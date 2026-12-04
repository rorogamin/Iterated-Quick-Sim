#!/usr/bin/env python3
"""Regression tests for Iterated Quick Sim v1.0.22."""

from __future__ import annotations

import copy
import json
import os
import subprocess
import sys
import tempfile
import tomllib
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import Benchmark
import IO
import Iterated_Quick_Sim
import verify_cert


CODE_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.join(os.path.dirname(CODE_DIR), "certs")


def _load_cert(name: str) -> dict:
  with open(os.path.join(CERTS_DIR, name), "r", encoding="utf-8") as f:
    return json.load(f)


class TestMalformedCertificates(unittest.TestCase):
  def setUp(self):
    self.cert = _load_cert("bb7_halt_cert.json")

  def test_null_macro_config_rejected_cleanly(self):
    c = copy.deepcopy(self.cert)
    c["macro_config"] = None
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, replay_timeout=0.5)

  def test_non_object_macro_config_rejected_cleanly(self):
    for bad in ([], 0, "x", True):
      c = copy.deepcopy(self.cert)
      c["macro_config"] = bad
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(c, replay_timeout=0.5)

  def test_missing_macro_config_rejected_cleanly(self):
    c = copy.deepcopy(self.cert)
    del c["macro_config"]
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, replay_timeout=0.5)

  def test_cli_reports_failure_without_traceback(self):
    c = copy.deepcopy(self.cert)
    c["macro_config"] = None
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
      json.dump(c, f)
      path = f.name
    try:
      proc = subprocess.run(
        [sys.executable, "-O", "verify_cert.py", path],
        cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
      )
    finally:
      os.unlink(path)
    self.assertEqual(proc.returncode, 1, proc.stderr)
    self.assertIn("VERIFICATION FAILED", proc.stderr)
    self.assertNotIn("Traceback", proc.stderr)


class TestLinearRuleSymbolicBlock(unittest.TestCase):
  def test_linear_rule_with_symbolic_block_does_not_crash(self):
    # Regression: apply_linear_rule used the unimported module name
    # Algebraic_Expression and raised NameError on this machine at -n 2.
    tm = "1RB2LB---3LA_2LA2LB3RB1RC_2RC3RC2LA1LC"
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", tm, "-n", "2",
       "--max-loops=1000", "--json"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
    )
    self.assertNotIn("Traceback", p.stderr)
    self.assertNotIn("NameError", p.stderr)
    self.assertEqual(json.loads(p.stdout.strip().splitlines()[-1])["status"], "OVER_LOOPS")


class TestTransfiniteMultFunc(unittest.TestCase):
  def test_mult_func_falls_back_to_iterated_expression(self):
    # Regression: a Level-(omega+1) repeat count times an f_omega block count has no
    # product representation; the iterated form must be used instead of raising.
    from Macro.Rule_Func import Mult_Func
    from Iterated_Expr import Variable, F_Omega, F_Omega_Plus_1
    from Iterated_Expression import Iterated_Expression

    f = Mult_Func(Variable(), 0, 2, 4)
    start = F_Omega(7, 2 * F_Omega_Plus_1(10, 5) + 1)
    reps = F_Omega_Plus_1(10, 5)
    out = f.apply_rep(start, reps)
    self.assertIsInstance(out, Iterated_Expression)

  def test_closed_form_matches_iterated_expression(self):
    # x -> 2x + 4 applied n times is 5*2^n - 4; the fallback must agree with it.
    from Macro.Rule_Func import Mult_Func
    from Iterated_Expr import Variable
    from Iterated_Expression import Iterated_Expression
    from NatExpr import to_BigInterval

    f = Mult_Func(Variable(), 0, 2, 4)
    for n in (0, 1, 3, 5):
      expected = 5 * 2 ** n - 4
      for expr in (f.apply_rep(1, n), Iterated_Expression(f.expr, f.var, 1, n)):
        bound = to_BigInterval(expr)
        self.assertEqual(bound.lower.try_eval(), expected)
        self.assertEqual(bound.upper.try_eval(), expected)

  def test_bb35_transfinite_block_count_machine_halts(self):
    # Regression: this machine hit "Cannot multiply SymLinearCombo by 2^f_{omega+1}(...)"
    # and exited EXPRESSION_TOO_COMPLEX at loop 2,609; it must halt.  Rejecting an
    # omitted motif whose real neighbour is only a motif fragment changes the
    # macro path (2,833 loops instead of the old 2,617-loop shortcut), but the
    # machine still halts.
    tm = "4RB3RA1LC2RB1RZ_3LC3LA4LA2RB3LB_3RA1LA3LC2RC4LB"
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", tm, "--json", "--no-strict-proven"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=120,
    )
    self.assertNotIn("Traceback", p.stderr)
    self.assertEqual(p.returncode, 0, p.stderr)
    data = json.loads(p.stdout.strip().splitlines()[-1])
    self.assertEqual(data["status"], "HALT")
    self.assertEqual(data["total_loops"], 2833)
    self.assertTrue(data["score_exact"])

  def test_mult_func_zero_reps_returns_start(self):
    # Zero applications is the start itself, even when the start is symbolic.
    from Macro.Rule_Func import Mult_Func
    from Iterated_Expr import F_Omega, Variable

    start = F_Omega(3, 5)
    self.assertIs(Mult_Func(Variable(), 0, 2, 4).apply_rep(start, 0), start)

  def test_mult_func_coef_one_is_additive(self):
    # coef == 1 is x -> x + const; the closed form divides by coef - 1.
    from Macro.Rule_Func import Mult_Func
    from Iterated_Expr import Variable

    self.assertEqual(Mult_Func(Variable(), 0, 1, 5).apply_rep(3, 4), 23)

  def test_mult_func_coef_one_negative_const_rejected(self):
    # coef=1 with const<0 is decreasing; it used to divide by coef-1 in compute_min.
    from Macro.Rule_Func import Mult_Func
    from Iterated_Expr import Variable

    with self.assertRaises(ValueError):
      Mult_Func(Variable(), 0, 1, -5)

  def test_mult_func_depth_cap_falls_back(self):
    # The ExpInt depth cap can strike while building m_n, not just at the product.
    import Exp_Int
    from Macro.Rule_Func import Mult_Func
    from Iterated_Expr import Variable
    from Iterated_Expression import Iterated_Expression

    old_depth = Exp_Int.MAX_DEPTH
    try:
      Exp_Int.MAX_DEPTH = 10_000
      reps = 1
      for _ in range(60):
        reps = Exp_Int.exp_int(2, reps)
      Exp_Int.MAX_DEPTH = 50
      out = Mult_Func(Variable(), 0, 2, 4).apply_rep(1, reps)
      self.assertIsInstance(out, Iterated_Expression)
    finally:
      Exp_Int.MAX_DEPTH = old_depth


class TestExpIntTrivialBases(unittest.TestCase):
  def test_exp_int_does_not_hang_on_base_one_or_zero(self):
    # 1^n and 0^n used to construct an ExpTerm and hang in normalization.
    from Exp_Int import exp_int

    self.assertEqual(exp_int(1, 10 ** 6), 1)
    self.assertEqual(exp_int(0, 5), 0)
    with self.assertRaises(ZeroDivisionError):
      exp_int(0, -1)


class TestTapeSymbolicArithmeticFallback(unittest.TestCase):
  def test_symbolic_block_count_does_not_crash_get_nonzeros(self):
    from Macro import Tape
    from Iterated_Expr import F_Omega
    from Exp_Int import exp_int
    from Big_Interval import BigInterval

    class Block:
      def __init__(self, symbol, num):
        self.symbol = symbol
        self.num = num

    tape = Tape.Chain_Tape()
    tape.tape = [[Block(0, 1), Block(1, F_Omega(3, 5))], [Block(0, 1)]]
    value = exp_int(2, 10 ** 6)
    out = tape.get_nonzeros(lambda sym: value if sym == 1 else 0, 5)
    self.assertIsInstance(out, BigInterval)
    # The 5 is kept; the unrepresentable product is dropped, not crashed on.
    self.assertEqual(out.lower.try_eval(), 5)
    self.assertEqual(out.upper.try_eval(), 5)
    self.assertTrue(tape.score_is_fallback)


class TestSimScoreFallbackFlag(unittest.TestCase):
  def test_tape_fallback_marks_score_not_exact(self):
    from Macro import Tape
    from Iterated_Expr import F_Omega
    from Exp_Int import exp_int
    from Big_Interval import BigInterval
    from Iterated_Quick_Sim import Iterated_Simulator

    class Block:
      def __init__(self, symbol, num):
        self.symbol, self.num = symbol, num

    value = exp_int(2, 10 ** 6)

    class Machine:
      eval_symbol = staticmethod(lambda sym: value if sym == 1 else 0)
      eval_state = staticmethod(lambda state: 5)

    tape = Tape.Chain_Tape()
    tape.tape = [[Block(0, 1), Block(1, F_Omega(3, 5))], [Block(0, 1)]]

    class Fake(Iterated_Simulator):
      def __init__(self):
        self.tape = tape
        self.machine = Machine()
        self.state = 0
        self.score_is_fallback = False

    fake = Fake()
    out = fake.get_nonzeros()
    self.assertIsInstance(out, BigInterval)
    self.assertTrue(fake.score_is_fallback)
    self.assertTrue(tape.score_is_fallback)


class TestCompactSymbolicOutput(unittest.TestCase):
  def test_champion_latex_uses_compact_number(self):
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py",
       "1RB3LB---2RA_2LC3RB1LC2RA_3RB1LB3LC2RC",
       "-n", "2", "--max-loops", "150000", "--latex", "--no-strict-proven"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=180,
    )
    self.assertEqual(p.returncode, 0, p.stderr)
    self.assertNotIn("λ", p.stdout)
    self.assertIn("no compact LaTeX form", p.stdout)
    self.assertIn("approximate score: ~ f_ω(15)", p.stdout)

  def test_programmatic_defaults_to_strict_proven(self):
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    self.assertTrue(opts.strict_proven)
    self.assertTrue(Iterated_Quick_Sim.STRICT_PROVEN_DEFAULT)
    opts.max_loops = 60000
    opts.time_limit = 30
    opts.quiet = True
    opts.print_final = False
    tnf = "1RB3LB1RZ2RA_2LC3RB1LC2RA_3RB1LB3LC2RC"
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(IO.get_tm(tnf), 2, True, opts)
    self.assertNotEqual(str(sim.op_state), "Halt")

  def test_strict_proven_is_default_and_no_flag_allows_heuristics(self):
    """The CLI must default to strict proofs; --no-strict-proven restores heuristic hunting."""
    tnf = "1RB3LB1RZ2RA_2LC3RB1LC2RA_3RB1LB3LC2RC"
    base = [sys.executable, "-O", "Iterated_Quick_Sim.py", tnf, "-n", "2", "--max-loops", "60000", "--json"]
    strict = subprocess.run(base, cwd=CODE_DIR, capture_output=True, text=True, timeout=120)
    self.assertEqual(strict.returncode, 3, strict.stderr)
    strict_data = json.loads(strict.stdout.strip().splitlines()[-1])
    self.assertEqual(strict_data["status"], "OVER_LOOPS")
    self.assertEqual(strict_data["proof_classification"], "UNDECIDED")

    heuristic = subprocess.run(base + ["--no-strict-proven"], cwd=CODE_DIR, capture_output=True, text=True, timeout=120)
    self.assertEqual(heuristic.returncode, 0, heuristic.stderr)
    heuristic_data = json.loads(heuristic.stdout.strip().splitlines()[-1])
    self.assertEqual(heuristic_data["status"], "HALT")
    self.assertEqual(heuristic_data["proof_classification"], "HEURISTIC_EXTRAPOLATION")


class TestMonotoneOmegaLevel(unittest.TestCase):
  """The printed f_ω(k) index must never fall below the deepest level the run applied.

  f_k applied to a value already at level L is still at level max(k, L), and tape
  values only grow, so the deepest applied level is a sound lower bound. Before this
  fix the BB(3,4) champion (published score (2 ↑^15 5)+14, level 15) printed ~f_ω(6)
  because the final expression had overwritten the level-15 stage.
  """

  CHAMPION = "1RB3LB---2RA_2LC3RB1LC2RA_3RB1LB3LC2RC"

  def _run(self, loops):
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.strict_proven = False  # This champion is a heuristic level-15 proof.
    opts.block_size = 2
    opts.auto_block_size = False
    opts.motif_rle = True
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.no_exp_zero_exponents = False
    opts.no_exp_mod_iterated = False
    opts.max_loops = loops
    opts.record_trace = False
    opts.compute_steps = False
    opts.print_final = False
    opts.time_limit = 120
    return Iterated_Quick_Sim.run_iterated_sim(
      IO.get_tm(self.CHAMPION), 2, True, opts, tm_tnf_override=self.CHAMPION)[0]

  def test_ordinal_floor_raises_printed_index(self):
    from Iterated_Expr import F_Omega
    from NatExpr import approx_str
    self.assertEqual(approx_str(F_Omega(k=6, x=5), ordinal_floor=15), "~ f_ω(15)")

  def test_ordinal_floor_never_lowers_index(self):
    from Iterated_Expr import F_Omega
    from NatExpr import approx_str
    self.assertEqual(approx_str(F_Omega(k=20, x=5), ordinal_floor=15), "~ f_ω(20)")

  def test_champion_reports_level_15_and_floor_is_monotone(self):
    Floor = Iterated_Quick_Sim.approx_str
    sim10 = self._run(10000)
    sim50 = self._run(50000)
    f10 = sim10.prover.max_omega_level
    f50 = sim50.prover.max_omega_level
    self.assertLessEqual(f10, f50)
    self.assertEqual(f50, 15)
    self.assertEqual(Floor(sim10.get_nonzeros(), ordinal_floor=f10), f"~ f_ω({f10})")
    self.assertEqual(Floor(sim50.get_nonzeros(), ordinal_floor=f50), "~ f_ω(15)")


class TestVersionConsistency(unittest.TestCase):
  def test_version_agrees_across_all_published_artifacts(self):
    # The version constant alone proves nothing: it must agree with the packaged
    # metadata, the README release name, the CLI/JSON output, and a certificate that
    # this exact build exports and the verifier accepts.
    v = Iterated_Quick_Sim.IQS_VERSION
    root = os.path.dirname(CODE_DIR)
    with open(os.path.join(root, "pyproject.toml"), "rb") as f:
      self.assertEqual(tomllib.load(f)["project"]["version"], v)
    with open(os.path.join(root, "README.md"), "r", encoding="utf-8") as f:
      self.assertIn(f"# Iterated-Quick-Sim (`v{v}`)", f.read())

    cli = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "--version"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
    )
    self.assertEqual(cli.stdout.strip(), f"Iterated_Quick_Sim {v}")

    js = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB1RZ_1LA1RA", "--json"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
    )
    self.assertEqual(json.loads(js.stdout)["version"], v)

    tm = IO.get_tm("1RB1RZ_1LA1RA")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.print_final = False
    opts.compute_steps = True
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, False, opts)
    cert = Iterated_Quick_Sim.build_proof_certificate(tm, sim, 1, False)
    self.assertEqual(cert["prover_version"], v)
    res = verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)
    self.assertTrue(res["verified"])

  def test_three_component_prover_version_accepted(self):
    c = _load_cert("bb7_halt_cert.json")
    c["prover_version"] = "1.0.22"
    res = verify_cert.verify_certificate(c, replay_timeout=0.5)
    self.assertTrue(res["verified"])

  def test_four_component_prover_version_still_accepted(self):
    c = _load_cert("bb7_halt_cert.json")
    c["prover_version"] = "1.0.22.1"
    res = verify_cert.verify_certificate(c, replay_timeout=0.5)
    self.assertTrue(res["verified"])

  def test_pre_21_prover_version_rejected(self):
    c = _load_cert("bb7_halt_cert.json")
    c["prover_version"] = "1.0.20.99"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, replay_timeout=0.5)


class TestBenchmarkPresetGroups(unittest.TestCase):
  def test_every_preset_group_resolves(self):
    for group in Benchmark.PRESET_GROUPS:
      cfgs = Benchmark._resolve_config_names(None, group)
      self.assertTrue(cfgs, group)

  def test_modifiers_group_contains_const_blocks_preset(self):
    names = [c.name for c in Benchmark._resolve_config_names(None, "modifiers")]
    self.assertIn("plus_const_blocks", names)

  def test_unknown_preset_name_reports_choices(self):
    with self.assertRaises(ValueError) as ctx:
      Benchmark._resolve_config_names("definitely_not_a_preset", None)
    self.assertIn("Choices", str(ctx.exception))


class TestCondensedStatusOutput(unittest.TestCase):
  def test_condensed_cli_output(self):
    import re

    p = subprocess.run(
      [
        sys.executable, "-O", "Iterated_Quick_Sim.py",
        "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB",
        "-n", "1", "--no-motif-rle", "--strict-proven",
      ],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=120,
    )
    self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
    out = p.stdout

    self.assertRegex(out, r"Loops: [\d_]+ \(\d+% Base, \d+% Macro, \d+% Chain, \d+% Prover, \d+% Rule\)")
    self.assertIn("FGH iters: ", out)
    m = re.search(r"Rules by level: \{([^}]*)\}", out)
    self.assertIsNotNone(m, out)
    labels = [part.split(":", 1)[0].strip() for part in m.group(1).split(",")]
    self.assertIn("ω", labels)
    nums = [int(label) for label in labels if label.isdigit()]
    self.assertEqual(nums, sorted(nums, reverse=True))
    self.assertRegex(out, r"Elapsed time: \d+\.\d{3}s")
    max_span = re.search(r"^Max Span: (.+)$", out, re.M)
    self.assertIsNotNone(max_span, out)
    self.assertNotEqual(max_span.group(1).strip(), "0", out)
    for obsolete in ("Times Applied:", "Tape copies:", "Iterated rules proven:", "Num Nonzeros:", "\nSpan:"):
      self.assertNotIn(obsolete, out)

  def test_short_approx_str_big_interval(self):
    from Big_Interval import BigInterval, Knuth10
    from NatExpr import short_approx_or_full_str, short_approx_str

    lower = Knuth10(1000, 0, 0, 0)
    upper = Knuth10(1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1)
    self.assertEqual(short_approx_str(BigInterval(lower, upper)), "10↑¹⁰ ...")
    self.assertEqual(short_approx_or_full_str(5), "5")

  def test_span_fallback_preserves_lower_bound(self):
    import unittest.mock as mock
    import Exp_Int
    import Iterated_Quick_Sim
    from Macro import Simulator

    sim = Iterated_Quick_Sim.Iterated_Simulator.__new__(Iterated_Quick_Sim.Iterated_Simulator)
    sim._cur_span = 7
    sim._max_span = 0
    sim._backsymbol_extra = lambda: 0
    with mock.patch.object(Simulator.Simulator, "_update_span", side_effect=ValueError("boom")):
      sim._update_span(recompute=True)
    self.assertEqual(sim._max_span, 7)

    class Tape:
      def get_macro_size(self):
        return 9

    sim._cur_span = 11
    sim._max_span = 0
    with mock.patch.object(Simulator.Simulator, "_update_span", side_effect=Exp_Int.ExpIntException("boom")):
      sim._update_span(recompute=True)
    self.assertEqual(sim._max_span, 11)

    sim._cur_span = 0
    sim._max_span = 0
    sim.tape = Tape()
    with mock.patch.object(Simulator.Simulator, "_update_span", side_effect=ValueError("boom")):
      sim._update_span(recompute=True)
    self.assertEqual(sim._max_span, 9)

  def test_legacy_scripts_redirect(self):
    import Quick_Sim
    import Enumerate

    self.assertTrue(callable(Quick_Sim.run))
    self.assertTrue(callable(Enumerate.main))
    for script, target in (("Quick_Sim.py", "Iterated_Quick_Sim.py"), ("Enumerate.py", "Iterated_Enumerate.py")):
      p = subprocess.run(
        [sys.executable, script], cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
      )
      self.assertEqual(p.returncode, 2, f"{script}: {p.stdout}{p.stderr}")
      self.assertIn(f"Wrong script -- run {target} for the Iterated version.", p.stderr)


if __name__ == "__main__":
  unittest.main()
