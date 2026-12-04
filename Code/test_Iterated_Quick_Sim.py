# test_Iterated_Quick_Sim.py
# Comprehensive verification & benchmark suite for Iterated_Quick_Sim:
# 1. Symbolic AST & Decidable Guards (Iterated_Expr.py)
# 2. Regression tests on existing Level 1..4 Busy Beaver benchmarks
# 3. Real f_omega / Graham champions (8x2-w3, 9x2-w7, 10x2-Graham) + cert verification
# 4. Dedicated synthetic f_{omega+1} benchmark (2+ full f_omega iterations -> Level-(omega+1)
#    synthesis -> atomic f_{omega+1} collapse -> certificate export -> verify_cert.py)
# 5. Negative tamper tests confirming verify_cert.py fails loudly on any gap.

from __future__ import annotations

import json
import os
from pathlib import Path
import tempfile
import unittest

import IO
from Iterated_Expr import (
  F_Omega,
  F_Omega_Iter,
  F_Omega_Plus_1,
  ModInvariant,
  OrdinalLevel,
  SymLinearCombo,
  expr_from_dict,
  expr_to_dict,
  prove_ge,
  prove_gt,
  prove_gt_zero,
  symbolic_mod,
)
import Iterated_Quick_Sim
from Macro import Iterated_Proof_System, Tape, Turing_Machine
from Macro.Iterated_Proof_System import (
  IteratedProverLevel,
  ParameterizedTemplate,
  TraceEvent,
)
from NatExpr import InfNat
import verify_cert
from verify_cert import CertVerificationError, verify_certificate


class TestIteratedExprAndGuards(unittest.TestCase):
  def test_ordinal_level_ordering(self):
    l1 = OrdinalLevel.finite(1)
    l4 = OrdinalLevel.finite(4)
    lw = OrdinalLevel.omega()
    lw1 = OrdinalLevel.omega_plus_one()
    lw2 = lw1.succ()
    self.assertTrue(l1 < l4 < lw < lw1 < lw2)
    self.assertEqual(str(l4), "4")
    self.assertEqual(str(lw), "ω")
    self.assertEqual(str(lw1), "ω+1")
    self.assertEqual(OrdinalLevel.from_value(lw1.to_dict()), lw1)

  def test_symbolic_ast_never_evals_and_decidable_guards(self):
    inv = ModInvariant(fixed_residues=((2, 0), (4, 2), (8, 2)), min_k=2, min_x=1)
    fw = F_Omega(k=10, x=4, rule_id=5, mod_invariant=inv, min_k=2, min_x=1)
    self.assertIsNone(fw.try_eval())
    self.assertTrue(prove_gt_zero(fw))
    self.assertTrue(prove_ge(fw, 10**9))
    self.assertEqual(symbolic_mod(fw, 2), 0)
    self.assertEqual(symbolic_mod(fw, 4), 2)
    self.assertEqual(symbolic_mod(fw, 8), 2)
    self.assertEqual(fw % 4, 2)
    # Unproven modulus must return None (never guess!)
    self.assertIsNone(symbolic_mod(fw, 3))

    # Linear combinations preserve decidable bounds and modular arithmetic
    combo = 3 * fw + 5
    self.assertIsInstance(combo, SymLinearCombo)
    self.assertIsNone(combo.try_eval())
    self.assertTrue(prove_gt(combo, 10**6))
    self.assertEqual(symbolic_mod(combo, 4), (3 * 2 + 5) % 4)

    # F_Omega_Iter and F_Omega_Plus_1
    fwi = F_Omega_Iter(m=64, x=4, rule_id=5, mod_invariant=inv, min_x=1)
    fw1 = F_Omega_Plus_1(m=64, x=4, rule_id=6, mod_invariant=inv, min_m=1, min_x=1)
    self.assertIsNone(fwi.try_eval())
    self.assertIsNone(fw1.try_eval())
    self.assertTrue(prove_ge(fw1, 10**12))
    self.assertEqual(symbolic_mod(fw1, 8), 2)
    self.assertTrue(fw < fwi < fw1)
    # Round-trip JSON serialization
    self.assertEqual(expr_from_dict(expr_to_dict(fw1)), fw1)



  def test_mixed_expint_f_omega_sum_and_arrow_iterations(self):
    from Exp_Int import exp_int
    from Algebraic_Expression import Variable, VariableToExpression
    from Iterated_Expression import Iterated_Expression

    inv = ModInvariant(fixed_residues=((2, 0), (4, 2), (8, 2)), min_k=1, min_x=1)
    e1 = exp_int(2, exp_int(2, 16))
    e2 = exp_int(2, 2 * F_Omega_Plus_1(1, 5, rule_id=9, mod_invariant=inv) + 12)
    s = e1 + e2
    self.assertEqual(s.approx_str(), "~ f^1_ω(5)")

    # Arrow-notation iteration count: 3^^83
    x = Variable()
    tower_3_83 = Iterated_Expression(exp_int(3, VariableToExpression(x)), x, 1, 83)
    self.assertEqual(Iterated_Quick_Sim.format_iteration_count(tower_3_83), "3^^83")

  def test_bb37_halts_and_verifies(self):
    import Iterated_Expression
    tnf = "6LC3LB0RA2RA4LB5LC5LA_1RZ3RB1LC2RA3RB4LC3RA_3RB1LB3LC2RC4LC1LC6LA"
    tm = IO.parse_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.strict_proven = False  # This regression exercises the heuristic structural proof path.
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.compute_steps = False
    opts.quiet = True
    opts.motif_rle = True
    opts.max_loops = 100000
    self.addCleanup(setattr, Iterated_Expression, 'ALLOW_MOD_ITERATED', Iterated_Expression.ALLOW_MOD_ITERATED)
    Iterated_Expression.ALLOW_MOD_ITERATED = True
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 2, True, opts)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tf:
      cert_path = tf.name
    try:
      cert = Iterated_Quick_Sim.build_proof_certificate(tm, sim, 2, True)
      with open(cert_path, "w") as f:
        json.dump(cert, f)
      report = verify_cert.verify_certificate(cert, allow_partial=True)
      self.assertTrue(report["verified"])
      self.assertEqual(report["outcome_status"], "HALT")
    finally:
      if os.path.exists(cert_path):
        os.remove(cert_path)

  def test_iterated_enumerate_holdout_file(self):
    import Iterated_Enumerate
    with tempfile.TemporaryDirectory() as td:
      in_path = os.path.join(td, "holdouts.txt")
      out_path = os.path.join(td, "out.pb")
      with open(in_path, "w") as f:
        f.write("1RB2RA1LA3LA4LB_2LB2RC4LA2LA1RB_1RZ2RC3RB2LB1LB\n")
      Iterated_Enumerate.main([
        "--infile", in_path,
        "--no-expand",
        "--no-output",
        "--outfile", out_path,
        "--force",
        "--no-ctl",
        "--no-reverse-engineer",
        "--lin-steps", "0",
        "--max-loops", "5000",
      ])
      with IO.Reader(out_path) as reader:
        recs = list(reader)
      self.assertEqual(len(recs), 1)
      self.assertTrue(recs[0].is_halting())


class TestRegressionLevel1To4(unittest.TestCase):
  def setUp(self):
    self.root_dir = os.path.normpath(os.path.join(os.path.dirname(__file__), os.pardir))

  def test_regression_11x2_green(self):
    tm = IO.load_tm(Path(self.root_dir) / "Machines" / "11x2-Green", 0)
    opts = Iterated_Quick_Sim.create_default_iterated_options(prover_level=int(IteratedProverLevel.OMEGA_PLUS_1))
    opts.block_size = 2
    opts.backsymbol = True
    opts.limited_rules = False
    opts.max_loops = 100_000
    opts.print_final = False
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 2, True, opts)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    self.assertGreaterEqual(sim.prover.num_rules_by_level.get(4, 0), 1)
    self.assertEqual(sim.get_nonzeros().approx_str(), "~ 10 ↑↑↑ ~ 10^15.3")
    summary = verify_certificate(cert, allow_partial=True)
    self.assertTrue(summary["verified"])
    self.assertEqual(summary["outcome_status"], "HALT")

  def test_regression_ack34(self):
    tm = IO.parse_tm("1RB3LB1RZ2RA_2LC3RB1LC2RA_3RB1LB3LC2RC")
    opts = Iterated_Quick_Sim.create_default_iterated_options(prover_level=int(IteratedProverLevel.OMEGA_PLUS_1))
    opts.block_size = 2
    opts.backsymbol = True
    opts.limited_rules = False
    opts.max_loops = 25_000
    opts.max_steps_in_backsymbol = 250
    opts.print_final = False
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 2, True, opts)
    self.assertGreaterEqual(sim.prover.num_rules_by_level.get(4, 0), 1)
    self.assertEqual(sim.get_nonzeros().approx_str(), "~ 10 ↑↑↑ ~ 10^^65_533.6")
    self.assertTrue(verify_certificate(cert, allow_partial=True)["verified"])


class TestRealFOmegaChampions(unittest.TestCase):
  def setUp(self):
    self.root_dir = os.path.normpath(os.path.join(os.path.dirname(__file__), os.pardir))

  def _run_champion(self, rel_path: str, max_loops: int = 12_000):
    tm_path = Path(self.root_dir) / rel_path
    tm = IO.load_tm(tm_path, 0)
    with open(tm_path, "r", encoding="utf-8") as f:
      tnf_str = f.read().strip().splitlines()[0].strip()
    opts = Iterated_Quick_Sim.create_default_iterated_options(prover_level=int(IteratedProverLevel.OMEGA_PLUS_1))
    opts.strict_proven = False  # These real champions are proved via the heuristic path.
    opts.max_loops = max_loops
    opts.print_final = False
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, None, True, opts, tm_tnf_override=tnf_str)
    return sim, cert, tnf_str

  def test_8x2_w3_diagonalizes_to_omega_and_verifies(self):
    sim, cert, tnf = self._run_champion("Machines/8x2-w3", max_loops=12_000)
    self.assertGreaterEqual(len(sim.prover.omega_rules), 1)
    self.assertGreaterEqual(len(sim.prover.omega_super_steps), 1)
    summary = verify_certificate(cert, expected_tnf=tnf, allow_partial=True)
    self.assertTrue(summary["verified"])
    self.assertGreaterEqual(summary["omega_rules"], 1)
    self.assertGreaterEqual(summary["omega_applications"], 1)

  def test_10x2_graham_proves_omega_and_omega_plus_1_and_verifies(self):
    sim, cert, tnf = self._run_champion("Machines/10x2-Graham", max_loops=25_000)
    self.assertGreaterEqual(len(sim.prover.omega_rules), 1)
    self.assertGreaterEqual(len(sim.prover.omega_plus_1_rules), 1)
    self.assertGreaterEqual(len(sim.prover.omega_super_steps), 2)
    nz_str = sim.get_nonzeros().approx_str()
    self.assertNotIn("100000", nz_str)
    self.assertIn("_ω(", nz_str)
    summary = verify_certificate(cert, expected_tnf=tnf, allow_partial=True)
    self.assertTrue(summary["verified"])
    self.assertGreaterEqual(summary["omega_rules"], 1)
    self.assertGreaterEqual(summary["omega_plus_1_rules"], 1)
    self.assertGreaterEqual(summary["omega_applications"], 1)
    self.assertGreaterEqual(summary["omega_plus_1_applications"], 1)



  def test_bb35_halts_at_f_omega_4_and_verifies(self):
    tnf = "1RB2RA1LA3LA4LB_2LB2RC4LA2LA1RB_1RZ2RC3RB2LB1LB"
    tm = IO.parse_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options(prover_level=int(IteratedProverLevel.OMEGA_PLUS_1))
    opts.max_loops = 10_000
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.motif_rle = True
    opts.print_final = False
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, None, True, opts, tm_tnf_override=tnf)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    self.assertEqual(sim.prover.f_omega_iterations, 4)
    self.assertIn("f^4_ω(", sim.get_nonzeros().approx_str())
    summary = verify_certificate(cert, expected_tnf=tnf, allow_partial=True)
    self.assertTrue(summary["verified"])
    self.assertEqual(summary["outcome_status"], "HALT")

  def test_bb36_halts_at_transfinite_iter_and_verifies(self):
    tnf = "3LB3RA2RB1LA4RA0LC_4RA2RA3LB1LC5RC5RB_1RZ4LB3RB1LC1RB2LA"
    tm = IO.parse_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options(prover_level=int(IteratedProverLevel.OMEGA_PLUS_1))
    opts.max_loops = 10_000
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.motif_rle = True
    opts.print_final = False
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, None, True, opts, tm_tnf_override=tnf)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    self.assertIn("_ω(", sim.get_nonzeros().approx_str())
    summary = verify_certificate(cert, expected_tnf=tnf, allow_partial=True)
    self.assertTrue(summary["verified"])
    self.assertEqual(summary["outcome_status"], "HALT")


class TestSyntheticFOmegaPlus1Benchmark(unittest.TestCase):
  def setUp(self):
    import Iterated_Expression
    self._orig_allow_mod = Iterated_Expression.ALLOW_MOD_ITERATED
  def tearDown(self):
    import Iterated_Expression
    Iterated_Expression.ALLOW_MOD_ITERATED = self._orig_allow_mod
  # Dedicated end-to-end f_{omega+1} stress test verifying:
  # - Finite witness rules (Level 1 -> Level 2 -> Level 3)
  # - Counter-bound Level-omega rule synthesis & 2+ full f_omega iterations
  # - Automatic Level-(omega+1) loop synthesis by induction on outer counter m
  # - Atomic collapse of remaining m=62 iterations into F_Omega_Plus_1(62, ...)
  # - Decidable guards (prove_ge and symbolic_mod) after f_{omega+1} super-step
  # - Complete JSON certificate export (including raw concrete_segment) & verify_cert.py check
  # - Loud failure on tampered certificates.

  def test_end_to_end_f_omega_plus_1_and_cert_verification(self):
    # Use 2-state halting TM "1RB1LB_1LA1RZ" as the concrete TM backing the benchmark
    tnf = "1RB1LB_1LA1RZ"
    tm = IO.parse_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options(prover_level=int(IteratedProverLevel.OMEGA_PLUS_1))
    opts.strict_proven = False  # Synthetic benchmark exercises heuristic omega synthesis.
    opts.block_size = 1
    opts.backsymbol = False
    opts.record_trace = True
    opts.print_final = False

    sim = Iterated_Quick_Sim.Iterated_Simulator(tm, opts)
    prover = sim.prover

    # 1. Register 3 ascending finite witness rules (Levels 1, 2, 3)
    state_A = Turing_Machine.Simple_Machine_State(0)
    dummy_tape = Tape.Chain_Tape()
    dummy_tape.init(0, Turing_Machine.RIGHT, opts)
    for lvl in (1, 2, 3):
      t_init = dummy_tape.copy()
      t_diff = dummy_tape.copy()
      r = Iterated_Proof_System.Diff_Rule(
        t_init, t_diff, state_A, None, num_loops=4 * lvl, rule_num=prover.num_rules, level=lvl, states_last_seen={}
      )
      r.ordinal_level = OrdinalLevel.finite(lvl)
      prover.num_rules += 1
      prover.all_rules_ordered.append(r)
      prover.num_rules_by_ordinal[r.ordinal_level] += 1

    # 2. Register counter-bound Level-omega rule:
    #    Tape pattern: 0^inf  3^m  2^k  1^x  A> 0^inf
    #    Applies f_omega(k, x) atomically on (2^k, 1^x) with mod invariant (2->0, 4->2, 8->2).
    tpl = ParameterizedTemplate(
      binding_mode="counter",
      state=state_A,
      direction=Turing_Machine.RIGHT,
      dec_symbol=2,
      dec_min=1,
      dec_step=1,
      grow_symbol=1,
      grow_min=1,
      motif_symbols=(),
      anchor_left_suffix=(),
      right_symbols=(0,),
      stride=1,
      base_level=1,
      min_k=2,
      counter_symbol=2,
      counter_side=0,
    )
    mod_inv = ModInvariant(fixed_residues=((2, 0), (4, 2), (8, 2)), min_k=2, min_x=1)
    omega_rule = prover.register_counter_omega_rule(
      template=tpl,
      base_rule_num=0,
      witness_rule_nums=[0, 1, 2],
      recurrence_desc="Counter-bound diagonalization over Levels [1, 2, 3]: f_omega(k, x) = F_k(x)",
      mod_invariant=mod_inv,
      base_name="f_ω",
    )
    self.assertEqual(omega_rule.ordinal_level, OrdinalLevel.omega())

    # Record a concrete 2-step segment verified directly on raw TNF "1RB1LB_1LA1RZ"
    # Step 0: (head=0, state=0, tape={}) -> write 1, R, state 1 => (head=1, state=1, tape={0:1})
    # Step 1: (head=1, state=1, tape={0:1}) -> read 0 -> write 1, L, state 0 => (head=0, state=0, tape={0:1, 1:1})
    prover.trace_events.append(
      TraceEvent(
        kind="concrete_segment",
        loop_num=0,
        details={
          "start_tape": {},
          "start_head": 0,
          "start_state": 0,
          "num_steps": 2,
          "end_tape": {"0": 1, "1": 1},
          "end_head": 0,
          "end_state": 0,
        },
      )
    )

    # 3. Execute 2 full Level-omega iterations with outer counter 3^m decrementing (64 -> 63 -> 62)
    #    and Graham-style feedback: output of pass 1 feeds back as k for pass 2!
    def make_tape(m_val, k_val, x_val):
      t = Tape.Chain_Tape()
      t.init(0, Turing_Machine.RIGHT, opts)
      t.tape[0] = [
        Tape.Repeated_Symbol(0, InfNat()),
        Tape.Repeated_Symbol(3, m_val),
        Tape.Repeated_Symbol(2, k_val),
        Tape.Repeated_Symbol(1, x_val),
      ]
      t.tape[1] = [Tape.Repeated_Symbol(0, InfNat())]
      return t

    # Pass 1 (m = 64, k = 4, x = 4) -> Level-omega fires -> x1 = f_ω(4, 4)
    t1 = make_tape(64, 4, 4)
    res1 = prover.log_and_apply(t1, state_A, loop_num=10)
    self.assertEqual(res1.condition, Iterated_Proof_System.APPLY_RULE)
    x1 = res1.new_tape.tape[0][-1].num
    self.assertIsInstance(x1, F_Omega)
    self.assertEqual(symbolic_mod(x1, 4), 2)

    # Glue step decrements outer counter 64 -> 63 and feeds x1 back into depth counter k!
    # Pass 2 (m = 63, k = x1, x = 4) -> Level-omega fires -> x2 = f_ω(f_ω(4, 4), 4)
    # This 2nd Level-omega super-step automatically triggers Level-(omega+1) synthesis!
    t2 = make_tape(63, x1, 4)
    res2 = prover.log_and_apply(t2, state_A, loop_num=25)
    self.assertEqual(res2.condition, Iterated_Proof_System.APPLY_RULE)
    x2 = res2.new_tape.tape[0][-1].num
    self.assertIsInstance(x2, F_Omega)
    self.assertEqual(len(prover.omega_plus_1_rules), 1)
    w1_rule = prover.omega_plus_1_rules[0]
    self.assertEqual(w1_rule.ordinal_level, OrdinalLevel.omega_plus_one())
    self.assertEqual(w1_rule.feedback_mode, "k_feedback")

    # Pass 3 (m = 62, k = x2, x = 4) -> Level-(omega+1) rule fires ATOMICALLY!
    # Collapses all 62 remaining iterations in a single f_{omega+1}(62, x2) super-step!
    t3 = make_tape(62, x2, 4)
    res3 = prover.log_and_apply(t3, state_A, loop_num=40)
    self.assertEqual(res3.condition, Iterated_Proof_System.APPLY_RULE)
    sim.tape = res3.new_tape
    sim.state = state_A
    sim.op_state = Turing_Machine.HALT
    sim.num_loops = 41

    final_x = sim.tape.tape[0][-1].num
    self.assertIsInstance(final_x, F_Omega_Plus_1)
    self.assertTrue(prove_ge(final_x, 10**12))
    self.assertEqual(symbolic_mod(final_x, 2), 0)
    self.assertEqual(symbolic_mod(final_x, 4), 2)
    self.assertEqual(symbolic_mod(final_x, 8), 2)

    # 4. Export JSON certificate and verify with standalone verify_cert.py
    cert = Iterated_Quick_Sim.build_proof_certificate(tm, sim, block_size=1, backsymbol=False, tm_tnf_override=tnf)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tmp:
      json.dump(cert, tmp, indent=2)
      cert_path = tmp.name

    try:
      with open(cert_path, "r", encoding="utf-8") as f:
        loaded = json.load(f)
      summary = verify_certificate(loaded, expected_tnf=tnf, allow_partial=True)
      self.assertTrue(summary["verified"])
      self.assertEqual(summary["finite_rules"], 3)
      self.assertEqual(summary["omega_rules"], 1)
      self.assertEqual(summary["omega_plus_1_rules"], 1)
      self.assertEqual(summary["omega_applications"], 2)
      self.assertEqual(summary["omega_plus_1_applications"], 1)
      self.assertGreaterEqual(summary["concrete_segments_verified"], 1)
      self.assertEqual(summary["outcome_status"], "HALT")

      # 5. Negative tamper tests: verify_cert MUST fail loudly on any gap!
      # (a) TNF mismatch
      with self.assertRaises(CertVerificationError):
        verify_certificate(loaded, expected_tnf="1RB0LB_1LA1RZ")

      # (b) Broken inner_omega_rule_id reference
      bad1 = json.loads(json.dumps(loaded))
      bad1["rules"]["omega_plus_1_rules"][0]["inner_omega_rule_id"] = 999
      with self.assertRaises(CertVerificationError):
        verify_certificate(bad1, expected_tnf=tnf)

      # (c) Tampered concrete segment (wrong end_head)
      bad2 = json.loads(json.dumps(loaded))
      bad2["execution_trace"][0]["end_head"] = 99
      with self.assertRaises(CertVerificationError):
        verify_certificate(bad2, expected_tnf=tnf)

      # (d) Guard violation (k_arg below min_k)
      bad3 = json.loads(json.dumps(loaded))
      bad3["execution_trace"][1]["k_arg"] = {"type": "Const", "val": 0}
      with self.assertRaises(CertVerificationError):
        verify_certificate(bad3, expected_tnf=tnf)
    finally:
      os.unlink(cert_path)


  def test_motif_touch_tracking_no_false_halt(self):
    # Regression test: motif compression on back_dir must update min_untouched_prefix
    # so limited rules never drop motif increments (and -O never produces a false halt).
    tm = IO.parse_tm("1RB2LD2LB_1LC2LA0RB_2LD0LB---_2RB0LB2RA")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.block_size = 3
    opts.backsymbol = True
    opts.motif_rle = True
    opts.compute_steps = True
    opts.max_loops = 20_000
    opts.record_trace = False
    opts.print_final = False
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 3, True, opts)
    self.assertEqual(sim.op_state, Turing_Machine.RUNNING)
    self.assertEqual(int(sim.step_num), 163_720)
    self.assertEqual(int(sim.get_nonzeros()), 138)

  def test_symlinearcombo_audit_invariants(self):
    from fractions import Fraction
    inv = ModInvariant(fixed_residues=((2, 0),), min_k=1, min_x=1)
    a = F_Omega(5, 3, rule_id=1, mod_invariant=inv)
    b = F_Omega(6, 3, rule_id=2, mod_invariant=inv)
    # Order-independent equality and hashing
    c1 = a + b + 3
    c2 = b + a + 3
    self.assertEqual(c1, c2)
    self.assertEqual(hash(c1), hash(c2))
    # Fraction scaling
    half = (2 * a + 4) * Fraction(1, 2)
    self.assertEqual(half, a + 2)
    # prove_ge must not blindly approve huge bounds > 10**9 or huge negative const offsets
    self.assertTrue(prove_ge(a, 100))
    self.assertFalse(prove_ge(a - 10**15, 1))
    self.assertFalse(prove_ge(-1 * a, 1))

  def test_m6_5x3_halts_and_verifies(self):
    import Iterated_Expression
    tnf = "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB"
    tm = IO.parse_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.motif_rle = False
    opts.compute_steps = False
    opts.quiet = True
    opts.max_loops = 10_000
    opts.record_trace = True
    opts.print_final = False
    self.addCleanup(setattr, Iterated_Expression, 'ALLOW_MOD_ITERATED', Iterated_Expression.ALLOW_MOD_ITERATED)
    Iterated_Expression.ALLOW_MOD_ITERATED = True
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts, tm_tnf_override=tnf)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    rep = verify_cert.verify_certificate(cert, expected_tnf=tnf)
    self.assertTrue(rep["verified"])
    self.assertEqual(rep["outcome_status"], "HALT")


  def test_approx_str_f_omega_dominance(self):
    import Exp_Int
    inv = ModInvariant(fixed_residues=((2, 0),), min_k=1, min_x=1)
    small = F_Omega(5, 2, rule_id=1, mod_invariant=inv)
    big_k = Exp_Int.exp_int(2, 65536)
    big = F_Omega(big_k, small, rule_id=2, mod_invariant=inv)
    # Large k must dominate smaller nested x in approx_str
    self.assertNotIn("f_ω(5)", big.approx_str())
    self.assertTrue(big.approx_str().startswith("~ f_ω("))
    # SymLinearCombo must pick the larger F_Omega term
    combo = small + big
    self.assertEqual(combo.approx_str(), big.approx_str())
    # Nested f_ω(6, f_ω(2^65536, 2)) must unwrap to inner larger k, not f_ω(6)
    nested = F_Omega(6, big, rule_id=3, mod_invariant=inv)
    self.assertEqual(nested.approx_str(), big.approx_str())

  def test_bb7_halts_with_structural_induction_and_verifies(self):
    import Iterated_Expression
    tnf = "1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB"
    tm = IO.parse_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.strict_proven = False  # BB(7) regression depends on structural induction.
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.motif_rle = True
    opts.inductive = True
    opts.compute_steps = False
    opts.quiet = True
    opts.max_loops = 20_000
    opts.record_trace = True
    opts.print_final = False
    self.addCleanup(setattr, Iterated_Expression, 'ALLOW_MOD_ITERATED', Iterated_Expression.ALLOW_MOD_ITERATED)
    Iterated_Expression.ALLOW_MOD_ITERATED = True
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 8, True, opts, tm_tnf_override=tnf)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    self.assertEqual(sim.prover.num_failed_proofs, 0)
    nz_approx = sim.get_nonzeros().approx_str()
    self.assertTrue(nz_approx.startswith("~ f^2_ω(~ 10^^65_533"), f"Unexpected nonzeros: {nz_approx}")
    rep = verify_cert.verify_certificate(cert, expected_tnf=tnf)
    self.assertTrue(rep["verified"])
    self.assertEqual(rep["outcome_status"], "HALT")
    self.assertEqual(rep["structural_lemmas"], 2)

  def test_strict_proven_strong_induction_and_gating(self):
    import Iterated_Expression
    # 1. BB(3,5) halts under --strict-proven via genuine non-circular Strong Induction (Unwind-Rewind).
    tnf = "1RB2RA1LA3LA4LB_2LB2RC4LA2LA1RB_1RZ2RC3RB2LB1LB"
    tm = IO.parse_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.motif_rle = True
    opts.strict_proven = True
    opts.compute_steps = False
    opts.quiet = True
    opts.max_loops = 10_000
    opts.print_final = False
    self.addCleanup(setattr, Iterated_Expression, 'ALLOW_MOD_ITERATED', Iterated_Expression.ALLOW_MOD_ITERATED)
    Iterated_Expression.ALLOW_MOD_ITERATED = True
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts, tm_tnf_override=tnf)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    self.assertGreaterEqual(len(sim.prover.omega_rules), 1)
    for r in sim.prover.omega_rules:
      self.assertEqual(r.proof_status, "PROVEN_BY_INDUCTION")
    # 2. 10x2-Green halts cleanly under --strict-proven with 0 heuristic steps.
    tm_green = IO.get_tm("../Machines/10x2-Green")
    opts2 = Iterated_Quick_Sim.create_default_iterated_options()
    opts2.exp_zero_exponents = True
    opts2.exp_mod_iterated = True
    opts2.strict_proven = True
    opts2.compute_steps = False
    opts2.quiet = True
    opts2.max_loops = 5_000
    opts2.print_final = False
    sim2, _ = Iterated_Quick_Sim.run_iterated_sim(tm_green, 2, True, opts2)
    self.assertEqual(sim2.op_state, Turing_Machine.HALT)

  def test_expint_iterative_comparison_no_recursion_error(self):
    import sys
    import Exp_Int
    old_lim = sys.getrecursionlimit()
    old_depth = Exp_Int.MAX_DEPTH
    try:
      sys.setrecursionlimit(1000)
      Exp_Int.MAX_DEPTH = 2000
      a = Exp_Int.exp_int(2, 1001)
      b = Exp_Int.exp_int(2, 1001) + 1
      for _ in range(1200):
        a = Exp_Int.exp_int(2, a)
        b = Exp_Int.exp_int(2, b)
      self.assertEqual((b - a).sign, 1)
      self.assertFalse(b == a)
      self.assertTrue(b > a)
      self.assertTrue(a < b)
      # Exact small-diff edge case: 1 * 2^(2^1001 + 1) < 10 * 2^(2^1001)
      x = Exp_Int.exp_int(2, 1001)
      u = Exp_Int.exp_int(2, x + 1)
      v = 10 * Exp_Int.exp_int(2, x)
      self.assertTrue(u < v)
      self.assertTrue(v > u)
      self.assertEqual((v - u).sign, 1)
    finally:
      sys.setrecursionlimit(old_lim)
      Exp_Int.MAX_DEPTH = old_depth

  def test_f_omega_nested_super_finite_order(self):
    from Iterated_Expr import F_Omega, prove_ge
    inner = F_Omega(k=6, x=1, rule_id="r_in", base_name="f_ω", min_k=1, min_x=1)
    outer = F_Omega(k=5, x=inner, rule_id="r_out", base_name="f_ω_10", min_k=6, min_x=2)
    self.assertTrue(inner.guaranteed_super_finite())
    self.assertTrue(outer.guaranteed_super_finite())
    self.assertTrue((outer - 2) > 0)
    self.assertTrue(prove_ge(outer - 2, 1))
    # Huge Python int vs ExpInt soundness check (2^1000 vs 2^2000)
    import Exp_Int
    e1000 = Exp_Int.exp_int(2, 1000)
    self.assertTrue(e1000 < (1 << 2000))
    self.assertFalse(e1000 > (1 << 2000))
    self.assertTrue(e1000 == (1 << 1000))

  def test_verify_cert_rational_exp_denom_and_motif_replay(self):
    import json, os, subprocess, sys, tempfile
    import verify_cert
    # Unit check: 2 * (-5 + 5 * 2^((-4 + A)/2)) + 11 == (1 + 5 * 2^((-2 + A)/2))
    cands = verify_cert._format_exp_mul_add(
      2, -5, 5, 2, "((-4 + 5 * 2^9)/2)", 11, denom=1
    )
    self.assertIn("(1 + 5 * 2^((-2 + 5 * 2^9)/2))", cands)
    self.assertNotIn("(1 + 5 * 2^((-4 + 5 * 2^9)/2))", cands)
    # End-to-end strict-proven export + --strict-replay verification + tamper rejection
    tm = "1RB3LB3LA2RC_2LC---0RC3RB_3LA0LC1RB2RA"
    with tempfile.TemporaryDirectory() as td:
      cert_path = os.path.join(td, "cert.json")
      r1 = subprocess.run(
        [sys.executable, "-O", "Iterated_Quick_Sim.py", tm, "-n", "2", "--strict-proven", "--no-steps", f"--export-cert={cert_path}"],
        capture_output=True, text=True, check=False,
      )
      self.assertEqual(r1.returncode, 0, r1.stdout + r1.stderr)
      with open(cert_path, "r", encoding="utf-8") as f:
        data = json.load(f)
      summary = verify_cert.verify_certificate(data, expected_tnf=tm, strict_replay=True)
      self.assertTrue(summary["verified"])
      self.assertEqual(summary["unverified_finite_rules"], [])
      # Tamper the reported nonzero formula; the strict replay must reject it.
      repr_str = data["outcome"]["nonzeros"]["repr"]
      self.assertIn(" * 2^", repr_str)
      data["outcome"]["nonzeros"]["repr"] = repr_str.replace(" * 2^", " * 3^", 1)
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(data, expected_tnf=tm, strict_replay=True)

if __name__ == "__main__":
  unittest.main()
