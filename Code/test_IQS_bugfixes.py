#!/usr/bin/env python3
"""Comprehensive regression tests for Iterated Quick Sim TM bug fixes."""

from __future__ import annotations

from fractions import Fraction
import json
import math
import os
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import Algebraic_Expression
import Big_Interval
from Big_Interval import BigInterval, Knuth10
import Exp_Int
from Exp_Int import ExpInt, ExpIntException, ExpTerm, exp_int
import IO
import io_pb2
import Iterated_Batch
import Iterated_Expr
from Iterated_Expr import (
  F_Omega,
  F_Omega_Iter,
  F_Omega_Plus_1,
  IteratedExprGaveUp,
  ModInvariant,
  OrdinalLevel,
  SymLinearCombo,
  SymbolicFGHExpr,
  _ordinal_rank,
  expr_from_dict,
  expr_to_dict,
  safe_lower_bound,
)
import Iterated_Expression
from Iterated_Expression import Iterated_Expression as ItExpr, Iterated_Math, Iterated_Term
import Iterated_Quick_Sim
import Macro_Simulator
from Macro import Inductive_Engine, Iterated_Proof_System, Proof_System, Tape, Turing_Machine
import NatExpr
from NatExpr import ConstInt, InfNat, approx_str, uparrow_sort_key
import verify_cert


CODE_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.join(os.path.dirname(CODE_DIR), "certs")


class TestExpIntFixes(unittest.TestCase):
  def test_expterm_normalize_zero_coef_guard(self):
    t = ExpTerm(2, 1, 3)
    t.coef = 0
    with self.assertRaises(ValueError):
      t.normalize()

  def test_expint_fraction_add_mul_exact(self):
    e = ExpInt([ExpTerm(3, 1, 2000)], const=0, denom=1)
    s = e + Fraction(1, 2)
    self.assertIsInstance(s, ExpInt)
    self.assertEqual(s.denom, 2)
    self.assertEqual(s.const, 1)
    self.assertEqual(s.terms[0].coef, 2)

    p = e * Fraction(5, 4)
    self.assertIsInstance(p, ExpInt)
    self.assertEqual(p.denom, 4)
    self.assertEqual(p.terms[0].coef, 5)

    p2 = Fraction(5, 4) * e
    self.assertEqual(p, p2)

  def test_expint_mod_and_div_zero_negative(self):
    e = ExpInt([ExpTerm(2, 1, 2000)], const=1, denom=1)
    with self.assertRaises(ZeroDivisionError):
      _ = e % 0
    with self.assertRaises(ExpIntException):
      _ = e % -3
    with self.assertRaises(ExpIntException):
      _ = e % None
    with self.assertRaises(ZeroDivisionError):
      _ = e / 0


class TestBigIntervalFixes(unittest.TestCase):
  def test_biginterval_mul_pow_large_exponent(self):
    k1 = Knuth10(9 * 10**999, 1)
    k2 = Knuth10(9 * 10**999, 1)
    prod = BigInterval(k1) * BigInterval(k2)
    self.assertLessEqual(prod.lower, prod.upper)

    base = BigInterval(Knuth10(10))
    pw = base ** BigInterval(k1)
    self.assertLessEqual(pw.lower, pw.upper)

    pw2 = BigInterval(Knuth10(2), Knuth10(11)) ** BigInterval(Knuth10(1000, 1))
    self.assertLessEqual(pw2.lower, pw2.upper)

  def test_biginterval_truediv_zero_lower(self):
    with self.assertRaises(ZeroDivisionError):
      _ = BigInterval(Knuth10(10)) / BigInterval(Knuth10(0), Knuth10(5))


class TestNatExprAndOrdinalDAGFixes(unittest.TestCase):
  def test_uparrow_sort_key_total_order(self):
    items = [
      (math.inf,),
      ("f_{ω+1}", 2, 10),
      ("f_ω^m", 2, 10),
      ("f_ω", 3, 10),
      (2, 2, 5),
      (0, 10),
    ]
    sorted_items = sorted(items, key=uparrow_sort_key)
    self.assertEqual(sorted_items[0], (0, 10))
    self.assertEqual(sorted_items[1], (2, 2, 5))
    self.assertEqual(sorted_items[2][0], "f_ω")
    self.assertEqual(sorted_items[3][0], "f_ω^m")
    self.assertEqual(sorted_items[4][0], "f_{ω+1}")
    self.assertEqual(sorted_items[-1], (math.inf,))

  def test_approx_str_zero(self):
    self.assertEqual(approx_str(ConstInt(0)), "0")
    self.assertEqual(approx_str(0), "0")

  def test_deep_shared_dag_memoization_fast(self):
    e: SymbolicFGHExpr | int = 10
    for _ in range(18):
      e = F_Omega(e, e, rule_id=1)
    t0 = time.monotonic()
    rk = _ordinal_rank(e)
    u = e.uparrow_size_approx
    sk = uparrow_sort_key(u)
    h = hash(e)
    elapsed = time.monotonic() - t0
    self.assertEqual(rk, (1, 18))
    self.assertIsInstance(h, int)
    self.assertIsInstance(sk, tuple)
    self.assertLess(elapsed, 0.25)


class TestIteratedExprFixes(unittest.TestCase):
  def test_ordinal_level_from_value(self):
    ol1 = OrdinalLevel.from_value({"kind": "omega", "omega_coeff": 2, "offset": 3})
    self.assertEqual(ol1.omega_coeff, 2)
    self.assertEqual(ol1.finite_part, 3)

    ol2 = OrdinalLevel.from_value("omega*2+3")
    self.assertEqual(ol2.omega_coeff, 2)
    self.assertEqual(ol2.finite_part, 3)

  def test_ordinal_rank_hierarchy(self):
    fw = F_Omega(3, 5, rule_id=1)
    fi = F_Omega_Iter(3, 5, rule_id=2)
    fp = F_Omega_Plus_1(3, 5, rule_id=3)
    self.assertLess(_ordinal_rank(fw), _ordinal_rank(fi))
    self.assertLess(_ordinal_rank(fi), _ordinal_rank(fp))

  def test_symlinearcombo_hash_eq_and_fraction(self):
    fw = F_Omega(ConstInt(3), ConstInt(5), rule_id=1)
    c1 = SymLinearCombo(((fw, 1),), 0)
    self.assertEqual(c1, fw)
    self.assertEqual(hash(c1), hash(fw))

    c_frac = SymLinearCombo(((fw, Fraction(1, 2)),), Fraction(3, 2))
    d = expr_to_dict(c_frac)
    rt = expr_from_dict(d)
    self.assertEqual(rt, c_frac)
    self.assertEqual(abs(-fw), SymLinearCombo(((fw, 1),), 0))
    self.assertGreaterEqual(safe_lower_bound(Fraction(7, 2)), 3)
    self.assertGreaterEqual(safe_lower_bound(c_frac), 1)


class TestIteratedExpressionFixes(unittest.TestCase):
  def test_mod_zero_or_neg(self):
    x = Algebraic_Expression.Variable()
    vx = Algebraic_Expression.VariableToExpression(x)
    base_e = exp_int(2, vx) + 1
    ie = ItExpr(base_e, x, 5, 3)
    im = Iterated_Math([Iterated_Term(ie, 1)], const=0)
    with self.assertRaises(ZeroDivisionError):
      _ = im % 0
    with self.assertRaises(ZeroDivisionError):
      _ = im % -2

  def test_iterated_math_abs_empty_and_negative(self):
    empty = Iterated_Math([], const=-7)
    self.assertEqual(abs(empty), 7)
    x = Algebraic_Expression.Variable()
    vx = Algebraic_Expression.VariableToExpression(x)
    base_e = exp_int(2, vx) + 1
    ie = ItExpr(base_e, x, 5, 3)
    neg = Iterated_Math([Iterated_Term(ie, -1)], const=0)
    pos = abs(neg)
    self.assertTrue(Exp_Int.struct_eq(pos, -neg))


class TestTapeProverAndInductiveFixes(unittest.TestCase):
  def test_tape_motif_helpers(self):
    tm = IO.get_tm("1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB")
    ms = Tape.Motif_Symbol((1, 0))
    self.assertEqual(Tape.eval_motif_symbol(ms, tm.eval_symbol), 1)
    self.assertEqual(Tape.motif_block_size(ms), 2)
    one = Tape.Repeated_Symbol(1, 2)
    zero = Tape.Repeated_Symbol(0, 2)
    self.assertTrue(Proof_System._zero_min_boundary_is_partial(Tape.Motif_Symbol((0, 1)), [zero, one]))
    self.assertTrue(Proof_System._zero_min_boundary_is_partial(Tape.Motif_Symbol((1, 0)), [zero, one]))
    self.assertTrue(Proof_System._zero_min_boundary_is_partial(Tape.Motif_Symbol((2, 1, 0)), [zero, one]))
    self.assertFalse(Proof_System._zero_min_boundary_is_partial(Tape.Motif_Symbol((1, 0)), [zero, zero]))

  def test_past_config_repr(self):
    pc = Proof_System.Past_Config()
    pc.log_config(42)
    r = repr(pc)
    self.assertIn("42", r)

  def test_hidden_state_deterministic_eq_hash_repr(self):
    h1 = Turing_Machine.Hidden_State()
    h2 = Turing_Machine.Hidden_State()
    self.assertEqual(h1, h2)
    self.assertEqual(hash(h1), hash(h2))
    self.assertEqual(repr(h1), "Hidden_State")
    bs1 = Turing_Machine.Backsymbol_Macro_Machine_State(h1, 1)
    bs2 = Turing_Machine.Backsymbol_Macro_Machine_State(h2, 1)
    self.assertEqual(bs1, bs2)
    self.assertEqual(hash(bs1), hash(bs2))
    self.assertEqual(str(bs1), str(bs2))
    self.assertNotIn("0x", str(bs1))

  def test_snapshot_restore_prover_state(self):
    tm = IO.get_tm("1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    prover = Iterated_Proof_System.Iterated_Proof_System(tm, opts, "")
    prover.record_trace = True
    prover.max_rule_level_used = 3
    self.assertEqual(prover._compositional_app_count, 0)

    dummy_rule = type("Dummy", (), {"num_uses": 5})()
    snap = Inductive_Engine._snapshot_prover_state(prover, extra_rules=(dummy_rule,))
    prover.frozen = True
    prover.record_trace = False
    prover.max_rule_level_used = 9
    dummy_rule.num_uses = 99
    Inductive_Engine._restore_prover_state(prover, snap)
    self.assertTrue(prover.record_trace)
    self.assertEqual(prover.max_rule_level_used, 3)
    self.assertEqual(dummy_rule.num_uses, 5)

  def test_select_best_block_size_with_time_limit(self):
    tm = IO.get_tm("1RB1RZ_1LA1RA")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    bs = Inductive_Engine.select_best_block_size(tm, opts, per_bs_time_limit=2.0)
    self.assertGreaterEqual(bs, 1)


class TestQuickSimVerifierBatchSimulatorFixes(unittest.TestCase):
  def test_run_iterated_sim_restores_globals_and_options(self):
    prev_add = Exp_Int.ALLOW_ADD
    prev_mul = Exp_Int.ALLOW_MUL
    prev_mod = Iterated_Expression.ALLOW_MOD_ITERATED
    prev_nv = Algebraic_Expression.Variable.num_vars
    try:
      tm = IO.get_tm("1RB1RZ_1LA1RA")
      opts = Iterated_Quick_Sim.create_default_iterated_options()
      opts.exp_mod_iterated = not prev_mod
      opts.print_final = False
      orig_bs = opts.block_size
      sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts)
      self.assertEqual(sim.op_state, Turing_Machine.HALT)
      self.assertEqual(opts.block_size, orig_bs)
      self.assertEqual(Exp_Int.ALLOW_ADD, prev_add)
      self.assertEqual(Exp_Int.ALLOW_MUL, prev_mul)
      self.assertEqual(Iterated_Expression.ALLOW_MOD_ITERATED, prev_mod)
      self.assertEqual(Algebraic_Expression.Variable.num_vars, prev_nv)
    finally:
      Exp_Int.ALLOW_ADD = prev_add
      Exp_Int.ALLOW_MUL = prev_mul
      Iterated_Expression.ALLOW_MOD_ITERATED = prev_mod
      Algebraic_Expression.Variable.num_vars = prev_nv

  def test_cli_conflicts_and_json_undecided_and_latex(self):
    # Conflicting --exp-zero-exponents / --no-exp-zero-exponents
    p1 = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB1RZ_1LA1RA", "--exp-zero-exponents", "--no-exp-zero-exponents"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=15,
    )
    self.assertNotEqual(p1.returncode, 0)

    # Undecided JSON output (max_loops=1 on 3-state TM) -> exit code 3 (OVER_LOOPS)
    p2 = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB", "--max-loops", "1", "--json", "--latex"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=15,
    )
    self.assertEqual(p2.returncode, 3, p2.stderr)
    data = json.loads(p2.stdout.splitlines()[0])
    self.assertEqual(data["proof_classification"], "UNDECIDED")
    self.assertEqual(data["structural_lemmas"], 0)

    # Halting JSON + LaTeX prints LaTeX output when --json is not suppressing stdout
    p3 = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB1RZ_1LA1RA", "--latex"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=15,
    )
    self.assertEqual(p3.returncode, 0, p3.stderr)
    self.assertIn("Turing Machine Halted", p3.stdout)

  def test_concrete_halt_cert_export_and_verify(self):
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tf:
      cert_path = tf.name
    try:
      tm = IO.get_tm("1RB1RZ_1LA1RA")
      opts = Iterated_Quick_Sim.create_default_iterated_options()
      opts.print_final = False
      opts.compute_steps = True
      sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, False, opts)
      cert = Iterated_Quick_Sim.build_proof_certificate(tm, sim, 1, False)
      self.assertIn("init_state", cert["macro_config"])
      self.assertIn("prover_level", cert["macro_config"])
      with open(cert_path, "w", encoding="utf-8") as f:
        json.dump(cert, f)
      res = verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)
      self.assertTrue(res["verified"])
      self.assertEqual(res["proof_classification"], "FORMAL_INDUCTIVE_PROOF")
    finally:
      if os.path.exists(cert_path):
        os.unlink(cert_path)

  def test_verify_cert_rejections(self):
    bb35_path = os.path.join(CERTS_DIR, "bb35_halt_cert.json")
    with open(bb35_path, "r", encoding="utf-8") as f:
      base_cert = json.load(f)

    # 1. Forged final_config.state under --strict-replay
    c1 = json.loads(json.dumps(base_cert))
    c1["execution_trace"][-1]["final_config"]["state"] = "(Z,2)"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, strict_replay=True)

    # 2. Duplicate conflicting mod_invariant
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.check_mod_invariant({"fixed_residues": [[2, 0], [2, 1]], "min_k": 1, "min_x": 1})

    # 3. bool masquerading as int in num_states / ast_lower_bound
    c3 = json.loads(json.dumps(base_cert))
    c3["num_states"] = True
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c3)
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.ast_lower_bound({"type": "Const", "val": True})

    # 4. Missing k_arg in omega_rule trace event
    c4 = json.loads(json.dumps(base_cert))
    for ev in c4["execution_trace"]:
      if ev.get("kind") == "omega_rule":
        del ev["k_arg"]
        break
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c4)

    # 5. Mismatched init_state on initial loop_num=0 concrete_segment
    c5 = json.loads(json.dumps(base_cert))
    c5["execution_trace"][0]["start_state"] = 1
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c5)

    # 6. Invalid replay_timeout
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(base_cert, replay_timeout=float("nan"))
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(base_cert, replay_timeout=0.0)

    # 7. --require-formal fails on undecided cert even with allow_partial=True
    c7 = json.loads(json.dumps(base_cert))
    c7["outcome"]["status"] = "OVER_LOOPS"
    c7["execution_trace"][-1]["status"] = "OVER_LOOPS"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c7, allow_partial=True, require_formal=True)

    # 8. EXPRESSION_TOO_COMPLEX accepted under allow_partial=True (with valid trace classification)
    c8 = json.loads(json.dumps(base_cert))
    c8["outcome"]["status"] = "EXPRESSION_TOO_COMPLEX"
    c8["execution_trace"][-1]["status"] = "EXPRESSION_TOO_COMPLEX"
    r8 = verify_cert.verify_certificate(c8, allow_partial=True)
    self.assertEqual(r8["proof_classification"], "UNDECIDED")

  def test_batch_tier_and_depth_restore_and_cli_validation(self):
    class _FakeExpr:
      def __init__(self, u):
        self.uparrow_size_approx = u

    self.assertEqual(Iterated_Batch._classify_tier(_FakeExpr(("f_ω", 2, 5))), (100, 0))
    self.assertEqual(Iterated_Batch._classify_tier(_FakeExpr(("f_ω^m", 2, 5))), (101, 0))
    self.assertEqual(Iterated_Batch._classify_tier(_FakeExpr(("f_{ω+1}", 2, 5))), (102, 0))

    prev_depth = Exp_Int.MAX_DEPTH
    try:
      cfg = {
        "prover_level": int(Iterated_Proof_System.MAX_PROVER_LEVEL),
        "max_loops": 2,
        "time_limit": 2.0,
        "strict_proven": False,
        "block_size": 1,
        "backsymbol": True,
        "motif_rle": True,
        "inductive": True,
        "max_exp_depth": 123,
        "no_exp_mod_iterated": False,
      }
      row = Iterated_Batch._run_one_tm("1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB", cfg)
      self.assertEqual(Exp_Int.MAX_DEPTH, prev_depth)
      self.assertEqual(row["classification"], "UNDECIDED")
    finally:
      Exp_Int.MAX_DEPTH = prev_depth

    p_bad = subprocess.run(
      [sys.executable, "-O", "Iterated_Batch.py", "in.txt", "out.tsv", "--workers", "0"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=15,
    )
    self.assertNotEqual(p_bad.returncode, 0)

  def test_motif_zero_slot_does_not_false_halt_bb6_holdouts(self):
    # Regression: a motif rule could consume an omitted zero-min block by
    # position while the real tape had a plain fragment of that motif.  Both
    # of these BB(6) holdouts used to report UNDEFINED under default motif_rle
    # and --strict-proven, and their false certificates passed strict replay.
    for tm in (
      "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---",
      "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---",
    ):
      p = subprocess.run(
        [sys.executable, "-O", "Iterated_Quick_Sim.py", tm, "--strict-proven", "--max-loops=200000", "--json", "--no-steps"],
        cwd=CODE_DIR, capture_output=True, text=True, timeout=300,
      )
      self.assertNotIn("Traceback", p.stderr)
      self.assertEqual(p.returncode, 3, p.stdout + p.stderr)
      data = json.loads(p.stdout.strip().splitlines()[-1])
      self.assertEqual(data["status"], "OVER_LOOPS")
      self.assertEqual(data["total_loops"], 200000)

  def test_old_false_motif_certs_fail_strict_replay(self):
    # These are the certificates the buggy zero-min motif matching used to
    # produce.  They must never verify again.
    base = os.path.join(os.path.dirname(CODE_DIR), "Testdata", "motif_zero_min")
    for name in ("bb6_motif_false_cert_1.json", "bb6_motif_false_cert_2.json"):
      with open(os.path.join(base, name), "r", encoding="utf-8") as f:
        cert = json.load(f)
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)

  def test_macro_simulator_no_mutate_and_iterated_path(self):
    tm = IO.get_tm("1RB1RZ_1LA1RA")

    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.max_loops = 100
    opts.time = 5.0
    opts.tape_limit = 50
    opts.limited_rules = False
    opts.compute_steps = True
    opts.iterated_prover = True
    opts.iterated_level = "omega+1"
    opts.exp_mod_iterated = False

    prev_mod = Iterated_Expression.ALLOW_MOD_ITERATED
    sim_info = io_pb2.SimulatorInfo()
    bb_status = io_pb2.BBStatus()
    Macro_Simulator.simulate_machine(tm, opts, sim_info, bb_status)
    self.assertTrue(opts.compute_steps)
    self.assertEqual(Iterated_Expression.ALLOW_MOD_ITERATED, prev_mod)
    self.assertEqual(sim_info.result.num_loops, 3)

    opts.iterated_level = "bogus_level"
    with self.assertRaises(ValueError):
      Macro_Simulator.simulate_machine(tm, opts, sim_info, bb_status)

  def test_verify_iterated_coq_no_admitted(self):
    coq_path = os.path.join(CODE_DIR, "VerifyIterated.v")
    with open(coq_path, "r", encoding="utf-8") as f:
      text = f.read()
    self.assertNotIn("Admitted.", text)


if __name__ == "__main__":
  unittest.main()
