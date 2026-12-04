#!/usr/bin/env python3
"""Comprehensive regression and feature tests for IQS 1.0.21.2 bug fixes and upgrades."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest

import Algebraic_Expression
import Exp_Int
import IO
import Iterated_Batch
import Iterated_Quick_Sim
import NatExpr
import verify_cert
from Macro import Inductive_Engine, Iterated_Proof_System, Turing_Machine


class TestIQS10212FixesAndUpgrades(unittest.TestCase):
  def test_version_flag(self):
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "--version"],
      capture_output=True,
      text=True,
      check=True,
    )
    self.assertIn(Iterated_Quick_Sim.IQS_VERSION, p.stdout)

  def test_iterated_level_3_not_overwritten(self):
    """Bug #2 fix: --iterated-level=3 must NOT silently escalate to Level-omega (5)."""
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/3x4-a14", "-n", "2", "--iterated-level=3", "--max-loops=2000", "--json"],
      capture_output=True,
      text=True,
    )
    data = json.loads(p.stdout)
    self.assertEqual(data["omega_rules"], 0)
    self.assertEqual(data["omega_plus_1_rules"], 0)

  def test_named_iterated_level_and_invalid_level(self):
    p_ok = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", "--iterated-level=iterated", "--json"],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p_ok.returncode, 0)
    self.assertEqual(json.loads(p_ok.stdout)["status"], "HALT")

    p_bad = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", "--iterated-level=bogus"],
      capture_output=True,
      text=True,
    )
    self.assertNotEqual(p_bad.returncode, 0)
    self.assertIn("Invalid prover level", p_bad.stderr)

  def test_lowercase_and_invalid_start_state(self):
    p_ok = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", "-s", "a", "--json"],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p_ok.returncode, 0)

    p_bad = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", "-s", "ZZ"],
      capture_output=True,
      text=True,
    )
    self.assertNotEqual(p_bad.returncode, 0)

  def test_short_halter_certificate_exact_steps(self):
    """Bug #3 fix: <64-step halters must record exact concrete_segment num_steps."""
    with tempfile.TemporaryDirectory() as td:
      cert_path = os.path.join(td, "short.json")
      p = subprocess.run(
        [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", f"--export-cert={cert_path}", "-q"],
        capture_output=True,
        text=True,
      )
      self.assertEqual(p.returncode, 0)
      with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
      self.assertEqual(cert["prover_version"], Iterated_Quick_Sim.IQS_VERSION)
      self.assertEqual(cert["execution_trace"][0]["num_steps"], 6)
      res = verify_cert.verify_certificate(cert, strict_replay=True)
      self.assertTrue(res["verified"])

  def test_time_limit_exit_code_7(self):
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB0LC1RA_1LB2LA0RB_0LD2LC---_0RA2RD1LD", "-n", "1", "--max-loops=0", "--time-limit=0.15", "--json"],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p.returncode, 7)
    data = json.loads(p.stdout)
    self.assertEqual(data["status"], "OVER_TIME")
    self.assertEqual(data["exit_code"], 7)

  def test_nat_expr_fast_path_and_ae_min_val_cache(self):
    self.assertTrue(NatExpr.is_scalar(42))
    self.assertTrue(NatExpr.is_const(42))
    expr = Algebraic_Expression.NewVariableExpression() * 3 + 5
    m1 = Algebraic_Expression.min_val(expr)
    m2 = Algebraic_Expression.min_val(expr)
    self.assertEqual(m1, m2)
    self.assertIn("_cached_min_val", expr.__dict__)

  def test_exp_int_eval_and_pow_guards(self):
    # Huge constant exponent must not overflow float in ExpTerm.eval
    huge_exp = 10**400
    t = Exp_Int.ExpTerm(2, 1, huge_exp)
    self.assertIsNotNone(t.uparrow_size_approx)
    # Negative exponent must not crash eval
    t_neg = Exp_Int.ExpTerm(2, 1, -5)
    self.assertIsNotNone(t_neg.uparrow_size_approx)

  def test_select_best_block_size_respects_opts_and_undefined(self):
    # Machine halting via UNDEFINED ('---') in a few steps
    tm = IO.get_tm("1RB1LB_1LA---")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.backsymbol = False
    bs = Inductive_Engine.select_best_block_size(tm, opts, candidates=(1, 2), probe_loops=200)
    self.assertEqual(bs, 1)

  def test_batch_runner_tsv_and_jsonl(self):
    with tempfile.TemporaryDirectory() as td:
      in_path = os.path.join(td, "in.txt")
      out_tsv = os.path.join(td, "out.tsv")
      out_jsonl = os.path.join(td, "out.jsonl")
      with open(in_path, "w", encoding="utf-8") as f:
        f.write("1RB1LB_1LA1RZ\n")
        f.write("1RB0LC3LC1RZ_1LC0LA1LB0RC_3RA2LB3LA2RC\n")
      rc1 = Iterated_Batch.main([in_path, out_tsv, "--workers", "2", "--block-size", "2", "--max-loops", "3000", "--time-limit", "3.0", "--strict-proven", "-q"])
      self.assertEqual(rc1, 0)
      with open(out_tsv, "r", encoding="utf-8") as f:
        lines = [l.strip() for l in f if l.strip()]
      self.assertEqual(len(lines), 3)
      self.assertIn("HALT", lines[1])
      self.assertIn("HALT", lines[2])

      rc2 = Iterated_Batch.main([in_path, out_jsonl, "--workers", "1", "--block-size", "2", "--max-loops", "3000", "--format", "jsonl", "--strict-proven", "-q"])
      self.assertEqual(rc2, 0)
      with open(out_jsonl, "r", encoding="utf-8") as f:
        objs = [json.loads(l) for l in f if l.strip()]
      self.assertEqual(len(objs), 2)
      self.assertEqual(objs[1]["classification"], "FORMAL_INDUCTIVE_PROOF")

  def test_batch_strict_proven_is_default_and_can_be_disabled(self):
    """Batch must default to strict proofs; --no-strict-proven restores heuristic hunting."""
    with tempfile.TemporaryDirectory() as td:
      in_path = os.path.join(td, "in.txt")
      out_strict = os.path.join(td, "strict.jsonl")
      out_heur = os.path.join(td, "heur.jsonl")
      with open(in_path, "w", encoding="utf-8") as f:
        f.write("1RB3LB1RZ2RA_2LC3RB1LC2RA_3RB1LB3LC2RC\n")
      common = [in_path, "--workers", "1", "--block-size", "2", "--max-loops", "60000", "--time-limit", "10", "--format", "jsonl", "-q"]
      self.assertEqual(Iterated_Batch.main(common[:1] + [out_strict] + common[1:]), 0)
      self.assertEqual(Iterated_Batch.main(common[:1] + [out_heur] + common[1:] + ["--no-strict-proven"]), 0)
      with open(out_strict, "r", encoding="utf-8") as f:
        strict = json.loads(f.readline())
      with open(out_heur, "r", encoding="utf-8") as f:
        heur = json.loads(f.readline())
      self.assertEqual(strict["status"], "LIMIT")
      self.assertEqual(strict["classification"], "UNDECIDED")
      self.assertEqual(heur["status"], "HALT")
      self.assertEqual(heur["classification"], "HEURISTIC_EXTRAPOLATION")


if __name__ == "__main__":
  unittest.main()
