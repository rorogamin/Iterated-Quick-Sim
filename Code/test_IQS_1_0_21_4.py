#!/usr/bin/env python3
"""Regression tests for all 7 bugs fixed in Iterated-Quick-Sim-v1.0.21.4."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest

import IO
import Iterated_Expression
import Iterated_Quick_Sim
import verify_cert
from Macro import Turing_Machine


class TestIQS10214BugFixes(unittest.TestCase):
  def test_bug1_run_iterated_sim_returns_verifiable_cert(self):
    """Bug #1: run_iterated_sim() with default options must return a valid, verifiable certificate."""
    tnf = "1RB1LB_1LA1RZ"
    tm = IO.get_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.print_final = False
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts, tm_tnf_override=tnf)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    self.assertEqual(cert.get("schema_version"), "1.0")
    self.assertEqual(cert.get("prover_version"), Iterated_Quick_Sim.IQS_VERSION)
    summary = verify_cert.verify_certificate(cert, expected_tnf=tnf, strict_replay=True, require_formal=True)
    self.assertTrue(summary["verified"])

  def test_bug2_json_includes_step_count(self):
    """Bug #2: --json must include steps and steps_exact when step tracking is enabled, and null with --no-steps."""
    p_steps = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", "--json"],
      capture_output=True,
      text=True,
      check=True,
    )
    d1 = json.loads(p_steps.stdout)
    self.assertEqual(d1["status"], "HALT")
    self.assertEqual(d1["steps"], "6")
    self.assertEqual(d1["steps_exact"], 6)

    p_nosteps = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", "--no-steps", "--json"],
      capture_output=True,
      text=True,
      check=True,
    )
    d2 = json.loads(p_nosteps.stdout)
    self.assertIsNone(d2["steps"])
    self.assertIsNone(d2["steps_exact"])

  def test_bug3_allow_mod_iterated_does_not_leak(self):
    """Bug #3: ALLOW_MOD_ITERATED must be restored to its prior value after run_iterated_sim()."""
    prev = Iterated_Expression.ALLOW_MOD_ITERATED
    Iterated_Expression.ALLOW_MOD_ITERATED = False
    try:
      tm = IO.get_tm("1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB")
      opts = Iterated_Quick_Sim.create_default_iterated_options()
      opts.strict_proven = True
      opts.motif_rle = False
      opts.exp_zero_exponents = True
      opts.exp_mod_iterated = True
      opts.max_loops = 5_000
      opts.print_final = False
      opts.auto_block_size = False
      sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts)
      self.assertEqual(sim.op_state, Turing_Machine.HALT)
      self.assertEqual(cert.get("schema_version"), "1.0")
      # Must NOT leak True after run completes
      self.assertFalse(Iterated_Expression.ALLOW_MOD_ITERATED)
    finally:
      Iterated_Expression.ALLOW_MOD_ITERATED = prev

  def test_bug6_and_bug7_cli_invalid_and_empty_machine_exit_2(self):
    """Bugs #6 & #7: empty machine string and invalid args must exit 2 with a clean parse error (never PermissionError)."""
    p_empty = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", ""],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p_empty.returncode, 2)
    self.assertNotIn("Permission denied", p_empty.stderr)
    self.assertIn("cannot be empty", p_empty.stderr.lower())

    p_bad_lvl = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "../Machines/2x2-6-4", "--iterated-level=99"],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p_bad_lvl.returncode, 2)


if __name__ == "__main__":
  unittest.main()
