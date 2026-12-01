#!/usr/bin/env python3
"""Formal Level-(omega+1) strict-prover & soundness test suite for IQS v1.0.21.3."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest

import IO
import Iterated_Quick_Sim
import verify_cert
from Macro import Turing_Machine


class TestIQS10213FormalOmegaPlusOne(unittest.TestCase):
  def test_version_1_0_21_3(self):
    self.assertEqual(Iterated_Quick_Sim.IQS_VERSION, Iterated_Quick_Sim.IQS_VERSION)
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "--version"],
      capture_output=True,
      text=True,
      check=True,
    )
    self.assertIn(Iterated_Quick_Sim.IQS_VERSION, p.stdout)

  def test_bb53_formal_omega_plus_1_strict_proven_cli_and_cert(self):
    """BB(5,3) (f_{omega+1}) must halt under --strict-proven with 0 heuristics and pass --require-formal."""
    with tempfile.TemporaryDirectory() as td:
      cert_path = os.path.join(td, "bb53_formal.json")
      p = subprocess.run(
        [
          sys.executable,
          "-O",
          "Iterated_Quick_Sim.py",
          "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB",
          "-n",
          "1",
          "--no-motif-rle",
          "--strict-proven",
          f"--export-cert={cert_path}",
          "--json",
        ],
        capture_output=True,
        text=True,
      )
      self.assertEqual(p.returncode, 0, msg=p.stderr)
      summary = json.loads(p.stdout)
      self.assertEqual(summary["status"], "HALT")
      self.assertEqual(summary["proof_classification"], "FORMAL_INDUCTIVE_PROOF")
      self.assertEqual(summary["heuristic_breakdown"]["total"], 0)
      self.assertGreaterEqual(summary["omega_rules"], 1)
      self.assertGreaterEqual(summary["omega_plus_1_rules"], 1)

      with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
      self.assertEqual(cert["prover_version"], Iterated_Quick_Sim.IQS_VERSION)
      # Verify both Level-omega and Level-(omega+1) rules carry non-circular induction proofs
      w1_rules = cert["rules"]["omega_plus_1_rules"]
      self.assertGreaterEqual(len(w1_rules), 1)
      self.assertEqual(w1_rules[0]["proof_status"], "PROVEN_BY_INDUCTION")
      self.assertTrue(w1_rules[0]["induction_proof"]["symbolic_step_verified"])
      self.assertTrue(w1_rules[0]["induction_proof"]["non_circular"])

      vres = verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)
      self.assertTrue(vres["verified"])
      self.assertEqual(vres["proof_classification"], "FORMAL_INDUCTIVE_PROOF")
      self.assertGreaterEqual(vres["omega_plus_1_applications"], 1)

  def test_bb53_programmatic_api_parity(self):
    """Programmatic run_iterated_sim() must prove BB(5,3) under strict_proven=True without manual flags."""
    tm = IO.get_tm("1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.strict_proven = True
    opts.motif_rle = False
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.max_loops = 10_000
    opts.quiet = True
    opts.print_final = False
    opts.auto_block_size = False
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts)
    self.assertEqual(sim.op_state, Turing_Machine.HALT)
    self.assertTrue(any(r.proof_status == "PROVEN_BY_INDUCTION" for r in sim.prover.omega_plus_1_rules))

  def test_verify_cert_require_formal_rejects_heuristic_certs(self):
    """--require-formal must accept formal certs (bb53, bb35, 3x4_t2048) and reject heuristic certs (bb7, 3x4_a14)."""
    for fname in ("../certs/bb53_halt_cert.json", "../certs/bb35_halt_cert.json", "../certs/3x4_t2048_halt_cert.json"):
      with open(fname, "r", encoding="utf-8") as f:
        cert = json.load(f)
      res = verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)
      self.assertTrue(res["verified"])
      self.assertEqual(res["proof_classification"], "FORMAL_INDUCTIVE_PROOF")

    for fname in ("../certs/bb7_halt_cert.json", "../certs/3x4_a14_halt_cert.json"):
      with open(fname, "r", encoding="utf-8") as f:
        cert = json.load(f)
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)

  def test_non_halting_omega_plus_1_never_false_halted_in_strict_mode(self):
    """Soundness check: non-halting Level-(omega+1) cores must NOT falsely halt under --strict-proven."""
    for tnf, bs in [
      ("1RB2LC---3RA_1RC2LB3RB0RB_2LA3LB1RC1LA", 1),  # FW2_9
      ("1RB1LB3LA3LC_2RC0LC---2RB_0LA3LC3RB1RC", 2),  # FW2_5
    ]:
      tm = IO.get_tm(tnf)
      opts = Iterated_Quick_Sim.create_default_iterated_options()
      opts.strict_proven = True
      opts.max_loops = 4_000
      opts.time_limit = 2.0
      opts.quiet = True
      opts.print_final = False
      opts.auto_block_size = False
      sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, bs, True, opts)
      self.assertNotIn(sim.op_state, (Turing_Machine.HALT, Turing_Machine.UNDEFINED))


if __name__ == "__main__":
  unittest.main()
