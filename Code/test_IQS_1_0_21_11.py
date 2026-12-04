#!/usr/bin/env python3
"""Regression tests for Iterated-Quick-Sim-v1.0.21.11 (CR-8, CR-9, H-5, M-9, M-10, M-11, L-13, CO-22, CO-23)."""

from __future__ import annotations

import copy
import json
import subprocess
import sys
import unittest

import Iterated_Quick_Sim
import verify_cert


class TestIQS102111VerifierHardening(unittest.TestCase):
  def test_cr8_formal_laundering_via_num_uses_zero_or_booleans_rejected(self):
    """CR-8: Setting num_uses=0 OR forging proof_status/induction_proof booleans on 3x4_a14 must fail --require-formal."""
    with open("../certs/3x4_a14_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    # Route A: num_uses = 0 on every omega and omega+1 rule
    c1 = copy.deepcopy(base)
    for r in c1["rules"]["omega_rules"] + c1["rules"]["omega_plus_1_rules"]:
      r["num_uses"] = 0
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, require_formal=True)
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, strict_replay=True)

    # Route B: forge proof_status="PROVEN_BY_INDUCTION" + induction_proof booleans
    c2 = copy.deepcopy(base)
    for r in c2["rules"]["omega_rules"] + c2["rules"]["omega_plus_1_rules"]:
      r["proof_status"] = "PROVEN_BY_INDUCTION"
      r["induction_proof"] = {"symbolic_step_verified": True, "non_circular": True}
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c2, require_formal=True)

  def test_cr9_running_partial_cert_fabricated_tape_rejected_under_strict_replay(self):
    """CR-9: Fabricating a RUNNING partial cert with invented tape and ExpInt('999999') must fail --strict-replay --allow-partial."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c = json.load(f)
    c["outcome"]["status"] = "RUNNING"
    c["execution_trace"][-1]["status"] = "RUNNING"
    c["outcome"]["nonzeros"] = {"type": "ExpInt", "repr": "999999"}
    c["outcome"]["span"] = {"type": "ExpInt", "repr": "999999"}
    c["execution_trace"][-1]["final_config"] = {
      "state": "(B,0)",
      "direction": 1,
      "left": [{"symbol": "0", "count": {"type": "Inf"}}],
      "right": [{"symbol": "0", "count": {"type": "Inf"}}, {"symbol": "1", "count": {"type": "ExpInt", "repr": "999999"}}],
    }
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, strict_replay=True, allow_partial=True)

  def test_h5_heuristic_certs_fail_strict_formal_with_accurate_heuristic_error(self):
    """H-5: 3x4_a14, 7x2_a11_pavel, and bb7 must fail --strict-replay --require-formal as heuristic, not replay mismatch."""
    for fn in ("../certs/3x4_a14_halt_cert.json", "../certs/7x2_a11_pavel_halt_cert.json", "../certs/bb7_halt_cert.json"):
      with open(fn, "r", encoding="utf-8") as f:
        c = json.load(f)
      with self.assertRaises(verify_cert.CertVerificationError) as ctx:
        verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)
      self.assertIn("certificate is heuristic", str(ctx.exception), f"Wrong error for {fn}: {ctx.exception}")

  def test_m9_m10_m11_co23_required_fields_and_bool_const_rejected(self):
    """M-9, M-10, M-11, CO-23: Missing prover_version/steps/direction, string direction, and Const(true) must raise CertVerificationError."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    # M-9: missing prover_version rejected; future 1.0.22.0 accepted by schema
    c_pv = copy.deepcopy(base)
    del c_pv["prover_version"]
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c_pv)
    c_pv2 = copy.deepcopy(base)
    c_pv2["prover_version"] = "1.0.22.0"
    res = verify_cert.verify_certificate(c_pv2, strict_replay=True, require_formal=True)
    self.assertTrue(res["verified"])

    # M-10: missing outcome.steps rejected
    c_st = copy.deepcopy(base)
    del c_st["outcome"]["steps"]
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c_st)

    # M-11: missing direction or string direction rejected cleanly
    c_d1 = copy.deepcopy(base)
    del c_d1["execution_trace"][-1]["final_config"]["direction"]
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c_d1)
    c_d2 = copy.deepcopy(base)
    c_d2["execution_trace"][-1]["final_config"]["direction"] = "R"
    with self.assertRaises(verify_cert.CertVerificationError) as ctx:
      verify_cert.verify_certificate(c_d2)
    self.assertIn("final_config.direction", str(ctx.exception))

    # CO-23: Const(True) rejected
    c_bc = copy.deepcopy(base)
    c_bc["outcome"]["nonzeros"] = {"type": "Const", "val": True}
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c_bc)

  def test_co22_verify_certificate_does_not_mutate_input_cert(self):
    """CO-22: verify_certificate() must not inject _ord_key or mutate the caller's cert dict."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      cert = json.load(f)
    snapshot = copy.deepcopy(cert)
    res = verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)
    self.assertTrue(res["verified"])
    self.assertEqual(cert, snapshot)

  def test_cr10_pruned_trace_cannot_launder_formal(self):
    """CR-10: deleting the omega/omega+1 trace events (or the rule lists) with num_uses=0 must not verify as formal."""
    with open("../certs/3x4_a14_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)
    keep = ("concrete_segment", "finite_rule", "terminal")

    c1 = copy.deepcopy(base)
    c1["execution_trace"] = [ev for ev in c1["execution_trace"] if ev.get("kind") in keep]
    for r in c1["rules"]["omega_rules"] + c1["rules"]["omega_plus_1_rules"]:
      r["num_uses"] = 0
    with self.assertRaises(verify_cert.CertVerificationError) as ctx:
      verify_cert.verify_certificate(c1, require_formal=True)
    self.assertIn("heuristic", str(ctx.exception))

    c2 = copy.deepcopy(c1)
    c2["rules"].pop("omega_rules", None)
    c2["rules"].pop("omega_plus_1_rules", None)
    with self.assertRaises(verify_cert.CertVerificationError) as ctx2:
      verify_cert.verify_certificate(c2, require_formal=True)
    self.assertIn("heuristic", str(ctx2.exception))

    # Plain structural verification cannot know this, but it must not claim the classification
    # was replay-verified.
    res = verify_cert.verify_certificate(c1)
    self.assertEqual(res["classification_basis"], "TRACE_DECLARED")

  def test_default_never_reports_unreplayed_formal_claim_as_formal(self):
    """A forged proof_status must not be reported as FORMAL without --require-formal replay."""
    with open("../certs/3x4_a14_halt_cert.json", "r", encoding="utf-8") as f:
      cert = json.load(f)
    for r in cert["rules"]["omega_rules"] + cert["rules"]["omega_plus_1_rules"]:
      r["proof_status"] = "PROVEN_BY_INDUCTION"
      r["induction_proof"] = {"symbolic_step_verified": True, "non_circular": True}
    res = verify_cert.verify_certificate(cert)
    self.assertEqual(res["proof_classification"], "UNVERIFIED_FORMAL_CLAIM")
    self.assertFalse(res["proof_verified"])
    self.assertEqual(res["classification_basis"], "TRACE_DECLARED")

  def test_cli_no_strict_replay_is_structural_only(self):
    """--no-strict-replay must actually select structural-only mode."""
    p = subprocess.run(
      [sys.executable, "-O", "verify_cert.py", "../certs/bb53_halt_cert.json", "--no-strict-replay"],
      capture_output=True, text=True,
    )
    self.assertEqual(p.returncode, 0, p.stderr)
    summary = json.loads(p.stdout.split("VERIFIED OK:", 1)[1])
    self.assertEqual(summary["classification_basis"], "TRACE_DECLARED")
    self.assertEqual(summary["proof_classification"], "UNVERIFIED_FORMAL_CLAIM")
    self.assertFalse(summary["proof_verified"])

  def test_classification_basis_replay_verified(self):
    """classify_basis: only a replay-backed mode may report REPLAY_VERIFIED."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      cert = json.load(f)
    self.assertEqual(verify_cert.verify_certificate(cert)["classification_basis"], "TRACE_DECLARED")
    self.assertEqual(
      verify_cert.verify_certificate(cert, require_formal=True)["classification_basis"],
      "REPLAY_VERIFIED",
    )
    self.assertEqual(
      verify_cert.verify_certificate(cert, strict_replay=True)["classification_basis"],
      "REPLAY_VERIFIED",
    )

  def test_l13_abbreviated_conflicting_flags_rejected(self):
    """L-13: Prefix-abbreviated conflicting flags like --motif --no-motif-rle must exit 2."""
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "--motif", "--no-motif-rle", "1RB1LB_1LA1RZ"],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p.returncode, 2)
    self.assertIn("Conflicting flags", p.stderr)


if __name__ == "__main__":
  unittest.main()
