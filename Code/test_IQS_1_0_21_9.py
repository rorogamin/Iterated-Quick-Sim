#!/usr/bin/env python3
"""Regression tests for Iterated-Quick-Sim-v1.0.21.9 (CR-4, CR-5, H-3, CO-9)."""

from __future__ import annotations

import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest

import Iterated_Quick_Sim
import verify_cert


class TestIQS10219EndToEndReplayAndSelfVerify(unittest.TestCase):
  def test_cr4_status_bypass_with_state_edit_and_inf_reason_rejected(self):
    """CR-4: Relabelling HALT -> INF_REPEAT with (Z,1)->(B,1) and inf_reason (free-text OR valid enum) must fail."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    for fake_reason in ("forged witness", "INF_PROOF_SYSTEM"):
      c = copy.deepcopy(base)
      c["outcome"]["status"] = "INF_REPEAT"
      c["execution_trace"][-1]["status"] = "INF_REPEAT"
      c["execution_trace"][-1]["final_config"]["state"] = "(B,1)"
      c["outcome"]["inf_reason"] = fake_reason
      with self.assertRaises(verify_cert.CertVerificationError, msg=f"Accepted CR-4 bypass with inf_reason={fake_reason!r}"):
        verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)

  def test_cr5_rule_event_graft_const_10e6_and_running_to_halt_rejected(self):
    """CR-5: Grafting (Z,0)+Const(10^6) onto bb53 HALT proof OR onto a 200-loop RUNNING cert must fail."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c1 = json.load(f)
    c1["execution_trace"][-1]["final_config"] = {
      "state": "(Z,0)",
      "direction": 1,
      "left": [{"symbol": "0", "count": {"type": "Inf"}}, {"symbol": "1", "count": {"type": "Const", "val": 10**6}}],
      "right": [{"symbol": "0", "count": {"type": "Inf"}}],
    }
    c1["outcome"]["nonzeros"] = {"type": "Const", "val": 10**6}
    c1["outcome"]["span"] = {"type": "Const", "val": 10**6}
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, strict_replay=True, require_formal=True)

    # Also test 200-loop RUNNING partial cert grafted into HALT + (Z,0) + Const(10^6)
    with tempfile.TemporaryDirectory() as td:
      part_path = os.path.join(td, "part.json")
      subprocess.run(
        [
          sys.executable, "-O", "Iterated_Quick_Sim.py",
          "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB",
          "-n", "1", "--no-motif-rle", "--strict-proven",
          "--max-loops=200", "--export-partial-cert", f"--export-cert={part_path}",
        ],
        capture_output=True,
        text=True,
      )
      with open(part_path, "r", encoding="utf-8") as f:
        c2 = json.load(f)
      c2["outcome"]["status"] = "HALT"
      c2["execution_trace"][-1]["status"] = "HALT"
      c2["execution_trace"][-1]["final_config"] = {
        "state": "(Z,0)",
        "direction": 1,
        "left": [{"symbol": "0", "count": {"type": "Inf"}}, {"symbol": "1", "count": {"type": "Const", "val": 10**6}}],
        "right": [{"symbol": "0", "count": {"type": "Inf"}}],
      }
      c2["outcome"]["nonzeros"] = {"type": "Const", "val": 10**6}
      c2["outcome"]["span"] = {"type": "Const", "val": 10**6}
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(c2, strict_replay=True, require_formal=True)

  def test_h3_self_verify_round_trip_for_halt_undefined_and_inf_repeat(self):
    """H-3: Simulator's own exported HALT, UNDEFINED, and INF_REPEAT certs must all verify under --strict-replay."""
    cases = [
      ("HALT", ["1RB1LB_1LA1RZ", "-n", "1"]),
      ("UNDEFINED", ["1RB---_1LA1RZ", "-n", "1"]),
      ("INF_REPEAT", ["1RB0LA_0LA0RB", "-n", "1"]),
    ]
    with tempfile.TemporaryDirectory() as td:
      for expected_status, cli_args in cases:
        cert_path = os.path.join(td, f"{expected_status.lower()}.json")
        p_run = subprocess.run(
          [sys.executable, "-O", "Iterated_Quick_Sim.py"] + cli_args + [f"--export-cert={cert_path}"],
          capture_output=True,
          text=True,
        )
        self.assertTrue(os.path.exists(cert_path), f"No cert written for {expected_status}: rc={p_run.returncode} {p_run.stderr}")
        with open(cert_path, "r", encoding="utf-8") as f:
          cert = json.load(f)
        self.assertEqual(cert["outcome"]["status"], expected_status)
        p_ver = subprocess.run(
          [sys.executable, "-O", "verify_cert.py", cert_path, "--strict-replay"],
          capture_output=True,
          text=True,
        )
        self.assertEqual(p_ver.returncode, 0, f"Self-verify failed for {expected_status}: {p_ver.stdout} {p_ver.stderr}")

  def test_co9_bool_loop_num_rejected(self):
    """CO-9: loop_num: true must be rejected by _strict_int()."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c = json.load(f)
    c["execution_trace"][0]["loop_num"] = True
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)


if __name__ == "__main__":
  unittest.main()
