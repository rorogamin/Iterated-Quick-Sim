#!/usr/bin/env python3
"""Regression tests for Iterated-Quick-Sim-v1.0.21.8 (CR-2, CR-3, H-2, M-6, M-7, L-10, L-11, CO-5, CO-6, CO-8)."""

from __future__ import annotations

import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest

import IO
import Iterated_Quick_Sim
import verify_cert


class TestIQS10218SecurityAndSchemaFixes(unittest.TestCase):
  def test_cr2_two_field_status_relabel_rejected(self):
    """CR-2: Relabelling BOTH outcome.status and terminal.status on a HALT cert to INF_REPEAT or UNDEFINED must fail."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    for fake_status in ("INF_REPEAT", "UNDEFINED"):
      c = copy.deepcopy(base)
      c["outcome"]["status"] = fake_status
      c["execution_trace"][-1]["status"] = fake_status
      with self.assertRaises(verify_cert.CertVerificationError, msg=f"Accepted relabel to {fake_status}"):
        verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)

  def test_cr3_grafted_1_loop_terminal_rejected(self):
    """CR-3: Grafting a 1-loop RUNNING or trivial Const(1) terminal onto bb53 HALT proof must fail."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    # Case 1: Active non-halted state (like a 1-loop RUNNING tape)
    c1 = copy.deepcopy(base)
    c1["execution_trace"][-1]["final_config"] = {
      "state": "(B,1)",
      "direction": 1,
      "left": [{"symbol": "0", "count": {"type": "Inf"}}, {"symbol": "1", "count": {"type": "Const", "val": 1}}],
      "right": [{"symbol": "0", "count": {"type": "Inf"}}],
    }
    c1["outcome"]["nonzeros"] = {"type": "Const", "val": 1}
    c1["outcome"]["span"] = {"type": "Const", "val": 1}
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, strict_replay=True, require_formal=True)

    # Case 2: Forged halted state (Z,1) with trivial Const(1) tape on a transfinite proof
    c2 = copy.deepcopy(c1)
    c2["execution_trace"][-1]["final_config"]["state"] = "(Z,1)"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c2, strict_replay=True, require_formal=True)

  def test_m6_duplicate_finite_and_omega_rule_events_rejected(self):
    """M-6: Duplicating finite_rule or omega_rule events (same loop OR +1 loop) must be rejected."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    # 1. Duplicate finite_rule at same loop
    c1 = copy.deepcopy(base)
    fi = next(i for i, e in enumerate(c1["execution_trace"]) if e["kind"] == "finite_rule")
    c1["execution_trace"].insert(fi + 1, copy.deepcopy(c1["execution_trace"][fi]))
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, strict_replay=True, require_formal=True)

    # 2. Duplicate omega_rule at same loop and at +1 loop
    oi = next(i for i, e in enumerate(base["execution_trace"]) if e["kind"] == "omega_rule")
    for delta in (0, 1):
      c2 = copy.deepcopy(base)
      dup = copy.deepcopy(c2["execution_trace"][oi])
      dup["loop_num"] = dup["loop_num"] + delta
      c2["execution_trace"].insert(oi + 1, dup)
      with self.assertRaises(verify_cert.CertVerificationError, msg=f"Accepted omega_rule dup delta={delta}"):
        verify_cert.verify_certificate(c2, strict_replay=True, require_formal=True)

  def test_m7_and_co6_malformed_fields_raise_cert_error_cleanly(self):
    """M-7 & CO-6: Malformed certificate field types and bool block_size must raise CertVerificationError, never raw crashes."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    def mut(fn):
      c = copy.deepcopy(base)
      fn(c)
      return c

    mutations = [
      mut(lambda c: c["execution_trace"][0].__setitem__("start_tape", None)),
      mut(lambda c: c["execution_trace"][0].__setitem__("start_tape", [])),
      mut(lambda c: c["execution_trace"][0].__setitem__("start_tape", {"a": 1})),
      mut(lambda c: c["execution_trace"][0].__setitem__("end_tape", [])),
      mut(lambda c: c["execution_trace"][0].__setitem__("num_steps", "x")),
      mut(lambda c: c["execution_trace"][0].__setitem__("num_steps", None)),
      mut(lambda c: c["execution_trace"][0].__setitem__("start_head", "x")),
      mut(lambda c: c["execution_trace"][0].__setitem__("start_state", [])),
      mut(lambda c: c["outcome"].__setitem__("outer_loops", "many")),
      mut(lambda c: c.__setitem__("outcome", [])),
      mut(lambda c: c.__setitem__("macro_config", [])),
      mut(lambda c: c["macro_config"].__setitem__("block_size", True)),
    ]
    for i, mc in enumerate(mutations):
      with self.assertRaises(verify_cert.CertVerificationError, msg=f"Mutation {i} did not raise CertVerificationError"):
        verify_cert.verify_certificate(mc, strict_replay=True, require_formal=True)

    # CLI must also exit 1 with no Traceback on hostile cert
    with tempfile.TemporaryDirectory() as td:
      bad_path = os.path.join(td, "bad.json")
      with open(bad_path, "w", encoding="utf-8") as f:
        json.dump(mutations[9], f)
      p = subprocess.run([sys.executable, "-O", "verify_cert.py", bad_path, "--strict-replay"], capture_output=True, text=True)
      self.assertEqual(p.returncode, 1)
      self.assertNotIn("Traceback", p.stderr)

  def test_l10_json_includes_trace_truncated(self):
    """L-10: --json summary includes trace_truncated boolean."""
    p = subprocess.run(
      [
        sys.executable, "-O", "Iterated_Quick_Sim.py",
        "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB",
        "-n", "1", "--no-motif-rle", "--strict-proven", "--json",
      ],
      capture_output=True,
      text=True,
      check=True,
    )
    data = json.loads(p.stdout.strip().splitlines()[-1])
    self.assertIn("trace_truncated", data)
    self.assertFalse(data["trace_truncated"])

  def test_l11_nonfinite_time_limit_rejected(self):
    """L-11: --time-limit=nan and --time-limit=inf must exit 2."""
    for val in ("nan", "inf", "-inf"):
      p = subprocess.run(
        [sys.executable, "-O", "Iterated_Quick_Sim.py", f"--time-limit={val}", "1RB1LB_1LA1RZ"],
        capture_output=True,
        text=True,
      )
      self.assertEqual(p.returncode, 2, f"Expected rc=2 for --time-limit={val}, got {p.returncode}")

  def test_co5_and_co8_clear_cli_error_messages(self):
    """CO-5 & CO-8: Extra positional arg and lowercase TNF give accurate error messages with rc=2."""
    p1 = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB1LB_1LA1RZ", "extra_arg"],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p1.returncode, 2)
    self.assertIn("Expected exactly 1", p1.stderr)

    p2 = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1rb---_---"],
      capture_output=True,
      text=True,
    )
    self.assertEqual(p2.returncode, 2)
    self.assertIn("uppercase", p2.stderr)
    self.assertNotIn("No such file", p2.stderr)


if __name__ == "__main__":
  unittest.main()
