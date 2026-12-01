#!/usr/bin/env python3
"""Regression tests for Iterated-Quick-Sim-v1.0.21.10 (CR-6, CR-7, H-4, M-8, L-12, CO-1, CO-3, CO-4, CO-10, CO-11, CO-12)."""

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


def _double_sym_coefs(obj):
  if isinstance(obj, dict):
    out = {}
    for k, v in obj.items():
      if k in ("coef", "coefficient", "c", "const") and isinstance(v, int) and not isinstance(v, bool):
        out[k] = v * 2
      else:
        out[k] = _double_sym_coefs(v)
    return out
  if isinstance(obj, list):
    return [_double_sym_coefs(x) for x in obj]
  return obj


class TestIQS102110ExactReplayAndPolish(unittest.TestCase):
  def test_cr6_expint_score_plus_1_and_symlinearcombo_doubled_rejected(self):
    """CR-6: Shifting bb53 ExpInt score by +1 OR doubling bb35 SymLinearCombo coefs must be rejected."""
    # 1. bb53 ExpInt score +1
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c1 = json.load(f)
    fc_left = c1["execution_trace"][-1]["final_config"]["left"]
    for b in fc_left:
      if b["count"].get("type") == "ExpInt":
        b["count"]["repr"] = b["count"]["repr"].replace("(1 + ", "(2 + ", 1)
    c1["outcome"]["nonzeros"]["repr"] = c1["outcome"]["nonzeros"]["repr"].replace("(2 + ", "(3 + ", 1)
    c1["outcome"]["span"]["repr"] = c1["outcome"]["span"]["repr"].replace("(2 + ", "(3 + ", 1)
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, strict_replay=True, require_formal=True)

    # 2. bb35 SymLinearCombo coefficients doubled
    with open("../certs/bb35_halt_cert.json", "r", encoding="utf-8") as f:
      c2 = json.load(f)
    c2["execution_trace"][-1]["final_config"] = _double_sym_coefs(c2["execution_trace"][-1]["final_config"])
    c2["outcome"]["nonzeros"] = _double_sym_coefs(c2["outcome"]["nonzeros"])
    c2["outcome"]["span"] = _double_sym_coefs(c2["outcome"]["span"])
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c2, strict_replay=True, require_formal=True)

  def test_cr7_and_m8_running_200_loop_cert_grafted_with_expint_1_rejected(self):
    """CR-7 & M-8: A 200-loop RUNNING cert with inflated total_loops and grafted ExpInt('1') HALT must fail."""
    with tempfile.TemporaryDirectory() as td:
      part_path = os.path.join(td, "p200.json")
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
        c = json.load(f)
      c["outcome"]["status"] = "HALT"
      c["execution_trace"][-1]["status"] = "HALT"
      c["execution_trace"][-1]["final_config"] = {
        "state": "(Z,0)",
        "direction": 1,
        "left": [{"symbol": "0", "count": {"type": "Inf"}}, {"symbol": "1", "count": {"type": "ExpInt", "repr": "1"}}],
        "right": [{"symbol": "0", "count": {"type": "Inf"}}],
      }
      c["outcome"]["nonzeros"] = {"type": "ExpInt", "repr": "1"}
      c["outcome"]["span"] = {"type": "ExpInt", "repr": "1"}
      c["outcome"]["prover_loops"] = int(c["outcome"]["prover_loops"]) + 1000
      c["outcome"]["total_loops"] = int(c["outcome"]["outer_loops"]) + int(c["outcome"]["prover_loops"])
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)

  def test_h4_allow_partial_still_replays_decided_certificates(self):
    """H-4: --allow-partial must NOT skip end-to-end replay for decided statuses (HALT/INF_REPEAT/UNDEFINED)."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c = json.load(f)
    c["outcome"]["status"] = "INF_REPEAT"
    c["execution_trace"][-1]["status"] = "INF_REPEAT"
    c["execution_trace"][-1]["final_config"]["state"] = "(B,1)"
    c["outcome"]["inf_reason"] = "INF_PROOF_SYSTEM"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, strict_replay=True, require_formal=True, allow_partial=True)

  def test_co10_co11_co12_co1_inf_reason_steps_tape_and_prover_version_verified(self):
    """CO-1, CO-10, CO-11, CO-12: Fake prover_version, wrong inf_reason, fake steps, and reversed tape must fail."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    # CO-1: prover_version 9.9.9
    c_pv = copy.deepcopy(base)
    c_pv["prover_version"] = "9.9.9"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c_pv, strict_replay=True, require_formal=True)

    # CO-11: fake steps Const(10^9)
    c_st = copy.deepcopy(base)
    c_st["outcome"]["steps"] = {"type": "Const", "val": 10**9}
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c_st, strict_replay=True, require_formal=True)

    # CO-12: flipped terminal direction & reversed left tape
    c_tp = copy.deepcopy(base)
    c_tp["execution_trace"][-1]["final_config"]["direction"] = 0
    c_tp["execution_trace"][-1]["final_config"]["left"].reverse()
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c_tp, strict_replay=True, require_formal=True)

    # CO-10: relabel INF_CHAIN_STEP -> INF_MACRO_STEP
    with tempfile.TemporaryDirectory() as td:
      inf_path = os.path.join(td, "inf.json")
      subprocess.run(
        [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB0LA_0LA0RB", "-n", "1", f"--export-cert={inf_path}"],
        capture_output=True,
        text=True,
      )
      with open(inf_path, "r", encoding="utf-8") as f:
        c_inf = json.load(f)
      self.assertEqual(c_inf["outcome"]["inf_reason"], "INF_CHAIN_STEP")
      c_inf["outcome"]["inf_reason"] = "INF_MACRO_STEP"
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(c_inf, strict_replay=True)

  def test_l12_co3_co4_lenient_rows_block_zero_and_conflicting_flags(self):
    """L-12, CO-3, CO-4: 1RB---_--- parses cleanly; -n 0 and conflicting flags exit 2."""
    # L-12: short row padded with --- parses cleanly and reaches UNDEFINED
    tm = IO.get_tm("1RB---_---")
    self.assertEqual(tm.num_states, 2)
    self.assertEqual(tm.num_symbols, 2)
    p_u = subprocess.run([sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB---_---", "--json"], capture_output=True, text=True)
    self.assertEqual(p_u.returncode, 0)
    self.assertEqual(json.loads(p_u.stdout.strip().splitlines()[-1])["status"], "UNDEFINED")

    # CO-3: -n 0 rejected with exit 2
    p_b0 = subprocess.run([sys.executable, "-O", "Iterated_Quick_Sim.py", "-n", "0", "1RB1LB_1LA1RZ"], capture_output=True, text=True)
    self.assertEqual(p_b0.returncode, 2)

    # CO-4: contradictory flags rejected with exit 2
    for flags in (["--motif-rle", "--no-motif-rle"], ["--auto-block-size", "--no-auto-block-size"]):
      p_cf = subprocess.run([sys.executable, "-O", "Iterated_Quick_Sim.py"] + flags + ["1RB1LB_1LA1RZ"], capture_output=True, text=True)
      self.assertEqual(p_cf.returncode, 2, f"Expected rc=2 for {flags}")


if __name__ == "__main__":
  unittest.main()
