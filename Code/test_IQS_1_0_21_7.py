#!/usr/bin/env python3
"""Regression tests for Iterated-Quick-Sim-v1.0.21.7 (CR-1, H-1, M-1..M-6, L-1..L-9)."""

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


class TestIQS10217AuditFixes(unittest.TestCase):
  def test_cr1_outcome_status_must_match_terminal_status(self):
    """CR-1: Relabelling HALT as INF_REPEAT or terminal status as RUNNING must be rejected."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      base = json.load(f)

    # 1. Relabel outcome.status -> INF_REPEAT
    c1 = copy.deepcopy(base)
    c1["outcome"]["status"] = "INF_REPEAT"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c1, strict_replay=True, require_formal=True)

    # 2. Relabel terminal event status -> RUNNING
    c2 = copy.deepcopy(base)
    c2["execution_trace"][-1]["status"] = "RUNNING"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c2, strict_replay=True, require_formal=True)

  def test_m6_duplicate_concrete_segment_rejected(self):
    """M-6: Duplicating a concrete_segment trace event must be rejected."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c = json.load(f)
    cs_idx = next(i for i, e in enumerate(c["execution_trace"]) if e["kind"] == "concrete_segment")
    c["execution_trace"].insert(cs_idx + 1, copy.deepcopy(c["execution_trace"][cs_idx]))
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)

  def test_m4_trace_truncated_flag_emitted_and_enforced(self):
    """M-4: Certificate includes trace_truncated and verifier rejects truncated certs unless allow_partial=True."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c = json.load(f)
    c["trace_truncated"] = True
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)

    # Freshly built cert carries trace_truncated=False
    tm = IO.parse_tm("1RB1LB_1LA1RZ")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.print_final = False
    _, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts)
    self.assertIn("trace_truncated", cert)
    self.assertFalse(cert["trace_truncated"])

  def test_l9_malformed_block_size_raises_cert_error_not_index_error(self):
    """L-9: Malformed macro_config.block_size must raise CertVerificationError, not IndexError."""
    with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
      c = json.load(f)
    c["macro_config"]["block_size"] = 0
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, strict_replay=True, require_formal=True)

  def test_h1_cp1252_env_preserves_utf8_symbols_without_question_marks(self):
    """H-1: Even with PYTHONIOENCODING=cp1252, CLI reconfigures stdout to UTF-8 instead of printing '?'."""
    env = dict(os.environ)
    env["PYTHONIOENCODING"] = "cp1252"
    p = subprocess.run(
      [
        sys.executable, "-O", "Iterated_Quick_Sim.py",
        "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB",
        "-n", "1", "--no-motif-rle", "--strict-proven",
      ],
      capture_output=True,
      env=env,
      check=True,
    )
    out = p.stdout.decode("utf-8")
    self.assertIn("ω", out)
    self.assertNotIn("f_?", out)

  def test_m3_deterministic_binder_ids_across_repeated_in_process_runs(self):
    """M-3: Repeated in-process runs of the same machine must render identical score strings."""
    tnf = "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB"
    renders = []
    for _ in range(3):
      tm = IO.get_tm(tnf)
      opts = Iterated_Quick_Sim.create_default_iterated_options()
      opts.strict_proven = True
      opts.motif_rle = False
      opts.exp_zero_exponents = True
      opts.exp_mod_iterated = True
      opts.max_loops = 5_000
      opts.print_final = False
      sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts, tm_tnf_override=tnf)
      renders.append(str(sim.get_nonzeros()))
    self.assertEqual(renders[0], renders[1])
    self.assertEqual(renders[1], renders[2])

  def test_m5_l3_l4_malformed_tnf_exits_2_cleanly(self):
    """M-5, L-3, L-4: Malformed, undeclared-symbol, lowercase, or whitespace TNFs exit 2 with no traceback."""
    bad_tnfs = [
      "1RB",
      "1RB_",
      "5RB---_---",
      "1RB2LA_1LA",
      "1RB2LB_2LA1RZ_1LA3RA",
      "1rb---_---",
      "1RB1LB\t1LA1RZ",
    ]
    for tnf in bad_tnfs:
      p = subprocess.run(
        [sys.executable, "-O", "Iterated_Quick_Sim.py", tnf],
        capture_output=True,
        text=True,
      )
      self.assertEqual(p.returncode, 2, f"Expected rc=2 for {tnf!r}, got {p.returncode}: {p.stderr}")
      self.assertNotIn("Traceback", p.stderr, f"Raw traceback for {tnf!r}: {p.stderr}")

  def test_l2_negative_cli_limits_rejected_with_exit_2(self):
    """L-2: Negative loop/time/block-size and non-positive depth/terms must exit 2."""
    bad_argvs = [
      ["--max-loops=-5", "1RB1LB_1LA1RZ"],
      ["--time-limit=-1", "1RB1LB_1LA1RZ"],
      ["--max-exp-depth=0", "1RB1LB_1LA1RZ"],
      ["--max-exp-terms=-1", "1RB1LB_1LA1RZ"],
      ["-n", "-3", "1RB1LB_1LA1RZ"],
    ]
    for argv in bad_argvs:
      p = subprocess.run(
        [sys.executable, "-O", "Iterated_Quick_Sim.py"] + argv,
        capture_output=True,
        text=True,
      )
      self.assertEqual(p.returncode, 2, f"Expected rc=2 for {argv}, got {p.returncode}: {p.stderr}")

  def test_l1_export_cert_undecided_notifies_user(self):
    """L-1: --export-cert on an undecided run without --export-partial-cert prints a clear note to stderr."""
    with tempfile.TemporaryDirectory() as td:
      out_path = os.path.join(td, "undecided.json")
      p = subprocess.run(
        [
          sys.executable, "-O", "Iterated_Quick_Sim.py",
          "../Machines/2x3-Wolfram_Prize", "--max-loops=200", f"--export-cert={out_path}",
        ],
        capture_output=True,
        text=True,
      )
      self.assertEqual(p.returncode, 3)
      self.assertFalse(os.path.exists(out_path))
      self.assertIn("--export-partial-cert", p.stderr)


if __name__ == "__main__":
  unittest.main()
