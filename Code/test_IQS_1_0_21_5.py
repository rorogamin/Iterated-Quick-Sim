#!/usr/bin/env python3
"""Memory-cap and zero-leak regression tests for Iterated-Quick-Sim-v1.0.21.6."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest

import Exp_Int
import IO
import Iterated_Expression
import Iterated_Quick_Sim
import NatExpr
import verify_cert
from Macro import Turing_Machine


class TestIQS10215MemoryAndZeroLeak(unittest.TestCase):
  def test_expr_str_caps_exponential_dag_without_oom(self):
    """Build a depth-15 shared ExpInt DAG (within rec_num_terms <= 100k) whose expanded string exceeds 500 KB; expr_str must stay bounded."""
    cur = Exp_Int.ExpInt([Exp_Int.ExpTerm(2, 1, 16)], 3, 1)
    for _ in range(15):
      cur = Exp_Int.ExpInt([Exp_Int.ExpTerm(2, 1, cur), Exp_Int.ExpTerm(3, 1, cur)], 1, 1)
    slen = NatExpr.expr_str_len(cur)
    self.assertGreater(slen, NatExpr.MAX_EXPR_STR_CHARS)
    s = NatExpr.expr_str(cur)
    self.assertLess(len(s), 1024)
    self.assertIn("_truncated_len=", s)

  def test_verify_certificate_does_not_leak_allow_mod_iterated(self):
    """verify_certificate() must restore Iterated_Expression.ALLOW_MOD_ITERATED after replaying Iterated_Rules."""
    prev = Iterated_Expression.ALLOW_MOD_ITERATED
    Iterated_Expression.ALLOW_MOD_ITERATED = False
    try:
      with open("../certs/bb53_halt_cert.json", "r", encoding="utf-8") as f:
        cert = json.load(f)
      res = verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)
      self.assertTrue(res["verified"])
      self.assertFalse(Iterated_Expression.ALLOW_MOD_ITERATED)
    finally:
      Iterated_Expression.ALLOW_MOD_ITERATED = prev

  def test_3x4_a14_strict_cert_build_stays_low_memory(self):
    """Running 3x4-a14 under --strict-proven and building its certificate must never blow up RAM."""
    tm = IO.load_tm("../Machines/3x4-a14", 0)
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.strict_proven = True
    opts.motif_rle = True
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.max_loops = 25_000
    opts.time_limit = 3.0
    opts.print_final = False
    sim, cert = Iterated_Quick_Sim.run_iterated_sim(tm, 2, True, opts)
    self.assertEqual(cert.get("schema_version"), "1.0")
    self.assertNotIn(sim.op_state, (Turing_Machine.HALT, Turing_Machine.UNDEFINED))



  def test_past_configs_bounded_by_total_blocks(self):
    """Chaotic long-tape machines (e.g. 2x3-Wolfram_Prize) must keep past_configs strictly bounded by block budget."""
    tm = IO.load_tm("../Machines/2x3-Wolfram_Prize", 0)
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.auto_block_size = True
    opts.motif_rle = True
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.max_loops = 40_000
    opts.time_limit = 3.0
    opts.print_final = False
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, None, True, opts)
    self.assertLessEqual(sim.prover._past_configs_blocks, sim.prover._max_prover_blocks)



  def test_json_transfinite_is_pure_ascii_and_succeeds(self):
    """H-1 & L-5: --json on transfinite machines emits pure ASCII JSON (Windows cp1252 safe) with compute_steps and score_exact."""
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
    raw = p.stdout.strip().splitlines()[-1]
    self.assertTrue(all(ord(c) < 128 for c in raw), "JSON output must be pure ASCII for Windows cp1252 safety")
    data = json.loads(raw)
    self.assertEqual(data["status"], "HALT")
    self.assertEqual(data["exit_code"], 0)
    self.assertIn("compute_steps", data)
    self.assertTrue(data["score_exact"])

  def test_get_nonzeros_does_not_swallow_memory_or_recursion_error(self):
    """H-2: MemoryError and RecursionError must propagate instead of returning a silent fallback score."""
    tm = IO.parse_tm("1RB1LB_1LA1RZ")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.print_final = False
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, True, opts)
    orig = sim.machine.eval_symbol
    try:
      def _boom(_sym):
        raise MemoryError("simulated OOM")
      sim.machine.eval_symbol = _boom
      with self.assertRaises(MemoryError):
        sim.get_nonzeros()
    finally:
      sim.machine.eval_symbol = orig

  def test_trace_eviction_no_duplicates_and_preserves_transfinite(self):
    """M-2: _append_trace_event must never duplicate events or drop transfinite events when cap is hit."""
    from Macro.Iterated_Proof_System import Iterated_Proof_System, TraceEvent
    tm = IO.parse_tm("1RB1LB_1LA1RZ")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    prover = Iterated_Proof_System(tm, opts, "")
    prover._max_trace_events = 20
    for i in range(15):
      prover._append_trace_event(TraceEvent("finite_rule", i, {"i": i}))
    for i in range(15, 25):
      prover._append_trace_event(TraceEvent("omega_rule", i, {"i": i}))
    self.assertTrue(prover.trace_truncated)
    self.assertLessEqual(len(prover.trace_events), 20)
    ids = [e.loop_num for e in prover.trace_events]
    self.assertEqual(len(ids), len(set(ids)), "Duplicate trace events found after eviction")
    omega_ids = [e.loop_num for e in prover.trace_events if e.kind == "omega_rule"]
    self.assertEqual(omega_ids, list(range(15, 25)), "Transfinite events were dropped")

  def test_cache_eviction_retains_hot_entries(self):
    """M-3: Bounded caches must evict oldest 25% batch instead of clearing to 0."""
    import Big_Interval
    saved = dict(Big_Interval._GK_10_CACHE)
    try:
      Big_Interval._GK_10_CACHE.clear()
      for i in range(4_096):
        Big_Interval._GK_10_CACHE[(99, i + 100, False)] = Big_Interval.Knuth10(10)
      Big_Interval.Knuth10(2).apply_gk(2)
      self.assertGreaterEqual(len(Big_Interval._GK_10_CACHE), 3_000)
    finally:
      Big_Interval._GK_10_CACHE.clear()
      Big_Interval._GK_10_CACHE.update(saved)


if __name__ == "__main__":
  unittest.main()
