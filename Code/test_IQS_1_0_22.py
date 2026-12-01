#!/usr/bin/env python3
"""Regression tests for Iterated Quick Sim v1.0.22."""

from __future__ import annotations

import copy
import json
import os
import subprocess
import sys
import tempfile
import tomllib
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import Benchmark
import IO
import Iterated_Quick_Sim
import verify_cert


CODE_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.join(os.path.dirname(CODE_DIR), "certs")


def _load_cert(name: str) -> dict:
  with open(os.path.join(CERTS_DIR, name), "r", encoding="utf-8") as f:
    return json.load(f)


class TestMalformedCertificates(unittest.TestCase):
  def setUp(self):
    self.cert = _load_cert("bb7_halt_cert.json")

  def test_null_macro_config_rejected_cleanly(self):
    c = copy.deepcopy(self.cert)
    c["macro_config"] = None
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, replay_timeout=0.5)

  def test_non_object_macro_config_rejected_cleanly(self):
    for bad in ([], 0, "x", True):
      c = copy.deepcopy(self.cert)
      c["macro_config"] = bad
      with self.assertRaises(verify_cert.CertVerificationError):
        verify_cert.verify_certificate(c, replay_timeout=0.5)

  def test_missing_macro_config_rejected_cleanly(self):
    c = copy.deepcopy(self.cert)
    del c["macro_config"]
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, replay_timeout=0.5)

  def test_cli_reports_failure_without_traceback(self):
    c = copy.deepcopy(self.cert)
    c["macro_config"] = None
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
      json.dump(c, f)
      path = f.name
    try:
      proc = subprocess.run(
        [sys.executable, "-O", "verify_cert.py", path],
        cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
      )
    finally:
      os.unlink(path)
    self.assertEqual(proc.returncode, 1, proc.stderr)
    self.assertIn("VERIFICATION FAILED", proc.stderr)
    self.assertNotIn("Traceback", proc.stderr)


class TestLinearRuleSymbolicBlock(unittest.TestCase):
  def test_linear_rule_with_symbolic_block_does_not_crash(self):
    # Regression: apply_linear_rule used the unimported module name
    # Algebraic_Expression and raised NameError on this machine at -n 2.
    tm = "1RB2LB---3LA_2LA2LB3RB1RC_2RC3RC2LA1LC"
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", tm, "-n", "2",
       "--max-loops=1000", "--json"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
    )
    self.assertNotIn("Traceback", p.stderr)
    self.assertNotIn("NameError", p.stderr)
    self.assertEqual(json.loads(p.stdout.strip().splitlines()[-1])["status"], "OVER_LOOPS")


class TestCompactSymbolicOutput(unittest.TestCase):
  def test_champion_latex_uses_compact_number(self):
    p = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py",
       "1RB3LB---2RA_2LC3RB1LC2RA_3RB1LB3LC2RC",
       "-n", "2", "--max-loops", "150000", "--latex"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=180,
    )
    self.assertEqual(p.returncode, 0, p.stderr)
    self.assertNotIn("λ", p.stdout)
    self.assertIn("no compact LaTeX form", p.stdout)
    self.assertIn("approximate score: ~ f_ω(15)", p.stdout)


class TestMonotoneOmegaLevel(unittest.TestCase):
  """The printed f_ω(k) index must never fall below the deepest level the run applied.

  f_k applied to a value already at level L is still at level max(k, L), and tape
  values only grow, so the deepest applied level is a sound lower bound. Before this
  fix the BB(3,4) champion (published score (2 ↑^15 5)+14, level 15) printed ~f_ω(6)
  because the final expression had overwritten the level-15 stage.
  """

  CHAMPION = "1RB3LB---2RA_2LC3RB1LC2RA_3RB1LB3LC2RC"

  def _run(self, loops):
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.block_size = 2
    opts.auto_block_size = False
    opts.motif_rle = True
    opts.exp_zero_exponents = True
    opts.exp_mod_iterated = True
    opts.no_exp_zero_exponents = False
    opts.no_exp_mod_iterated = False
    opts.max_loops = loops
    opts.record_trace = False
    opts.compute_steps = False
    opts.print_final = False
    opts.time_limit = 120
    return Iterated_Quick_Sim.run_iterated_sim(
      IO.get_tm(self.CHAMPION), 2, True, opts, tm_tnf_override=self.CHAMPION)[0]

  def test_ordinal_floor_raises_printed_index(self):
    from Iterated_Expr import F_Omega
    from NatExpr import approx_str
    self.assertEqual(approx_str(F_Omega(k=6, x=5), ordinal_floor=15), "~ f_ω(15)")

  def test_ordinal_floor_never_lowers_index(self):
    from Iterated_Expr import F_Omega
    from NatExpr import approx_str
    self.assertEqual(approx_str(F_Omega(k=20, x=5), ordinal_floor=15), "~ f_ω(20)")

  def test_champion_reports_level_15_and_floor_is_monotone(self):
    Floor = Iterated_Quick_Sim.approx_str
    sim10 = self._run(10000)
    sim50 = self._run(50000)
    f10 = sim10.prover.max_omega_level
    f50 = sim50.prover.max_omega_level
    self.assertLessEqual(f10, f50)
    self.assertEqual(f50, 15)
    self.assertEqual(Floor(sim10.get_nonzeros(), ordinal_floor=f10), f"~ f_ω({f10})")
    self.assertEqual(Floor(sim50.get_nonzeros(), ordinal_floor=f50), "~ f_ω(15)")


class TestVersionConsistency(unittest.TestCase):
  def test_version_agrees_across_all_published_artifacts(self):
    # The version constant alone proves nothing: it must agree with the packaged
    # metadata, the README release name, the CLI/JSON output, and a certificate that
    # this exact build exports and the verifier accepts.
    v = Iterated_Quick_Sim.IQS_VERSION
    root = os.path.dirname(CODE_DIR)
    with open(os.path.join(root, "pyproject.toml"), "rb") as f:
      self.assertEqual(tomllib.load(f)["project"]["version"], v)
    with open(os.path.join(root, "README.md"), "r", encoding="utf-8") as f:
      self.assertIn(f"# Iterated-Quick-Sim (`v{v}`)", f.read())

    cli = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "--version"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
    )
    self.assertEqual(cli.stdout.strip(), f"Iterated_Quick_Sim {v}")

    js = subprocess.run(
      [sys.executable, "-O", "Iterated_Quick_Sim.py", "1RB1RZ_1LA1RA", "--json"],
      cwd=CODE_DIR, capture_output=True, text=True, timeout=60,
    )
    self.assertEqual(json.loads(js.stdout)["version"], v)

    tm = IO.get_tm("1RB1RZ_1LA1RA")
    opts = Iterated_Quick_Sim.create_default_iterated_options()
    opts.print_final = False
    opts.compute_steps = True
    sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, 1, False, opts)
    cert = Iterated_Quick_Sim.build_proof_certificate(tm, sim, 1, False)
    self.assertEqual(cert["prover_version"], v)
    res = verify_cert.verify_certificate(cert, strict_replay=True, require_formal=True)
    self.assertTrue(res["verified"])

  def test_three_component_prover_version_accepted(self):
    c = _load_cert("bb7_halt_cert.json")
    c["prover_version"] = "1.0.22"
    res = verify_cert.verify_certificate(c, replay_timeout=0.5)
    self.assertTrue(res["verified"])

  def test_four_component_prover_version_still_accepted(self):
    c = _load_cert("bb7_halt_cert.json")
    c["prover_version"] = "1.0.22.1"
    res = verify_cert.verify_certificate(c, replay_timeout=0.5)
    self.assertTrue(res["verified"])

  def test_pre_21_prover_version_rejected(self):
    c = _load_cert("bb7_halt_cert.json")
    c["prover_version"] = "1.0.20.99"
    with self.assertRaises(verify_cert.CertVerificationError):
      verify_cert.verify_certificate(c, replay_timeout=0.5)


class TestBenchmarkPresetGroups(unittest.TestCase):
  def test_every_preset_group_resolves(self):
    for group in Benchmark.PRESET_GROUPS:
      cfgs = Benchmark._resolve_config_names(None, group)
      self.assertTrue(cfgs, group)

  def test_modifiers_group_contains_const_blocks_preset(self):
    names = [c.name for c in Benchmark._resolve_config_names(None, "modifiers")]
    self.assertIn("plus_const_blocks", names)

  def test_unknown_preset_name_reports_choices(self):
    with self.assertRaises(ValueError) as ctx:
      Benchmark._resolve_config_names("definitely_not_a_preset", None)
    self.assertIn("Choices", str(ctx.exception))


if __name__ == "__main__":
  unittest.main()
