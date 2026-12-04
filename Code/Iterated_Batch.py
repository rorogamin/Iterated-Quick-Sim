#!/usr/bin/env python3
"""Crash-proof, hang-proof parallel batch runner for Iterated_Quick_Sim v1.0.21.2.

Uses persistent worker processes supervised by a parent hard-kill watchdog so
even pathological bignum or deep-tower machines can never stall a batch sweep.

Usage (from Code/):
  python3 -O Iterated_Batch.py machines.txt out.tsv --workers 4 --block-size 0 --max-loops 10000 --time-limit 2.0
  python3 -O Iterated_Batch.py machines.txt out.jsonl --format jsonl --strict-proven
"""

from __future__ import annotations

import argparse
import copy
import json
import math
import multiprocessing as mp
import os
import queue
import signal
import sys
import time
from typing import Any

sys.setrecursionlimit(max(sys.getrecursionlimit(), 25_000))

import Exp_Int
import IO
import Iterated_Expression
import Iterated_Quick_Sim
from Macro import Iterated_Proof_System, Turing_Machine
from NatExpr import approx_str, uparrow_sort_key


def _classify_tier(val: Any) -> tuple[int, int]:
  """Return (tier, sub) from a NatExpr/int value for sorting and filtering."""
  if hasattr(val, "uparrow_size_approx"):
    u = val.uparrow_size_approx
    k = uparrow_sort_key(u)
    if isinstance(u[0], str):
      # Transfinite FGH tier: f_w -> 100, f_w^(m) -> 101, f^2_w / f_{w+1} -> 102
      if "^2" in u[0] or "+1" in u[0]:
        return (102, 0)
      if "^m" in u[0]:
        return (101, 0)
      return (100, 0)
    # Finite up-arrow tier: (kind, arrows, height, top)
    arrows = int(u[0]) if isinstance(u[0], int) else 0
    height = int(u[1]) if len(u) > 1 and isinstance(u[1], int) else 0
    if arrows >= 3:
      return (arrows + 1, height)
    if arrows == 2 and height >= 2:
      return (3, height)
    if arrows == 2 and height == 1:
      return (1, 0)
    return (0, 0)
  return (0, 0)


def _run_one_tm(tnf: str, cfg: dict[str, Any]) -> dict[str, Any]:
  t0 = time.monotonic()
  try:
    tm = IO.get_tm(tnf)
    opts = Iterated_Quick_Sim.create_default_iterated_options(prover_level=cfg["prover_level"])
    opts.max_loops = cfg["max_loops"]
    opts.time_limit = cfg["time_limit"]
    opts.strict_proven = cfg["strict_proven"]
    opts.auto_block_size = cfg["block_size"] <= 0
    opts.block_size = None if cfg["block_size"] <= 0 else cfg["block_size"]
    opts.backsymbol = cfg["backsymbol"]
    opts.motif_rle = cfg["motif_rle"]
    opts.inductive = cfg["inductive"] and not cfg["strict_proven"]
    opts.quiet = True
    opts.print_final = False
    opts.record_trace = False

    prev_max_depth = Exp_Int.MAX_DEPTH
    Exp_Int.MAX_DEPTH = cfg["max_exp_depth"]
    try:
      opts.exp_zero_exponents = cfg["prover_level"] >= 3
      opts.exp_mod_iterated = (cfg["prover_level"] >= 3) and not cfg["no_exp_mod_iterated"]

      sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, opts.block_size, opts.backsymbol, opts)
    finally:
      Exp_Int.MAX_DEPTH = prev_max_depth
    elapsed = time.monotonic() - t0

    if sim.op_state in (Turing_Machine.HALT, Turing_Machine.UNDEFINED):
      status = "HALT" if sim.op_state == Turing_Machine.HALT else "UNDEFINED"
    elif getattr(sim, "timed_out", False):
      status = "TIMEOUT"
    elif sim.op_state == Turing_Machine.INF_REPEAT:
      status = "INF"
    elif sim.op_state == Turing_Machine.EXPRESSION_TOO_COMPLEX:
      status = "COMPLEX"
    elif sim.op_state == Turing_Machine.OVER_LOOPS:
      status = "OVER_LOOPS"
    else:
      status = "LIMIT"

    nz = sim.get_nonzeros()
    tier, sub = _classify_tier(nz)
    nz_s = approx_str(nz)

    heur_total = 0
    om_cnt = 0
    w1_cnt = 0
    if sim.prover:
      om_cnt = len(getattr(sim.prover, "omega_rules", []))
      w1_cnt = len(getattr(sim.prover, "omega_plus_1_rules", []))
      heur_om = sum(1 for r in getattr(sim.prover, "omega_rules", []) if getattr(r, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(r, "num_uses", 0) > 0)
      heur_w1 = sum(1 for r in getattr(sim.prover, "omega_plus_1_rules", []) if getattr(r, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(r, "num_uses", 0) > 0)
      seen_sl = {}
      for l in list(getattr(sim, "structural_lemmas", [])) + list(getattr(sim.prover, "structural_lemmas", [])):
        seen_sl[id(l)] = l
      heur_sl = sum(1 for l in seen_sl.values() if getattr(l, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(l, "num_uses", 0) > 0)
      heur_total = heur_om + heur_w1 + heur_sl + int(getattr(sim.prover, "_compositional_app_count", 0))

    classification = (
      ("FORMAL_INDUCTIVE_PROOF" if heur_total == 0 else "HEURISTIC_EXTRAPOLATION")
      if status in ("HALT", "UNDEFINED", "INF") else "UNDECIDED"
    )
    return {
      "machine": tnf,
      "status": status,
      "tier": tier,
      "sub": sub,
      "loops": int(sim.total_loops),
      "sec": round(elapsed, 3),
      "nonzeros": nz_s,
      "omega_rules": om_cnt,
      "omega_plus_1_rules": w1_cnt,
      "classification": classification,
    }
  except Exception as exc:
    return {
      "machine": tnf,
      "status": f"ERROR:{type(exc).__name__}",
      "tier": 0,
      "sub": 0,
      "loops": 0,
      "sec": round(time.monotonic() - t0, 3),
      "nonzeros": str(exc)[:120],
      "omega_rules": 0,
      "omega_plus_1_rules": 0,
      "classification": "ERROR",
    }


def _worker_loop(task_q: mp.Queue, res_q: mp.Queue, cfg: dict[str, Any]) -> None:
  while True:
    item = task_q.get()
    if item is None:
      break
    idx, tnf = item
    res = _run_one_tm(tnf, cfg)
    res_q.put((idx, res))


def run_batch(
  machines: list[str],
  cfg: dict[str, Any],
  workers: int = 2,
  min_tier: int = 0,
  keep_timeouts: bool = True,
  quiet: bool = False,
) -> list[dict[str, Any]]:
  """Execute machines across supervised workers with hard-kill watchdog."""
  if not machines:
    return []

  workers = max(1, min(int(workers), len(machines)))
  hard_limit = float(cfg["time_limit"]) + 1.0 if cfg["time_limit"] > 0 else 0.0

  ctx = mp.get_context("spawn")
  active_workers: list[dict[str, Any]] = []

  def spawn_worker() -> dict[str, Any]:
    tq = ctx.Queue()
    rq = ctx.Queue()
    p = ctx.Process(target=_worker_loop, args=(tq, rq, cfg), daemon=True)
    p.start()
    return {"proc": p, "tq": tq, "rq": rq, "busy": False, "idx": -1, "tnf": "", "t0": 0.0}

  for _ in range(workers):
    active_workers.append(spawn_worker())

  next_i = 0
  done_count = 0
  halts = 0
  timeouts = 0
  results: list[tuple[int, dict[str, Any]]] = []
  t_start = time.monotonic()

  try:
    while done_count < len(machines):
      # Dispatch idle workers
      for w in active_workers:
        if not w["busy"] and next_i < len(machines):
          tnf = machines[next_i]
          w["tq"].put((next_i, tnf))
          w["busy"] = True
          w["idx"] = next_i
          w["tnf"] = tnf
          w["t0"] = time.monotonic()
          next_i += 1

      progressed = False
      now = time.monotonic()
      for wi, w in enumerate(active_workers):
        if not w["busy"]:
          continue
        try:
          idx, res = w["rq"].get_nowait()
          w["busy"] = False
          done_count += 1
          progressed = True
          if res["status"] in ("HALT", "UNDEFINED"):
            halts += 1
          elif res["status"] in ("TIMEOUT", "HARD_TIMEOUT"):
            timeouts += 1
          keep = (
            res["status"] in ("HALT", "UNDEFINED")
            or res["tier"] >= min_tier
            or (keep_timeouts and res["status"] in ("TIMEOUT", "HARD_TIMEOUT"))
          )
          if keep:
            results.append((idx, res))
          if not quiet and done_count % 200 == 0:
            print(
              f"[{time.monotonic() - t_start:.1f}s] {done_count}/{len(machines)} done | "
              f"halts={halts} timeouts={timeouts} kept={len(results)}",
              file=sys.stderr,
              flush=True,
            )
        except queue.Empty:
          elapsed = now - w["t0"]
          dead = not w["proc"].is_alive()
          if dead or (hard_limit > 0 and elapsed >= hard_limit):
            if w["proc"].is_alive():
              sigkill = getattr(signal, "SIGKILL", None)
              try:
                if sigkill is not None and w["proc"].pid is not None:
                  os.kill(w["proc"].pid, sigkill)
                else:
                  w["proc"].kill()
              except Exception:
                w["proc"].terminate()
              w["proc"].join(timeout=1.0)
            idx = w["idx"]
            tnf = w["tnf"]
            status = "HARD_TIMEOUT" if not dead else "WORKER_CRASH"
            timeouts += 1
            done_count += 1
            progressed = True
            res = {
              "machine": tnf,
              "status": status,
              "tier": 0,
              "sub": 0,
              "loops": 0,
              "sec": round(elapsed, 3),
              "nonzeros": "-",
              "omega_rules": 0,
              "omega_plus_1_rules": 0,
              "classification": status,
            }
            if keep_timeouts:
              results.append((idx, res))
            for q_obj in (w["tq"], w["rq"]):
              try:
                q_obj.close()
                q_obj.join_thread()
              except Exception:
                pass
            active_workers[wi] = spawn_worker()

      if not progressed:
        time.sleep(0.01)
  finally:
    for w in active_workers:
      if w["proc"].is_alive():
        try:
          w["tq"].put(None)
        except Exception:
          pass
        w["proc"].join(timeout=0.5)
        if w["proc"].is_alive():
          w["proc"].terminate()
          w["proc"].join(timeout=0.5)
      for q_obj in (w["tq"], w["rq"]):
        try:
          q_obj.close()
          q_obj.join_thread()
        except Exception:
          pass

  results.sort(key=lambda kv: kv[0])
  if not quiet:
    print(
      f"FINISHED {done_count}/{len(machines)} in {time.monotonic() - t_start:.1f}s | "
      f"halts={halts} timeouts={timeouts} kept={len(results)}",
      file=sys.stderr,
      flush=True,
    )
  return [r for _, r in results]


def main(argv: list[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description=f"Crash-proof parallel batch runner for IQS {Iterated_Quick_Sim.IQS_VERSION}")
  ap.add_argument("input_file", help="Text file with one TNF machine per line (blank/# lines ignored)")
  ap.add_argument("output_file", help="Output path (.tsv or .jsonl)")
  ap.add_argument("--workers", type=int, default=2, help="Parallel worker processes [Default: 2]")
  ap.add_argument("--block-size", type=int, default=0, help="Macro block size (0 = auto-block-size) [Default: 0]")
  ap.add_argument("--max-loops", type=int, default=10_000, help="Max loops per machine [Default: 10000]")
  ap.add_argument("--time-limit", type=float, default=2.0, help="Per-machine wall-clock limit in seconds (0=unlimited) [Default: 2.0]")
  ap.add_argument("--strict-proven", action="store_true", default=Iterated_Quick_Sim.STRICT_PROVEN_DEFAULT, help="Require formal inductive proofs (default)")
  ap.add_argument("--no-strict-proven", dest="strict_proven", action="store_false", help="Allow heuristic extrapolation for candidate hunting")
  ap.add_argument("--iterated-level", default="max", help="Ordinal prover level (0-5 or none/base/exp/iterated/omega/omega+1/max)")
  ap.add_argument("--no-backsymbol", dest="backsymbol", action="store_false", default=True)
  ap.add_argument("--no-motif-rle", dest="motif_rle", action="store_false", default=True)
  ap.add_argument("--no-inductive", dest="inductive", action="store_false", default=True)
  ap.add_argument("--max-exp-depth", type=int, default=2000)
  ap.add_argument("--no-exp-mod-iterated", action="store_true", default=False)
  ap.add_argument("--min-tier", type=int, default=0, help="Only emit non-halting rows with tier >= min-tier [Default: 0]")
  ap.add_argument("--no-keep-timeouts", dest="keep_timeouts", action="store_false", default=True)
  ap.add_argument("--format", choices=("tsv", "jsonl"), default="tsv")
  ap.add_argument("-q", "--quiet", action="store_true", default=False)
  args = ap.parse_args(argv)
  if args.workers < 1:
    ap.error(f"--workers must be >= 1, got {args.workers}")
  if args.max_loops < 0:
    ap.error(f"--max-loops must be >= 0, got {args.max_loops}")
  if not math.isfinite(args.time_limit) or args.time_limit < 0:
    ap.error(f"--time-limit must be finite and >= 0, got {args.time_limit}")
  if args.max_exp_depth < 1:
    ap.error(f"--max-exp-depth must be >= 1, got {args.max_exp_depth}")

  norm_lvl = str(args.iterated_level).strip().lower()
  if norm_lvl in Iterated_Quick_Sim._LEVEL_NAME_MAP:
    prover_level = Iterated_Quick_Sim._LEVEL_NAME_MAP[norm_lvl]
  else:
    try:
      prover_level = int(norm_lvl)
    except ValueError:
      ap.error(f"Invalid --iterated-level: {args.iterated_level!r}")
    if not (0 <= prover_level <= int(Iterated_Proof_System.MAX_PROVER_LEVEL)):
      ap.error(f"--iterated-level out of range: {prover_level}")

  with open(args.input_file, "r", encoding="utf-8") as f:
    machines = [ln.strip().split()[0] for ln in f if ln.strip() and not ln.strip().startswith("#")]

  cfg = {
    "prover_level": prover_level,
    "max_loops": args.max_loops,
    "time_limit": args.time_limit,
    "strict_proven": args.strict_proven,
    "block_size": args.block_size,
    "backsymbol": args.backsymbol,
    "motif_rle": args.motif_rle,
    "inductive": args.inductive,
    "max_exp_depth": args.max_exp_depth,
    "no_exp_mod_iterated": args.no_exp_mod_iterated,
  }

  rows = run_batch(
    machines,
    cfg,
    workers=args.workers,
    min_tier=args.min_tier,
    keep_timeouts=args.keep_timeouts,
    quiet=args.quiet,
  )

  with open(args.output_file, "w", encoding="utf-8") as out:
    if args.format == "jsonl":
      for r in rows:
        out.write(json.dumps(r, ensure_ascii=False) + "\n")
    else:
      cols = ["machine", "status", "tier", "sub", "loops", "sec", "nonzeros", "omega_rules", "omega_plus_1_rules", "classification"]
      out.write("\t".join(cols) + "\n")
      for r in rows:
        out.write("\t".join(str(r[c]) for c in cols) + "\n")
  return 0


if __name__ == "__main__":
  sys.exit(main())
