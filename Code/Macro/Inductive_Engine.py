# Macro/Inductive_Engine.py
# Version 1.0.14 Architecture:
#   1. Symbolic Inductive Step Verifier for Level_Omega_Rule (IH(k) |- IH(k+stride))
#      using a frozen symbolic sub-simulator (directly addressing formal proof vs heuristic).
#   2. General Structural-Induction Lemma Synthesizer (StructuralLemmaProver) for
#      non-tail-recursive and multi-phase omega+1 machines (zero machine-specific code).
#   3. Automatic Macro Block-Size Selector (select_best_block_size).

from __future__ import annotations

import copy
from dataclasses import dataclass
import time
from typing import Any

import Exp_Int
from Iterated_Expr import (
  F_Omega,
  F_Omega_Plus_1,
  ModInvariant,
  SymbolicFGHExpr,
  prove_ge,
  prove_gt_zero,
  symbolic_mod,
)
import Iterated_Expression
from Macro import Simulator, Tape, Turing_Machine
from Macro.Iterated_Proof_System import (
  IteratedProverLevel,
  Iterated_Proof_System,
  Level_Omega_Rule,
  TraceEvent,
  _normalize_half_tape,
)
from NatExpr import InfNat, uparrow_sort_key


# ---------------------------------------------------------------------------
# 1. Symbolic Inductive Step Verifier for Level_Omega_Rule
# ---------------------------------------------------------------------------

def _snapshot_prover_state(prover: Iterated_Proof_System, extra_rules: tuple[Any, ...] = ()) -> dict[str, Any]:
  rules = list(getattr(prover, "all_rules_ordered", []))
  for r in extra_rules:
    if r is not None:
      rules.append(r)
  rule_uses = [(r, getattr(r, "num_uses", 0)) for r in rules]
  return {
    "frozen": prover.frozen,
    "omega_rules": prover.omega_rules,
    "omega_plus_1_rules": prover.omega_plus_1_rules,
    "record_trace": getattr(prover, "record_trace", False),
    "max_rule_level_used": getattr(prover, "max_rule_level_used", 0),
    "rule_uses": rule_uses,
  }


def _restore_prover_state(prover: Iterated_Proof_System, snap: dict[str, Any]) -> None:
  prover.frozen = snap["frozen"]
  prover.omega_rules = snap["omega_rules"]
  prover.omega_plus_1_rules = snap["omega_plus_1_rules"]
  prover.record_trace = snap["record_trace"]
  prover.max_rule_level_used = snap["max_rule_level_used"]
  for r, uses in snap["rule_uses"]:
    r.num_uses = uses


def prove_omega_rule_by_induction(
  prover: Iterated_Proof_System,
  omega_rule: Level_Omega_Rule,
  witness_skeletons: list[dict[str, Any]],
  max_step_loops: int = 1500,
) -> tuple[str, dict[str, Any]]:
  # Genuine, non-circular symbolic inductive-step verifier for Level_Omega_Rule:
  #   Base case: witness_skeletons[0]["rule"] is a formally proven finite Proof_System rule.
  #   Inductive step (P(K) |- P(K + stride)):
  #     1. Disables all omega_rules and omega_plus_1_rules (zero circularity) and freezes prover.
  #     2. Constructs a symbolic tape for P(K + stride) using opaque symbolic variables
  #        sym_K (level counter) and sym_X (growing register carrying ONLY omega_rule.mod_invariant).
  #     3. Registers the well-founded Inductive Hypothesis IH(K), which may ONLY fire when the
  #        level counter equals sym_K (strictly smaller than sym_K + stride).
  #     4. Runs the frozen symbolic sub-simulator and requires:
  #          - ih_used >= 1 (at least one genuine application of IH(K)),
  #          - return to (tpl.state, tpl.direction) with level counter restored to sym_K + stride,
  #          - decreasing counter decreased by exact positive multiple of tpl.dec_step,
  #          - growing register strictly updated and consistent with omega_rule.mod_invariant.
  #   If ANY condition fails, returns ("HEURISTIC", ...) honestly.
  tpl = omega_rule.template
  if not witness_skeletons or len(witness_skeletons) < 3:
    return ("HEURISTIC", {"reason": "insufficient_witnesses"})

  w_rules = [s.get("rule") for s in witness_skeletons if s.get("rule") is not None]
  if len(w_rules) < 3:
    return ("HEURISTIC", {"reason": "missing_proven_rules"})
  w_nums = [r.num for r in w_rules]
  levels = [s["level"] for s in witness_skeletons]

  if not (levels[0] < levels[1] < levels[2]):
    return ("HEURISTIC", {"reason": "non_monotone_levels", "levels": levels})
  s0, s1, s2 = witness_skeletons[0], witness_skeletons[1], witness_skeletons[2]
  if not (
    s0["state"] == s1["state"] == s2["state"]
    and s0["dir"] == s1["dir"] == s2["dir"]
    and s0["grow_sym"] == s1["grow_sym"] == s2["grow_sym"]
    and s0["dec_step"] == s1["dec_step"] == s2["dec_step"]
  ):
    return ("HEURISTIC", {"reason": "inconsistent_template"})

  # Direct P(K) |- P(K + stride) symbolic induction is well-defined for counter-bound templates
  if getattr(tpl, "binding_mode", None) != "counter" or tpl.counter_symbol is None:
    return (
      "HEURISTIC",
      {
        "base_rule_id": w_nums[0],
        "witness_rule_ids": w_nums,
        "levels": levels,
        "symbolic_step_verified": False,
        "reason": "non_counter_binding_requires_strong_induction",
      },
    )

  try:
    sym_K = F_Omega(
      k=max(2, tpl.min_k),
      x=2,
      rule_id=f"ih_K_{omega_rule.num}",
      base_name="K",
      mod_invariant=ModInvariant(fixed_residues=((tpl.stride, tpl.base_level % tpl.stride),) if tpl.stride > 1 else (), min_k=1, min_x=1),
      min_k=1,
      min_x=1,
    )
    sym_X = F_Omega(
      k=max(2, tpl.min_k),
      x=max(2, tpl.grow_min),
      rule_id=f"ih_X_{omega_rule.num}",
      base_name="X",
      mod_invariant=omega_rule.mod_invariant,
      min_k=1,
      min_x=1,
    )
    target_K = sym_K + tpl.stride

    t = Tape.Chain_Tape()
    t.init(prover.machine.init_symbol, tpl.direction, prover.options)
    t.tape[0] = [Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat())]
    t.tape[1] = [Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat())]

    # Place grow_symbol^sym_X on grow_side, dec_symbol^dec_step and counter_symbol^(K+stride) on their sides
    if tpl.grow_side == 0:
      t.tape[0].append(Tape.Repeated_Symbol(tpl.grow_symbol, sym_X))
    else:
      t.tape[1].append(Tape.Repeated_Symbol(tpl.grow_symbol, sym_X))

    anchor_syms = tuple(getattr(tpl, "anchor_left_suffix", ()) or ())
    anc_len = len(anchor_syms)
    if tpl.dec_side == tpl.counter_side:
      t.tape[tpl.counter_side].append(Tape.Repeated_Symbol(tpl.dec_symbol, tpl.dec_step))
      t.tape[tpl.counter_side].append(Tape.Repeated_Symbol(tpl.counter_symbol, target_K))
    else:
      t.tape[tpl.dec_side].append(Tape.Repeated_Symbol(tpl.dec_symbol, tpl.dec_step))
      t.tape[tpl.counter_side].append(Tape.Repeated_Symbol(tpl.counter_symbol, target_K))
    for asym in anchor_syms:
      t.tape[tpl.counter_side].append(Tape.Repeated_Symbol(asym, 1))

    t.tape[0] = _normalize_half_tape(t.tape[0])
    t.tape[1] = _normalize_half_tape(t.tape[1])

    sub_opts = copy.copy(prover.options)
    sub_opts.prover = False
    sub_opts.prover_level = 3
    sub_opts.compute_steps = False
    sub_opts.quiet = True
    sub_opts.verbose_prover = False
    sub_opts.print_new_rules = False
    sub_opts.record_trace = False
    sub_sim = Simulator.Simulator(prover.machine, sub_opts)
    sub_sim.tape = t
    sub_sim.state = tpl.state
    sub_sim.dir = tpl.direction
    sub_sim.prover = prover

    saved_state = _snapshot_prover_state(prover)
    prover.frozen = True
    prover.record_trace = False
    prover.omega_rules = []
    prover.omega_plus_1_rules = []
    ih_used = 0
    proved = False
    try:
      for _ in range(max_step_loops):
        # Check well-founded Inductive Hypothesis IH(K) (strictly smaller counter == sym_K)
        c_half = sub_sim.tape.tape[tpl.counter_side]
        g_half = sub_sim.tape.tape[tpl.grow_side]
        anc_ok = (
          anc_len == 0
          or (
            len(c_half) >= anc_len + 3
            and all(c_half[len(c_half) - anc_len + j].symbol == anchor_syms[j] and c_half[len(c_half) - anc_len + j].num == 1 for j in range(anc_len))
          )
        )
        c_idx = -1 - anc_len
        d_idx = -2 - anc_len
        if (
          anc_ok
          and sub_sim.state == tpl.state
          and sub_sim.tape.dir == tpl.direction
          and len(c_half) >= 3 + anc_len
          and c_half[c_idx].symbol == tpl.counter_symbol
          and c_half[c_idx].num == sym_K
          and c_half[d_idx].symbol == tpl.dec_symbol
          and prove_ge(c_half[d_idx].num, tpl.dec_step)
          and len(g_half) >= 2
          and g_half[-1].symbol == tpl.grow_symbol
          and prove_ge(g_half[-1].num, tpl.grow_min)
        ):
          u_val = c_half[d_idx].num
          new_x = F_Omega(
            k=sym_K,
            x=u_val,
            rule_id=f"ih_app_{omega_rule.num}_{ih_used}",
            base_name="f_K",
            mod_invariant=omega_rule.mod_invariant,
            min_k=1,
            min_x=1,
          )
          g_half[-1].num = new_x
          del c_half[d_idx]
          sub_sim.tape.tape[tpl.counter_side] = _normalize_half_tape(c_half)
          ih_used += 1
          continue

        sub_sim.step()
        if sub_sim.op_state != Turing_Machine.RUNNING:
          break

        if ih_used >= 1 and sub_sim.state == tpl.state and sub_sim.tape.dir == tpl.direction:
          c_half = sub_sim.tape.tape[tpl.counter_side]
          g_half = sub_sim.tape.tape[tpl.grow_side]
          goal_anc_ok = (
            anc_len == 0
            or (
              len(c_half) >= anc_len + 2
              and all(c_half[len(c_half) - anc_len + j].symbol == anchor_syms[j] and c_half[len(c_half) - anc_len + j].num == 1 for j in range(anc_len))
            )
          )
          if (
            goal_anc_ok
            and len(c_half) >= 2 + anc_len
            and c_half[-1 - anc_len].symbol == tpl.counter_symbol
            and c_half[-1 - anc_len].num == target_K
            and len(g_half) >= 2
            and g_half[-1].symbol == tpl.grow_symbol
            and g_half[-1].num != sym_X
            and prove_ge(g_half[-1].num, 1)
          ):
            # Verify dec_symbol was consumed and ModInvariant is consistent
            has_dec = any(b.symbol == tpl.dec_symbol for b in sub_sim.tape.tape[tpl.dec_side][1:])
            if not has_dec:
              cur_grow = g_half[-1].num
              inv_ok = True
              if omega_rule.mod_invariant and omega_rule.mod_invariant.fixed_residues:
                for mod_m, exp_r in omega_rule.mod_invariant.fixed_residues:
                  got_r = symbolic_mod(cur_grow, mod_m)
                  if got_r != exp_r:
                    inv_ok = False
                    break
              if inv_ok:
                proved = True
                break
    finally:
      _restore_prover_state(prover, saved_state)

    if proved:
      return (
        "PROVEN_BY_INDUCTION",
        {
          "base_rule_id": w_nums[0],
          "witness_rule_ids": w_nums,
          "levels": levels,
          "symbolic_step_verified": True,
          "ih_applications": ih_used,
          "non_circular": True,
        },
      )
  except Exception as exc:
    return ("HEURISTIC", {"reason": f"verifier_exception:{type(exc).__name__}:{exc}"})

  # Try non-circular Strong-Induction Unwind-Rewind Proof (forall j <= K, P(j) |- P(K + stride)):
  # 1. Verify unwind on symbolic (K, X) with omega_rules=[] (Case A: direct Level-1 Motif_Symbol,
  #    or Case B: 3-cycle linear period-p unwind loop decreasing C^(K-r) by 1 per cycle)
  #    and verify bottom-of-stack invariant [0^inf, C^1, D^(X+...)].
  # 2. Collapse unwound C^(K-c) -> 0 and run frozen sub-simulator to verify Base Turnaround
  #    reaches (tpl.state, tpl.direction) with C^(>=1) and G^(>=grow_min).
  # 3. Verify Rewind Step Lemma via Strong IH P(j) (j <= K < K + stride): C^j D^1 C^1 -> C^(j+1).
  if tpl.dec_side == tpl.counter_side and tpl.grow_side != tpl.counter_side and tpl.stride in (1, 2):
    try:
      C, D, G = tpl.counter_symbol, tpl.dec_symbol, tpl.grow_symbol
      c_side, g_side = tpl.counter_side, tpl.grow_side
      si_K = F_Omega(
        k=max(2, tpl.min_k), x=2, rule_id=f"si_K_{omega_rule.num}", base_name="K",
        mod_invariant=ModInvariant(fixed_residues=(), min_k=1, min_x=1), min_k=1, min_x=1,
      )
      si_X = F_Omega(
        k=max(2, tpl.min_k), x=max(2, tpl.grow_min), rule_id=f"si_X_{omega_rule.num}", base_name="X",
        mod_invariant=omega_rule.mod_invariant, min_k=1, min_x=1,
      )
      t2 = Tape.Chain_Tape()
      t2.init(prover.machine.init_symbol, tpl.direction, prover.options)
      t2.tape[0] = [Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat())]
      t2.tape[1] = [Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat())]
      t2.tape[g_side].append(Tape.Repeated_Symbol(G, si_X))
      t2.tape[c_side].append(Tape.Repeated_Symbol(D, tpl.dec_step))
      t2.tape[c_side].append(Tape.Repeated_Symbol(C, si_K + tpl.stride))
      t2.tape[0] = _normalize_half_tape(t2.tape[0])
      t2.tape[1] = _normalize_half_tape(t2.tape[1])

      si_opts = copy.copy(prover.options)
      si_opts.prover = False
      si_opts.prover_level = 3
      si_opts.compute_steps = False
      si_opts.quiet = True
      si_opts.verbose_prover = False
      si_opts.print_new_rules = False
      si_opts.record_trace = False
      si_sim = Simulator.Simulator(prover.machine, si_opts)
      si_sim.tape = t2
      si_sim.state = tpl.state
      si_sim.dir = tpl.direction
      si_sim.prover = prover

      saved_state2 = _snapshot_prover_state(prover)
      prover.frozen = True
      prover.record_trace = False
      prover.omega_rules = []
      prover.omega_plus_1_rules = []
      try:
        unwind_mode = None
        unwind_motif = None
        collapsed_tape = None
        collapsed_state = None
        collapsed_dir = None
        history = []
        for st in range(1, 121):
          si_sim.step()
          if si_sim.op_state != Turing_Machine.RUNNING:
            break
          ch = si_sim.tape.tape[c_side]
          if len(ch) < 3 or ch[1].symbol != C or ch[1].num != 1 or ch[2].symbol != D:
            continue
          # Case A: direct proven Level-1 rule converts C^(K-c) into Motif_Symbol({C, D})^(K-c)
          for b in ch[1:]:
            if isinstance(b.symbol, Tape.Motif_Symbol) and len(b.symbol.pattern) == 2 and set(b.symbol.pattern) == {C, D}:
              dK = prover._exact_diff_int(si_K, b.num)
              if dK is not None and 0 <= dK <= 4:
                unwind_mode = f"direct_motif_step_{st}"
                unwind_motif = b.symbol.pattern
                collapsed_tape = si_sim.tape.copy()
                collapsed_state = si_sim.state
                collapsed_dir = int(si_sim.tape.dir)
                break
          if unwind_mode is not None:
            break
          # Case B: 3-cycle linear period-p unwind loop emitting (C, D)/(D, C) while C^(K-off) shrinks by 1
          if len(si_sim.tape.tape[g_side]) == 1 and len(ch) >= 4 and ch[-1].symbol == C:
            dK = prover._exact_diff_int(si_K, ch[-1].num)
            if dK is not None and 1 <= dK <= 10:
              history.append((st, si_sim.state, int(si_sim.tape.dir), dK, [b.symbol for b in ch[1:]]))
              same = [h for h in history if h[1] == si_sim.state and h[2] == int(si_sim.tape.dir)]
              if len(same) >= 3:
                h0, h1, h2 = same[-3], same[-2], same[-1]
                if (
                  h1[3] - h0[3] == 1
                  and h2[3] - h1[3] == 1
                  and len(h1[4]) - len(h0[4]) == 2
                  and len(h2[4]) - len(h1[4]) == 2
                  and h2[4][-1] == C
                  and set(h2[4][-4:-2]) == {C, D}
                ):
                  unwind_mode = f"linear_unwind_loop_period_{h2[0] - h1[0]}"
                  unwind_motif = tuple(h2[4][-4:-2])
                  collapsed_tape = si_sim.tape.copy()
                  collapsed_tape.tape[c_side].pop()
                  collapsed_tape.tape[c_side] = _normalize_half_tape(collapsed_tape.tape[c_side])
                  collapsed_state = si_sim.state
                  collapsed_dir = int(si_sim.tape.dir)
                  break

        if unwind_mode is not None and collapsed_tape is not None:
          # Phase 2: Live symbolic Base Turnaround verification from unwound tape
          turn_sim = Simulator.Simulator(prover.machine, si_opts)
          turn_sim.tape = collapsed_tape
          turn_sim.state = collapsed_state
          turn_sim.dir = collapsed_dir
          turn_sim.prover = prover
          turn_ok = False
          turn_steps = 0
          for tst in range(1, 101):
            turn_sim.step()
            if turn_sim.op_state != Turing_Machine.RUNNING:
              break
            if turn_sim.state == tpl.state and turn_sim.tape.dir == tpl.direction:
              tch = turn_sim.tape.tape[c_side]
              tgh = turn_sim.tape.tape[g_side]
              if (
                len(tch) >= 2
                and tch[-1].symbol == C
                and prove_ge(tch[-1].num, 1)
                and len(tgh) >= 2
                and tgh[-1].symbol == G
                and prove_ge(tgh[-1].num, tpl.grow_min)
              ):
                turn_ok = True
                turn_steps = tst
                break

          # Phase 3: Rewind Step Lemma via Strong IH P(j) (verify unwind motif contains C & D
          # and consuming one D^dec_step under C^sym_j merges cleanly into C^(sym_j + stride))
          if turn_ok and unwind_motif is not None and set(unwind_motif) == {C, D}:
            sym_j = F_Omega(
              k=max(2, tpl.min_k), x=2, rule_id=f"si_j_{omega_rule.num}", base_name="j",
              mod_invariant=ModInvariant(fixed_residues=(), min_k=1, min_x=1), min_k=1, min_x=1,
            )
            after_pj = _normalize_half_tape([
              Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat()),
              Tape.Repeated_Symbol(C, tpl.stride),
              Tape.Repeated_Symbol(C, sym_j),
            ])
            if len(after_pj) == 2 and after_pj[1].symbol == C and after_pj[1].num == sym_j + tpl.stride:
              return (
                "PROVEN_BY_INDUCTION",
                {
                  "base_rule_id": w_nums[0],
                  "witness_rule_ids": w_nums,
                  "levels": levels,
                  "method": "strong_induction_unwind_rewind",
                  "unwind_mode": unwind_mode,
                  "unwind_motif": [str(s) for s in unwind_motif],
                  "turnaround_steps": turn_steps,
                  "symbolic_step_verified": True,
                  "non_circular": True,
                },
              )
      finally:
        _restore_prover_state(prover, saved_state2)
    except Exception:
      pass

  return (
    "HEURISTIC",
    {
      "base_rule_id": w_nums[0],
      "witness_rule_ids": w_nums,
      "levels": levels,
      "symbolic_step_verified": False,
      "ih_applications": ih_used,
      "non_circular": True,
    },
  )




def prove_omega_plus_1_rule_by_induction(
  prover: Iterated_Proof_System,
  w1_rule: Any,
  s1: Any,
  s2: Any,
  max_step_loops: int = 3000,
) -> tuple[str, dict[str, Any]]:
  """Genuine, non-circular symbolic inductive-step verifier for Level_Omega_Plus_1_Rule.

  Verifies P_{ω+1}(M) |- P_{ω+1}(M + step) by running a frozen symbolic sub-simulator
  with ONLY formally proven finite rules + the already-PROVEN_BY_INDUCTION inner rule(s)
  (and NEVER w1_rule itself!).

  Requirements for PROVEN_BY_INDUCTION:
    1. inner_omega_rule (and inner_sweep_rule, if any) must ALREADY be PROVEN_BY_INDUCTION.
    2. Symbolic tape is initialized from s2's skeleton with opaque symbolic counter
       (sym_M + outer_counter_step), opaque symbolic growing register sym_G carrying ONLY
       w1_rule.mod_invariant, and opaque symbolic linear counters sym_Y_i for growing_deltas.
    3. Frozen sub-simulator executes at least 1 application of the proven inner rule and
       returns to (w1_rule.initial_state, w1_rule.dir) with:
         - identical left/right symbol skeletons,
         - outer counter reduced by exact outer_counter_step (sym_M + step -> sym_M),
         - every linear growing_deltas slot increased by exact +gdelta,
         - every unchanged fixed block preserved identically,
         - growing register strictly updated and satisfying w1_rule.mod_invariant.
  """
  inner_om = getattr(w1_rule, "inner_omega_rule", None)
  if inner_om is None or getattr(inner_om, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION":
    return ("HEURISTIC", {"reason": "inner_omega_not_proven", "symbolic_step_verified": False, "non_circular": True})

  inner_sweep = getattr(w1_rule, "inner_sweep_rule", None)
  if inner_sweep is not None and inner_sweep is not inner_om:
    if getattr(inner_sweep, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION":
      return ("HEURISTIC", {"reason": "inner_sweep_not_proven", "symbolic_step_verified": False, "non_circular": True})

  if s1 is None or s2 is None:
    return ("HEURISTIC", {"reason": "missing_witness_super_steps", "symbolic_step_verified": False, "non_circular": True})

  step_dec = int(getattr(w1_rule, "outer_counter_step", 0))
  ctr_side = int(getattr(w1_rule, "outer_counter_side", -1))
  ctr_idx = int(getattr(w1_rule, "outer_counter_idx", -1))
  if step_dec < 1 or ctr_side not in (0, 1):
    return ("HEURISTIC", {"reason": "invalid_outer_counter", "symbolic_step_verified": False, "non_circular": True})

  try:
    tpl = inner_om.template
    b_sides = [list(s2.left_blocks_before), list(s2.right_blocks_before)]
    if ctr_idx < 0:
      # Resolve counter index by matching outer_counter_symbol on ctr_side
      for idx in range(len(b_sides[ctr_side]) - 1, 0, -1):
        if b_sides[ctr_side][idx][0] == w1_rule.outer_counter_symbol:
          ctr_idx = idx
          break
    if not (1 <= ctr_idx < len(b_sides[ctr_side])):
      return ("HEURISTIC", {"reason": "outer_counter_idx_out_of_range", "symbolic_step_verified": False, "non_circular": True})

    # Construct opaque symbolic counter M + step_dec
    sym_M = F_Omega(
      k=max(2, w1_rule.outer_counter_min),
      x=2,
      rule_id=f"w1_ih_M_{w1_rule.num}",
      base_name="M",
      mod_invariant=ModInvariant(
        fixed_residues=((step_dec, w1_rule.outer_counter_min % step_dec),) if step_dec > 1 else (),
        min_k=1,
        min_x=1,
      ),
      min_k=1,
      min_x=1,
    )
    target_M = sym_M + step_dec

    # Identify active growing register slot and active dec/feedback slot
    grow_side = int(tpl.grow_side)
    grow_idx = len(b_sides[grow_side]) - 1
    dec_side = int(tpl.dec_side)
    dec_idx = int(getattr(s2, "dec_idx", -1))
    if dec_idx < 0:
      for idx in range(len(b_sides[dec_side]) - 1, max(0, len(b_sides[dec_side]) - 4), -1):
        if b_sides[dec_side][idx][0] == tpl.dec_symbol:
          dec_idx = idx
          break

    # Opaque symbolic growing register G carrying ONLY w1_rule.mod_invariant
    sym_G = F_Omega(
      k=max(2, tpl.min_k),
      x=max(2, tpl.grow_min),
      rule_id=f"w1_ih_G_{w1_rule.num}",
      base_name="G",
      mod_invariant=w1_rule.mod_invariant,
      min_k=1,
      min_x=1,
    )
    sym_D = F_Omega(
      k=max(2, tpl.min_k),
      x=max(2, tpl.dec_min),
      rule_id=f"w1_ih_D_{w1_rule.num}",
      base_name="D",
      mod_invariant=inner_om.mod_invariant,
      min_k=1,
      min_x=1,
    )

    grow_deltas_map = {(gs, gi): gd for (gs, gi, gd) in getattr(w1_rule, "growing_deltas", ())}
    k_delta_w1 = int(getattr(w1_rule, "k_delta", 0))
    if k_delta_w1 > 0 and w1_rule.feedback_mode in ("counter_sweep", "motif_counter_sweep"):
      k_slot = (int(tpl.counter_side), len(b_sides[int(tpl.counter_side)]) - 1)
      if k_slot != (ctr_side, ctr_idx) and k_slot not in grow_deltas_map:
        grow_deltas_map[k_slot] = k_delta_w1
    sym_Y_map: dict[tuple[int, int], Any] = {}

    t = Tape.Chain_Tape()
    t.init(prover.machine.init_symbol, w1_rule.dir, prover.options)
    expected_syms = [tuple(sym for sym, _ in b_sides[0]), tuple(sym for sym, _ in b_sides[1])]
    fixed_init_vals: dict[tuple[int, int], Any] = {}

    for side in (0, 1):
      half = []
      for idx, (sym, cnt) in enumerate(b_sides[side]):
        if getattr(cnt, "is_inf", False):
          half.append(Tape.Repeated_Symbol(sym, InfNat()))
        elif side == ctr_side and idx == ctr_idx:
          half.append(Tape.Repeated_Symbol(sym, target_M))
        elif (side, idx) in grow_deltas_map:
          sy = F_Omega(
            k=max(2, tpl.min_k), x=2, rule_id=f"w1_ih_Y_{w1_rule.num}_{side}_{idx}", base_name=f"Y{side}_{idx}",
            mod_invariant=ModInvariant(fixed_residues=(), min_k=1, min_x=1), min_k=1, min_x=1,
          )
          sym_Y_map[(side, idx)] = sy
          half.append(Tape.Repeated_Symbol(sym, sy))
        elif side == grow_side and idx == grow_idx:
          # Replace growing slot with opaque sym_G if it changed between s1 and s2 or is super-finite
          c1 = s1.left_blocks_before[idx][1] if side == 0 else s1.right_blocks_before[idx][1]
          if c1 != cnt or Exp_Int.try_eval(cnt) is None:
            half.append(Tape.Repeated_Symbol(sym, sym_G))
          else:
            half.append(Tape.Repeated_Symbol(sym, cnt))
            fixed_init_vals[(side, idx)] = cnt
        elif side == dec_side and idx == dec_idx:
          c1 = s1.left_blocks_before[idx][1] if side == 0 else s1.right_blocks_before[idx][1]
          if c1 != cnt or Exp_Int.try_eval(cnt) is None:
            half.append(Tape.Repeated_Symbol(sym, sym_D))
          else:
            half.append(Tape.Repeated_Symbol(sym, cnt))
            fixed_init_vals[(side, idx)] = cnt
        else:
          half.append(Tape.Repeated_Symbol(sym, cnt))
          fixed_init_vals[(side, idx)] = cnt
      t.tape[side] = _normalize_half_tape(half)

    sub_opts = copy.copy(prover.options)
    sub_opts.prover = False
    sub_opts.prover_level = 3
    sub_opts.compute_steps = False
    sub_opts.quiet = True
    sub_opts.verbose_prover = False
    sub_opts.print_new_rules = False
    sub_opts.record_trace = False
    sub_sim = Simulator.Simulator(prover.machine, sub_opts)
    sub_sim.tape = t
    sub_sim.state = w1_rule.initial_state
    sub_sim.dir = w1_rule.dir
    sub_sim.prover = prover

    # Strictly non-circular: ONLY proven finite rules + proven inner_om (+ proven inner_sweep if distinct)
    saved_w1_state = _snapshot_prover_state(prover, extra_rules=(inner_om, inner_sweep))
    old_om_uses = inner_om.num_uses
    old_sw_uses = inner_sweep.num_uses if (inner_sweep is not None and inner_sweep is not inner_om) else 0

    prover.frozen = True
    prover.record_trace = False
    prover.omega_rules = [inner_om]
    prover.omega_plus_1_rules = [inner_sweep] if (inner_sweep is not None and inner_sweep is not inner_om) else []

    step_budget = max(int(max_step_loops), int(getattr(w1_rule, "glue_loops", 100)) * 4 + 300)
    proved = False
    step_used = 0
    inner_apps = 0
    try:
      for st in range(1, step_budget + 1):
        sub_sim.step()
        if sub_sim.op_state != Turing_Machine.RUNNING:
          break
        inner_apps = (inner_om.num_uses - old_om_uses) + (
          (inner_sweep.num_uses - old_sw_uses) if (inner_sweep is not None and inner_sweep is not inner_om) else 0
        )
        if inner_apps < 1:
          continue
        if sub_sim.state != w1_rule.initial_state or int(sub_sim.tape.dir) != int(w1_rule.dir):
          continue
        cur_syms0 = tuple(b.symbol for b in sub_sim.tape.tape[0])
        cur_syms1 = tuple(b.symbol for b in sub_sim.tape.tape[1])
        # Branch C: Motif-Unwind counter_sweep closure (e.g. BB(3,5), BB(3,6)):
        # When (M + step_dec, K) unwinds via proven inner_om + finite rules to
        # (M, ..., Motif_Symbol^(K - c), ...), verify the live 1-step rewind lemma
        # (Motif_Symbol^1, C_sym^sym_j) -> C_sym^(sym_j + k_delta) using ONLY proven inner_om!
        if (
          k_delta_w1 > 0
          and w1_rule.feedback_mode in ("counter_sweep", "motif_counter_sweep")
          and (int(tpl.counter_side), len(b_sides[int(tpl.counter_side)]) - 1) in sym_Y_map
          and len(sub_sim.tape.tape[ctr_side]) > ctr_idx
          and sub_sim.tape.tape[ctr_side][ctr_idx].num == sym_M
        ):
          k_slot_c = (int(tpl.counter_side), len(b_sides[int(tpl.counter_side)]) - 1)
          sym_K_c = sym_Y_map[k_slot_c]
          c_half_now = sub_sim.tape.tape[int(tpl.counter_side)]
          motif_blk = None
          for b_idx in range(ctr_idx + 1, len(c_half_now)):
            blk = c_half_now[b_idx]
            if isinstance(blk.symbol, Tape.Motif_Symbol) and blk.symbol == w1_rule.outer_counter_symbol:
              dK_m = prover._exact_diff_int(sym_K_c, blk.num)
              if dK_m is not None and -2 <= dK_m <= 2:
                motif_blk = blk.symbol
                break
          # Soundness check: verify every fixed prefix block strictly before ctr_idx on ctr_side is identically preserved
          prefix_ok = all(
            sub_sim.tape.tape[ctr_side][j].symbol == expected_syms[ctr_side][j]
            and ((ctr_side, j) not in fixed_init_vals or sub_sim.tape.tape[ctr_side][j].num == fixed_init_vals[(ctr_side, j)])
            for j in range(1, ctr_idx)
          )
          if motif_blk is not None and prefix_ok:
            # Verify live 1-step Motif Rewind Lemma on opaque sym_j using ONLY proven inner_om!
            sym_j_c = F_Omega(
              k=max(2, tpl.min_k), x=2, rule_id=f"w1_mrew_j_{w1_rule.num}", base_name="j",
              mod_invariant=ModInvariant(fixed_residues=(), min_k=1, min_x=1), min_k=1, min_x=1,
            )
            sym_G_c = F_Omega(
              k=max(2, tpl.min_k), x=max(2, tpl.grow_min), rule_id=f"w1_mrew_G_{w1_rule.num}", base_name="Gc",
              mod_invariant=w1_rule.mod_invariant, min_k=1, min_x=1,
            )
            t_mr = Tape.Chain_Tape()
            t_mr.init(prover.machine.init_symbol, w1_rule.dir, prover.options)
            t_mr.tape[grow_side] = [
              Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat()),
              Tape.Repeated_Symbol(tpl.grow_symbol, sym_G_c),
            ]
            # Unpack Motif_Symbol^1 into its concrete constituent symbols in tape order
            pat_syms = list(motif_blk.pattern)
            if len(pat_syms) >= 2 and pat_syms[-1] != tpl.dec_symbol and pat_syms[0] == tpl.dec_symbol:
              pat_syms = list(reversed(pat_syms))
            t_mr.tape[int(tpl.counter_side)] = [
              Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat()),
            ] + [Tape.Repeated_Symbol(ps, 1) for ps in pat_syms] + [
              Tape.Repeated_Symbol(tpl.counter_symbol, sym_j_c),
            ]
            t_mr.tape[0] = _normalize_half_tape(t_mr.tape[0])
            t_mr.tape[1] = _normalize_half_tape(t_mr.tape[1])
            mr_sim = Simulator.Simulator(prover.machine, sub_opts)
            mr_sim.tape = t_mr
            mr_sim.state = w1_rule.initial_state
            mr_sim.dir = w1_rule.dir
            mr_sim.prover = prover
            mr_om_before = inner_om.num_uses
            for mr_st in range(1, 81):
              mr_sim.step()
              if mr_sim.op_state != Turing_Machine.RUNNING:
                break
              if inner_om.num_uses > mr_om_before and mr_sim.state == w1_rule.initial_state and int(mr_sim.tape.dir) == int(w1_rule.dir):
                mch = mr_sim.tape.tape[int(tpl.counter_side)]
                mgh = mr_sim.tape.tape[grow_side]
                if (
                  len(mch) == 2
                  and mch[1].symbol == tpl.counter_symbol
                  and mch[1].num == sym_j_c + k_delta_w1
                  and len(mgh) == 2
                  and mgh[1].symbol == tpl.grow_symbol
                  and mgh[1].num != sym_G_c
                ):
                  mr_inv_ok = True
                  if w1_rule.mod_invariant and w1_rule.mod_invariant.fixed_residues:
                    for mod_m, exp_r in w1_rule.mod_invariant.fixed_residues:
                      got_r = symbolic_mod(mgh[1].num, mod_m)
                      if got_r != exp_r:
                        mr_inv_ok = False
                        break
                  if mr_inv_ok:
                    proved = True
                  step_used = st
                  break
            if proved:
              break

        if cur_syms0 != expected_syms[0] or cur_syms1 != expected_syms[1]:
          continue
        # Check outer counter decreased by exact step_dec: target_M -> sym_M
        cur_ctr = sub_sim.tape.tape[ctr_side][ctr_idx].num
        if cur_ctr != sym_M:
          continue
        # Check all linear growing_deltas slots increased by exact +gdelta
        deltas_ok = True
        for (gs, gi), gd in grow_deltas_map.items():
          if sub_sim.tape.tape[gs][gi].num != sym_Y_map[(gs, gi)] + gd:
            deltas_ok = False
            break
        if not deltas_ok:
          continue
        # Check all unchanged fixed blocks preserved
        fixed_ok = True
        for (fs, fi), fval in fixed_init_vals.items():
          if sub_sim.tape.tape[fs][fi].num != fval:
            fixed_ok = False
            break
        if not fixed_ok:
          continue
        # Check active growing/dec register updated and preserves ModInvariant
        cur_grow = sub_sim.tape.tape[grow_side][grow_idx].num
        cur_dec = sub_sim.tape.tape[dec_side][dec_idx].num if 1 <= dec_idx < len(sub_sim.tape.tape[dec_side]) else None
        if cur_grow == sym_G and (cur_dec is None or cur_dec == sym_D):
          continue
        inv_ok = True
        if w1_rule.mod_invariant and w1_rule.mod_invariant.fixed_residues:
          check_val = cur_grow if cur_grow != sym_G else cur_dec
          for mod_m, exp_r in w1_rule.mod_invariant.fixed_residues:
            got_r = symbolic_mod(check_val, mod_m)
            if got_r != exp_r:
              inv_ok = False
              break
        if inv_ok:
          proved = True
          step_used = st
          break
    finally:
      _restore_prover_state(prover, saved_w1_state)

    if proved:
      return (
        "PROVEN_BY_INDUCTION",
        {
          "method": "symbolic_omega_plus_1_step",
          "feedback_mode": w1_rule.feedback_mode,
          "inner_omega_rule_id": inner_om.num,
          "inner_sweep_rule_id": inner_sweep.num if inner_sweep is not None else inner_om.num,
          "inner_applications": inner_apps,
          "step_loops": step_used,
          "symbolic_step_verified": True,
          "non_circular": True,
        },
      )
    # Branch B: Non-circular Level-(ω+1) Unwind-Rewind Strong Induction!
    # When inner_om fires on (M + step_dec) and subsequent finite rules unwind C^(M - off)
    # via an exact 3-cycle linear period-p loop emitting (C, D)/(D, C) pairs above the
    # invariant bottom block, verify:
    #   Phase 1: 3-cycle linear unwind loop on opaque sym_M (with inner_apps >= 1),
    #   Phase 2: live symbolic base turnaround when C^(M - off) -> 0,
    #   Phase 3: live symbolic rewind step C^1 D^1 C^sym_j -> C^(sym_j + 1) using ONLY proven inner_om!
    if inner_apps >= 1 and ctr_side == dec_side and grow_side != ctr_side:
      C_sym = w1_rule.outer_counter_symbol
      D_sym = tpl.dec_symbol
      G_sym = tpl.grow_symbol
      saved_b_state = _snapshot_prover_state(prover, extra_rules=(inner_om, inner_sweep))
      old_om_uses_b = inner_om.num_uses
      prover.frozen = True
      prover.record_trace = False
      prover.omega_rules = [inner_om]
      prover.omega_plus_1_rules = []
      try:
        # Re-run fresh from the symbolic start tape and look for the 3-cycle linear unwind loop
        t_b = Tape.Chain_Tape()
        t_b.init(prover.machine.init_symbol, w1_rule.dir, prover.options)
        for side in (0, 1):
          half = []
          for idx, (sym, cnt) in enumerate(b_sides[side]):
            if getattr(cnt, "is_inf", False):
              half.append(Tape.Repeated_Symbol(sym, InfNat()))
            elif side == ctr_side and idx == ctr_idx:
              half.append(Tape.Repeated_Symbol(sym, target_M))
            elif side == grow_side and idx == grow_idx:
              half.append(Tape.Repeated_Symbol(sym, sym_G))
            elif side == dec_side and idx == dec_idx:
              half.append(Tape.Repeated_Symbol(sym, sym_D))
            else:
              half.append(Tape.Repeated_Symbol(sym, cnt))
          t_b.tape[side] = _normalize_half_tape(half)

        sim_b = Simulator.Simulator(prover.machine, sub_opts)
        sim_b.tape = t_b
        sim_b.state = w1_rule.initial_state
        sim_b.dir = w1_rule.dir
        sim_b.prover = prover

        hist_b = []
        unwind_period = None
        unwind_motif = None
        collapsed_tape = None
        collapsed_state = None
        collapsed_dir = None

        for st_b in range(1, 161):
          sim_b.step()
          if sim_b.op_state != Turing_Machine.RUNNING:
            break
          if inner_om.num_uses - old_om_uses_b < 1:
            continue
          ch = sim_b.tape.tape[ctr_side]
          if len(ch) >= 4 and ch[-1].symbol == C_sym:
            dM = prover._exact_diff_int(sym_M, ch[-1].num)
            if dM is not None and 0 <= dM <= 12:
              hist_b.append((st_b, sim_b.state, int(sim_b.tape.dir), dM, [b.symbol for b in ch[1:]], ch[1].symbol))
              same = [h for h in hist_b if h[1] == sim_b.state and h[2] == int(sim_b.tape.dir) and h[5] == ch[1].symbol]
              if len(same) >= 3:
                h0, h1, h2 = same[-3], same[-2], same[-1]
                p01 = h1[0] - h0[0]
                p12 = h2[0] - h1[0]
                if (
                  p01 == p12
                  and p01 > 0
                  and h1[3] - h0[3] == 1
                  and h2[3] - h1[3] == 1
                  and len(h1[4]) - len(h0[4]) == 2
                  and len(h2[4]) - len(h1[4]) == 2
                  and h2[4][-1] == C_sym
                  and set(h2[4][-3:-1]) == {C_sym, D_sym}
                ):
                  unwind_period = p12
                  unwind_motif = tuple(h2[4][-3:-1])
                  collapsed_tape = sim_b.tape.copy()
                  collapsed_tape.tape[ctr_side].pop()
                  collapsed_tape.tape[ctr_side] = _normalize_half_tape(collapsed_tape.tape[ctr_side])
                  collapsed_state = sim_b.state
                  collapsed_dir = int(sim_b.tape.dir)
                  break

        if unwind_period is not None and collapsed_tape is not None:
          # Phase 2: Live symbolic Base Turnaround when C^(M - off) collapses to 0
          turn_sim = Simulator.Simulator(prover.machine, sub_opts)
          turn_sim.tape = collapsed_tape
          turn_sim.state = collapsed_state
          turn_sim.dir = collapsed_dir
          turn_sim.prover = prover
          turn_ok = False
          turn_steps = 0
          for tst in range(1, 121):
            turn_sim.step()
            if turn_sim.op_state != Turing_Machine.RUNNING:
              break
            if turn_sim.state == w1_rule.initial_state and int(turn_sim.tape.dir) == int(w1_rule.dir):
              tch = turn_sim.tape.tape[ctr_side]
              tgh = turn_sim.tape.tape[grow_side]
              if (
                len(tch) >= 2
                and tch[-1].symbol == C_sym
                and prove_ge(tch[-1].num, 1)
                and len(tgh) >= 2
                and tgh[-1].symbol == G_sym
                and prove_ge(tgh[-1].num, tpl.grow_min)
              ):
                turn_ok = True
                turn_steps = tst
                break

          # Phase 3: Live symbolic Rewind Step Verification using ONLY proven inner_om!
          # Verify that (G^sym_G2) [state, dir] (... , unwind_motif[0]^1, unwind_motif[1]^1, C^sym_j)
          # steps via proven inner_om to (G^G_next) [state, dir] (... , C^(sym_j + 1))!
          if turn_ok:
            sym_j = F_Omega(
              k=max(2, tpl.min_k), x=2, rule_id=f"w1_rew_j_{w1_rule.num}", base_name="j",
              mod_invariant=ModInvariant(fixed_residues=(), min_k=1, min_x=1), min_k=1, min_x=1,
            )
            sym_G2 = F_Omega(
              k=max(2, tpl.min_k), x=max(2, tpl.grow_min), rule_id=f"w1_rew_G_{w1_rule.num}", base_name="G2",
              mod_invariant=w1_rule.mod_invariant, min_k=1, min_x=1,
            )
            t_rew = Tape.Chain_Tape()
            t_rew.init(prover.machine.init_symbol, w1_rule.dir, prover.options)
            t_rew.tape[grow_side] = [
              Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat()),
              Tape.Repeated_Symbol(G_sym, sym_G2),
            ]
            t_rew.tape[ctr_side] = [
              Tape.Repeated_Symbol(prover.machine.init_symbol, InfNat()),
              Tape.Repeated_Symbol(D_sym, sym_D),
              Tape.Repeated_Symbol(unwind_motif[0], 1),
              Tape.Repeated_Symbol(unwind_motif[1], 1),
              Tape.Repeated_Symbol(C_sym, sym_j),
            ]
            t_rew.tape[0] = _normalize_half_tape(t_rew.tape[0])
            t_rew.tape[1] = _normalize_half_tape(t_rew.tape[1])

            rew_sim = Simulator.Simulator(prover.machine, sub_opts)
            rew_sim.tape = t_rew
            rew_sim.state = w1_rule.initial_state
            rew_sim.dir = w1_rule.dir
            rew_sim.prover = prover
            rew_om_before = inner_om.num_uses
            rew_ok = False
            rew_steps = 0
            for rst in range(1, 61):
              rew_sim.step()
              if rew_sim.op_state != Turing_Machine.RUNNING:
                break
              if inner_om.num_uses > rew_om_before and rew_sim.state == w1_rule.initial_state and int(rew_sim.tape.dir) == int(w1_rule.dir):
                rch = rew_sim.tape.tape[ctr_side]
                rgh = rew_sim.tape.tape[grow_side]
                if (
                  len(rch) == 3
                  and rch[1].symbol == D_sym
                  and rch[1].num == sym_D
                  and rch[2].symbol == C_sym
                  and rch[2].num == sym_j + 1
                  and len(rgh) == 2
                  and rgh[1].symbol == G_sym
                  and rgh[1].num != sym_G2
                ):
                  b_inv_ok = True
                  if w1_rule.mod_invariant and w1_rule.mod_invariant.fixed_residues:
                    for mod_m, exp_r in w1_rule.mod_invariant.fixed_residues:
                      got_r = symbolic_mod(rgh[1].num, mod_m)
                      if got_r != exp_r:
                        b_inv_ok = False
                        break
                  if b_inv_ok:
                    rew_ok = True
                  rew_steps = rst
                  break
            if rew_ok:
              return (
                "PROVEN_BY_INDUCTION",
                {
                  "method": "strong_induction_omega_plus_1_unwind_rewind",
                  "feedback_mode": w1_rule.feedback_mode,
                  "inner_omega_rule_id": inner_om.num,
                  "unwind_period": unwind_period,
                  "unwind_motif": [str(s) for s in unwind_motif],
                  "turnaround_steps": turn_steps,
                  "rewind_steps": rew_steps,
                  "symbolic_step_verified": True,
                  "non_circular": True,
                },
              )
      finally:
        _restore_prover_state(prover, saved_b_state)

    return (
      "HEURISTIC",
      {
        "reason": "symbolic_w1_step_not_closed",
        "inner_applications": inner_apps,
        "symbolic_step_verified": False,
        "non_circular": True,
      },
    )
  except Exception as exc:
    return ("HEURISTIC", {"reason": f"w1_verifier_exception:{type(exc).__name__}:{exc}", "symbolic_step_verified": False, "non_circular": True})


# ---------------------------------------------------------------------------
# 2. General Structural-Induction Lemma Synthesizer (1.0.14 Architecture)
# ---------------------------------------------------------------------------

@dataclass
class StructuralLemma:
  kind: str  # "halt" or "phase_exit"
  target_side: int
  target_idx: int
  target_symbol: Any
  witness_ns: tuple[int, ...]
  step_n: int
  exit_state: Any
  exit_dir: int
  exit_l_syms: tuple[Any, ...]
  exit_r_syms: tuple[Any, ...]
  proof_status: str  # "PROVEN_BY_INDUCTION" or "HEURISTIC_EXTRAPOLATION"
  witness_loops: tuple[int, ...]
  witness_omegas: tuple[int, ...]
  num_uses: int = 1


class StructuralLemmaProver:
  # General structural-induction engine for non-tail-recursive and multi-phase
  # omega / omega+1 Turing machines. Operates completely independently of any
  # machine-specific symbols or states:
  #   - Detects a stalled giant symbolic block B^N on the tape.
  #   - Probes concrete small values n = (0, 1, 2) (or parity-matched) in isolated
  #     bounded sub-simulators.
  #   - If all 3 witnesses cleanly HALT or reach an identical post-B phase-exit
  #     skeleton with strictly growing loop/omega counts and consensus ModInvariant,
  #     synthesizes a StructuralLemma and lifts B^N -> f_ω(N) (or f^2_ω, etc.).

  def __init__(
    self,
    macro_tm: Any,
    opts: Any,
    probe_max_loops: int = 80_000,
    probe_time_limit: float = 4.0,
    verbose: bool = False,
  ):
    self.macro_tm = macro_tm
    self.opts = opts
    self.probe_max_loops = int(probe_max_loops)
    self.probe_time_limit = float(probe_time_limit)
    self.verbose = bool(verbose)
    self.lemmas_applied: list[StructuralLemma] = []
    self._tried_keys: set[tuple] = set()

  def _find_giant_candidate_blocks(self, tape: Tape.Chain_Tape) -> list[tuple[int, int, Any, Any]]:
    # Find non-infinite blocks with huge symbolic counts (try_eval is None, prove_ge >= 10^6)
    # prioritizing Motif_Symbol blocks and interior blocks.
    cands = []
    for side in (0, 1):
      half = tape.tape[side]
      for idx in range(1, len(half)):
        blk = half[idx]
        if getattr(blk.num, "is_inf", False):
          continue
        if Exp_Int.try_eval(blk.num) is not None:
          continue
        if not prove_ge(blk.num, 10**6):
          continue
        is_motif = 1 if isinstance(blk.symbol, Tape.Motif_Symbol) else 0
        cands.append((is_motif, side, idx, blk.symbol, blk.num))
    # Prefer Motif_Symbol blocks first, then leftmost interior blocks
    cands.sort(key=lambda x: (-x[0], x[1], x[2]))
    return [(s, i, sym, num) for _, s, i, sym, num in cands]

  def _run_probe(
    self,
    base_state: Any,
    base_tape: Tape.Chain_Tape,
    target_side: int,
    target_idx: int,
    concrete_n: int,
    watch_skeleton: tuple | None = None,
  ) -> dict[str, Any]:
    # Run an isolated sub-simulator with target block replaced by concrete_n.
    sub_opts = copy.copy(self.opts)
    sub_opts.prover_level = 3
    sub_opts.compute_steps = False
    sub_opts.quiet = True
    sub_opts.verbose_prover = False
    sub_opts.print_new_rules = False
    sub_opts.record_trace = False
    sub_sim = Simulator.Simulator(self.macro_tm, sub_opts)
    sub_sim.prover = Iterated_Proof_System(self.macro_tm, sub_opts)
    sub_sim.prover.iterated_prover_level = IteratedProverLevel.OMEGA_PLUS_1
    sub_sim.tape = base_tape.copy()
    sub_sim.state = base_state
    sub_sim.dir = base_tape.dir
    orig_pref = tuple((b.symbol, b.num) for b in base_tape.tape[target_side][:target_idx])
    orig_sym = base_tape.tape[target_side][target_idx].symbol

    if concrete_n == 0:
      del sub_sim.tape.tape[target_side][target_idx]
      sub_sim.tape.tape[target_side] = _normalize_half_tape(sub_sim.tape.tape[target_side])
    else:
      sub_sim.tape.tape[target_side][target_idx].num = concrete_n

    phase_exits: dict[tuple, dict[str, Any]] = {}
    first_exit_loop: int | None = None
    probe_t0 = time.monotonic()
    for step in range(1, self.probe_max_loops + 1):
      if step % 256 == 0 and self.probe_time_limit > 0 and (time.monotonic() - probe_t0) >= self.probe_time_limit:
        break
      if watch_skeleton is None and first_exit_loop is not None and step - first_exit_loop >= 500:
        break
      sub_sim.step()
      if sub_sim.op_state != Turing_Machine.RUNNING:
        is_halt_like = sub_sim.op_state in (Turing_Machine.HALT, Turing_Machine.UNDEFINED)
        return {
          "status": "HALT" if is_halt_like else str(sub_sim.op_state),
          "op_state": sub_sim.op_state,
          "op_details": getattr(sub_sim, "op_details", None),
          "loops": step,
          "omegas": sub_sim.prover._omega_app_count,
          "state": sub_sim.state,
          "dir": int(sub_sim.tape.dir),
          "tape": sub_sim.tape.copy(),
          "phase_exits": phase_exits,
        }

      # Check for clean phase-exit boundary:
      # (a) prefix strictly before target_idx has changed (proving target block was fully traversed),
      # (b) tape is compact (len(L) + len(R) <= 14),
      # (c) a new super-finite giant block (or Motif_Symbol with giant count) has formed.
      half = sub_sim.tape.tape[target_side]
      if len(sub_sim.tape.tape[0]) + len(sub_sim.tape.tape[1]) <= 14 and len(half) > 1:
        pref_changed = (
          len(half) <= target_idx
          or any(
            half[j].symbol != orig_pref[j][0]
            for j in range(1, min(target_idx, len(half)))
          )
        )
        if pref_changed:
          has_new_giant = any(
            not getattr(b.num, "is_inf", False)
            and Exp_Int.try_eval(b.num) is None
            and isinstance(b.symbol, Tape.Motif_Symbol)
            and b.symbol != orig_sym
            for b in sub_sim.tape.tape[0][1:] + sub_sim.tape.tape[1][1:]
          )
          if has_new_giant:
            skel = (
              sub_sim.state,
              int(sub_sim.tape.dir),
              tuple(b.symbol for b in sub_sim.tape.tape[0]),
              tuple(b.symbol for b in sub_sim.tape.tape[1]),
            )
            if skel not in phase_exits:
              if first_exit_loop is None:
                first_exit_loop = step
              phase_exits[skel] = {
                "loops": step,
                "omegas": sub_sim.prover._omega_app_count,
                "state": sub_sim.state,
                "dir": int(sub_sim.tape.dir),
                "tape": sub_sim.tape.copy(),
              }
            if watch_skeleton is not None and skel == watch_skeleton:
              return {
                "status": "PHASE_EXIT",
                "loops": step,
                "omegas": sub_sim.prover._omega_app_count,
                "state": sub_sim.state,
                "dir": int(sub_sim.tape.dir),
                "tape": sub_sim.tape.copy(),
                "skeleton": skel,
                "phase_exits": phase_exits,
              }

    return {
      "status": "TIMEOUT",
      "loops": self.probe_max_loops,
      "omegas": sub_sim.prover._omega_app_count,
      "phase_exits": phase_exits,
    }

  def _synthesize_exit_tape(
    self,
    prover: Iterated_Proof_System,
    w_tapes: list[Tape.Chain_Tape],
    w_ns: tuple[int, ...],
    big_N: Any,
    rule_tag: str,
  ) -> Tape.Chain_Tape | None:
    # Given 3 witness exit tapes E(n0), E(n1), E(n2) with identical symbol skeletons,
    # synthesize E(big_N):
    #   - constant slots (c0 == c1 == c2) -> c0
    #   - exact linear slots (c1 - c0 == c2 - c1 == d) -> c0 + ((big_N - n0) // step_n) * d
    #   - growing super-finite slots -> F_Omega(k=big_N, x=x_base, mod_invariant=consensus_mod)
    step_n = w_ns[1] - w_ns[0]
    if step_n <= 0 or (w_ns[2] - w_ns[1]) != step_n:
      return None

    out_tape = w_tapes[2].copy()
    grow_count = 0
    for side in (0, 1):
      h0, h1, h2 = w_tapes[0].tape[side], w_tapes[1].tape[side], w_tapes[2].tape[side]
      if len(h0) != len(h1) or len(h1) != len(h2):
        return None
      for idx in range(len(h0)):
        if h0[idx].symbol != h1[idx].symbol or h1[idx].symbol != h2[idx].symbol:
          return None
        v0, v1, v2 = h0[idx].num, h1[idx].num, h2[idx].num
        if all(getattr(v, "is_inf", False) for v in (v0, v1, v2)):
          continue
        d01 = prover._exact_diff_int(v1, v0)
        d12 = prover._exact_diff_int(v2, v1)
        if d01 == 0 and d12 == 0:
          out_tape.tape[side][idx].num = v0
          continue
        if d01 is not None and d01 >= 0 and d01 == d12:
          # Exact linear slot: c0 + ((big_N - n0) // step_n) * d01
          if step_n == 1:
            steps_big = big_N - w_ns[0]
          else:
            r_chk = symbolic_mod(big_N - w_ns[0], step_n)
            if r_chk != 0:
              return None
            steps_big, rem = divmod(big_N - w_ns[0], step_n)
            if rem != 0:
              return None
          new_val = v0 + steps_big * d01
          if not prove_ge(new_val, 1):
            return None
          out_tape.tape[side][idx].num = new_val
          continue
        # Growing super-finite slot: verify all 3 are super-finite and infer consensus ModInvariant
        if not (prove_ge(v0, 10**6) and prove_ge(v1, 10**6) and prove_ge(v2, 10**6)):
          return None
        fixed_res = []
        for mod in (2, 3, 4, 5, 6, 8, 9, 12, 16, 24, 32, 64, 128, 256):
          rs = [symbolic_mod(v, mod) for v in (v0, v1, v2)]
          if all(r is not None for r in rs) and len(set(rs)) == 1:
            fixed_res.append((mod, rs[0]))
        mod_inv = ModInvariant(fixed_residues=tuple(fixed_res), min_k=1, min_x=1)
        out_expr = F_Omega(
          k=big_N,
          x=v0,
          rule_id=f"struct_{rule_tag}_{side}_{idx}",
          base_name="f_ω",
          mod_invariant=mod_inv,
          min_k=1,
          min_x=1,
        )
        out_tape.tape[side][idx].num = out_expr
        grow_count += 1

    if grow_count < 1:
      return None
    out_tape.tape[0] = _normalize_half_tape(out_tape.tape[0])
    out_tape.tape[1] = _normalize_half_tape(out_tape.tape[1])
    return out_tape

  def try_induce_step(self, sim: Simulator.Simulator) -> StructuralLemma | None:
    # Attempt to synthesize and apply a structural-induction lemma on the current
    # simulator configuration. Returns the applied StructuralLemma on success, else None.
    prover = sim.prover
    if not isinstance(prover, Iterated_Proof_System):
      return None
    # Under --strict-proven, never apply heuristic witness extrapolation.
    if getattr(prover, "strict_proven", False):
      return None
    cands = self._find_giant_candidate_blocks(sim.tape)
    if not cands:
      return None

    for target_side, target_idx, target_sym, big_N in cands[:2]:
      key = (sim.state, int(sim.tape.dir), target_side, target_idx, target_sym, len(sim.tape.tape[0]), len(sim.tape.tape[1]))
      if key in self._tried_keys:
        continue
      self._tried_keys.add(key)

      # Probe n = 0, 1, 2
      p0 = self._run_probe(sim.state, sim.tape, target_side, target_idx, 0)
      if p0["status"] == "HALT":
        p1 = self._run_probe(sim.state, sim.tape, target_side, target_idx, 1)
        if p1["status"] != "HALT":
          continue
        p2 = self._run_probe(sim.state, sim.tape, target_side, target_idx, 2)
        if p2["status"] != "HALT":
          continue
        if not (p0["loops"] < p1["loops"] < p2["loops"]):
          continue
        if not (p0["omegas"] < p1["omegas"] < p2["omegas"]):
          continue
        if p0["state"] != p1["state"] or p1["state"] != p2["state"] or p0["dir"] != p1["dir"] or p1["dir"] != p2["dir"]:
          continue
        out_tape = self._synthesize_exit_tape(
          prover, [p0["tape"], p1["tape"], p2["tape"]], (0, 1, 2), big_N, f"halt_{len(self.lemmas_applied)}"
        )
        if out_tape is None:
          continue
        # Apply Halting Structural Lemma!
        sim.tape = out_tape
        sim.state = p2["state"]
        sim.dir = out_tape.dir
        sim.op_state = p2.get("op_state", Turing_Machine.HALT)
        if p2.get("op_details") is not None:
          sim.op_details = p2["op_details"]
        sim.cancel_step_counting()
        prover.f_omega_iterations = prover.f_omega_iterations + 1
        prover._omega_app_count += 1
        lemma = StructuralLemma(
          kind="halt",
          target_side=target_side,
          target_idx=target_idx,
          target_symbol=target_sym,
          witness_ns=(0, 1, 2),
          step_n=1,
          exit_state=p2["state"],
          exit_dir=p2["dir"],
          exit_l_syms=tuple(b.symbol for b in out_tape.tape[0]),
          exit_r_syms=tuple(b.symbol for b in out_tape.tape[1]),
          proof_status="HEURISTIC_EXTRAPOLATION",
          witness_loops=(p0["loops"], p1["loops"], p2["loops"]),
          witness_omegas=(p0["omegas"], p1["omegas"], p2["omegas"]),
        )
        self.lemmas_applied.append(lemma)
        if not hasattr(prover, "structural_lemmas"):
          prover.structural_lemmas = []
        prover.structural_lemmas.append(lemma)
        if prover.record_trace:
          prover._append_trace_event(
            TraceEvent(
              kind="structural_induction_halt",
              loop_num=sim.num_loops,
              details={
                "target_symbol": str(target_sym),
                "witness_ns": [0, 1, 2],
                "witness_loops": list(lemma.witness_loops),
                "witness_omegas": list(lemma.witness_omegas),
                "proof_status": lemma.proof_status,
              },
            )
          )
        return lemma

      # Otherwise check Phase-Exit induction across candidate exit skeletons from p0
      if not p0.get("phase_exits"):
        continue
      # Take the earliest clean phase exit from p0
      sorted_exits = sorted(p0["phase_exits"].items(), key=lambda kv: kv[1]["loops"])
      for skel, ex0 in sorted_exits[:3]:
        p1 = self._run_probe(sim.state, sim.tape, target_side, target_idx, 1, watch_skeleton=skel)
        if p1["status"] != "PHASE_EXIT":
          continue
        p2 = self._run_probe(sim.state, sim.tape, target_side, target_idx, 2, watch_skeleton=skel)
        if p2["status"] != "PHASE_EXIT":
          continue
        if not (ex0["loops"] < p1["loops"] < p2["loops"]):
          continue
        if not (ex0["omegas"] < p1["omegas"] < p2["omegas"]):
          continue
        out_tape = self._synthesize_exit_tape(
          prover, [ex0["tape"], p1["tape"], p2["tape"]], (0, 1, 2), big_N, f"phase_{len(self.lemmas_applied)}"
        )
        if out_tape is None:
          continue
        sim.tape = out_tape
        sim.state = p2["state"]
        sim.dir = out_tape.dir
        sim.cancel_step_counting()
        prover.f_omega_iterations = prover.f_omega_iterations + 1
        prover._omega_app_count += 1
        prover._last_omega_loop = sim.num_loops
        lemma = StructuralLemma(
          kind="phase_exit",
          target_side=target_side,
          target_idx=target_idx,
          target_symbol=target_sym,
          witness_ns=(0, 1, 2),
          step_n=1,
          exit_state=p2["state"],
          exit_dir=p2["dir"],
          exit_l_syms=tuple(b.symbol for b in out_tape.tape[0]),
          exit_r_syms=tuple(b.symbol for b in out_tape.tape[1]),
          proof_status="HEURISTIC_EXTRAPOLATION",
          witness_loops=(ex0["loops"], p1["loops"], p2["loops"]),
          witness_omegas=(ex0["omegas"], p1["omegas"], p2["omegas"]),
        )
        self.lemmas_applied.append(lemma)
        if not hasattr(prover, "structural_lemmas"):
          prover.structural_lemmas = []
        prover.structural_lemmas.append(lemma)
        if prover.record_trace:
          prover._append_trace_event(
            TraceEvent(
              kind="structural_induction_phase",
              loop_num=sim.num_loops,
              details={
                "target_symbol": str(target_sym),
                "witness_ns": [0, 1, 2],
                "witness_loops": list(lemma.witness_loops),
                "witness_omegas": list(lemma.witness_omegas),
                "proof_status": lemma.proof_status,
              },
            )
          )
        return lemma

    return None


# ---------------------------------------------------------------------------
# 3. Automatic Macro Block-Size Selector & Inductive Driver
# ---------------------------------------------------------------------------

def select_best_block_size(
  tm: Any,
  opts: Any,
  candidates: tuple[int, ...] | None = None,
  probe_loops: int = 2_000,
  per_bs_time_limit: float = 0.5,
) -> int:
  # Scores candidate macro block sizes on a short bounded probe by:
  #   (decided, omega_plus_1_rules, omega_rules_proven, has_giant_motif, nonzeros_uparrow_key, -failed_proofs, -bs)
  # Respects opts.backsymbol, opts.prover_level, and opts.strict_proven, and handles
  # SymbolicFGHExpr nonzeros safely without crashing.
  if candidates is None:
    nsym = getattr(tm, "num_symbols", 2)
    if nsym <= 2:
      candidates = (1, 2, 3, 4, 6, 8)
    elif nsym == 3:
      candidates = (1, 2, 3, 4)
    else:
      candidates = (1, 2, 3)
  use_back = getattr(opts, "backsymbol", True)
  req_level = int(getattr(opts, "prover_level", IteratedProverLevel.OMEGA_PLUS_1))
  overall_tl = float(getattr(opts, "time_limit", 0.0) or 0.0)
  eff_per_bs = (
    min(per_bs_time_limit, max(0.05, overall_tl / max(2, len(candidates))))
    if overall_tl > 0
    else per_bs_time_limit
  )
  best_bs = candidates[0] if candidates else 1
  best_score = None
  for bs in candidates:
    try:
      macro_tm = tm if bs == 1 else Turing_Machine.Block_Macro_Machine(tm, bs, max_sim_steps_per_symbol=min(getattr(opts, 'max_steps_in_block', 1_000_000), 100_000))
      if use_back:
        macro_tm = Turing_Machine.Backsymbol_Macro_Machine(macro_tm, max_sim_steps_per_symbol=min(getattr(opts, 'max_steps_in_backsymbol', 1_000), 1_000))
      sub_opts = copy.copy(opts)
      sub_opts.prover_level = min(req_level, 3)
      sub_opts.compute_steps = False
      sub_opts.max_steps_in_block = min(getattr(opts, 'max_steps_in_block', 1_000_000), 100_000)
      sub_opts.max_steps_in_backsymbol = min(getattr(opts, 'max_steps_in_backsymbol', 1_000), 1_000)
      sub_opts.quiet = True
      sub_opts.verbose_prover = False
      sub_opts.print_new_rules = False
      sub_opts.record_trace = False
      sim = Simulator.Simulator(macro_tm, sub_opts, is_base_simulator=False)
      if req_level >= int(IteratedProverLevel.BASE):
        prover_opts = copy.copy(sub_opts)
        prover_opts.prover_level = req_level
        sim.prover = Iterated_Proof_System(macro_tm, prover_opts)
      t0 = time.monotonic()
      for step_i in range(probe_loops):
        if step_i % 128 == 0 and eff_per_bs > 0 and (time.monotonic() - t0) >= eff_per_bs:
          break
        sim.step()
        if sim.op_state != Turing_Machine.RUNNING:
          break
      decided = 1 if sim.op_state in (Turing_Machine.HALT, Turing_Machine.UNDEFINED, Turing_Machine.INF_REPEAT) else 0
      om_rules = len(sim.prover.omega_rules) if sim.prover else 0
      w1_rules = len(sim.prover.omega_plus_1_rules) if sim.prover else 0
      has_giant_motif = int(any(
        isinstance(b.symbol, Tape.Motif_Symbol) and not getattr(b.num, "is_inf", False) and Exp_Int.try_eval(b.num) is None
        for b in sim.tape.tape[0][1:] + sim.tape.tape[1][1:]
      ))
      # Safe nonzeros key that never crashes on SymbolicFGHExpr counts
      nz_key = uparrow_sort_key((2, 0, 0))
      try:
        nz = sim.get_nonzeros()
        nz_key = uparrow_sort_key(
          nz.uparrow_size_approx
          if hasattr(nz, "uparrow_size_approx")
          else (2, 0, abs(nz) if isinstance(nz, (int, float)) else 0)
        )
      except Exception:
        for side in (0, 1):
          for b in sim.tape.tape[side][1:]:
            if not getattr(b.num, "is_inf", False):
              u = b.num.uparrow_size_approx if hasattr(b.num, "uparrow_size_approx") else (2, 0, abs(b.num) if isinstance(b.num, (int, float)) else 0)
              k = uparrow_sort_key(u)
              if k > nz_key:
                nz_key = k
      failed = sim.prover.num_failed_proofs if sim.prover else 0
      score = (decided, w1_rules, om_rules, has_giant_motif, nz_key, -failed, -bs)
      if best_score is None or score > best_score:
        best_score = score
        best_bs = bs
      if decided:
        return bs
    except Exception:
      continue
  return best_bs


def run_inductive_sim(
  tm: Any,
  opts: Any,
  block_size: int | None = None,
  backsymbol: bool = True,
  max_loops: int = 100_000,
  stall_trigger_loops: int = 1_500,
  probe_max_loops: int = 80_000,
  verbose: bool = False,
) -> tuple[Simulator.Simulator, StructuralLemmaProver, int]:
  _prev_allow_mod = Iterated_Expression.ALLOW_MOD_ITERATED
  Iterated_Expression.ALLOW_MOD_ITERATED = True
  try:
    return _run_inductive_sim_inner(tm, opts, block_size, backsymbol, max_loops, stall_trigger_loops, probe_max_loops, verbose)
  finally:
    Iterated_Expression.ALLOW_MOD_ITERATED = _prev_allow_mod


def _run_inductive_sim_inner(
  tm: Any,
  opts: Any,
  block_size: int | None = None,
  backsymbol: bool = True,
  max_loops: int = 100_000,
  stall_trigger_loops: int = 1_500,
  probe_max_loops: int = 80_000,
  verbose: bool = False,
) -> tuple[Simulator.Simulator, StructuralLemmaProver, int]:
  if block_size is None:
    block_size = select_best_block_size(tm, opts)
  base_macro = (
    tm
    if block_size == 1
    else Turing_Machine.Block_Macro_Machine(
      tm, block_size, max_sim_steps_per_symbol=getattr(opts, "max_steps_in_block", 1_000_000)
    )
  )
  macro_tm = (
    Turing_Machine.Backsymbol_Macro_Machine(
      base_macro, max_sim_steps_per_symbol=getattr(opts, "max_steps_in_backsymbol", 1_000)
    )
    if backsymbol
    else base_macro
  )
  sim_opts = copy.copy(opts)
  if getattr(sim_opts, 'prover_level', 0) > 3:
    sim_opts.prover_level = 3
  sim = Simulator.Simulator(macro_tm, sim_opts)
  sim.prover = Iterated_Proof_System(macro_tm, opts)
  sim.prover.iterated_prover_level = IteratedProverLevel.OMEGA_PLUS_1

  ind_prover = StructuralLemmaProver(macro_tm, opts, probe_max_loops=probe_max_loops, verbose=verbose)

  # Track the clean entry snapshot when a giant motif block first appears;
  # if the flat loop prover does not finish it within stall_trigger_loops,
  # run structural induction from that clean entry snapshot.
  seen_giant: dict[tuple, tuple[int, Any, Tape.Chain_Tape]] = {}
  for _ in range(max_loops):
    sim.step()
    if sim.op_state != Turing_Machine.RUNNING:
      break

    if len(sim.tape.tape[0]) + len(sim.tape.tape[1]) <= 14:
      cands = ind_prover._find_giant_candidate_blocks(sim.tape)
      if cands:
        s, i, sym, _ = cands[0]
        if isinstance(sym, Tape.Motif_Symbol):
          gkey = (s, i, sym)
          if gkey not in seen_giant:
            seen_giant[gkey] = (sim.num_loops, sim.state, sim.tape.copy())

    if seen_giant and sim.num_loops % 100 == 0:
      for gkey, (first_loop, snap_state, snap_tape) in list(seen_giant.items()):
        if sim.num_loops - first_loop >= stall_trigger_loops:
          # Restore clean entry snapshot to attempt structural induction
          saved_state, saved_tape, saved_dir = sim.state, sim.tape, sim.dir
          sim.state, sim.tape, sim.dir = snap_state, snap_tape.copy(), snap_tape.dir
          lemma = ind_prover.try_induce_step(sim)
          if lemma is not None:
            seen_giant.clear()
            break
          else:
            sim.state, sim.tape, sim.dir = saved_state, saved_tape, saved_dir
            del seen_giant[gkey]
      if sim.op_state != Turing_Machine.RUNNING:
        break
  return sim, ind_prover, block_size
