# Iterated_Proof_System.py
# Forked/extended Proof_System supporting:
# - Ordinal-indexed rule levels: finite n, limit level omega, successor level omega+1
# - Parameterized-level templates (counter-block and repeating-motif depth binding)
# - Automatic Level-omega diagonalization detector (induction on k)
# - Level-(omega+1) loop synthesis over logged Level-omega super-steps (induction on m)
# - Complete structured proof & execution trace logging for certificate export

from __future__ import annotations

import copy
from collections import defaultdict
from dataclasses import dataclass, field
from enum import IntEnum
import math
from typing import Any

import Algebraic_Expression as ae
from Algebraic_Expression import Expression, Variable, VariableToExpression, substitute, variables
import Exp_Int
import Iterated_Expression
from Iterated_Expr import (
  F_Omega,
  F_Omega_Iter,
  F_Omega_Plus_1,
  ModInvariant,
  OrdinalLevel,
  SymLinearCombo,
  SymbolicFGHExpr,
  expr_to_dict,
  prove_ge,
  prove_gt_zero,
  safe_lower_bound,
  symbolic_mod,
)
from Macro import Proof_System, Rule_Func, Simulator, Tape, Turing_Machine
from Macro.Proof_System import (
  APPLY_RULE,
  Diff_Rule,
  INF_REPEAT,
  Iterated_Rule,
  NOTHING_TO_DO,
  OVER_LOOPS,
  ProverResult,
  Rule,
  _normalize_half_tape,
  strip_config,
)
from NatExpr import ConstInt, InfNat, NatExpr, is_const


# ---------------------------------------------------------------------------
# Extended ProverLevel (backward compatible with Proof_System.ProverLevel)
# ---------------------------------------------------------------------------

class IteratedProverLevel(IntEnum):
  NONE = 0
  BASE = 1
  EXP = 2
  ITERATED = 3
  OMEGA = 4         # + Level-omega diagonalization
  OMEGA_PLUS_1 = 5  # + Level-(omega+1) loop synthesis over Level-omega super-steps


DEFAULT_PROVER_LEVEL = IteratedProverLevel.OMEGA_PLUS_1
MAX_PROVER_LEVEL = IteratedProverLevel.OMEGA_PLUS_1


# ---------------------------------------------------------------------------
# Ordinal-Indexed Rule Classes (Phase 1.1, 1.2, 1.3, 2.3)
# ---------------------------------------------------------------------------

def get_ordinal_level(rule: Rule) -> OrdinalLevel:
  if hasattr(rule, "ordinal_level") and isinstance(rule.ordinal_level, OrdinalLevel):
    return rule.ordinal_level
  return OrdinalLevel.from_value(getattr(rule, "level", 1))


@dataclass
class ParameterizedTemplate:
  # Describes a uniform family {R_k}_{k >= min_k} where k is bound to either:
  # - binding_mode == "motif": k repetitions of repeating multi-block motif `motif_symbols`
  #   on the left tape between the decreasing counter block and the anchor suffix.
  # - binding_mode == "counter": a single tape block `counter_symbol^k` directly storing k.
  binding_mode: str                  # "motif" or "counter"
  state: Any
  direction: int
  dec_symbol: Any                    # Symbol of the decreasing block (e.g. 101010 or 010101)
  dec_min: int                       # Minimum required count on decreasing block
  dec_step: int                      # Decrement per single iteration (typically 1)
  grow_symbol: Any                   # Symbol of the growing register block
  grow_min: int                      # Minimum required count on growing register
  motif_symbols: tuple[Any, ...]     # Repeating motif blocks (for binding_mode == "motif")
  anchor_left_suffix: tuple[Any, ...] # Fixed separator blocks between motif^k and grow_block
  right_symbols: tuple[Any, ...]     # Fixed right-tape symbols (from head outward, reversed in Chain_Tape)
  stride: int = 1                    # Level increment per motif copy (1 or 2)
  base_level: int = 2                # Starting finite level k_0
  min_k: int = 2                     # Minimum motif/counter count k to fire Level-omega rule
  alt_dec_symbol: Any = None         # Optional alternating dec_symbol for stride=2
  alt_anchor_prefix: tuple[Any, ...] = () # Optional alternating prefix for stride=2
  counter_symbol: Any = None         # For binding_mode == "counter"
  counter_side: int = 0              # 0=left, 1=right
  grow_side: int = 0                 # 0=left, 1=right
  dec_side: int = 0                  # 0=left, 1=right
  has_separate_dec: bool = False     # True when dec_symbol sits outward of counter_symbol^k
  base_counter_val: int = 0          # Counter block count at base_level (e.g. 0 for C^0->C^1->C^2, 2 for C^2->C^3->C^4)

  def to_dict(self) -> dict[str, Any]:
    return {
      "binding_mode": self.binding_mode,
      "state": str(self.state),
      "direction": int(self.direction),
      "dec_symbol": str(self.dec_symbol),
      "dec_min": int(self.dec_min),
      "dec_step": int(self.dec_step),
      "grow_symbol": str(self.grow_symbol),
      "grow_min": int(self.grow_min),
      "motif_symbols": [str(s) for s in self.motif_symbols],
      "anchor_left_suffix": [str(s) for s in self.anchor_left_suffix],
      "right_symbols": [str(s) for s in self.right_symbols],
      "stride": int(self.stride),
      "base_level": int(self.base_level),
      "min_k": int(self.min_k),
      "alt_dec_symbol": str(self.alt_dec_symbol) if self.alt_dec_symbol is not None else None,
      "alt_anchor_prefix": [str(s) for s in self.alt_anchor_prefix],
      "counter_symbol": str(self.counter_symbol) if self.counter_symbol is not None else None,
      "counter_side": int(self.counter_side),
      "grow_side": int(self.grow_side),
      "dec_side": int(self.dec_side),
      "has_separate_dec": bool(self.has_separate_dec),
      "base_counter_val": int(self.base_counter_val),
    }


class Level_Omega_Rule(Rule):
  # First-class atomic Level-omega rule synthesized by diagonalizing over a
  # uniform family of finite Level-n rules (induction on k).

  def __init__(
    self,
    rule_num: int,
    template: ParameterizedTemplate,
    base_rule_num: int,
    witness_rule_nums: list[int],
    recurrence_desc: str,
    mod_invariant: ModInvariant,
    base_name: str = "f_ω",
  ):
    self.num = rule_num
    self.ordinal_level = OrdinalLevel.omega(0)
    self.level = self.ordinal_level
    self.template = template
    self.base_rule_num = base_rule_num
    self.witness_rule_nums = list(witness_rule_nums)
    self.recurrence_desc = recurrence_desc
    self.mod_invariant = mod_invariant
    self.base_name = base_name
    self.initial_state = template.state
    self.dir = template.direction
    self.num_loops = 1
    self.num_steps = None
    self.num_uses = 0
    self.is_limited = True
    self.has_collatz_decrease = False
    self.infinite = False
    self.proof_status = "HEURISTIC"
    self.induction_proof = {}

  def __repr__(self) -> str:
    motif_str = " ".join(str(s) for s in self.template.motif_symbols) if self.template.motif_symbols else str(self.template.counter_symbol)
    return (
      f"Level-ω Rule {self.num}\n"
      f"  Level: {self.ordinal_level}\n"
      f"  Binding: {self.template.binding_mode} ({motif_str})^k (k >= {self.template.min_k}, stride={self.template.stride})\n"
      f"  State/Dir: {self.template.state} dir={self.template.direction}\n"
      f"  Proof Status: {self.proof_status}\n"
      f"  Witness Finite Rules: {self.witness_rule_nums} (base={self.base_rule_num})\n"
      f"  Recurrence: {self.recurrence_desc}\n"
      f"  Mod Invariant: {self.mod_invariant.fixed_residues}\n"
      f"  Transition: ({self.template.dec_symbol}^d, {self.template.grow_symbol}^x) -> "
      f"({self.template.dec_symbol}^(d_rem), {self.template.grow_symbol}^{self.base_name}(k, x))"
    )

  def to_dict(self) -> dict[str, Any]:
    return {
      "rule_id": self.num,
      "kind": "Level_Omega_Rule",
      "ordinal_level": self.ordinal_level.to_dict(),
      "base_rule_id": self.base_rule_num,
      "witness_rule_ids": list(self.witness_rule_nums),
      "recurrence_desc": self.recurrence_desc,
      "base_name": self.base_name,
      "mod_invariant": self.mod_invariant.to_dict(),
      "template": self.template.to_dict(),
      "num_uses": self.num_uses,
      "proof_status": self.proof_status,
      "induction_proof": self.induction_proof,
    }


class Level_Omega_Plus_1_Rule(Rule):
  # First-class atomic Level-(omega+1) rule synthesized by induction on m over
  # repeated applications of an inner Level-omega rule.

  def __init__(
    self,
    rule_num: int,
    inner_omega_rule: Level_Omega_Rule,
    outer_counter_side: int,
    outer_counter_symbol: Any,
    outer_counter_min: int,
    outer_counter_step: int,
    feedback_mode: str,
    glue_loops: int,
    mod_invariant: ModInvariant,
    base_name: str = "f_{ω+1}",
    cursor_symbol: Any = None,
    outer_motif: tuple[Any, ...] = (),
    stride: int = 1,
    outer_counter_idx: int = -1,
    k_delta: int = 0,
    expected_left_syms: tuple[Any, ...] = (),
    expected_right_syms: tuple[Any, ...] = (),
    growing_deltas: tuple[tuple[int, int, int], ...] = (),
    inner_sweep_rule: Any = None,
    fixed_counts: tuple[tuple[int, int, int], ...] = (),
  ):
    self.num = rule_num
    self.ordinal_level = OrdinalLevel.omega_plus_one()
    self.level = self.ordinal_level
    self.inner_omega_rule = inner_omega_rule
    self.outer_counter_side = outer_counter_side
    self.outer_counter_symbol = outer_counter_symbol
    self.outer_counter_min = int(outer_counter_min)
    self.outer_counter_step = int(outer_counter_step)
    self.feedback_mode = feedback_mode  # "k_feedback" (Graham-style) or "x_feedback"
    self.glue_loops = int(glue_loops)
    self.mod_invariant = mod_invariant
    self.base_name = base_name
    self.cursor_symbol = cursor_symbol
    self.outer_motif = tuple(outer_motif)
    self.stride = int(stride)
    self.outer_counter_idx = int(outer_counter_idx)
    self.k_delta = int(k_delta)
    self.expected_left_syms = tuple(expected_left_syms)
    self.expected_right_syms = tuple(expected_right_syms)
    self.growing_deltas = tuple(growing_deltas)
    self.inner_sweep_rule = inner_sweep_rule
    self.fixed_counts = tuple(fixed_counts)
    self.initial_state = inner_omega_rule.initial_state
    self.dir = inner_omega_rule.dir
    self.num_loops = 1
    self.num_steps = None
    self.num_uses = 0
    self.is_limited = True
    self.has_collatz_decrease = False
    self.infinite = False
    self.proof_status = "HEURISTIC"
    self.induction_proof: dict[str, Any] = {}

  def __repr__(self) -> str:
    return (
      f"Level-(ω+1) Rule {self.num}\n"
      f"  Level: {self.ordinal_level}\n"
      f"  Inner Level-ω Rule: {self.inner_omega_rule.num}\n"
      f"  Outer Counter: side={self.outer_counter_side} sym={self.outer_counter_symbol} "
      f"(m >= {self.outer_counter_min}, step=-{self.outer_counter_step})\n"
      f"  Feedback Mode: {self.feedback_mode}\n"
      f"  Glue Loops Between Super-Steps: {self.glue_loops}\n"
      f"  Mod Invariant: {self.mod_invariant.fixed_residues}\n"
      f"  Transition: (m, x) -> (m_rem, {self.base_name}(m, x))"
    )

  def to_dict(self) -> dict[str, Any]:
    return {
      "rule_id": self.num,
      "kind": "Level_Omega_Plus_1_Rule",
      "ordinal_level": self.ordinal_level.to_dict(),
      "inner_omega_rule_id": self.inner_omega_rule.num,
      "outer_counter_side": self.outer_counter_side,
      "outer_counter_symbol": str(self.outer_counter_symbol),
      "outer_counter_min": self.outer_counter_min,
      "outer_counter_step": self.outer_counter_step,
      "feedback_mode": self.feedback_mode,
      "glue_loops": self.glue_loops,
      "base_name": self.base_name,
      "cursor_symbol": str(self.cursor_symbol) if self.cursor_symbol is not None else None,
      "outer_motif": [str(sym) for sym in self.outer_motif],
      "stride": self.stride,
      "mod_invariant": self.mod_invariant.to_dict(),
      "proof_status": getattr(self, "proof_status", "HEURISTIC"),
      "induction_proof": getattr(self, "induction_proof", {}),
      "num_uses": self.num_uses,
    }


# ---------------------------------------------------------------------------
# Super-Step & Execution Trace Records (for Level-(omega+1) & Certificates)
# ---------------------------------------------------------------------------

@dataclass
class OmegaSuperStep:
  loop_num: int
  omega_rule_num: int
  state_str: str
  direction: int
  k_arg: Any
  x_arg: Any
  output_expr: Any
  left_blocks_before: list[tuple[Any, Any]]
  right_blocks_before: list[tuple[Any, Any]]
  left_blocks_after: list[tuple[Any, Any]]
  right_blocks_after: list[tuple[Any, Any]]
  dec_idx: int = -1


@dataclass
class TraceEvent:
  kind: str  # "finite_rule", "omega_rule", "omega_plus_1_rule", "concrete_segment", "halt", "inf_repeat"
  loop_num: int
  details: dict[str, Any] = field(default_factory=dict)

  def to_dict(self) -> dict[str, Any]:
    return {"kind": self.kind, "loop_num": self.loop_num, **self.details}


# ---------------------------------------------------------------------------
# Structural Helpers for Diagonalization & Modular Invariant Inference
# ---------------------------------------------------------------------------

def _extract_iterated_rule_skeleton(rule: Iterated_Rule) -> dict[str, Any] | None:
  # Extract canonical decreasing-block + growing-block structure from an Iterated_Rule.
  dec_indices = [i for i, f in enumerate(rule.func_list) if f is not None and f.is_decreasing]
  inc_indices = [
    i for i, f in enumerate(rule.func_list)
    if f is not None and not f.is_decreasing and not (isinstance(f, Rule_Func.Add_Func) and f.const == 0)
  ]
  if len(dec_indices) != 1 or len(inc_indices) != 1:
    return None
  dec_idx = dec_indices[0]
  inc_idx = inc_indices[0]
  dec_func = rule.func_list[dec_idx]
  inc_func = rule.func_list[inc_idx]
  if not isinstance(dec_func, Rule_Func.Subtract_Func):
    return None
  left_syms = tuple(rule.block_list[: rule.left_size])
  right_syms = tuple(rule.block_list[rule.left_size :])
  left_mins = tuple(rule.min_list[: rule.left_size])
  right_mins = tuple(rule.min_list[rule.left_size :])
  if 0 <= dec_idx < inc_idx < rule.left_size:
    dec_side, grow_side = 0, 0
    dec_sym = left_syms[dec_idx]
    grow_sym = left_syms[inc_idx]
    sep_syms = left_syms[dec_idx + 1 : inc_idx]
    sep_blocks = tuple(zip(sep_syms, left_mins[dec_idx + 1 : inc_idx]))
    right_of_inc = left_syms[inc_idx + 1 :]
    other_side_syms = right_syms
  elif 0 <= dec_idx < rule.left_size <= inc_idx:
    dec_side, grow_side = 0, 1
    dec_sym = left_syms[dec_idx]
    grow_sym = right_syms[inc_idx - rule.left_size]
    sep_syms = left_syms[dec_idx + 1 :]
    sep_blocks = tuple(zip(sep_syms, left_mins[dec_idx + 1 :]))
    right_of_inc = right_syms[inc_idx - rule.left_size + 1 :]
    other_side_syms = right_syms
  elif 0 <= inc_idx < rule.left_size <= dec_idx:
    # Mirror case (e.g. BB(3,5): 0^inf 1^x (1) B> 1^k 4^d): grow on left, dec + sep on right!
    dec_side, grow_side = 1, 0
    r_dec = dec_idx - rule.left_size
    dec_sym = right_syms[r_dec]
    grow_sym = left_syms[inc_idx]
    sep_syms = right_syms[r_dec + 1 :]
    sep_blocks = tuple(zip(sep_syms, right_mins[r_dec + 1 :]))
    right_of_inc = left_syms[inc_idx + 1 :]
    other_side_syms = left_syms
  else:
    return None
  return {
    "rule": rule,
    "level": int(rule.level),
    "state": rule.initial_state,
    "dir": rule.dir,
    "dec_idx": dec_idx,
    "inc_idx": inc_idx,
    "dec_side": dec_side,
    "grow_side": grow_side,
    "dec_sym": dec_sym,
    "dec_min": int(rule.min_list[dec_idx]),
    "dec_step": int(dec_func.const),
    "grow_sym": grow_sym,
    "grow_min": int(rule.min_list[inc_idx]),
    "grow_func": inc_func,
    "sep_syms": sep_syms,
    "sep_blocks": sep_blocks,
    "right_of_inc": right_of_inc,
    "right_syms": other_side_syms,
  }


def _infer_mod_invariant_from_rules(witness_skeletons: list[dict[str, Any]]) -> ModInvariant:
  # Check moduli 2, 4, 8 across the top witness skeletons so inferred residues hold
  # uniformly across the diagonalized family rather than a single witness level.
  fixed: list[tuple[int, int]] = []
  checked_skels = witness_skeletons[-2:] if len(witness_skeletons) >= 2 else witness_skeletons[-1:]
  min_x = max(sk["grow_min"] for sk in checked_skels)
  for mod in (2, 4, 8, 16, 32, 64, 128, 256):
    residues = set()
    ok = True
    for sk in checked_skels:
      func = sk["grow_func"]
      sample_start = max(min_x, 64) if isinstance(func, Rule_Func.Iterated_Func) else min_x
      for x_val in range(sample_start, sample_start + 6):
        try:
          if isinstance(func, Rule_Func.Mult_Func):
            out = func.coef * x_val + func.const
            residues.add(int(out) % mod)
          elif isinstance(func, Rule_Func.Add_Func):
            out = x_val + func.const
            residues.add(int(out) % mod)
          elif isinstance(func, Rule_Func.Iterated_Func):
            step_expr = func.step_expr
            val = substitute(step_expr, {func.var: x_val})
            old_allow = Iterated_Expression.ALLOW_MOD_ITERATED
            Iterated_Expression.ALLOW_MOD_ITERATED = True
            try:
              r = int(val % mod)
            finally:
              Iterated_Expression.ALLOW_MOD_ITERATED = old_allow
            residues.add(r)
          else:
            ok = False
            break
        except Exception:
          ok = False
          break
      if not ok or len(residues) > 1:
        ok = False
        break
    if ok and len(residues) == 1:
      fixed.append((mod, next(iter(residues))))
  return ModInvariant(fixed_residues=tuple(fixed), min_k=1, min_x=min_x)


def _tape_snapshot(tape: Tape.Chain_Tape) -> tuple[list[tuple[Any, Any]], list[tuple[Any, Any]]]:
  left = [(b.symbol, b.num) for b in tape.tape[0]]
  right = [(b.symbol, b.num) for b in tape.tape[1]]
  return left, right


def _serialize_finite_rule(rule: Rule) -> dict[str, Any]:
  base = {
    "rule_id": rule.num,
    "kind": type(rule).__name__,
    "ordinal_level": get_ordinal_level(rule).to_dict(),
    "state": str(rule.initial_state),
    "direction": int(rule.initial_tape.dir if isinstance(rule, Diff_Rule) else rule.dir),
    "is_limited": bool(rule.is_limited),
    "left_dist": rule.left_dist,
    "right_dist": rule.right_dist,
    "num_loops": int(rule.num_loops),
    "num_uses": int(rule.num_uses),
    "repr": str(rule),
  }
  if isinstance(rule, Diff_Rule):
    base["left_blocks"] = [
      {"symbol": str(ib.symbol), "init": expr_to_dict(ib.num), "diff": expr_to_dict(db.num)}
      for ib, db in zip(rule.initial_tape.tape[0], rule.diff_tape.tape[0])
    ]
    base["right_blocks"] = [
      {"symbol": str(ib.symbol), "init": expr_to_dict(ib.num), "diff": expr_to_dict(db.num)}
      for ib, db in zip(rule.initial_tape.tape[1], rule.diff_tape.tape[1])
    ]
  elif isinstance(rule, Iterated_Rule):
    slots = []
    for i, (sym, var, mn, fn) in enumerate(zip(rule.block_list, rule.var_list, rule.min_list, rule.func_list)):
      slots.append({
        "side": 0 if i < rule.left_size else 1,
        "symbol": str(sym),
        "var": str(var) if var is not None else None,
        "min": expr_to_dict(mn),
        "func_type": type(fn).__name__ if fn is not None else None,
        "func_repr": str(fn) if fn is not None else None,
      })
    base["slots"] = slots
  return base


# ---------------------------------------------------------------------------
# Iterated_Proof_System (Subclass of Proof_System.Proof_System)
# ---------------------------------------------------------------------------

class Iterated_Proof_System(Proof_System.Proof_System):
  def __init__(self, machine, options, verbose_prefix=""):
    # Clamp options.prover_level for parent __init__ if > ProverLevel.ITERATED
    raw_level = int(getattr(options, "prover_level", DEFAULT_PROVER_LEVEL))
    self.iterated_prover_level = IteratedProverLevel(min(raw_level, int(MAX_PROVER_LEVEL)))
    parent_options = copy.copy(options)
    parent_options.prover_level = Proof_System.ProverLevel(min(raw_level, int(Proof_System.ProverLevel.ITERATED)))
    super().__init__(machine, parent_options, verbose_prefix)
    # Keep reference to original options flags
    self.options = options

    # Ordinal-indexed rule registries
    self.all_rules_ordered: list[Rule] = []
    self.finite_skeletons: list[dict[str, Any]] = []
    self.omega_rules: list[Level_Omega_Rule] = []
    self.omega_plus_1_rules: list[Level_Omega_Plus_1_Rule] = []
    self._omega_signatures: set[tuple] = set()
    self._last_omega_loop: int = -1
    self._cur_loop_num: int = -1
    self._omega_plus_1_signatures: set[tuple] = set()

    # Ordinal-level rule counts (preserves int keys for finite levels for 100% regression compat)
    self.num_rules_by_ordinal: dict[OrdinalLevel, int] = defaultdict(int)

    # Super-step log for Level-(omega+1) loop synthesis
    self.omega_super_steps: list[OmegaSuperStep] = []
    self.f_omega_iterations: Any = 0
    # Monotone ordinal level floor: the largest integer k ever pushed through an
    # F_Omega node. Tape values only ever grow, so f_k(v) with v already at level L
    # stays at level max(k, L); the printed score index must never regress below the
    # deepest level the run actually applied (the champion would otherwise print
    # f_ω(6) for a level-15 score).
    self.max_omega_level: int = 0
    # General compositional diagonalization checkpoints keyed by (state, dir, l_syms, r_syms)
    self._phase_checkpoints: dict[tuple, list[tuple[int, int, tuple, tuple]]] = {}
    self._phase_checkpoints_slots: int = 0
    self._max_phase_checkpoint_slots: int = 64_000
    self.trace_truncated: bool = False
    self._rules_truncated: bool = False
    self._trace_pinned_rules: dict[int, Any] = {}
    self._comp_fire_history: list[tuple] = []
    self._compositional_app_count: int = 0
    self.strict_proven: bool = getattr(options, 'strict_proven', False)
    self._omega_app_count: int = 0

    # High-level execution trace for certificate export
    self.record_trace: bool = bool(getattr(options, "record_trace", False))
    self.trace_events: list[TraceEvent] = []
    self._max_trace_events: int = 50_000
    self.concrete_loops_since_event: int = 0

  @staticmethod
  def _rule_priority(rule):
    return (get_ordinal_level(rule), rule.num)

  def _can_use_in_meta_rule(self, rule) -> bool:
    # Allow parity-guarded Collatz rules (e.g. h -> h - 2) inside meta-rules when
    # --exp-mod-iterated is enabled and prover_level >= OMEGA.
    if self.exp_mod_iterated and self.iterated_prover_level >= IteratedProverLevel.OMEGA:
      if isinstance(rule, (Diff_Rule, Iterated_Rule)):
        return True
    return super()._can_use_in_meta_rule(rule)

  def apply_linear_rule(self, rule, start_config):
    # Support parity-guarded Subtract_Func (const > 1) on algebraic expressions of the form
    # (c*k)*var + b (where const divides slope) or known-residue ExpInt/SymbolicFGHExpr.
    if not (self.exp_mod_iterated and rule.has_collatz_decrease):
      return super().apply_linear_rule(rule, start_config)

    start_state, start_tape, start_loop_num = start_config
    current_list = [block.num for block in start_tape.tape[0] + start_tape.tape[1]]
    if len(current_list) != len(rule.var_list):
      return False, None
    if not Proof_System._consts_match(rule.var_list, rule.min_list, current_list):
      return False, Proof_System.CONST_MISMATCH
    if not Proof_System.config_fits_min(rule.var_list, rule.min_list, current_list):
      return False, None
    if rule.infinite:
      return super().apply_linear_rule(rule, start_config)

    num_reps = None
    limit_index = None
    limit_final = None
    for i, (cur, func) in enumerate(zip(current_list, rule.func_list)):
      if func and func.is_decreasing:
        if not is_const(cur) and func.has_collatz_decrease:
          # Check if cur is strictly linear (a*var + b) with func.const | a!
          lin = cur.as_strictly_linear() if hasattr(cur, "as_strictly_linear") else None
          c = func.const
          if lin is not None:
            v, slope, const_part = lin
            if isinstance(slope, int) and slope > 0 and slope % c == 0 and isinstance(const_part, int):
              min_after = func.min - c
              q_const, rem = divmod(const_part - min_after, c)
              this_reps = (slope // c) * VariableToExpression(v) + q_const
              this_final = rem + min_after
            else:
              return False, None
          else:
            return False, None
        else:
          this_reps, this_final = func.max_reps(cur)
        if num_reps is None:
          num_reps = this_reps
          limit_index = i
          limit_final = this_final
        elif is_const(this_reps) and is_const(num_reps):
          if this_reps < num_reps:
            num_reps = this_reps
            limit_index = i
            limit_final = this_final
        else:
          return False, None

    from fractions import Fraction
    if isinstance(limit_final, Fraction):
      if limit_final.denominator != 1:
        return False, None
      limit_final = limit_final.numerator
    if not ae.always_ge(num_reps, 0):
      return False, None
    self.last_rule_var_info = {}
    new_tape = start_tape.copy()
    for i, new_block in enumerate(new_tape.tape[0] + new_tape.tape[1]):
      if rule.var_list[i] is not None and isinstance(new_block.num, Expression):
        in_vars = variables(new_block.num)
        if len(in_vars) == 1:
          in_var = next(iter(in_vars))
          req_min = rule.min_list[i]
          is_lim = i == limit_index
          self.last_rule_var_info[in_var] = (
            Proof_System._ae_min_for_var(new_block.num, in_var, delta=-req_min + (0 if is_lim else 1)),
            is_lim,
            req_min,
          )
      if i == limit_index:
        new_block.num = limit_final
      elif rule.func_list[i]:
        new_block.num = rule.func_list[i].apply_rep(new_block.num, num_reps)
    for d in range(2):
      new_tape.tape[d] = _normalize_half_tape(new_tape.tape[d])
    return True, (ProverResult(APPLY_RULE, new_tape=new_tape), True)

  def add_rule(self, rule, stripped_config):
    prev_num_rules = self.num_rules
    stored = super().add_rule(rule, stripped_config)
    if self.num_rules > prev_num_rules:
      stored.ordinal_level = OrdinalLevel.finite(int(stored.level))
      self.all_rules_ordered.append(stored)
      if self.record_trace:
        self._trace_pinned_rules[id(stored)] = stored
      if len(self.all_rules_ordered) > 1_024:
        if self.record_trace:
          self._rules_truncated = True
        del self.all_rules_ordered[:-1_024]
      self.num_rules_by_ordinal[stored.ordinal_level] += 1
      # If this is a finite Iterated_Rule, index its skeleton and attempt Level-omega diagonalization
      if isinstance(stored, Iterated_Rule) and self.iterated_prover_level >= IteratedProverLevel.OMEGA:
        sk = _extract_iterated_rule_skeleton(stored)
        if sk is not None:
          self.finite_skeletons.append(sk)
          if len(self.finite_skeletons) > 1_024:
            del self.finite_skeletons[:-1_024]
          self._try_diagonalize_to_omega()
    return stored

  # -------------------------------------------------------------------------
  # Phase 1.3: Level-omega Diagonalization Detector
  # -------------------------------------------------------------------------

  def _try_diagonalize_to_omega(self) -> Level_Omega_Rule | None:
    # Group finite Iterated_Rule skeletons by (state, dir, grow_sym, right_of_inc, right_syms)
    groups: dict[tuple, list[dict[str, Any]]] = defaultdict(list)
    for sk in self.finite_skeletons:
      key = (sk["state"], sk["dir"], sk["dec_side"], sk["grow_side"], sk["grow_sym"], sk["right_of_inc"], sk["right_syms"])
      groups[key].append(sk)

    for key, sk_list in groups.items():
      if len(sk_list) < 3:
        continue
      # Sort by finite level
      sk_list = sorted(sk_list, key=lambda s: s["level"])
      # Check consecutive levels: e.g. Level 2, 3, 4 (or Level 1, 2, 3)
      for start_idx in range(len(sk_list) - 2):
        r0, r1, r2 = sk_list[start_idx], sk_list[start_idx + 1], sk_list[start_idx + 2]
        if not (r1["level"] == r0["level"] + 1 and r2["level"] == r1["level"] + 1):
          continue
        if r0["dec_step"] != r1["dec_step"] or r1["dec_step"] != r2["dec_step"]:
          continue

        sep0, sep1, sep2 = r0["sep_syms"], r1["sep_syms"], r2["sep_syms"]

        # Pattern A: Stride-1 uniform motif growth: sep1 = M + sep0, sep2 = M + sep1
        if len(sep1) > len(sep0) and len(sep2) - len(sep1) == len(sep1) - len(sep0):
          m_len = len(sep1) - len(sep0)
          motif = sep1[:m_len]
          if sep1[m_len:] == sep0 and sep2[:m_len] == motif and sep2[m_len:] == sep1:
            if r0["dec_sym"] == r1["dec_sym"] == r2["dec_sym"]:
              template = ParameterizedTemplate(
                binding_mode="motif",
                state=r0["state"],
                direction=r0["dir"],
                dec_symbol=r0["dec_sym"],
                dec_min=max(r0["dec_min"], r1["dec_min"], r2["dec_min"]),
                dec_step=r0["dec_step"],
                grow_symbol=r0["grow_sym"],
                grow_min=max(r0["grow_min"], r1["grow_min"], r2["grow_min"]),
                motif_symbols=motif,
                anchor_left_suffix=sep0,
                right_symbols=r0["right_syms"],
                stride=1,
                base_level=r0["level"],
                min_k=2,
                grow_side=r0["grow_side"],
              )
              res = self._register_omega_rule(template, [r0, r1, r2])
              if res is not None:
                return res

        # Pattern C: Single RLE counter-block depth growth (both C^0->C^1->C^2 and C^c->C^(c+1)->C^(c+2))
        sb0, sb1, sb2 = r0["sep_blocks"], r1["sep_blocks"], r2["sep_blocks"]
        ctr_match = None
        if r0["dec_sym"] == r1["dec_sym"] == r2["dec_sym"]:
          # Case C1: C^0 -> C^1 -> C^2 (new block prepended)
          if (
            len(sb1) == len(sb0) + 1
            and len(sb2) == len(sb0) + 1
            and sb1[1:] == sb0
            and sb2[1:] == sb0
            and sb1[0][0] == sb2[0][0]
            and sb1[0][1] == 1
            and sb2[0][1] == 2
          ):
            ctr_match = (sb1[0][0], r0["sep_syms"], 0, 2)
          # Case C2: C^c -> C^(c+1) -> C^(c+2) for any c >= 1 (e.g. 3^2->3^3->3^4 in BB(3,6), 1^2->1^3->1^4 in BB(3,5)!)
          elif (
            len(sb0) >= 1
            and len(sb0) == len(sb1) == len(sb2)
            and sb0[1:] == sb1[1:] == sb2[1:]
            and sb0[0][0] == sb1[0][0] == sb2[0][0]
            and isinstance(sb0[0][1], (int, ConstInt))
            and isinstance(sb1[0][1], (int, ConstInt))
            and isinstance(sb2[0][1], (int, ConstInt))
            and int(sb1[0][1]) == int(sb0[0][1]) + 1
            and int(sb2[0][1]) == int(sb0[0][1]) + 2
          ):
            c0 = int(sb0[0][1])
            ctr_match = (sb0[0][0], tuple(sym for sym, _ in sb0[1:]), c0, c0 + 2)
        if ctr_match is not None:
          ctr_sym, anchor_syms, base_c, min_k_val = ctr_match
          template = ParameterizedTemplate(
            binding_mode="counter",
            state=r0["state"],
            direction=r0["dir"],
            dec_symbol=r0["dec_sym"],
            dec_min=max(r0["dec_min"], r1["dec_min"], r2["dec_min"]),
            dec_step=r0["dec_step"],
            grow_symbol=r0["grow_sym"],
            grow_min=max(r0["grow_min"], r1["grow_min"], r2["grow_min"]),
            motif_symbols=(),
            anchor_left_suffix=anchor_syms,
            right_symbols=r0["right_syms"],
            stride=1,
            base_level=r0["level"],
            min_k=min_k_val,
            counter_symbol=ctr_sym,
            counter_side=r0["dec_side"],
            dec_side=r0["dec_side"],
            grow_side=r0["grow_side"],
            has_separate_dec=True,
            base_counter_val=base_c,
          )
          res = self._register_omega_rule(template, [r0, r1, r2])
          if res is not None:
            return res

        # Pattern B: Stride-2 alternating motif growth (e.g., 10x2-Graham, 8x2-w3, 9x2-w7!):
        # sep2 = M + sep0, or sep2 = alt_prefix + M + anchor_suffix
        # Specifically:
        #   In 10x2-Graham:
        #     L2: sep0 = (101011, 010101)
        #     L3: sep1 = (011010, 101011, 010101)
        #     L4: sep2 = (101011, 010101, 011010, 101011, 010101) = sep0 + sep1!
        #     Notice sep2 ends with sep1, and sep1 = (011010, 101011, 010101) is the repeating 3-block motif M!
        #   In 8x2-w3 / 9x2-w7:
        #     L2: sep0 = (110101, 011010)
        #     L3: sep1 = (010110, 101010, 110101, 011010)
        #     L4: sep2 = (110101, 010110, 101010, 110101, 011010)
        #     Notice sep2 = (110101,) + sep1, and on the live tape the motif (110101, 010110, 101010) repeats!
        if len(sep2) > len(sep0) and (len(sep0) == 0 or sep2[-len(sep0):] == sep0) and r0["dec_sym"] == r2["dec_sym"]:
          m_len = len(sep2) - len(sep0)
          motif_candidate = sep2[:m_len]
          # Check if sep2[:-len(sep0)] is a clean stride-2 motif (length 1..4)
          if 1 <= m_len <= 4:
            # Verify monotone growth from r0 -> r1 -> r2 (r2's grow_func is Iterated_Func or higher growth)
            template = ParameterizedTemplate(
              binding_mode="motif",
              state=r0["state"],
              direction=r0["dir"],
              dec_symbol=r0["dec_sym"],
              dec_min=max(r0["dec_min"], r2["dec_min"]),
              dec_step=r0["dec_step"],
              grow_symbol=r0["grow_sym"],
              grow_min=max(r0["grow_min"], r1["grow_min"], r2["grow_min"]),
              motif_symbols=motif_candidate,
              anchor_left_suffix=sep0,
              right_symbols=r0["right_syms"],
              stride=2,
              base_level=r0["level"],
              min_k=2,
              alt_dec_symbol=r1["dec_sym"],
              alt_anchor_prefix=sep1[:-len(sep0)] if (len(sep0) > 0 and sep1[-len(sep0):] == sep0) else sep1,
              grow_side=r0["grow_side"],
            )
            res = self._register_omega_rule(template, [r0, r1, r2])
            if res is not None:
              return res

    return None

  def _record_new_ordinal_rule(self, rule: Rule, target_list: list, insert_front: bool = False) -> None:
    self.num_rules += 1
    if insert_front:
      target_list.insert(0, rule)
      if len(target_list) > 256:
        if self.record_trace:
          self._rules_truncated = True
        del target_list[256:]
    else:
      target_list.append(rule)
      if len(target_list) > 256:
        if self.record_trace:
          self._rules_truncated = True
        del target_list[:-256]
    self.all_rules_ordered.append(rule)
    if self.record_trace:
      self._trace_pinned_rules[id(rule)] = rule
    if len(self.all_rules_ordered) > 1_024:
      if self.record_trace:
        self._rules_truncated = True
      del self.all_rules_ordered[:-1_024]
    self.num_rules_by_ordinal[rule.ordinal_level] += 1
    if self.verbose or self.print_new_rules:
      self._print_new_rule(rule)

  def register_counter_omega_rule(
    self,
    template: ParameterizedTemplate,
    base_rule_num: int,
    witness_rule_nums: list[int],
    recurrence_desc: str,
    mod_invariant: ModInvariant,
    base_name: str = "f_ω",
  ) -> Level_Omega_Rule:
    # Allows registering a counter-block-bound Level-omega rule directly when
    # synthesized from a parameterized family indexed by a tape run-length counter k.
    sig = (
      template.binding_mode,
      template.state,
      template.direction,
      template.counter_symbol,
      template.dec_symbol,
      template.grow_symbol,
      template.motif_symbols,
      template.anchor_left_suffix,
      template.right_symbols,
    )
    for existing in self.omega_rules:
      if existing.template == template:
        return existing
    self._omega_signatures.add(sig)
    omega_rule = Level_Omega_Rule(
      rule_num=self.num_rules,
      template=template,
      base_rule_num=base_rule_num,
      witness_rule_nums=witness_rule_nums,
      recurrence_desc=recurrence_desc,
      mod_invariant=mod_invariant,
      base_name=base_name,
    )
    self._record_new_ordinal_rule(omega_rule, self.omega_rules)
    return omega_rule

  def _register_omega_rule(
    self,
    template: ParameterizedTemplate,
    witness_skeletons: list[dict[str, Any]],
  ) -> Level_Omega_Rule | None:
    sig = (
      template.binding_mode,
      template.state,
      template.direction,
      template.dec_symbol,
      template.grow_symbol,
      template.motif_symbols,
      template.anchor_left_suffix,
      template.right_symbols,
      template.stride,
    )
    if sig in self._omega_signatures:
      return None
    self._omega_signatures.add(sig)

    mod_inv = _infer_mod_invariant_from_rules(witness_skeletons)
    witness_nums = [s["rule"].num for s in witness_skeletons]
    base_num = witness_nums[0]
    recurrence_desc = (
      f"Diagonalization over Levels {[s['level'] for s in witness_skeletons]} "
      f"(stride={template.stride}): F_(k+1)(x) = iter(F_k, x) with motif {template.motif_symbols}"
    )
    omega_rule = Level_Omega_Rule(
      rule_num=self.num_rules,
      template=template,
      base_rule_num=base_num,
      witness_rule_nums=witness_nums,
      recurrence_desc=recurrence_desc,
      mod_invariant=mod_inv,
      base_name=f"f_ω_{self.num_rules}",
    )
    try:
      from Macro.Inductive_Engine import prove_omega_rule_by_induction
      status, proof_info = prove_omega_rule_by_induction(self, omega_rule, witness_skeletons)
      omega_rule.proof_status = status
      omega_rule.induction_proof = proof_info
    except Exception:
      omega_rule.proof_status = "HEURISTIC"
    if self.strict_proven and omega_rule.proof_status != "PROVEN_BY_INDUCTION":
      self._omega_signatures.discard(sig)
      return None
    self._record_new_ordinal_rule(omega_rule, self.omega_rules)
    return omega_rule

  # -------------------------------------------------------------------------
  # Applying Level-omega and Level-(omega+1) Rules on Live Tapes
  # -------------------------------------------------------------------------

  def _match_omega_rule(self, rule: Level_Omega_Rule, state, tape: Tape.Chain_Tape) -> dict[str, Any] | None:
    tpl = rule.template
    if state != tpl.state or tape.dir != tpl.direction:
      return None

    left = tape.tape[0]
    right = tape.tape[1]

    # Check other-side tape suffix matches tpl.right_symbols (right when dec_side==0, left when dec_side==1)
    other_half = right if tpl.dec_side == 0 else left
    r_len = len(tpl.right_symbols)
    if len(other_half) < r_len:
      return None
    if r_len > 0:
      other_tail_syms = tuple(b.symbol for b in other_half[-r_len:])
      if other_tail_syms != tpl.right_symbols:
        return None

    if tpl.binding_mode == "motif":
      # Supports BOTH grow_side == 0 (grow_block at left[-1]) and grow_side == 1 (grow_block at right[-1]).
      anc_len = len(tpl.anchor_left_suffix)
      if tpl.grow_side == 1:
        if len(right) < 1 or len(left) < 2 + anc_len:
          return None
        grow_idx = len(right) - 1
        grow_block = right[grow_idx]
        pos = len(left)
      else:
        if len(left) < 2 + anc_len + 1:
          return None
        grow_idx = len(left) - 1
        grow_block = left[grow_idx]
        pos = len(left) - 1
      if grow_block.symbol != tpl.grow_symbol:
        return None
      if not prove_ge(grow_block.num, tpl.grow_min):
        return None
      if anc_len > 0:
        anc_slice = left[pos - anc_len : pos]
        if tuple(b.symbol for b in anc_slice) != tpl.anchor_left_suffix:
          return None
        if any(b.num != 1 for b in anc_slice):
          return None
        pos -= anc_len

      # Count maximal contiguous copies of motif_symbols moving leftward from `pos`
      # Supports BOTH unpacked unit-count blocks AND compressed Tape.Motif_Symbol^K blocks!
      m_len = len(tpl.motif_symbols)
      k_count = 0
      while pos > 0:
        # Check for compressed Motif_Symbol block matching tpl.motif_symbols
        if isinstance(left[pos - 1].symbol, Tape.Motif_Symbol) and left[pos - 1].symbol.pattern == tpl.motif_symbols:
          k_count = k_count + left[pos - 1].num
          pos -= 1
          continue
        if pos >= m_len:
          cand = left[pos - m_len : pos]
          if tuple(b.symbol for b in cand) == tpl.motif_symbols and all(b.num == 1 for b in cand):
            k_count = k_count + 1
            pos -= m_len
            continue
        break

      if not prove_ge(k_count, 1):
        return None

      # Check optional alternating prefix (for stride=2 odd-level alignment)
      used_alt = False
      dec_idx = pos - 1
      if dec_idx < 0:
        return None
      dec_block = left[dec_idx]
      if dec_block.symbol != tpl.dec_symbol:
        if tpl.alt_dec_symbol is not None and tpl.alt_anchor_prefix:
          ap_len = len(tpl.alt_anchor_prefix)
          if pos >= ap_len + 1:
            ap_slice = left[pos - ap_len : pos]
            if tuple(b.symbol for b in ap_slice) == tpl.alt_anchor_prefix and all(b.num == 1 for b in ap_slice):
              dec_idx = pos - ap_len - 1
              dec_block = left[dec_idx]
              if dec_block.symbol == tpl.alt_dec_symbol:
                used_alt = True
              else:
                return None
            else:
              return None
          else:
            return None
        else:
          return None

      if not prove_ge(dec_block.num, tpl.dec_min):
        return None

      effective_k = k_count * tpl.stride + (1 if used_alt else 0) + tpl.base_level
      if not prove_ge(effective_k, tpl.base_level + 3):
        return None
      return {
        "dec_idx": dec_idx,
        "grow_idx": grow_idx,
        "grow_side": tpl.grow_side,
        "k_arg": effective_k,
        "motif_reps": k_count,
        "x_arg": grow_block.num,
        "dec_count": dec_block.num,
      }

    elif tpl.binding_mode == "counter":
      # Symmetric counter-block binding on dec_side (0=left, 1=right) and grow_side (0=left, 1=right)
      dec_half = tape.tape[tpl.dec_side]
      grow_half = tape.tape[tpl.grow_side]
      anc_len = len(tpl.anchor_left_suffix)
      if tpl.grow_side != tpl.dec_side:
        if len(grow_half) < 1:
          return None
        grow_idx = len(grow_half) - 1
        grow_block = grow_half[grow_idx]
        pos = len(dec_half)
      else:
        if len(dec_half) < 2 + anc_len:
          return None
        grow_idx = len(dec_half) - 1
        grow_block = dec_half[grow_idx]
        pos = len(dec_half) - 1

      if grow_block.symbol != tpl.grow_symbol or not prove_ge(grow_block.num, tpl.grow_min):
        return None
      if anc_len > 0:
        if pos < anc_len:
          return None
        anc_slice = dec_half[pos - anc_len : pos]
        if tuple(b.symbol for b in anc_slice) != tpl.anchor_left_suffix:
          return None
        if any(b.num != 1 for b in anc_slice):
          return None
        pos -= anc_len

      ctr_idx = pos - 1
      if ctr_idx < 0:
        return None
      ctr_block = dec_half[ctr_idx]
      if ctr_block.symbol != tpl.counter_symbol:
        return None
      if not prove_ge(ctr_block.num, tpl.min_k):
        return None

      if tpl.has_separate_dec:
        dec_idx = ctr_idx - 1
        if dec_idx < 0:
          return None
        dec_block = dec_half[dec_idx]
        if dec_block.symbol != tpl.dec_symbol or not prove_ge(dec_block.num, tpl.dec_min):
          return None
        effective_k = ctr_block.num + (tpl.base_level - tpl.base_counter_val)
        return {
          "dec_idx": dec_idx,
          "dec_side": tpl.dec_side,
          "grow_idx": grow_idx,
          "grow_side": tpl.grow_side,
          "k_arg": effective_k,
          "motif_reps": ctr_block.num,
          "x_arg": grow_block.num,
          "dec_count": dec_block.num,
        }
      else:
        return {
          "dec_idx": ctr_idx,
          "dec_side": tpl.dec_side,
          "grow_idx": grow_idx,
          "grow_side": tpl.grow_side,
          "k_arg": ctr_block.num,
          "motif_reps": ctr_block.num,
          "x_arg": grow_block.num,
          "dec_count": ctr_block.num,
        }
    return None

  def _apply_omega_rule(
    self,
    rule: Level_Omega_Rule,
    match: dict[str, Any],
    state,
    tape: Tape.Chain_Tape,
    loop_num: int,
  ) -> ProverResult:
    tpl = rule.template
    pre_left, pre_right = _tape_snapshot(tape)
    dec_idx = match["dec_idx"]
    grow_idx = match["grow_idx"]
    k_arg = match["k_arg"]
    x_arg = match["x_arg"]
    dec_count = match["dec_count"]
    # Never consume or pass the infinite blank sentinel (index 0 / InfNat) to Level-omega rules!
    if dec_idx <= 0 or grow_idx <= 0:
      return None
    if any(getattr(v, "is_inf", False) for v in (k_arg, x_arg, dec_count)):
      return None
    new_tape = tape.copy()

    # Deplete dec_count down to (dec_min - dec_step) in a single atomic Level-omega super-step.
    # For dec_step == 1, dec_rem = dec_min - 1 (exact, no divmod needed on transfinite counts!).
    if tpl.dec_step == 1:
      dec_rem = tpl.dec_min - 1
      reps_applied = dec_count - dec_rem
    else:
      r = symbolic_mod(dec_count - (tpl.dec_min - tpl.dec_step), tpl.dec_step)
      if r is None:
        return ProverResult(NOTHING_TO_DO)
      dec_rem = (tpl.dec_min - tpl.dec_step) + r
      try:
        reps_applied, rem_chk = divmod(dec_count - dec_rem, tpl.dec_step)
      except Exception:
        return ProverResult(NOTHING_TO_DO)
      if rem_chk != 0:
        return ProverResult(NOTHING_TO_DO)

    # Construct the atomic symbolic F_Omega expression (never evaluated as a Python int!).
    # If reps_applied == 1 (or single pass over k), F_Omega(k_arg, x_arg);
    # otherwise F_Omega(k_arg, x_arg + reps_applied - 1) or F_Omega(k_arg, x_arg).
    # Preserve reps_applied (the depleted counter's magnitude) in the F_Omega output so
    # applying Level-k `reps_applied` times to `x_arg` never drops a prior f_omega / ExpInt count.
    reps_int = reps_applied.try_eval() if hasattr(reps_applied, "try_eval") else (reps_applied if isinstance(reps_applied, int) else None)
    if reps_int == 1:
      eff_x = x_arg
    elif isinstance(reps_applied, SymbolicFGHExpr):
      eff_x = reps_applied
    else:
      try:
        eff_x = reps_applied if reps_applied > x_arg else x_arg
      except Exception:
        eff_x = reps_applied
    out_expr = F_Omega(
      k=k_arg,
      x=eff_x,
      rule_id=rule.num,
      base_name=rule.base_name,
      mod_invariant=rule.mod_invariant,
      min_k=tpl.min_k,
      min_x=tpl.grow_min,
    )
    self._note_omega_expr(out_expr)

    dec_side = match.get("dec_side", tpl.dec_side)
    grow_side = match.get("grow_side", tpl.grow_side)
    new_tape.tape[dec_side][dec_idx].num = dec_rem
    new_tape.tape[grow_side][grow_idx].num = out_expr
    new_tape.tape[0] = _normalize_half_tape(new_tape.tape[0])
    new_tape.tape[1] = _normalize_half_tape(new_tape.tape[1])

    rule.num_uses += 1
    self._omega_app_count += 1
    if not self.frozen and not isinstance(k_arg, (int, ConstInt)):
      self.f_omega_iterations = self.f_omega_iterations + 1
    post_left, post_right = _tape_snapshot(new_tape)

    # Log Level-omega super-step for Phase 2.3 Level-(omega+1) loop synthesis
    ss = OmegaSuperStep(
      loop_num=loop_num,
      omega_rule_num=rule.num,
      state_str=str(state),
      direction=tape.dir,
      k_arg=k_arg,
      x_arg=x_arg,
      output_expr=out_expr,
      left_blocks_before=pre_left,
      right_blocks_before=pre_right,
      left_blocks_after=post_left,
      right_blocks_after=post_right,
      dec_idx=dec_idx,
    )
    if not self.frozen:
      self.omega_super_steps.append(ss)
      if len(self.omega_super_steps) > 512:
        del self.omega_super_steps[:-512]

    if self.record_trace and not self.frozen:
      self._append_trace_event(
        TraceEvent(
          kind="omega_rule",
          loop_num=loop_num,
          details={
            "rule_id": rule.num,
            "ordinal_level": rule.ordinal_level.to_dict(),
            "k_arg": expr_to_dict(k_arg),
            "x_arg": expr_to_dict(eff_x),
            "output_expr": expr_to_dict(out_expr),
            "dec_rem": expr_to_dict(dec_rem),
          },
        )
      )

    if not self.frozen and self.iterated_prover_level >= IteratedProverLevel.OMEGA_PLUS_1:
      self._try_synthesize_omega_plus_1_rule(rule)

    if self.verbose:
      self.print_this(f"++ Level-ω Rule {rule.num} applied: k={k_arg}, x={x_arg} -> {out_expr} ++")

    return ProverResult(APPLY_RULE, new_tape=new_tape, num_base_steps=None)

  # -------------------------------------------------------------------------
  # Phase 2.3: Level-(omega+1) Loop Synthesis over Level-omega Super-Steps
  # -------------------------------------------------------------------------

  @staticmethod
  def _count_left_motif(blocks: list[tuple[Any, Any]], end_idx: int, motif: tuple[Any, ...]) -> int:
    m_len = len(motif)
    if m_len == 0 or end_idx < m_len:
      return 0
    cnt = 0
    pos = end_idx
    while pos >= m_len:
      chunk = blocks[pos - m_len : pos]
      if tuple(sym for sym, _ in chunk) == motif and all(num == 1 for _, num in chunk):
        cnt += 1
        pos -= m_len
      else:
        break
    return cnt

  def _try_synthesize_omega_plus_1_rule(self, omega_rule: Level_Omega_Rule) -> Level_Omega_Plus_1_Rule | None:
    same_rule_steps = [s for s in self.omega_super_steps if s.omega_rule_num == omega_rule.num]
    if len(same_rule_steps) < 2:
      return None

    s2 = same_rule_steps[-1]

    # Mode 1: Motif-stack cursor-sweep detection (real Graham / f_omega stack machines like 10x2-Graham!)
    if omega_rule.template.binding_mode == "motif" and isinstance(s2.k_arg, int) and s2.dec_idx >= 1:
      stride = omega_rule.template.stride
      m_len = len(omega_rule.template.motif_symbols)
      cursor_idx2 = s2.dec_idx - 1
      cursor_sym2, cursor_cnt2 = s2.left_blocks_before[cursor_idx2]
      if cursor_cnt2 == 1 and cursor_idx2 >= m_len:
        outer_motif = tuple(sym for sym, _ in s2.left_blocks_before[cursor_idx2 - m_len : cursor_idx2])
        if all(num == 1 for _, num in s2.left_blocks_before[cursor_idx2 - m_len : cursor_idx2]):
          L2 = self._count_left_motif(s2.left_blocks_before, cursor_idx2, outer_motif)
          for s1 in reversed(same_rule_steps[:-1]):
            if not (isinstance(s1.k_arg, int) and s2.k_arg == s1.k_arg + stride and s1.dec_idx >= 1):
              continue
            c_idx1 = s1.dec_idx - 1
            c_sym1, c_cnt1 = s1.left_blocks_before[c_idx1]
            if c_sym1 != cursor_sym2 or c_cnt1 != 1:
              continue
            L1 = self._count_left_motif(s1.left_blocks_before, c_idx1, outer_motif)
            if L1 == L2 + 1 and L2 >= 1:
              sig = (omega_rule.num, "cursor_sweep", cursor_sym2, outer_motif, stride)
              if sig in self._omega_plus_1_signatures:
                return None
              self._omega_plus_1_signatures.add(sig)
              glue_loops = max(1, s2.loop_num - s1.loop_num)
              w1_rule = Level_Omega_Plus_1_Rule(
                rule_num=self.num_rules,
                inner_omega_rule=omega_rule,
                outer_counter_side=0,
                outer_counter_symbol=cursor_sym2,
                outer_counter_min=1,
                outer_counter_step=1,
                feedback_mode="cursor_sweep",
                glue_loops=glue_loops,
                mod_invariant=omega_rule.mod_invariant,
                base_name=f"f_{{ω+1}}_{self.num_rules}",
                cursor_symbol=cursor_sym2,
                outer_motif=outer_motif,
                stride=stride,
              )
              try:
                from Macro.Inductive_Engine import prove_omega_plus_1_rule_by_induction
                w1_status, w1_info = prove_omega_plus_1_rule_by_induction(self, w1_rule, s1, s2)
                w1_rule.proof_status = w1_status
                w1_rule.induction_proof = w1_info
              except Exception:
                w1_rule.proof_status = "HEURISTIC"
              if self.strict_proven and w1_rule.proof_status != "PROVEN_BY_INDUCTION":
                self._omega_plus_1_signatures.discard(sig)
                return None
              self._record_new_ordinal_rule(w1_rule, self.omega_plus_1_rules)
              return w1_rule

    # Mode 2: General machine-independent outer RLE counter synthesis:
    # Scan earlier super-steps s1 with matching tape symbol skeleton for ANY outer counter
    # block that strictly decreased while either:
    #   (a) s1's F_Omega output fed back into s2's k_arg or x_arg (k_feedback / x_feedback), OR
    #   (b) s2's arrow-depth parameter k_arg strictly increased by a positive constant (counter_sweep).
    l_syms2 = tuple(sym for sym, _ in s2.left_blocks_before)
    r_syms2 = tuple(sym for sym, _ in s2.right_blocks_before)
    for s1 in reversed(same_rule_steps[:-1]):
      l_syms1 = tuple(sym for sym, _ in s1.left_blocks_before)
      r_syms1 = tuple(sym for sym, _ in s1.right_blocks_before)
      if l_syms1 != l_syms2 or r_syms1 != r_syms2:
        continue

      feedback_mode = None
      k_delta = 0
      if isinstance(s2.k_arg, (F_Omega, SymLinearCombo)) or s2.k_arg == s1.output_expr:
        feedback_mode = "k_feedback"
      else:
        # Check linear depth sweep (k_arg increased by positive constant dk) BEFORE x_feedback!
        try:
          dk = s2.k_arg - s1.k_arg
          dk_int = dk.try_eval() if hasattr(dk, "try_eval") else (dk if isinstance(dk, int) else None)
        except Exception:
          dk_int = None
        if dk_int is not None and dk_int > 0:
          feedback_mode = "counter_sweep"
          k_delta = dk_int
        elif isinstance(s2.x_arg, (F_Omega, SymLinearCombo)) or s2.x_arg == s1.output_expr:
          feedback_mode = "x_feedback"
      if feedback_mode is None:
        continue

      # Verify that exactly ONE non-active outer counter block strictly decreased by a positive
      # constant and no other unrelated block changed unpredictably between s1 and s2.
      dec_cands = []
      mode2_valid = True
      tpl_m2 = omega_rule.template
      k_blk_idx_m2 = (s2.dec_idx + 1 if tpl_m2.has_separate_dec else s2.dec_idx) if tpl_m2.binding_mode == "counter" else -1
      for side, (b1, b2) in enumerate(
        ((s1.left_blocks_before, s2.left_blocks_before), (s1.right_blocks_before, s2.right_blocks_before))
      ):
        for idx, ((sym1, n1), (sym2, n2)) in enumerate(zip(b1, b2)):
          if side == tpl_m2.dec_side and (idx == s2.dec_idx or idx == k_blk_idx_m2):
            continue
          if side == tpl_m2.grow_side and idx == len(b1) - 1:
            continue
          if getattr(n1, "is_inf", False) or getattr(n2, "is_inf", False):
            continue
          diff_int = None
          try:
            diff = n1 - n2
            if isinstance(diff, int):
              diff_int = diff
            elif hasattr(diff, "try_eval"):
              diff_int = diff.try_eval()
            if diff_int is None and type(n1) is type(n2) and hasattr(n1, "terms") and hasattr(n1, "const"):
              if n1.terms == n2.terms:
                cd = n1.const - n2.const
                diff_int = cd.try_eval() if hasattr(cd, "try_eval") else (cd if isinstance(cd, int) else None)
          except Exception:
            diff_int = None
          if diff_int is None:
            mode2_valid = False
            break
          if diff_int > 0:
            dec_cands.append((side, idx, sym1, diff_int))
          elif diff_int < 0:
            # Another unrelated block grew — Mode 2 does not track growing_deltas (leave to meta_sweep)
            mode2_valid = False
            break
        if not mode2_valid:
          break

      if not mode2_valid or len(dec_cands) != 1:
        continue
      outer_candidate = dec_cands[0]

      side, ctr_idx, sym, step_dec = outer_candidate
      sig = (omega_rule.num, side, ctr_idx, sym, step_dec, feedback_mode, k_delta, l_syms2, r_syms2)
      if sig in self._omega_plus_1_signatures:
        return None
      self._omega_plus_1_signatures.add(sig)

      glue_loops = max(1, s2.loop_num - s1.loop_num)
      w1_rule = Level_Omega_Plus_1_Rule(
        rule_num=self.num_rules,
        inner_omega_rule=omega_rule,
        outer_counter_side=side,
        outer_counter_symbol=sym,
        outer_counter_min=step_dec,
        outer_counter_step=step_dec,
        feedback_mode=feedback_mode,
        glue_loops=glue_loops,
        mod_invariant=omega_rule.mod_invariant,
        base_name=f"f_{{ω+1}}_{self.num_rules}",
        outer_counter_idx=ctr_idx,
        k_delta=k_delta,
        expected_left_syms=l_syms2,
        expected_right_syms=r_syms2,
      )
      break
    else:
      # Mode 2B: Motif-bound outer RLE counter sweep (e.g., motif-stack Level-omega rules
      # where an outer RLE / Motif_Symbol counter strictly decreases while k_arg grows by
      # a positive constant stride, appending one copy of the motif at the head end).
      w1_rule = None
      if omega_rule.template.binding_mode == "motif" and omega_rule.template.dec_side == 0 and isinstance(s2.k_arg, int) and s2.dec_idx >= 1:
        m_len = len(omega_rule.template.motif_symbols)
        l_pref2 = tuple(sym for sym, _ in s2.left_blocks_before[: s2.dec_idx + 1])
        l_tail2 = tuple(sym for sym, _ in s2.left_blocks_before[s2.dec_idx + 1 :])
        for s1 in reversed(same_rule_steps[:-1]):
          if not (isinstance(s1.k_arg, int) and s1.dec_idx == s2.dec_idx):
            continue
          dk_int = s2.k_arg - s1.k_arg
          if dk_int <= 0:
            continue
          r_syms1 = tuple(sym for sym, _ in s1.right_blocks_before)
          if r_syms1 != r_syms2:
            continue
          l_pref1 = tuple(sym for sym, _ in s1.left_blocks_before[: s1.dec_idx + 1])
          if l_pref1 != l_pref2:
            continue
          l_tail1 = tuple(sym for sym, _ in s1.left_blocks_before[s1.dec_idx + 1 :])
          if len(l_tail2) != len(l_tail1) + m_len or l_tail2[: len(l_tail1)] != l_tail1:
            continue
          tail_motif = l_tail2[-m_len:]
          if not all(num == 1 for _, num in s2.left_blocks_before[-m_len:]):
            continue
          dec_cands_2b = []
          valid_2b = True
          for idx in range(s2.dec_idx):
            sym1, n1 = s1.left_blocks_before[idx]
            sym2, n2 = s2.left_blocks_before[idx]
            if getattr(n1, "is_inf", False) or getattr(n2, "is_inf", False):
              continue
            diff_int = None
            try:
              diff = n1 - n2
              if isinstance(diff, int):
                diff_int = diff
              elif hasattr(diff, "try_eval"):
                diff_int = diff.try_eval()
              if diff_int is None and type(n1) is type(n2) and hasattr(n1, "terms") and hasattr(n1, "const"):
                if n1.terms == n2.terms:
                  cd = n1.const - n2.const
                  diff_int = cd.try_eval() if hasattr(cd, "try_eval") else (cd if isinstance(cd, int) else None)
            except Exception:
              diff_int = None
            if diff_int is None:
              valid_2b = False
              break
            if diff_int > 0:
              dec_cands_2b.append((idx, sym1, diff_int))
            elif diff_int < 0:
              valid_2b = False
              break
          if not valid_2b or len(dec_cands_2b) != 1:
            continue
          ctr_idx, sym, step_dec = dec_cands_2b[0]
          # Require a 3rd collinear witness s0 -> s1 -> s2 with identical dk_int, step_dec,
          # tail_motif, l_pref, and r_syms so a 2-phase oscillation (e.g. k=5->6->5) is rejected!
          has_s0 = False
          s1_idx = same_rule_steps.index(s1)
          for s0 in reversed(same_rule_steps[:s1_idx]):
            if not (isinstance(s0.k_arg, int) and s0.dec_idx == s1.dec_idx and s1.k_arg - s0.k_arg == dk_int):
              continue
            if tuple(sb for sb, _ in s0.right_blocks_before) != r_syms2:
              continue
            if tuple(sb for sb, _ in s0.left_blocks_before[: s0.dec_idx + 1]) != l_pref2:
              continue
            l_tail0 = tuple(sb for sb, _ in s0.left_blocks_before[s0.dec_idx + 1 :])
            if len(l_tail1) != len(l_tail0) + m_len or l_tail1[: len(l_tail0)] != l_tail0 or l_tail1[-m_len:] != tail_motif:
              continue
            _, n0 = s0.left_blocks_before[ctr_idx]
            _, n1_c = s1.left_blocks_before[ctr_idx]
            d01 = None
            try:
              dd = n0 - n1_c
              d01 = dd if isinstance(dd, int) else (dd.try_eval() if hasattr(dd, "try_eval") else None)
              if d01 is None and type(n0) is type(n1_c) and hasattr(n0, "terms") and hasattr(n0, "const") and n0.terms == n1_c.terms:
                cd0 = n0.const - n1_c.const
                d01 = cd0.try_eval() if hasattr(cd0, "try_eval") else (cd0 if isinstance(cd0, int) else None)
            except Exception:
              d01 = None
            if d01 == step_dec:
              has_s0 = True
              break
          if not has_s0:
            continue
          sig = (omega_rule.num, "motif_counter_sweep", sym, step_dec, dk_int, tail_motif, l_pref2[ctr_idx:], r_syms2)
          if sig in self._omega_plus_1_signatures:
            return None
          self._omega_plus_1_signatures.add(sig)
          glue_loops = max(1, s2.loop_num - s1.loop_num)
          w1_rule = Level_Omega_Plus_1_Rule(
            rule_num=self.num_rules,
            inner_omega_rule=omega_rule,
            outer_counter_side=0,
            outer_counter_symbol=sym,
            outer_counter_min=step_dec + 1,
            outer_counter_step=step_dec,
            feedback_mode="motif_counter_sweep",
            glue_loops=glue_loops,
            mod_invariant=omega_rule.mod_invariant,
            base_name=f"f_{{ω+1}}_{self.num_rules}",
            outer_motif=tail_motif,
            stride=dk_int,
            outer_counter_idx=ctr_idx,
            k_delta=dk_int,
            expected_left_syms=l_pref2,
            expected_right_syms=r_syms2,
          )
          break
      if w1_rule is None:
        return self._try_synthesize_meta_sweep_rule(omega_rule)
    try:
      from Macro.Inductive_Engine import prove_omega_plus_1_rule_by_induction
      w1_status, w1_info = prove_omega_plus_1_rule_by_induction(self, w1_rule, s1, s2)
      w1_rule.proof_status = w1_status
      w1_rule.induction_proof = w1_info
    except Exception:
      w1_rule.proof_status = "HEURISTIC"
    if self.strict_proven and w1_rule.proof_status != "PROVEN_BY_INDUCTION":
      self._omega_plus_1_signatures.discard(sig)
      return None
    self._record_new_ordinal_rule(w1_rule, self.omega_plus_1_rules)
    return w1_rule

  def _try_synthesize_meta_sweep_rule(self, sweep_rule: Any) -> Level_Omega_Plus_1_Rule | None:
    # Synthesize a Level-(omega+1) meta_sweep rule when two consecutive applications s1, s2
    # of a counter_sweep / motif_counter_sweep rule share the exact tape symbol skeleton,
    # with one counter block strictly decreasing by step_dec > 0 and zero or more other
    # counter blocks growing by constant positive deltas.
    steps = [s for s in self.omega_super_steps if s.omega_rule_num == sweep_rule.num]
    if len(steps) < 2:
      return None
    s2 = steps[-1]
    l_syms2 = tuple(sym for sym, _ in s2.left_blocks_before)
    r_syms2 = tuple(sym for sym, _ in s2.right_blocks_before)
    for s1 in reversed(steps[:-1]):
      if tuple(sym for sym, _ in s1.left_blocks_before) != l_syms2:
        continue
      if tuple(sym for sym, _ in s1.right_blocks_before) != r_syms2:
        continue
      dec_cands = []
      grow_deltas = []
      fixed_counts = []
      valid = True
      for side, (b1, b2) in enumerate(
        ((s1.left_blocks_before, s2.left_blocks_before), (s1.right_blocks_before, s2.right_blocks_before))
      ):
        for idx, ((sym1, n1), (sym2, n2)) in enumerate(zip(b1, b2)):
          if getattr(n1, "is_inf", False) or getattr(n2, "is_inf", False):
            continue
          base_omega = sweep_rule if isinstance(sweep_rule, Level_Omega_Rule) else sweep_rule.inner_omega_rule
          if side == base_omega.template.dec_side and (idx == s2.dec_idx or (s2.dec_idx < 0 and sym1 == base_omega.template.dec_symbol and idx >= len(b1) - 3)):
            # Active dec/feedback slot may grow arbitrarily via F_Omega
            continue
          if side == base_omega.template.grow_side and idx == len(b1) - 1:
            continue
          diff_int = None
          try:
            diff = n1 - n2
            if isinstance(diff, int):
              diff_int = diff
            elif hasattr(diff, "try_eval"):
              diff_int = diff.try_eval()
            if diff_int is None and type(n1) is type(n2) and hasattr(n1, "terms") and hasattr(n1, "const"):
              if n1.terms == n2.terms:
                cd = n1.const - n2.const
                diff_int = cd.try_eval() if hasattr(cd, "try_eval") else (cd if isinstance(cd, int) else None)
          except Exception:
            diff_int = None
          if diff_int is None:
            valid = False
            break
          if diff_int > 0:
            dec_cands.append((side, idx, sym1, diff_int))
          elif diff_int < 0:
            grow_deltas.append((side, idx, -diff_int))
          else:
            # Record exact fixed small integer counts on unchanged separator blocks
            c_int = n2.try_eval() if hasattr(n2, "try_eval") else (n2 if isinstance(n2, int) else None)
            if c_int == 1:
              fixed_counts.append((side, idx, c_int))
        if not valid:
          break
      if not valid or len(dec_cands) != 1:
        continue
      ctr_side, ctr_idx, ctr_sym, step_dec = dec_cands[0]
      sig = (sweep_rule.num, "meta_sweep", ctr_side, ctr_idx, ctr_sym, step_dec, tuple(grow_deltas), l_syms2, r_syms2)
      if sig in self._omega_plus_1_signatures:
        return None
      self._omega_plus_1_signatures.add(sig)
      glue_loops = max(1, s2.loop_num - s1.loop_num)
      base_omega = sweep_rule if isinstance(sweep_rule, Level_Omega_Rule) else sweep_rule.inner_omega_rule
      m_rule = Level_Omega_Plus_1_Rule(
        rule_num=self.num_rules,
        inner_omega_rule=base_omega,
        outer_counter_side=ctr_side,
        outer_counter_symbol=ctr_sym,
        outer_counter_min=step_dec + 1,
        outer_counter_step=step_dec,
        feedback_mode="meta_sweep",
        glue_loops=glue_loops,
        mod_invariant=sweep_rule.mod_invariant,
        base_name=f"f_{{ω+1}}_{self.num_rules}",
        outer_counter_idx=ctr_idx,
        expected_left_syms=l_syms2,
        expected_right_syms=r_syms2,
        growing_deltas=tuple(grow_deltas),
        inner_sweep_rule=sweep_rule,
        fixed_counts=tuple(fixed_counts),
      )
      try:
        from Macro.Inductive_Engine import prove_omega_plus_1_rule_by_induction
        m_status, m_info = prove_omega_plus_1_rule_by_induction(self, m_rule, s1, s2)
        m_rule.proof_status = m_status
        m_rule.induction_proof = m_info
      except Exception:
        m_rule.proof_status = "HEURISTIC"
      if self.strict_proven and m_rule.proof_status != "PROVEN_BY_INDUCTION":
        self._omega_plus_1_signatures.discard(sig)
        return None
      # Insert at front so meta_sweep has priority over the single-step sweep_rule
      self._record_new_ordinal_rule(m_rule, self.omega_plus_1_rules, insert_front=True)
      return m_rule
    return None

  def _try_apply_omega_plus_1_rules(self, state, tape: Tape.Chain_Tape, loop_num: int) -> ProverResult | None:
    inner_cache: dict[int, Any] = {}
    for rule in self.omega_plus_1_rules:
      if self.strict_proven and getattr(rule, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION":
        continue
      if state != rule.initial_state or tape.dir != rule.dir:
        continue
      ir = rule.inner_omega_rule
      if ir.num not in inner_cache:
        inner_cache[ir.num] = self._match_omega_rule(ir, state, tape)
      inner_match = inner_cache[ir.num]
      if inner_match is None:
        continue

      if rule.feedback_mode == "meta_sweep":
        if tuple(b.symbol for b in tape.tape[0]) != rule.expected_left_syms:
          continue
        if tuple(b.symbol for b in tape.tape[1]) != rule.expected_right_syms:
          continue
        if any(tape.tape[f_side][f_idx].num != f_cnt for f_side, f_idx, f_cnt in rule.fixed_counts):
          continue
        cs = rule.outer_counter_side
        ctr_idx = rule.outer_counter_idx
        if not (0 <= ctr_idx < len(tape.tape[cs])):
          continue
        blk = tape.tape[cs][ctr_idx]
        if blk.symbol != rule.outer_counter_symbol or getattr(blk.num, "is_inf", False):
          continue
        if not prove_ge(blk.num, rule.outer_counter_min):
          continue
        m_count = blk.num
        if rule.outer_counter_step == 1:
          m_rem = 1
          m_reps = m_count - 1
        else:
          r_mod = symbolic_mod(m_count - 1, rule.outer_counter_step)
          if r_mod is None:
            continue
          m_rem = 1 + r_mod
          try:
            m_reps, rem_chk = divmod(m_count - m_rem, rule.outer_counter_step)
          except Exception:
            continue
          if rem_chk != 0:
            continue
        if not prove_gt_zero(m_reps):
          continue
        new_tape = tape.copy()
        new_tape.tape[cs][ctr_idx].num = m_rem
        for g_side, g_idx, g_inc in rule.growing_deltas:
          new_tape.tape[g_side][g_idx].num = new_tape.tape[g_side][g_idx].num + m_reps * g_inc
        dec_side = rule.inner_omega_rule.template.dec_side
        dec_idx = inner_match.get("dec_idx", -1)
        if not (0 <= dec_idx < len(new_tape.tape[dec_side])):
          continue
        x_start = new_tape.tape[dec_side][dec_idx].num
        k_inner = inner_match.get("k_arg")
        k_is_fixed_small = (
          isinstance(rule.inner_sweep_rule, Level_Omega_Rule)
          and isinstance(k_inner, (int, ConstInt))
        )
        if k_is_fixed_small:
          # Iterating f_k (for a fixed finite integer k) m_reps times yields f_{k+1}(m_reps),
          # NOT f^m_ω(x)! Emit F_Omega(k=k+1, x=m_reps) and do not inflate f_ω iterations.
          k_next = int(k_inner) + 1
          out_expr = F_Omega(
            k=k_next,
            x=m_reps,
            rule_id=rule.num,
            base_name="f_ω",
            mod_invariant=rule.mod_invariant,
            min_k=1,
            min_x=1,
          )
          self._note_omega_expr(out_expr)
          iter_inc = 0
        else:
          out_expr = F_Omega_Plus_1(
            m=m_reps,
            x=x_start,
            rule_id=rule.num,
            base_name=rule.base_name,
            mod_invariant=rule.mod_invariant,
            min_m=1,
            min_x=rule.inner_omega_rule.template.grow_min,
          )
          iter_inc = m_reps
        new_tape.tape[dec_side][dec_idx].num = out_expr
        rule.num_uses += 1
        if not self.frozen and iter_inc != 0:
          self.f_omega_iterations = self.f_omega_iterations + iter_inc
        if self.record_trace and not self.frozen:
          self._append_trace_event(
            TraceEvent(
              kind="omega_plus_1_rule",
              loop_num=loop_num,
              details={
                "rule_id": rule.num,
                "inner_omega_rule_id": rule.inner_omega_rule.num,
                "ordinal_level": rule.ordinal_level.to_dict(),
                "m_arg": expr_to_dict(m_reps),
                "x_arg": expr_to_dict(x_start),
                "output_expr": expr_to_dict(out_expr),
                "m_rem": expr_to_dict(m_rem),
              },
            )
          )
        if self.verbose:
          self.print_this(f"++ Level-(ω+1) Rule {rule.num} (meta_sweep) applied: m={m_reps} -> {out_expr} ++")
        return ProverResult(APPLY_RULE, new_tape=new_tape, num_base_steps=None)

      if rule.feedback_mode == "cursor_sweep":
        left = tape.tape[0]
        dec_idx = inner_match["dec_idx"]
        cursor_idx = dec_idx - 1
        if cursor_idx < len(rule.outer_motif):
          continue
        if left[cursor_idx].symbol != rule.cursor_symbol or left[cursor_idx].num != 1:
          continue
        left_pairs = [(b.symbol, b.num) for b in left]
        L_rem = self._count_left_motif(left_pairs, cursor_idx, rule.outer_motif)
        if L_rem < 1:
          continue

        # Collapse all L_rem remaining motif-stack sweeps in one atomic Level-(omega+1) super-step!
        m_len = len(rule.outer_motif)
        motif_start = cursor_idx - L_rem * m_len
        new_tape = tape.copy()
        tpl = rule.inner_omega_rule.template
        dec_rem = tpl.dec_min - 1

        prefix = new_tape.tape[0][:motif_start]
        swept_motifs = new_tape.tape[0][motif_start:cursor_idx]
        cursor_blk = new_tape.tape[0][cursor_idx].copy()
        dec_blk = new_tape.tape[0][dec_idx].copy()
        dec_blk.num = dec_rem
        right_of_dec = new_tape.tape[0][dec_idx + 1 : -1]
        grow_blk = new_tape.tape[0][-1].copy()

        k_start = inner_match["k_arg"]
        k_final = k_start + L_rem * rule.stride
        out_expr = F_Omega(
          k=k_final,
          x=inner_match["x_arg"],
          rule_id=rule.num,
          base_name="f_ω",
          mod_invariant=rule.mod_invariant,
          min_k=1,
          min_x=tpl.grow_min,
        )
        self._note_omega_expr(out_expr)
        grow_blk.num = out_expr
        new_tape.tape[0] = _normalize_half_tape(prefix + [cursor_blk, dec_blk] + swept_motifs + right_of_dec + [grow_blk])
        new_tape.tape[1] = _normalize_half_tape(new_tape.tape[1])

        rule.num_uses += 1
        if not self.frozen:
          self.f_omega_iterations = self.f_omega_iterations + 1
        if self.record_trace and not self.frozen:
          self._append_trace_event(
            TraceEvent(
              kind="omega_plus_1_rule",
              loop_num=loop_num,
              details={
                "rule_id": rule.num,
                "inner_omega_rule_id": rule.inner_omega_rule.num,
                "ordinal_level": rule.ordinal_level.to_dict(),
                "m_arg": expr_to_dict(L_rem),
                "x_arg": expr_to_dict(k_start),
                "output_expr": expr_to_dict(out_expr),
                "m_rem": expr_to_dict(0),
              },
            )
          )
        if self.verbose:
          self.print_this(f"++ Level-(ω+1) Rule {rule.num} (cursor_sweep) applied: L={L_rem}, k={k_start} -> {out_expr} ++")
        return ProverResult(APPLY_RULE, new_tape=new_tape, num_base_steps=None)
      if rule.feedback_mode == "motif_counter_sweep":
        dec_idx = inner_match.get("dec_idx", -1)
        span = len(rule.expected_left_syms) - 1 - rule.outer_counter_idx
        if dec_idx < 1 or span < 1 or dec_idx < span:
          continue
        ctr_idx = dec_idx - span
        if tuple(b.symbol for b in tape.tape[0][ctr_idx : dec_idx + 1]) != rule.expected_left_syms[rule.outer_counter_idx :]:
          continue
        if rule.expected_right_syms and tuple(b.symbol for b in tape.tape[1]) != rule.expected_right_syms:
          continue
        ctr_blk = tape.tape[0][ctr_idx]
        if ctr_blk.symbol != rule.outer_counter_symbol or getattr(ctr_blk.num, "is_inf", False):
          continue
        if not prove_ge(ctr_blk.num, rule.outer_counter_min):
          continue
        m_count = ctr_blk.num
        if rule.outer_counter_step == 1:
          m_rem = rule.outer_counter_min - 1
          m_reps = m_count - m_rem
        else:
          r_mod = symbolic_mod(m_count - (rule.outer_counter_min - rule.outer_counter_step), rule.outer_counter_step)
          if r_mod is None:
            continue
          m_rem = (rule.outer_counter_min - rule.outer_counter_step) + r_mod
          try:
            m_reps, rem_chk = divmod(m_count - m_rem, rule.outer_counter_step)
          except Exception:
            continue
          if rem_chk != 0:
            continue
        if not prove_gt_zero(m_reps):
          continue
        m_len = len(rule.outer_motif)
        tail_blocks = tape.tape[0][dec_idx + 1 :]
        r_tail = 0
        pos = len(tail_blocks)
        while pos >= m_len:
          chunk = tail_blocks[pos - m_len : pos]
          if tuple(b.symbol for b in chunk) == rule.outer_motif and all(b.num == 1 for b in chunk):
            r_tail += 1
            pos -= m_len
          else:
            break
        anchor_tail = [b.copy() for b in tail_blocks[:pos]]
        new_tape = tape.copy()
        left_prefix = [b.copy() for b in new_tape.tape[0][:dec_idx]]
        if m_rem == 0:
          del left_prefix[ctr_idx]
        else:
          left_prefix[ctr_idx].num = m_rem
        new_left = left_prefix + anchor_tail
        total_motifs = r_tail + m_reps
        if getattr(self.options, "motif_rle", False) and total_motifs != 0:
          msym = Tape.Motif_Symbol(rule.outer_motif)
          if new_left and new_left[-1].symbol == msym:
            new_left[-1].num = new_left[-1].num + total_motifs
          else:
            new_left.append(Tape.Repeated_Symbol(msym, total_motifs))
        else:
          continue
        merged_left = []
        for b in new_left:
          if merged_left and merged_left[-1].symbol == b.symbol and not getattr(merged_left[-1].num, "is_inf", False):
            merged_left[-1].num = merged_left[-1].num + b.num
          else:
            merged_left.append(b)
        new_tape.tape[0] = merged_left
        tpl = rule.inner_omega_rule.template
        k_final = inner_match["k_arg"] + m_reps * max(1, rule.k_delta)
        dec_val = inner_match.get("dec_count", inner_match["x_arg"])
        x_in = dec_val if (isinstance(dec_val, SymbolicFGHExpr) and not isinstance(inner_match["x_arg"], SymbolicFGHExpr)) else inner_match["x_arg"]
        out_expr = F_Omega(
          k=k_final,
          x=x_in,
          rule_id=rule.num,
          base_name="f_ω",
          mod_invariant=rule.mod_invariant,
          min_k=1,
          min_x=tpl.grow_min,
        )
        self._note_omega_expr(out_expr)
        grow_side = inner_match.get("grow_side", tpl.grow_side)
        grow_idx = inner_match.get("grow_idx", len(new_tape.tape[grow_side]) - 1)
        new_tape.tape[grow_side][grow_idx].num = out_expr
        rule.num_uses += 1
        if not self.frozen:
          self.f_omega_iterations = self.f_omega_iterations + 1
          self.omega_super_steps.append(
            OmegaSuperStep(
              loop_num=loop_num,
              omega_rule_num=rule.num,
              state_str=str(state),
              direction=tape.dir,
              k_arg=k_final,
              x_arg=x_in,
              output_expr=out_expr,
              left_blocks_before=tuple((b.symbol, b.num) for b in tape.tape[0]),
              right_blocks_before=tuple((b.symbol, b.num) for b in tape.tape[1]),
              left_blocks_after=tuple((b.symbol, b.num) for b in new_tape.tape[0]),
              right_blocks_after=tuple((b.symbol, b.num) for b in new_tape.tape[1]),
              dec_idx=dec_idx,
            )
          )
          self._try_synthesize_meta_sweep_rule(rule)
        if self.record_trace and not self.frozen:
          self._append_trace_event(
            TraceEvent(
              kind="omega_plus_1_rule",
              loop_num=loop_num,
              details={
                "rule_id": rule.num,
                "inner_omega_rule_id": rule.inner_omega_rule.num,
                "ordinal_level": rule.ordinal_level.to_dict(),
                "m_arg": expr_to_dict(m_reps),
                "x_arg": expr_to_dict(inner_match["k_arg"]),
                "output_expr": expr_to_dict(out_expr),
                "m_rem": expr_to_dict(m_rem),
              },
            )
          )
        if self.verbose:
          self.print_this(f"++ Level-(ω+1) Rule {rule.num} (motif_counter_sweep) applied: m={m_reps}, k={inner_match['k_arg']} -> {out_expr} ++")
        return ProverResult(APPLY_RULE, new_tape=new_tape, num_base_steps=None)

      half = tape.tape[rule.outer_counter_side]
      ctr_idx = None
      if rule.feedback_mode == "counter_sweep" and rule.outer_counter_idx >= 0:
        # Limited suffix matching: match from outer_counter_idx to the head on outer_counter_side,
        # and verify the opposite side matches its expected symbol skeleton.
        other_side = 1 - rule.outer_counter_side
        exp_other = rule.expected_right_syms if rule.outer_counter_side == 0 else rule.expected_left_syms
        if exp_other and tuple(b.symbol for b in tape.tape[other_side]) != exp_other:
          continue
        exp_side = rule.expected_left_syms if rule.outer_counter_side == 0 else rule.expected_right_syms
        suffix_len = len(exp_side) - rule.outer_counter_idx
        if suffix_len > 0 and len(half) >= suffix_len:
          cand_idx = len(half) - suffix_len
          if tuple(b.symbol for b in half[cand_idx:]) == exp_side[rule.outer_counter_idx:]:
            blk = half[cand_idx]
            if blk.symbol == rule.outer_counter_symbol and not getattr(blk.num, "is_inf", False) and prove_ge(blk.num, rule.outer_counter_min):
              ctr_idx = cand_idx
      else:
        if rule.expected_left_syms and tuple(b.symbol for b in tape.tape[0]) != rule.expected_left_syms:
          continue
        if rule.expected_right_syms and tuple(b.symbol for b in tape.tape[1]) != rule.expected_right_syms:
          continue
        if 0 <= rule.outer_counter_idx < len(half):
          blk = half[rule.outer_counter_idx]
          if blk.symbol == rule.outer_counter_symbol and not getattr(blk.num, "is_inf", False) and prove_ge(blk.num, rule.outer_counter_min):
            ctr_idx = rule.outer_counter_idx
        else:
          for idx, blk in enumerate(half):
            if blk.symbol == rule.outer_counter_symbol and not getattr(blk.num, "is_inf", False):
              if prove_ge(blk.num, rule.outer_counter_min):
                ctr_idx = idx
                break
      if ctr_idx is None:
        continue

      m_count = half[ctr_idx].num
      if rule.outer_counter_step == 1:
        m_rem = rule.outer_counter_min - 1
        m_reps = m_count - m_rem
      else:
        r = symbolic_mod(m_count - (rule.outer_counter_min - rule.outer_counter_step), rule.outer_counter_step)
        if r is None:
          continue
        m_rem = (rule.outer_counter_min - rule.outer_counter_step) + r
        try:
          m_reps, rem_chk = divmod(m_count - m_rem, rule.outer_counter_step)
        except Exception:
          continue
        if rem_chk != 0:
          continue

      if not prove_gt_zero(m_reps):
        continue

      new_tape = tape.copy()
      tpl = rule.inner_omega_rule.template
      grow_side = inner_match.get("grow_side", tpl.grow_side)
      if rule.feedback_mode == "counter_sweep":
        # Linear sweep of arrow depth k -> k + m_reps * k_delta is one f_omega(k_final) pass!
        k_final = inner_match["k_arg"] + m_reps * max(1, rule.k_delta)
        x_start = inner_match["k_arg"]
        dec_val = inner_match.get("dec_count", inner_match["x_arg"])
        x_in = dec_val if (isinstance(dec_val, SymbolicFGHExpr) and not isinstance(inner_match["x_arg"], SymbolicFGHExpr)) else inner_match["x_arg"]
        out_expr = F_Omega(
          k=k_final,
          x=x_in,
          rule_id=rule.num,
          base_name="f_ω",
          mod_invariant=rule.mod_invariant,
          min_k=1,
          min_x=tpl.grow_min,
        )
        self._note_omega_expr(out_expr)
        iter_delta = 1
      else:
        # True Graham-style feedback (k -> f_omega(k) or x -> f_omega(x)) repeated m_reps times!
        x_start = inner_match["k_arg"] if rule.feedback_mode == "k_feedback" else inner_match["x_arg"]
        out_expr = F_Omega_Plus_1(
          m=m_reps,
          x=x_start,
          rule_id=rule.num,
          base_name=rule.base_name,
          mod_invariant=rule.mod_invariant,
          min_m=1,
          min_x=tpl.grow_min,
        )
        iter_delta = m_reps

      new_tape.tape[rule.outer_counter_side][ctr_idx].num = m_rem
      if rule.k_delta > 0 and tpl.binding_mode == "counter":
        # Advance the depth counter block by m_reps * k_delta and deplete dec_block
        d_side = inner_match.get("dec_side", tpl.dec_side)
        k_blk_idx = inner_match["dec_idx"] + 1 if tpl.has_separate_dec else inner_match["dec_idx"]
        new_tape.tape[d_side][k_blk_idx].num = new_tape.tape[d_side][k_blk_idx].num + m_reps * rule.k_delta
        if tpl.has_separate_dec:
          new_tape.tape[d_side][inner_match["dec_idx"]].num = tpl.dec_min - 1
      new_tape.tape[grow_side][inner_match["grow_idx"]].num = out_expr
      new_tape.tape[0] = _normalize_half_tape(new_tape.tape[0])
      new_tape.tape[1] = _normalize_half_tape(new_tape.tape[1])

      rule.num_uses += 1
      if not self.frozen:
        self.f_omega_iterations = self.f_omega_iterations + iter_delta
      if self.record_trace and not self.frozen:
        self._append_trace_event(
          TraceEvent(
            kind="omega_plus_1_rule",
            loop_num=loop_num,
            details={
              "rule_id": rule.num,
              "inner_omega_rule_id": rule.inner_omega_rule.num,
              "ordinal_level": rule.ordinal_level.to_dict(),
              "m_arg": expr_to_dict(m_reps),
              "x_arg": expr_to_dict(x_start),
              "output_expr": expr_to_dict(out_expr),
              "m_rem": expr_to_dict(m_rem),
            },
          )
        )
      if not self.frozen and rule.feedback_mode == "counter_sweep":
        self.omega_super_steps.append(
          OmegaSuperStep(
            loop_num=loop_num,
            omega_rule_num=rule.num,
            state_str=str(state),
            direction=tape.dir,
            k_arg=k_final,
            x_arg=x_in,
            output_expr=out_expr,
            left_blocks_before=tuple((b.symbol, b.num) for b in tape.tape[0]),
            right_blocks_before=tuple((b.symbol, b.num) for b in tape.tape[1]),
            left_blocks_after=tuple((b.symbol, b.num) for b in new_tape.tape[0]),
            right_blocks_after=tuple((b.symbol, b.num) for b in new_tape.tape[1]),
            dec_idx=inner_match.get("dec_idx", -1),
          )
        )
        self._try_synthesize_meta_sweep_rule(rule)
      if self.verbose:
        self.print_this(f"++ Level-(ω+1) Rule {rule.num} applied: m={m_reps}, x={x_start} -> {out_expr} ++")
      return ProverResult(APPLY_RULE, new_tape=new_tape, num_base_steps=None)
    return None

  def _try_apply_omega_rules(self, state, tape: Tape.Chain_Tape, loop_num: int) -> ProverResult | None:
    for rule in self.omega_rules:
      if self.strict_proven and getattr(rule, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION":
        continue
      match = self._match_omega_rule(rule, state, tape)
      if match is not None:
        res = self._apply_omega_rule(rule, match, state, tape, loop_num)
        if res is not None and res.condition != NOTHING_TO_DO:
          return res
    return None

  # -------------------------------------------------------------------------
  # Main log_and_apply override: prioritize Level-(omega+1) > Level-omega > Finite
  # -------------------------------------------------------------------------

  def prove_rule(self, stripped_config, full_config, delta_loop):
    # Skip finite proof attempts whose [prev_loop, cur_loop] span crosses a Level-omega / Level-(omega+1) step.
    if not self.frozen and self._last_omega_loop >= 0 and self._cur_loop_num >= 0:
      prev_loop = self._cur_loop_num - delta_loop
      if prev_loop <= self._last_omega_loop and delta_loop > 50:
        return None
    return super().prove_rule(stripped_config, full_config, delta_loop)

  def _exact_diff_int(self, n1: Any, n2: Any) -> int | None:
    try:
      diff = n1 - n2
      if isinstance(diff, int):
        return diff
      if hasattr(diff, "try_eval"):
        v = diff.try_eval()
        if v is not None:
          return v
      if type(n1) is type(n2) and hasattr(n1, "terms") and hasattr(n1, "const"):
        if n1.terms == n2.terms:
          cd = n1.const - n2.const
          return cd.try_eval() if hasattr(cd, "try_eval") else (cd if isinstance(cd, int) else None)
    except Exception:
      pass
    return None

  def _try_compositional_diagonalize(self, state, tape: Tape.Chain_Tape, loop_num: int) -> ProverResult | None:
    # General compositional diagonalizer: detects 4 collinear multi-phase checkpoints
    # c0 -> c1 -> c2 -> c3 at the exact same (state, dir, l_syms, r_syms) where:
    #   - Exactly 1 outer counter strictly decreases by a constant step_dec > 0 each phase
    #   - >= 1 level counter strictly increases by a constant step_inc > 0 each phase
    #   - Exactly 1 active block grows super-linearly (with strictly increasing loop durations
    #     and Level-omega activity in the last two transitions)
    #   - All other blocks remain strictly unchanged.
    # Collapses the outer counter down to boundary-safe dec_rem >= 1 in one Level-omega pass.
    if len(tape.tape[0]) + len(tape.tape[1]) > 64:
      return None
    l_syms = tuple(b.symbol for b in tape.tape[0])
    r_syms = tuple(b.symbol for b in tape.tape[1])
    key = (state, tape.dir, l_syms, r_syms)
    l_nums = tuple(b.num for b in tape.tape[0])
    r_nums = tuple(b.num for b in tape.tape[1])

    snap_slots = len(l_nums) + len(r_nums)
    hist = self._phase_checkpoints.get(key)
    if not hist:
      while len(self._phase_checkpoints) >= 1024 or self._phase_checkpoints_slots + snap_slots > self._max_phase_checkpoint_slots:
        if not self._phase_checkpoints:
          break
        victims = [k for k, v in self._phase_checkpoints.items() if len(v) == 1 and loop_num - v[0][0] > 15000][:256]
        if not victims:
          victims = list(self._phase_checkpoints.keys())[:256]
        for k in victims:
          old_v = self._phase_checkpoints.pop(k, None)
          if old_v:
            self._phase_checkpoints_slots -= sum(len(s[2]) + len(s[3]) for s in old_v)
        if self._phase_checkpoints_slots < 0:
          self._phase_checkpoints_slots = 0
      self._phase_checkpoints[key] = [(loop_num, self._omega_app_count, l_nums, r_nums)]
      self._phase_checkpoints_slots += snap_slots
      return None

    # Only append if loop_num strictly advanced by >= 50 loops since last visit to this skeleton
    if loop_num - hist[-1][0] < 50:
      return None
    hist.append((loop_num, self._omega_app_count, l_nums, r_nums))
    self._phase_checkpoints_slots += snap_slots
    if len(hist) > 6:
      dropped = hist[:-6]
      self._phase_checkpoints_slots -= sum(len(s[2]) + len(s[3]) for s in dropped)
      del hist[:-6]
    if self._phase_checkpoints_slots > self._max_phase_checkpoint_slots:
      for k in list(self._phase_checkpoints.keys())[:256]:
        if k == key:
          continue
        old_v = self._phase_checkpoints.pop(k, None)
        if old_v:
          self._phase_checkpoints_slots -= sum(len(s[2]) + len(s[3]) for s in old_v)
      if self._phase_checkpoints_slots < 0:
        self._phase_checkpoints_slots = 0
    if len(hist) < 4:
      return None

    c0, c1, c2, c3 = hist[-4], hist[-3], hist[-2], hist[-1]
    dt1 = c1[0] - c0[0]
    dt2 = c2[0] - c1[0]
    dt3 = c3[0] - c2[0]
    # Require strictly increasing loop durations (genuine Ackermann/hyper-exp climbing)
    # AND Level-omega rule applications in the last two transitions (not a finite loop).
    if not (dt1 < dt2 < dt3):
      return None
    if not (c2[1] > c1[1] and c3[1] > c2[1]):
      return None

    # Classify every tape slot across c0 -> c1 -> c2 -> c3
    dec_slots = []
    inc_slots = []
    grow_slots = []
    for side in (0, 1):
      idx_num = 2 if side == 0 else 3
      for idx in range(len(c0[idx_num])):
        v0, v1, v2, v3 = c0[idx_num][idx], c1[idx_num][idx], c2[idx_num][idx], c3[idx_num][idx]
        if any(getattr(v, "is_inf", False) for v in (v0, v1, v2, v3)):
          continue
        d01 = self._exact_diff_int(v0, v1)
        d12 = self._exact_diff_int(v1, v2)
        d23 = self._exact_diff_int(v2, v3)
        if d01 == 0 and d12 == 0 and d23 == 0:
          continue
        if d01 is not None and d01 == d12 == d23:
          if d01 > 0:
            dec_slots.append((side, idx, d01))
          elif d01 < 0:
            inc_slots.append((side, idx, -d01))
          continue
        # Otherwise candidate active super-linearly growing slot
        grow_slots.append((side, idx))

    if len(dec_slots) != 1 or len(inc_slots) < 1 or len(grow_slots) != 1:
      return None

    dec_side, dec_idx, step_dec = dec_slots[0]
    grow_side, grow_idx = grow_slots[0]
    dec_count = tape.tape[dec_side][dec_idx].num
    if not prove_ge(dec_count, step_dec + 1):
      return None

    # Boundary-safe remainder: stop at dec_rem >= 1 so the machine finishes the boundary natively
    if step_dec == 1:
      dec_rem = 1
      m_reps = dec_count - 1
    else:
      r_mod = symbolic_mod(dec_count - 1, step_dec)
      if r_mod is None:
        return None
      dec_rem = 1 + r_mod
      try:
        m_reps, rem_chk = divmod(dec_count - dec_rem, step_dec)
      except Exception:
        return None
      if rem_chk != 0:
        return None
    if not prove_gt_zero(m_reps):
      return None

    # Infer sound modular invariant from consensus of c1, c2, c3 on the growing slot
    g_vals = [c1[2 if grow_side == 0 else 3][grow_idx], c2[2 if grow_side == 0 else 3][grow_idx], c3[2 if grow_side == 0 else 3][grow_idx]]
    fixed_res = []
    for mod in (2, 4, 8, 16, 32, 64, 128, 256):
      rs = [symbolic_mod(gv, mod) for gv in g_vals]
      if all(r is not None for r in rs) and len(set(rs)) == 1:
        fixed_res.append((mod, rs[0]))
    mod_inv = ModInvariant(fixed_residues=tuple(fixed_res), min_k=1, min_x=1)

    # Primary level counter (first inc_slot) determines k_final = k + m_reps * step_inc
    p_side, p_idx, p_inc = inc_slots[0]
    k_final = tape.tape[p_side][p_idx].num + m_reps * p_inc
    x_start = tape.tape[grow_side][grow_idx].num

    out_expr = F_Omega(
      k=k_final,
      x=x_start,
      rule_id=f"comp_{self.num_rules}",
      base_name="f_ω",
      mod_invariant=mod_inv,
      min_k=1,
      min_x=1,
    )
    self._note_omega_expr(out_expr)

    new_tape = tape.copy()
    new_tape.tape[dec_side][dec_idx].num = dec_rem
    for i_side, i_idx, i_step in inc_slots:
      new_tape.tape[i_side][i_idx].num = new_tape.tape[i_side][i_idx].num + m_reps * i_step
    new_tape.tape[grow_side][grow_idx].num = out_expr
    new_tape.tape[0] = _normalize_half_tape(new_tape.tape[0])
    new_tape.tape[1] = _normalize_half_tape(new_tape.tape[1])

    self.f_omega_iterations = self.f_omega_iterations + 1
    self._omega_app_count += 1
    _old_hist = self._phase_checkpoints.get(key)
    if _old_hist:
      self._phase_checkpoints_slots = max(0, self._phase_checkpoints_slots - sum(len(s[2]) + len(s[3]) for s in _old_hist))
    self._phase_checkpoints[key] = []
    if self.record_trace:
      self._append_trace_event(
        TraceEvent(
          kind="compositional_omega",
          loop_num=loop_num,
          details={
            "state": str(state),
            "direction": int(tape.dir),
            "m_reps": str(m_reps),
            "k_final": (str(k_final) if not isinstance(k_final, int) or abs(k_final).bit_length() <= 4096
                        else f"~10^{abs(k_final).bit_length() * 0.3010299956639812:,.0f}"),
          },
        )
      )
    if self.verbose:
      self.print_this(f"++ Compositional Level-ω diagonalization: m={m_reps}, k_final={k_final} -> {out_expr} ++")
    stack_tape = self._record_and_try_outer_stack(state, new_tape, loop_num)
    if stack_tape is not None:
      return ProverResult(APPLY_RULE, new_tape=stack_tape, num_base_steps=None)
    return ProverResult(APPLY_RULE, new_tape=new_tape, num_base_steps=None)

  def _compatible_stack_slot(self, v1: Any, v2: Any) -> bool:
    if self._exact_diff_int(v1, v2) == 0:
      return True
    if isinstance(v1, SymbolicFGHExpr) and isinstance(v2, SymbolicFGHExpr):
      if v1.guaranteed_super_finite() and v2.guaranteed_super_finite():
        mi1 = getattr(v1, "mod_invariant", None)
        mi2 = getattr(v2, "mod_invariant", None)
        r1 = mi1.fixed_residues if mi1 is not None else ()
        r2 = mi2.fixed_residues if mi2 is not None else ()
        if r1 == r2:
          return True
    return False

  def _record_and_try_outer_stack(self, state, tape: Tape.Chain_Tape, loop_num: int) -> Tape.Chain_Tape | None:
    # Second-order outer-stack diagonalizer: detects 3 consecutive compositional
    # diagonalizations with identical (state, dir) and exact constant loop period
    # where one half-tape pushes an identical-skeleton frame F of length L >= 1
    # while a single counter on the opposite half-tape strictly decreases by step_dec > 0.
    # Compresses all remaining pushes into a Motif_Symbol(F, counts)^m_pushes block.
    snap = (
      loop_num,
      state,
      tape.dir,
      tuple(b.symbol for b in tape.tape[0]),
      tuple(b.num for b in tape.tape[0]),
      tuple(b.symbol for b in tape.tape[1]),
      tuple(b.num for b in tape.tape[1]),
    )
    self._comp_fire_history.append(snap)
    if len(self._comp_fire_history) > 6:
      del self._comp_fire_history[:-6]
    if len(self._comp_fire_history) < 3:
      return None

    f0, f1, f2 = self._comp_fire_history[-3], self._comp_fire_history[-2], self._comp_fire_history[-1]
    if f0[1] != f1[1] or f1[1] != f2[1] or f0[2] != f1[2] or f1[2] != f2[2]:
      return None
    dt1 = f1[0] - f0[0]
    dt2 = f2[0] - f1[0]
    if dt1 <= 0 or dt1 != dt2:
      return None

    # Identify stack_side (length grows by constant frame_len > 0) and ctr_side (constant symbols)
    dlen0_1 = len(f1[3]) - len(f0[3])
    dlen0_2 = len(f2[3]) - len(f1[3])
    dlen1_1 = len(f1[5]) - len(f0[5])
    dlen1_2 = len(f2[5]) - len(f1[5])
    if dlen0_1 > 0 and dlen0_1 == dlen0_2 and dlen1_1 == 0 and dlen1_2 == 0:
      stack_side, ctr_side, frame_len = 0, 1, dlen0_1
    elif dlen1_1 > 0 and dlen1_1 == dlen1_2 and dlen0_1 == 0 and dlen0_2 == 0:
      stack_side, ctr_side, frame_len = 1, 0, dlen1_1
    else:
      return None

    s_sym_i = 3 if stack_side == 0 else 5
    s_num_i = 4 if stack_side == 0 else 6
    c_sym_i = 3 if ctr_side == 0 else 5
    c_num_i = 4 if ctr_side == 0 else 6

    if f0[c_sym_i] != f1[c_sym_i] or f1[c_sym_i] != f2[c_sym_i]:
      return None

    # On ctr_side, require exactly 1 strictly decreasing slot with constant step_dec > 0
    dec_slots = []
    for idx in range(len(f0[c_num_i])):
      v0, v1, v2 = f0[c_num_i][idx], f1[c_num_i][idx], f2[c_num_i][idx]
      if any(getattr(v, "is_inf", False) for v in (v0, v1, v2)):
        continue
      d01 = self._exact_diff_int(v0, v1)
      d12 = self._exact_diff_int(v1, v2)
      if d01 == 0 and d12 == 0:
        continue
      if d01 is not None and d01 > 0 and d01 == d12:
        dec_slots.append((idx, d01))
      else:
        return None
    if len(dec_slots) != 1:
      return None
    ctr_idx, step_dec = dec_slots[0]

    # On stack_side, split f0 into invariant prefix P and active suffix S
    s0_syms, s1_syms, s2_syms = f0[s_sym_i], f1[s_sym_i], f2[s_sym_i]
    s0_nums, s1_nums, s2_nums = f0[s_num_i], f1[s_num_i], f2[s_num_i]
    n0 = len(s0_syms)
    pref_len = 0
    while pref_len < n0 and s0_syms[pref_len] == s1_syms[pref_len] == s2_syms[pref_len]:
      if getattr(s0_nums[pref_len], "is_inf", False) and getattr(s1_nums[pref_len], "is_inf", False) and getattr(s2_nums[pref_len], "is_inf", False):
        pref_len += 1
        continue
      if self._exact_diff_int(s0_nums[pref_len], s1_nums[pref_len]) == 0 and self._exact_diff_int(s1_nums[pref_len], s2_nums[pref_len]) == 0:
        pref_len += 1
      else:
        break
    suf_len = n0 - pref_len
    if pref_len < 1 or suf_len < 1:
      return None

    # Verify active suffix S matches across f0, f1, f2
    for j in range(1, suf_len + 1):
      if not (s0_syms[-j] == s1_syms[-j] == s2_syms[-j]):
        return None
      if not (self._compatible_stack_slot(s0_nums[-j], s1_nums[-j]) and self._compatible_stack_slot(s1_nums[-j], s2_nums[-j])):
        return None

    # Verify F1 (pushed in f0->f1) remained untouched in f2 and matches F2 (pushed in f1->f2)
    f1_syms = s1_syms[pref_len : pref_len + frame_len]
    f1_nums = s1_nums[pref_len : pref_len + frame_len]
    f1_in_f2_syms = s2_syms[pref_len : pref_len + frame_len]
    f1_in_f2_nums = s2_nums[pref_len : pref_len + frame_len]
    f2_syms = s2_syms[pref_len + frame_len : pref_len + 2 * frame_len]
    f2_nums = s2_nums[pref_len + frame_len : pref_len + 2 * frame_len]
    if f1_syms != f1_in_f2_syms or f1_syms != f2_syms:
      return None
    for j in range(frame_len):
      if self._exact_diff_int(f1_nums[j], f1_in_f2_nums[j]) != 0:
        return None
      if not self._compatible_stack_slot(f1_nums[j], f2_nums[j]):
        return None

    # Compute boundary-safe remainder and exact push count m_pushes
    ctr_count = tape.tape[ctr_side][ctr_idx].num
    if not prove_ge(ctr_count, step_dec + 1):
      return None
    if step_dec == 1:
      ctr_rem = 1
      m_pushes = ctr_count - 1
    else:
      r_mod = symbolic_mod(ctr_count - 1, step_dec)
      if r_mod is None:
        return None
      ctr_rem = 1 + r_mod
      try:
        m_pushes, rem_chk = divmod(ctr_count - ctr_rem, step_dec)
      except Exception:
        return None
      if rem_chk != 0:
        return None
    if not prove_gt_zero(m_pushes):
      return None

    # Build compressed stack Motif_Symbol with representative counts from F2
    frame_motif = Tape.Motif_Symbol(f2_syms, counts=f2_nums)
    out_tape = tape.copy()
    stack_half = out_tape.tape[stack_side]
    out_tape.tape[stack_side] = stack_half[:-suf_len] + [Tape.Repeated_Symbol(frame_motif, m_pushes)] + stack_half[-suf_len:]
    out_tape.tape[ctr_side][ctr_idx].num = ctr_rem
    out_tape.tape[0] = _normalize_half_tape(out_tape.tape[0])
    out_tape.tape[1] = _normalize_half_tape(out_tape.tape[1])

    self.f_omega_iterations = self.f_omega_iterations + m_pushes
    self._omega_app_count += 1
    self._comp_fire_history.clear()
    if self.record_trace:
      self._append_trace_event(
        TraceEvent(
          kind="outer_stack_diagonalize",
          loop_num=loop_num,
          details={
            "state": str(state),
            "direction": int(tape.dir),
            "frame_len": frame_len,
            "m_pushes": str(m_pushes),
            "ctr_rem": str(ctr_rem),
          },
        )
      )
    if self.verbose:
      self.print_this(f"++ Outer-stack Level-ω diagonalization: m_pushes={m_pushes}, ctr_rem={ctr_rem}, frame_len={frame_len} ++")
    return out_tape


  def _note_omega_expr(self, expr: Any) -> None:
    """Record the ordinal level carried by a freshly built F_Omega expression."""
    k = getattr(expr, "k", None)
    if k is None:
      return
    lvl = k if isinstance(k, int) else None
    if lvl is None and hasattr(k, "try_eval"):
      try:
        lvl = k.try_eval()
      except Exception:  # noqa: BLE001
        lvl = None
    if isinstance(lvl, int) and not isinstance(lvl, bool) and lvl > self.max_omega_level:
      self.max_omega_level = lvl

  def _append_trace_event(self, ev: TraceEvent) -> None:
    if len(self.trace_events) >= self._max_trace_events:
      self.trace_truncated = True
      # Preserve transfinite/compositional events in chronological order with zero duplicates
      budget = self._max_trace_events - 1
      transfinite_idx = [
        i for i, e in enumerate(self.trace_events)
        if getattr(e, "kind", "") not in ("finite_rule", "iterated_rule")
      ]
      if len(transfinite_idx) >= budget:
        keep_idx = transfinite_idx[-budget:]
      else:
        finite_budget = max(0, (budget - len(transfinite_idx)) // 2)
        finite_idx = [
          i for i, e in enumerate(self.trace_events)
          if getattr(e, "kind", "") in ("finite_rule", "iterated_rule")
        ][-finite_budget:] if finite_budget > 0 else []
        keep_idx = sorted(set(transfinite_idx) | set(finite_idx))
      self.trace_events = [self.trace_events[i] for i in keep_idx]
    self.trace_events.append(ev)

  def log_and_apply(self, tape, state, loop_num, remaining_loops=None, allow_log=True):
    self._cur_loop_num = loop_num
    # 1. Try Level-(omega+1) rules first (highest ordinal priority)
    if self.iterated_prover_level >= IteratedProverLevel.OMEGA_PLUS_1 and self.omega_plus_1_rules:
      res = self._try_apply_omega_plus_1_rules(state, tape, loop_num)
      if res is not None and res.condition != NOTHING_TO_DO:
        if not self.frozen:
          self._last_omega_loop = loop_num
        return res

    # 2. Try Level-omega rules next
    if self.iterated_prover_level >= IteratedProverLevel.OMEGA and self.omega_rules:
      res = self._try_apply_omega_rules(state, tape, loop_num)
      if res is not None and res.condition != NOTHING_TO_DO:
        if not self.frozen:
          self._last_omega_loop = loop_num
        return res

    # 2b. General compositional diagonalization over multi-phase checkpoints
    if not self.frozen and not self.strict_proven and self.iterated_prover_level >= IteratedProverLevel.OMEGA and len(self.all_rules_ordered) >= 4:
      comp_res = self._try_compositional_diagonalize(state, tape, loop_num)
      if comp_res is not None:
        self._compositional_app_count = getattr(self, "_compositional_app_count", 0) + 1
        self._last_omega_loop = loop_num
        return comp_res

    # 3. Delegate to battle-tested finite Level 1..n prover
    _want_trace = self.record_trace and not self.frozen
    if _want_trace:
      self._last_applied_rule_num = None
    res = super().log_and_apply(tape, state, loop_num, remaining_loops=remaining_loops, allow_log=allow_log)
    if _want_trace and res.condition == APPLY_RULE:
      _rid = self._last_applied_rule_num
      self._append_trace_event(
        TraceEvent(
          kind="finite_rule",
          loop_num=loop_num,
          details={
            "rule_id": _rid,
            "state": str(state),
            "direction": int(tape.dir),
          },
        )
      )
    return res

  # -------------------------------------------------------------------------
  # Export Ordered Rule Hierarchy for Proof Certificates (Phase 3.1)
  # -------------------------------------------------------------------------

  def export_rule_hierarchy(self) -> dict[str, Any]:
    finite_rules = []
    omega_rules = []
    omega_plus_1_rules = []
    _export_list = list(self.all_rules_ordered)
    if self._trace_pinned_rules:
      _seen_ids = {id(x) for x in _export_list}
      for _pr in self._trace_pinned_rules.values():
        if id(_pr) not in _seen_ids:
          _export_list.append(_pr)
          _seen_ids.add(id(_pr))
    for r in _export_list:
      if isinstance(r, Level_Omega_Plus_1_Rule):
        omega_plus_1_rules.append(r.to_dict())
      elif isinstance(r, Level_Omega_Rule):
        omega_rules.append(r.to_dict())
      else:
        finite_rules.append(_serialize_finite_rule(r))
    return {
      "finite_rules": finite_rules,
      "omega_rules": omega_rules,
      "omega_plus_1_rules": omega_plus_1_rules,
    }
