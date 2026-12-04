#! /usr/bin/env python3
# Iterated_Quick_Sim.py
# Super Quick_Sim with ordinal-indexed proving power (finite Level n, Level omega
# diagonalization, and Level omega+1 loop synthesis) plus JSON proof certificate export.

from __future__ import annotations

import copy
import json
import math
import optparse
import os
import sys
sys.setrecursionlimit(max(sys.getrecursionlimit(), 25_000))
from pathlib import Path
from optparse import OptionParser
import time
from typing import Any

import Exp_Int
import Halting_Lib
import IO
from IO import StdText
import io_pb2
import TM_Print
from Iterated_Expr import OrdinalLevel, SymbolicFGHExpr, expr_to_dict
from Iterated_Expression import IteratedExprGaveUp
from Macro import Block_Finder, Iterated_Proof_System, Proof_System, Simulator, Tape, Turing_Machine
from NatExpr import approx_and_full_str, approx_str, uparrow_sort_key

IQS_VERSION = "1.0.23"
STRICT_PROVEN_DEFAULT = True


class Iterated_Simulator(Simulator.Simulator):
  # Subclass of Simulator.Simulator that plugs in Iterated_Proof_System and safely
  # handles transfinite SymbolicFGHExpr counts without crashing BigInterval or int eval.

  _share_loop_budget_with_eval = False

  @property
  def total_loops(self) -> int:
    # IQS's loop budget historically counts base/macro/chain/rule/prover loops but
    # not macro-table evaluation loops (those are an implementation detail and vary
    # with table caching). Keep that contract stable for -n/--max-loops and certs.
    return self.num_loops + (self.prover.num_loops if getattr(self, "prover", None) else 0)

  def __init__(
    self,
    machine: Turing_Machine.Turing_Machine,
    options: optparse.Values,
    verbose_prefix: str = "",
    init_tape: bool = True,
    is_base_simulator: bool = True,
  ):
    raw_level = int(getattr(options, "prover_level", Iterated_Proof_System.DEFAULT_PROVER_LEVEL))
    # Initialize parent with prover disabled, then attach Iterated_Proof_System directly
    parent_opts = copy.copy(options)
    parent_opts.prover_level = Proof_System.ProverLevel.NONE
    super().__init__(
      machine=machine,
      options=parent_opts,
      verbose_prefix=verbose_prefix,
      init_tape=init_tape,
      is_base_simulator=is_base_simulator,
    )
    self.options = options
    self.score_is_fallback = False
    if raw_level >= int(Iterated_Proof_System.IteratedProverLevel.BASE):
      self.prover = Iterated_Proof_System.Iterated_Proof_System(
        machine=self.machine,
        options=options,
        verbose_prefix=self.verbose_prefix + "  ",
      )
    else:
      self.prover = None

  _ARITH_FALLBACK_ERRORS = (
    TypeError, ValueError, OverflowError, NotImplementedError,
    Exp_Int.ExpIntException, Exp_Int.ExpIntGaveUp, IteratedExprGaveUp,
  )

  def _update_span(self, delta=None, recompute=False):
    try:
      super()._update_span(delta=delta, recompute=recompute)
    except self._ARITH_FALLBACK_ERRORS:
      # Keep a conservative lower bound instead of silently dropping the update.
      span = self._cur_span
      if isinstance(span, int) and span == 0:
        try:
          span = self.tape.get_macro_size()
        except self._ARITH_FALLBACK_ERRORS:
          return
      try:
        extra = self._backsymbol_extra()
        eff_span = span + extra if extra else span
      except self._ARITH_FALLBACK_ERRORS:
        eff_span = span
      if isinstance(self._max_span, int) and self._max_span == 0:
        self._max_span = eff_span

  @classmethod
  def _safe_sum_terms(cls, terms):
    total = 0
    best_fallback = 0
    best_key = uparrow_sort_key((2, 0, 0))
    for t in terms:
      u = t.uparrow_size_approx if hasattr(t, "uparrow_size_approx") else (2, 0, abs(t) if isinstance(t, (int, float)) else 0)
      k = uparrow_sort_key(u)
      if k > best_key:
        best_key = k
        best_fallback = t
      try:
        total = total + t
      except cls._ARITH_FALLBACK_ERRORS:
        total = best_fallback
    return total

  def get_nonzeros(self):
    try:
      result = super().get_nonzeros()
      self.score_is_fallback |= getattr(self.tape, "score_is_fallback", False)
      return result
    except self._ARITH_FALLBACK_ERRORS:
      self.score_is_fallback = True
      terms = []
      state_val = self.machine.eval_state(self.state)
      if state_val:
        terms.append(state_val)
      for d in range(2):
        for blk in self.tape.tape[d][1:]:
          val = Tape.eval_motif_symbol(blk.symbol, self.machine.eval_symbol)
          if val:
            try:
              terms.append(val * blk.num)
            except self._ARITH_FALLBACK_ERRORS:
              terms.append(blk.num)
      return self._safe_sum_terms(terms)

  def get_span(self):
    try:
      result = super().get_span()
      self.score_is_fallback |= getattr(self.tape, "score_is_fallback", False)
      return result
    except self._ARITH_FALLBACK_ERRORS:
      self.score_is_fallback = True
      terms = []
      for d in range(2):
        for blk in self.tape.tape[d][1:]:
          try:
            terms.append(Tape.motif_block_size(blk.symbol) * blk.num)
          except self._ARITH_FALLBACK_ERRORS:
            terms.append(blk.num)
      if self.state and hasattr(self.state, "back_symbol"):
        terms.append(Turing_Machine.block_size(self.state.back_symbol))
      return self._safe_sum_terms(terms)

  def _ordinal_floor(self) -> int:
    return int(getattr(getattr(self, "prover", None), "max_omega_level", 0) or 0)

  def _rules_by_level(self) -> dict[str, int]:
    by_ordinal = getattr(self.prover, "num_rules_by_ordinal", None) if self.prover else None
    if by_ordinal:
      items = sorted(by_ordinal.items(), key=lambda kv: _ordinal_key(kv[0]), reverse=True)
      return {str(level): count for level, count in items}
    by_level = getattr(self.prover, "num_rules_by_level", {}) if self.prover else {}
    return {str(level): by_level[level] for level in sorted(by_level, reverse=True)}

  def _max_span_str(self) -> str:
    floor = self._ordinal_floor()
    try:
      return approx_and_full_str(
        self.get_max_span(),
        max_chars=100,
        use_big_interval=self.use_big_interval,
        ordinal_floor=floor,
      )
    except Exception:
      return "N/A"

  def print_steps(self):
    print()
    total = int(self.total_loops)
    if total == 0:
      print("Loops: 0")
    else:
      prover_loops = int(self.prover.num_loops) if self.prover else 0
      base_loops = max(
        0, total - self.num_macro_moves - self.num_chain_moves - self.num_rule_moves - prover_loops
      )
      parts = [
        f"{100 * base_loops / total:.0f}% Base",
        f"{100 * self.num_macro_moves / total:.0f}% Macro",
        f"{100 * self.num_chain_moves / total:.0f}% Chain",
      ]
      if self.prover:
        parts.append(f"{100 * prover_loops / total:.0f}% Prover")
        parts.append(f"{100 * self.num_rule_moves / total:.0f}% Rule")
      print(f"Loops: {total:_} ({', '.join(parts)})")
    if self.prover:
      print("Rules proven:", self.prover.num_rules)
      print("FGH iters:", format_iteration_count(getattr(self.prover, "f_omega_iterations", 0)))
      print("Rules by level:", _format_rules_by_level(self._rules_by_level()))
      if getattr(self.prover, "num_meta_diff_rules", 0):
        print("  Meta diff rules (depth > 1):", self.prover.num_meta_diff_rules)
      print("Collatz rules:", self.prover.num_collatz_rules)
      if self.prover.num_duplicate_rules:
        print("Duplicate rules:", self.prover.num_duplicate_rules)
      print("Failed proofs:", self.prover.num_failed_proofs)
      if self.prover.past_configs is not None:
        print(f"Prover num past configs: {len(self.prover.past_configs):_}")
      else:
        print("Prover num past configs: 0")

  def print_self(self):
    self.print_steps()
    print(f"Elapsed time: {time.time() - self.start_time:.3f}s")
    print(self.tape.print_with_state(self.state, use_big_interval=self.use_big_interval))
    print("Max Span:", self._max_span_str())



def format_iteration_count(val: Any) -> str:
  # Formats f_omega iteration counts cleanly, supporting exact ints as well as
  # up-arrow / tetration / FGH symbolic counts (e.g. 3^^83, ~ 10^^83, ~ 10 ↑↑↑ 5, f_ω(4, 4)).
  if isinstance(val, int):
    if abs(val).bit_length() > 4096:
      return f"~10^{abs(val).bit_length() * 0.3010299956639812:,.0f}"
    return str(val)
  if isinstance(val, str):
    return val
  if isinstance(val, SymbolicFGHExpr):
    return val.approx_str()
  # Detect pure power-tower Iterated_Expression like (λx -> b^x)^n (x0) and print as b^^n!
  if type(val).__name__ == "Iterated_Expression":
    step = val.step_expr
    if type(step).__name__ == "ExpInt" and len(step.terms) == 1 and step.const == 0 and step.denom == 1:
      term = step.terms[0]
      _exp = term.exponent
      _is_var = (
        (type(_exp) is type(val.var) and _exp == val.var)
        or (
          type(_exp).__name__ == "Expression"
          and len(getattr(_exp, "terms", ())) == 1
          and getattr(_exp, "const", None) == 0
          and _exp.terms[0].coef == 1
          and len(_exp.terms[0].vars) == 1
          and _exp.terms[0].vars[0].var == val.var
          and _exp.terms[0].vars[0].pow == 1
        )
      )
      if term.coef == 1 and _is_var:
        return f"{term.base}^^{val.num_reps}"
  if hasattr(val, "try_eval"):
    ev = val.try_eval()
    if ev is not None and abs(ev) < 10**10:
      return str(ev)
  try:
    return approx_str(val)
  except Exception:
    u = getattr(val, "uparrow_size_approx", None)
    return f"~ uparrow{u}" if u is not None else "<expr>"


def _ordinal_key(level: Any) -> tuple[int, int]:
  if isinstance(level, int):
    return (0, level)
  return (
    int(getattr(level, "omega_coeff", 0) or 0),
    int(getattr(level, "finite_part", 0) or 0),
  )


def _format_rules_by_level(rules_by_level: dict[str, int]) -> str:
  return "{" + ", ".join(f"{level}: {count:_}" for level, count in rules_by_level.items()) + "}"


def _tm_to_tnf_string(base_machine: Turing_Machine.Simple_Machine) -> str:
  # Directly serialize Simple_Machine.trans_table to standard TNF string.
  return base_machine.ttable_str()


def _format_tape_for_cert(tape: Tape.Chain_Tape, state) -> dict[str, Any]:
  return {
    "state": str(state),
    "direction": int(tape.dir),
    "left": [{"symbol": str(b.symbol), "count": expr_to_dict(b.num)} for b in tape.tape[0]],
    "right": [{"symbol": str(b.symbol), "count": expr_to_dict(b.num)} for b in tape.tape[1]],
  }


def _cert_macro_config(sim: "Iterated_Simulator", block_size: int, backsymbol: bool, init_state: int) -> dict[str, Any]:
  opts = getattr(sim, "options", None)
  legacy_zero = bool(getattr(opts, "exp_zero_exponents", True))
  zero_start = bool(getattr(opts, "zero_exponents_start", legacy_zero))
  zero_end = bool(getattr(opts, "zero_exponents_end", legacy_zero))
  mod_iterated = bool(getattr(opts, "mod_iterated", getattr(opts, "exp_mod_iterated", True)))
  return {
    "block_size": int(block_size),
    "backsymbol": bool(backsymbol),
    "init_state": int(init_state),
    "prover_level": int(getattr(opts, "prover_level", Iterated_Proof_System.MAX_PROVER_LEVEL)),
    "motif_rle": bool(getattr(opts, "motif_rle", getattr(sim.tape, "motif_rle", False))),
    "strict_proven": bool(getattr(opts, "strict_proven", False)),
    "zero_exponents_start": zero_start,
    "zero_exponents_end": zero_end,
    "mod_iterated": mod_iterated,
    # Legacy keys keep older verifiers and fixtures readable; mirror the effective values.
    "exp_zero_exponents": zero_end,
    "exp_mod_iterated": mod_iterated,
    "inductive": bool(getattr(opts, "inductive", True)),
  }


def build_proof_certificate(
  base_machine: Turing_Machine.Simple_Machine,
  sim: Iterated_Simulator,
  block_size: int,
  backsymbol: bool,
  tm_tnf_override: str | None = None,
) -> dict[str, Any]:
  # Export self-contained Phase 3.1 JSON proof certificate.
  tnf = tm_tnf_override or _tm_to_tnf_string(base_machine)
  status_map = {
    Turing_Machine.HALT: "HALT",
    Turing_Machine.UNDEFINED: "UNDEFINED",
    Turing_Machine.INF_REPEAT: "INF_REPEAT",
    Turing_Machine.RUNNING: "RUNNING",
    Turing_Machine.OVER_LOOPS: "OVER_LOOPS",
    Turing_Machine.EXPRESSION_TOO_COMPLEX: "EXPRESSION_TOO_COMPLEX",
  }
  status = status_map.get(sim.op_state, str(sim.op_state))

  rule_hierarchy = sim.prover.export_rule_hierarchy() if sim.prover else {
    "finite_rules": [],
    "omega_rules": [],
    "omega_plus_1_rules": [],
  }

  import verify_cert as _vc
  _, _, _raw_table = _vc.parse_tnf(tnf)
  _init_st = int(getattr(base_machine, "init_state", 0))
  _has_prover_events = bool(sim.prover and getattr(sim.prover, "trace_events", None))
  if sim.op_state in (Turing_Machine.HALT, Turing_Machine.UNDEFINED) and not _has_prover_events:
    _ev_steps = Exp_Int.try_eval(sim.step_num) if sim.step_num is not None else None
    _concrete_cap = max(
      64,
      min(
        100_000,
        _ev_steps if isinstance(_ev_steps, int) and _ev_steps > 0 else max(64, sim.num_loops * max(1, block_size) * 64),
      ),
    )
  else:
    _concrete_cap = 64
  _end_tape, _end_head, _end_state, _, _actual_steps = _vc.simulate_raw_steps_counted(_raw_table, {}, 0, _init_st, _concrete_cap)
  _concrete_ev = {
    "kind": "concrete_segment",
    "loop_num": 0,
    "start_tape": {},
    "start_head": 0,
    "start_state": _init_st,
    "num_steps": int(_actual_steps),
    "end_tape": {str(k): int(v) for k, v in _end_tape.items()},
    "end_head": int(_end_head),
    "end_state": int(_end_state),
  }
  trace = [_concrete_ev] + ([ev.to_dict() for ev in getattr(sim.prover, "trace_events", [])] if sim.prover else [])
  trace.append({
    "kind": "terminal",
    "loop_num": sim.num_loops,
    "status": status,
    "final_config": _format_tape_for_cert(sim.tape, sim.state),
  })

  return {
    "schema_version": "1.0",
    "prover": "Iterated_Quick_Sim",
    "prover_version": IQS_VERSION,
    "tm_tnf": tnf,
    "num_states": int(base_machine.num_states),
    "num_symbols": int(base_machine.num_symbols),
    "macro_config": _cert_macro_config(sim, block_size, backsymbol, _init_st),
    "outcome": {
      "status": status,
      "total_loops": int(sim.total_loops),
      "outer_loops": int(sim.num_loops),
      "prover_loops": int(sim.prover.num_loops) if sim.prover else 0,
      "nonzeros": expr_to_dict(sim.get_nonzeros()),
      "span": expr_to_dict(sim.get_span()),
      "steps": expr_to_dict(sim.step_num) if sim.compute_steps and sim.step_num is not None else None,
      **({"inf_reason": io_pb2.InfReason.Name(sim.inf_reason)} if sim.op_state == Turing_Machine.INF_REPEAT else {}),
    },
    "trace_truncated": bool(
      sim.prover and (getattr(sim.prover, "trace_truncated", False) or getattr(sim.prover, "_rules_truncated", False))
    ),
    "rules": rule_hierarchy,
    "execution_trace": trace,
  }


def create_default_iterated_options(prover_level: int = int(Iterated_Proof_System.MAX_PROVER_LEVEL)) -> optparse.Values:
  parser = OptionParser()
  Simulator.add_option_group(parser, default_prover_level=Proof_System.MAX_PROVER_LEVEL)
  Block_Finder.add_option_group(parser)
  opts, _ = parser.parse_args([])
  opts.prover_level = prover_level
  opts.record_trace = True
  opts.quiet = True
  opts.verbose = False
  opts.verbose_prover = False
  opts.verbose_simulator = False
  opts.verbose_block_finder = False
  opts.print_rules = False
  opts.max_loops = 10_000
  opts.bf_loops = 10_000
  opts.print_time = 5.0
  opts.time_limit = 0.0
  opts.freeze_prover = False
  opts.max_print_chars = 300
  opts.latex = False
  opts.manual = False
  opts.print_macro_ttable = False
  opts.compute_steps = False
  opts.export_cert = None
  opts.export_partial_cert = False
  opts.auto_block_size = False
  opts.motif_rle = False
  opts.inductive = True
  opts.strict_proven = STRICT_PROVEN_DEFAULT
  opts.stall_loops = 1_500
  opts.probe_loops = 80_000
  opts.max_exp_depth = 2000
  opts.max_exp_terms = 100_000
  opts.no_exp_zero_exponents = False
  opts.no_exp_mod_iterated = False
  opts.exp_zero_exponents = False
  opts.exp_mod_iterated = False
  opts.print_final = True
  opts.json_output = False
  return opts


def run_iterated_sim(
  base_machine: Turing_Machine.Simple_Machine,
  block_size: int | None,
  back: bool,
  options: optparse.Values,
  tm_tnf_override: str | None = None,
) -> tuple[Iterated_Simulator, dict[str, Any]]:
  # Scoped management of global arithmetic flags so runs never leak state
  import Iterated_Expression as _IE
  import Algebraic_Expression as _AE
  _prev_allow_mod = _IE.ALLOW_MOD_ITERATED
  _prev_allow_add = Exp_Int.ALLOW_ADD
  _prev_allow_mul = Exp_Int.ALLOW_MUL
  _prev_max_depth = Exp_Int.MAX_DEPTH
  _prev_max_terms = Exp_Int.MAX_TERMS
  _explicit = bool(getattr(options, "_explicit_features", None))
  _legacy_mod = getattr(options, "exp_mod_iterated", None)
  if _explicit or _legacy_mod is None:
    _want_mod = bool(getattr(options, "mod_iterated", False))
  else:
    _want_mod = bool(_legacy_mod) and not getattr(options, "no_exp_mod_iterated", False)
  sim_opts = copy.copy(options)
  sim_opts.exp_mod_iterated = _want_mod
  sim_opts.mod_iterated = _want_mod
  _legacy_zero = getattr(options, "exp_zero_exponents", None)
  if _legacy_zero is not None and not _explicit:
    sim_opts.zero_exponents_start = bool(_legacy_zero)
    sim_opts.zero_exponents_end = bool(_legacy_zero)
  use_big_interval = getattr(sim_opts, "use_big_interval", True)
  time_limit = float(getattr(sim_opts, "time_limit", 0.0) or 0.0)
  run_t0 = time.monotonic()

  try:
    if getattr(sim_opts, "max_exp_depth", None):
      Exp_Int.MAX_DEPTH = int(sim_opts.max_exp_depth)
    if getattr(sim_opts, "max_exp_terms", None):
      Exp_Int.MAX_TERMS = int(sim_opts.max_exp_terms)
    _IE.ALLOW_MOD_ITERATED = _want_mod

    # Construct macro machine
    machine = base_machine
    if not block_size and getattr(sim_opts, "auto_block_size", False):
      from Macro.Inductive_Engine import select_best_block_size
      block_size = select_best_block_size(machine, sim_opts)
    if not block_size:
      bf_info = io_pb2.BlockFinderInfo()
      bf_info.parameters.compression_search_loops = sim_opts.bf_loops
      bf_info.parameters.mult_sim_loops = sim_opts.bf_loops
      bf_info.parameters.max_block_mult = getattr(sim_opts, "max_block_mult", 1)
      bf_info.parameters.block_mult = getattr(sim_opts, "block_mult", 1)
      bf_info.parameters.max_block_size = 0
      Block_Finder.block_finder(machine, sim_opts, bf_info.parameters, bf_info.result)
      block_size = bf_info.result.best_block_size or 1
    if not block_size or block_size < 1:
      block_size = 1

    if block_size != 1:
      machine = Turing_Machine.Block_Macro_Machine(machine, block_size)
    if back:
      machine = Turing_Machine.Backsymbol_Macro_Machine(machine)

    _AE.Variable.num_vars = 0
    Tape.Chain_Tape.num_copies = 0
    sim = Iterated_Simulator(machine, sim_opts)
    sim.structural_lemmas = []
    sim.timed_out = False
    sim.elapsed_sec = 0.0
    sim.use_big_interval = False

    use_inductive = (
      getattr(sim_opts, "inductive", True)
      and not getattr(sim_opts, "strict_proven", False)
      and sim.prover is not None
      and getattr(sim.prover, "iterated_prover_level", 0) >= Iterated_Proof_System.IteratedProverLevel.OMEGA
    )
    ind_prover = None
    seen_giant: dict[tuple, tuple[int, int, Any, Tape.Chain_Tape]] = {}
    stall_loops = getattr(sim_opts, "stall_loops", 1_500)
    if use_inductive:
      from Macro.Inductive_Engine import StructuralLemmaProver
      ind_prover = StructuralLemmaProver(
        machine,
        sim_opts,
        probe_max_loops=getattr(sim_opts, "probe_loops", 80_000),
        verbose=getattr(sim_opts, "verbose", False),
      )

    def _check_structural_induction() -> None:
      if ind_prover is None or sim.op_state != Turing_Machine.RUNNING or sim.prover is None:
        return
      # Only intervene when no Level-(omega+1) rule is already driving the machine
      if getattr(sim.prover, "omega_plus_1_rules", None):
        return
      if len(sim.tape.tape[0]) + len(sim.tape.tape[1]) <= 14:
        cands = ind_prover._find_giant_candidate_blocks(sim.tape)
        if cands:
          s, i, sym, _ = cands[0]
          if isinstance(sym, Tape.Motif_Symbol):
            gkey = (s, i, sym)
            if gkey not in seen_giant:
              seen_giant[gkey] = (sim.num_loops, sim.prover._omega_app_count, sim.state, sim.tape.copy())
      if seen_giant and sim.num_loops % 100 == 0:
        for gkey, (first_loop, first_om, snap_state, snap_tape) in list(seen_giant.items()):
          if sim.num_loops - first_loop >= stall_loops:
            # Only trigger if Level-omega is not already rapidly consuming the block
            if sim.prover._omega_app_count - first_om <= 2:
              saved_state, saved_tape, saved_dir = sim.state, sim.tape, sim.dir
              sim.state, sim.tape, sim.dir = snap_state, snap_tape.copy(), snap_tape.dir
              lemma = ind_prover.try_induce_step(sim)
              if lemma is not None:
                sim.structural_lemmas.append(lemma)
                if len(sim.structural_lemmas) > 512:
                  del sim.structural_lemmas[:-512]
                seen_giant.clear()
                return
              sim.state, sim.tape, sim.dir = saved_state, saved_tape, saved_dir
            del seen_giant[gkey]

    if sim_opts.quiet or sim_opts.verbose:
      if sim_opts.verbose:
        sim.verbose_print()
      while sim.op_state == Turing_Machine.RUNNING and (sim_opts.max_loops == 0 or sim.total_loops < sim_opts.max_loops):
        if time_limit > 0 and (time.monotonic() - run_t0) >= time_limit:
          sim.timed_out = True
          break
        sim.step(max_loops=sim_opts.max_loops)
        _check_structural_induction()
    else:
      last_print_time = time.time()
      while sim.op_state == Turing_Machine.RUNNING and (sim_opts.max_loops == 0 or sim.total_loops < sim_opts.max_loops):
        if time_limit > 0 and (time.monotonic() - run_t0) >= time_limit:
          sim.timed_out = True
          break
        sim.step(max_loops=sim_opts.max_loops)
        _check_structural_induction()
        if sim.num_loops % 1_000 == 0 or sim.op_state != Turing_Machine.RUNNING:
          cur_time = time.time()
          if cur_time - last_print_time >= sim_opts.print_time:
            sim.use_big_interval = use_big_interval
            sim.print_self()
            sim.use_big_interval = False
            last_print_time = cur_time
            if sim_opts.freeze_prover and sim.prover:
              sim.prover.frozen = True
  finally:
    _IE.ALLOW_MOD_ITERATED = _prev_allow_mod
    Exp_Int.ALLOW_ADD = _prev_allow_add
    Exp_Int.ALLOW_MUL = _prev_allow_mul
    Exp_Int.MAX_DEPTH = _prev_max_depth
    Exp_Int.MAX_TERMS = _prev_max_terms
  sim.elapsed_sec = time.monotonic() - run_t0
  sim.use_big_interval = use_big_interval
  if not getattr(sim_opts, "json_output", False) and (not sim_opts.quiet or getattr(sim_opts, "print_final", True)):
    sim.print_self()

  export_path = getattr(options, "export_cert", None)
  is_decided = sim.op_state in (Turing_Machine.HALT, Turing_Machine.INF_REPEAT, Turing_Machine.UNDEFINED)
  allow_partial = getattr(options, "export_partial_cert", False)
  should_build_cert = (export_path and (is_decided or allow_partial)) or (
    not export_path and getattr(options, "record_trace", False)
  )
  cert = (
    build_proof_certificate(base_machine, sim, block_size, back, tm_tnf_override=tm_tnf_override)
    if should_build_cert
    else {}
  )
  if export_path:
    if not is_decided and not allow_partial:
      print(
        f"Note: run ended undecided ({sim.op_state}); certificate not written to {export_path}. "
        "Pass --export-partial-cert to export a partial certificate.",
        file=sys.stderr,
      )
    if is_decided or allow_partial:
      with open(export_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)
      if not options.quiet:
        print(f"Exported proof certificate to {export_path}")
    elif not options.quiet:
      print(f"Skipping --export-cert: run did not reach a decided outcome ({sim.op_state}). Pass --export-partial-cert to export anyway.")
  return sim, cert


_LEVEL_NAME_MAP = {
  "none": 0,
  "base": 1,
  "exp": 2,
  "iterated": 3,
  "omega": 4,
  "w": 4,
  "omega+1": 5,
  "w+1": 5,
  "max": int(Iterated_Proof_System.MAX_PROVER_LEVEL),
}


def _parse_iterated_prover_level(option, opt_str, value, parser):
  norm = value.strip().lower()
  if norm in _LEVEL_NAME_MAP:
    parser.values.prover_level = _LEVEL_NAME_MAP[norm]
    parser.values._iterated_level_explicit = True
    return
  try:
    lvl = int(norm)
  except ValueError:
    raise optparse.OptionValueError(
      f"Invalid prover level {value!r}: expected 0-{int(Iterated_Proof_System.MAX_PROVER_LEVEL)}, "
      f"'none', 'base', 'exp', 'iterated', 'omega', 'omega+1', or 'max'."
    )
  if not (0 <= lvl <= int(Iterated_Proof_System.MAX_PROVER_LEVEL)):
    raise optparse.OptionValueError(
      f"Invalid prover level {value!r}: expected 0-{int(Iterated_Proof_System.MAX_PROVER_LEVEL)} or 'max'."
    )
  parser.values.prover_level = lvl
  parser.values._iterated_level_explicit = True


def main():
  # Deep finite power towers (e.g. nested 10^^ counters) recurse once per level
  # inside approx_str; the default 1000 is too low for multi-million-loop runs.
  sys.setrecursionlimit(max(sys.getrecursionlimit(), 100_000))
  for _stream in (sys.stdout, sys.stderr):
    if hasattr(_stream, "reconfigure"):
      try:
        _stream.reconfigure(encoding="utf-8", errors="strict")
      except Exception:
        try:
          _stream.reconfigure(errors="replace")
        except Exception:
          pass
  usage = "usage: %prog [options] tm"
  parser = OptionParser(usage=usage)
  parser.add_option("-q", "--quiet", action="store_true", help="Brief output")
  parser.add_option("-v", "--verbose", action="store_true", help="Verbose simulator and prover output")
  parser.add_option("--version", action="store_true", default=False, help="Print IQS version and exit")
  parser.add_option("--json", dest="json_output", action="store_true", default=False, help="Emit machine-readable JSON summary to stdout")
  parser.add_option("--time-limit", type=float, default=0.0, help="Wall-clock time limit in seconds (0=unlimited). [Default: %default]")
  parser.add_option("--max-loops", type=int, default=200_000, help="Maximum loops (0=unlimited). [Default: %default]")
  parser.add_option("--bf-loops", type=int, default=10_000, help="Block Finder loops. [Default: %default]")
  parser.add_option("--freeze-prover", action="store_true", help="Freeze prover after first print")
  parser.add_option("--start-state", "-s", default="A", help="Override start state [Default: %default]")
  parser.add_option("--max-steps-in-block", type=int, default=1_000_000,
                    help="Deprecated and ignored (upstream removed per-symbol base-step caps); use --max-loops.")
  parser.add_option("--max-steps-in-backsymbol", type=int, default=1_000,
                    help="Deprecated and ignored (upstream removed per-symbol base-step caps); use --max-loops.")
  parser.add_option("--print-time", type=float, default=5.0)
  parser.add_option("--max-print-chars", type=int, default=300)
  parser.add_option("--latex", action="store_true", help="Also print the nonzero score as a LaTeX formula when it is an ExpInt")
  parser.add_option("--export-cert", type="string", default=None, help="Export JSON proof certificate to path (decided outcomes only)")
  parser.add_option("--export-partial-cert", action="store_true", default=False, help="Allow --export-cert to write partial/undecided runs")
  parser.add_option("--max-exp-depth", type=int, default=2000, help="Max nested ExpInt tower depth [Default: %default]")
  parser.add_option("--max-exp-terms", type=int, default=100_000, help="Max recursive ExpInt terms before EXPRESSION_TOO_COMPLEX [Default: %default]")
  parser.add_option("--no-exp-zero-exponents", action="store_true", default=False, help="Disable zero-exponent rule proving")
  parser.add_option("--no-exp-mod-iterated", action="store_true", default=False, help="Disable modular iterated-expression reduction")
  parser.add_option("--motif-rle", action="store_true", default=True, help="Enable multi-block motif RLE compression (A B C)^N on Chain_Tape [Default: on]")
  parser.add_option("--no-motif-rle", dest="motif_rle", action="store_false", help="Disable multi-block motif RLE compression")
  parser.add_option("--inductive", action="store_true", default=True, help="Enable 1.0.14 structural-induction lemma prover [Default: on]")
  parser.add_option("--no-inductive", dest="inductive", action="store_false", help="Disable structural-induction lemma prover")
  parser.add_option("--strict-proven", action="store_true", default=STRICT_PROVEN_DEFAULT, help="Reject unproved heuristic Level-omega rules (only PROVEN_BY_INDUCTION) [Default: on]")
  parser.add_option("--no-strict-proven", dest="strict_proven", action="store_false", help="Allow heuristic extrapolation for candidate hunting (legacy behavior)")
  parser.add_option("--stall-loops", type=int, default=1_500, help="Stall loops before structural induction probes a giant block [Default: %default]")
  parser.add_option("--probe-loops", type=int, default=80_000, help="Loop budget per structural induction witness probe [Default: %default]")
  parser.add_option("--auto-block-size", action="store_true", default=True, help="Auto-select best macro block size when -n is omitted [Default: on]")
  parser.add_option("--no-auto-block-size", dest="auto_block_size", action="store_false", help="Use legacy Block_Finder instead of ordinal auto-block-size")
  parser.add_option(
    "--iterated-level",
    type="string",
    action="callback",
    callback=_parse_iterated_prover_level,
    default=int(Iterated_Proof_System.MAX_PROVER_LEVEL),
    help="Ordinal prover level (0=none, 1=base, 2=exp, 3=iterated, 4=omega, 5/max=omega+1).",
  )

  Simulator.add_option_group(parser, default_prover_level=Proof_System.MAX_PROVER_LEVEL)
  Block_Finder.add_option_group(parser)

  options, args = parser.parse_args()
  if options.version:
    print(f"Iterated_Quick_Sim {IQS_VERSION}")
    return 0
  if options.json_output:
    options.quiet = True
    options.print_final = False
  options.record_trace = bool(options.export_cert)
  options.verbose_block_finder = not options.quiet
  if options.quiet:
    options.verbose_simulator = False
    options.verbose_prover = False
  elif options.verbose:
    options.verbose_simulator = True
    options.verbose_prover = True

  if len(args) == 0:
    parser.error("Must provide a machine file or TNF string")
  if len(args) > 1:
    parser.error(f"Expected exactly 1 machine file or TNF string, got {len(args)}: {args!r}")

  # Default to OMEGA_PLUS_1 only when neither --iterated-level nor --prover-level was explicitly set.
  explicit_il = getattr(options, "_iterated_level_explicit", False)
  _ps = Proof_System._PROVER_LEVEL_PARSE_STATE.get(id(options), {})
  explicit_pl = bool(_ps.get("used_level") or _ps.get("used_deprecated"))
  if not explicit_il and not explicit_pl and getattr(options, "prover_level", None) == Proof_System.MAX_PROVER_LEVEL:
    options.prover_level = int(Iterated_Proof_System.MAX_PROVER_LEVEL)

  if options.max_loops is not None and int(options.max_loops) < 0:
    parser.error(f"--max-loops must be >= 0 (got {options.max_loops})")
  if options.bf_loops is not None and int(options.bf_loops) < 0:
    parser.error(f"--bf-loops must be >= 0 (got {options.bf_loops})")
  if options.max_steps_in_block is not None and int(options.max_steps_in_block) <= 0:
    parser.error(f"--max-steps-in-block must be > 0 (got {options.max_steps_in_block})")
  if options.max_steps_in_backsymbol is not None and int(options.max_steps_in_backsymbol) <= 0:
    parser.error(f"--max-steps-in-backsymbol must be > 0 (got {options.max_steps_in_backsymbol})")
  if options.stall_loops is not None and int(options.stall_loops) <= 0:
    parser.error(f"--stall-loops must be > 0 (got {options.stall_loops})")
  if options.probe_loops is not None and int(options.probe_loops) <= 0:
    parser.error(f"--probe-loops must be > 0 (got {options.probe_loops})")
  if getattr(options, "time_limit", 0.0) is not None:
    _tl = float(options.time_limit)
    if not math.isfinite(_tl) or _tl < 0.0:
      parser.error(f"--time-limit must be a finite number >= 0 (got {options.time_limit})")
  if getattr(options, "max_exp_depth", None) is not None and int(options.max_exp_depth) <= 0:
    parser.error(f"--max-exp-depth must be > 0 (got {options.max_exp_depth})")
  if getattr(options, "max_exp_terms", None) is not None and int(options.max_exp_terms) <= 0:
    parser.error(f"--max-exp-terms must be > 0 (got {options.max_exp_terms})")
  if options.block_size is not None and int(options.block_size) < 1:
    parser.error(f"--block-size must be >= 1 (got {options.block_size}); omit -n/--block-size to use automatic block size")
  _EXP_CONFLICT_MAP = {
    "exp_zero_exponents": ("exp_zero_exponents", True),
    "no_exp_zero_exponents": ("exp_zero_exponents", False),
    # Features' deprecated --exp-zero-exponents alias (sets zero_exponents_start).
    "zero_exponents_start": ("exp_zero_exponents", True),
    "exp_mod_iterated": ("exp_mod_iterated", True),
    "no_exp_mod_iterated": ("exp_mod_iterated", False),
  }
  # Deprecated Feature callbacks have dest=None, so match their flag strings directly.
  _EXP_CONFLICT_FLAGS = {
    "--exp-zero-exponents": ("exp_zero_exponents", True),
    "--exp-zero-exponents-start": ("exp_zero_exponents", True),
    "--exp-mod-iterated": ("exp_mod_iterated", True),
  }
  _seen_dest_vals: dict[str, set[bool]] = {}
  for _tok in sys.argv[1:]:
    if _tok == "--":
      break
    if not _tok.startswith("--"):
      continue
    _opt_str = _tok.split("=", 1)[0]
    _matches = [o for o in parser._long_opt if o.startswith(_opt_str)]
    _opt_obj = None
    if _opt_str in parser._long_opt:
      _opt_obj = parser._long_opt[_opt_str]
    elif len(_matches) == 1:
      _opt_obj = parser._long_opt[_matches[0]]
    if _opt_str in _EXP_CONFLICT_FLAGS:
      _cdest, _cval = _EXP_CONFLICT_FLAGS[_opt_str]
      _seen_dest_vals.setdefault(_cdest, set()).add(_cval)
    elif _opt_obj is not None:
      if _opt_obj.dest in _EXP_CONFLICT_MAP:
        _cdest, _cval = _EXP_CONFLICT_MAP[_opt_obj.dest]
        _seen_dest_vals.setdefault(_cdest, set()).add(_cval)
      elif _opt_obj.dest in ("motif_rle", "auto_block_size", "inductive") and _opt_obj.action in ("store_true", "store_false"):
        _seen_dest_vals.setdefault(_opt_obj.dest, set()).add(_opt_obj.action == "store_true")
  for _dest, _vals in _seen_dest_vals.items():
    if len(_vals) > 1:
      _flag_name = _dest.replace("_", "-")
      parser.error(f"Conflicting flags: cannot specify both --{_flag_name} and --no-{_flag_name}")

  if options.max_steps_in_block != 1_000_000 or options.max_steps_in_backsymbol != 1_000:
    print(
      "Warning: --max-steps-in-block/--max-steps-in-backsymbol are deprecated and ignored; "
      "use --max-loops for the overall loop budget.",
      file=sys.stderr,
    )

  tm_arg = args[0].strip()
  if not tm_arg:
    parser.error("Machine argument cannot be empty; provide a TNF string or path to a machine file")
  try:
    if any(ch in tm_arg for ch in ("\t", "\n", "\r")):
      raise ValueError(f"Invalid machine argument (contains control whitespace): {tm_arg!r}")
    if os.path.isfile(tm_arg):
      machine = IO.load_tm(Path(tm_arg), 0)
    elif ":" in tm_arg and tm_arg.rsplit(":", 1)[1].isdigit() and os.path.isfile(tm_arg.rsplit(":", 1)[0]):
      fname, rec = tm_arg.rsplit(":", 1)
      machine = IO.load_tm(Path(fname), int(rec))
    else:
      if "_" in tm_arg and all(c.isalnum() or c in "_-" for c in tm_arg) and any(c.islower() for c in tm_arg):
        raise ValueError("TNF transitions must use uppercase directions (L/R/S) and state letters (A-Z)")
      machine = IO.get_tm(tm_arg)
  except (ValueError, FileNotFoundError, OSError, AssertionError) as exc:
    parser.error(f"Invalid machine argument {tm_arg!r}: {exc}")
  st_raw = str(options.start_state).strip().upper()
  if len(st_raw) != 1 or not ("A" <= st_raw <= "Z"):
    parser.error(f"Invalid --start-state {options.start_state!r}: expected single state letter A-Z")
  start_state = ord(st_raw) - ord("A")
  if not (0 <= start_state < machine.num_states):
    parser.error(f"--start-state {st_raw!r} out of range for {machine.num_states}-state TM")
  machine.init_state = Turing_Machine.Simple_Machine_State(start_state)

  if not options.quiet and not options.json_output:
    if machine.num_states <= 10 and machine.num_symbols <= 10:
      print()
      print(TM_Print.tm_to_markdown(machine))
    print(machine.ttable_str())
    print()

  if getattr(options, "max_exp_depth", None):
    Exp_Int.MAX_DEPTH = int(options.max_exp_depth)
  if getattr(options, "max_exp_terms", None):
    Exp_Int.MAX_TERMS = int(options.max_exp_terms)

  # Enable zero-exponent and modular iterated-expression support by default for Level >= 3
  # unless explicitly disabled via --no-exp-zero-exponents / --no-exp-mod-iterated.
  # A -F/--feature choice is explicit and is never overwritten by these defaults.
  options._features_explicit = bool(getattr(options, "_explicit_features", None))
  if getattr(options, "prover_level", 0) >= 3:
    _explicit = getattr(options, "_explicit_features", set())
    _zero_default = not getattr(options, "no_exp_zero_exponents", False)
    _mod_default = not getattr(options, "no_exp_mod_iterated", False)
    if "zero_exponents_start" not in _explicit:
      options.zero_exponents_start = _zero_default
    if "zero_exponents_end" not in _explicit:
      options.zero_exponents_end = _zero_default
    if "mod_iterated" not in _explicit:
      options.mod_iterated = _mod_default

  sim, _ = run_iterated_sim(machine, options.block_size, options.backsymbol, options)

  # Reconcile heuristic counts across both sim and sim.prover (Bug #1 fix)
  heur_om = heur_w1 = heur_struct = heur_comp = total_heur = 0
  if sim.prover:
    heur_om = sum(1 for r in getattr(sim.prover, "omega_rules", []) if getattr(r, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(r, "num_uses", 0) > 0)
    heur_w1 = sum(1 for r in getattr(sim.prover, "omega_plus_1_rules", []) if getattr(r, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(r, "num_uses", 0) > 0)
    seen_sl = {}
    for l in list(getattr(sim, "structural_lemmas", [])) + list(getattr(sim.prover, "structural_lemmas", [])):
      seen_sl[id(l)] = l
    heur_struct = sum(1 for l in seen_sl.values() if getattr(l, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(l, "num_uses", 0) > 0)
    heur_comp = int(getattr(sim.prover, "_compositional_app_count", 0))
    total_heur = heur_om + heur_w1 + heur_struct + heur_comp

  if sim.op_state in (Turing_Machine.HALT, Turing_Machine.UNDEFINED):
    status_name = "HALT" if sim.op_state == Turing_Machine.HALT else "UNDEFINED"
    exit_code = 0
  elif getattr(sim, "timed_out", False):
    status_name = "OVER_TIME"
    exit_code = 7
  elif sim.op_state == Turing_Machine.INF_REPEAT:
    status_name = "INF_REPEAT"
    exit_code = 6
  elif sim.op_state == Turing_Machine.EXPRESSION_TOO_COMPLEX:
    status_name = "EXPRESSION_TOO_COMPLEX"
    exit_code = 4
  elif (
    sim.op_state in (Turing_Machine.OVER_LOOPS, Turing_Machine.RUNNING)
    or (options.max_loops and sim.total_loops >= options.max_loops)
  ):
    status_name = "OVER_LOOPS"
    exit_code = 3
  else:
    status_name = str(sim.op_state)
    exit_code = 1

  # Monotone ordinal floor: the deepest integer level the prover actually applied.
  # A score must never print an f_ω index below it (f_k of a level-L value stays level L).
  ordinal_floor = int(getattr(getattr(sim, "prover", None), "max_omega_level", 0) or 0)
  # A deep transfinite run's level can have millions of digits.  Emitting it as a
  # JSON number expands the whole decimal form (memory + file size); keep the
  # exact int only while it is small, otherwise report its magnitude.
  if ordinal_floor.bit_length() > 4096:
    _floor_out = f"~10^{ordinal_floor.bit_length() * 0.3010299956639812:,.0f}"
  else:
    _floor_out = ordinal_floor

  if getattr(options, "json_output", False):
    nz_val = sim.get_nonzeros()
    sp_val = sim.get_span()
    _steps_ev = Exp_Int.try_eval(sim.step_num) if (sim.compute_steps and sim.step_num is not None) else None
    _steps_exact = int(_steps_ev) if (_steps_ev is not None and abs(int(_steps_ev)) < 10**100) else None
    summary = {
      "version": IQS_VERSION,
      "tm_tnf": _tm_to_tnf_string(machine),
      "status": status_name,
      "exit_code": exit_code,
      "elapsed_sec": round(getattr(sim, "elapsed_sec", 0.0), 4),
      "total_loops": int(sim.total_loops),
      "outer_loops": int(sim.num_loops),
      "prover_loops": int(sim.prover.num_loops) if sim.prover else 0,
      "compute_steps": bool(sim.compute_steps),
      "steps": approx_str(sim.step_num) if (sim.compute_steps and sim.step_num is not None) else None,
      "steps_exact": _steps_exact,
      "nonzeros": approx_str(nz_val, ordinal_floor=ordinal_floor),
      "omega_level_floor": _floor_out,
      "span": approx_str(sp_val, ordinal_floor=ordinal_floor),
      "score_exact": not bool(getattr(sim, "score_is_fallback", False)),
      "trace_truncated": bool(sim.prover and (getattr(sim.prover, "trace_truncated", False) or getattr(sim.prover, "_rules_truncated", False))),
      "rules_proven": int(sim.prover.num_rules) if sim.prover else 0,
      "omega_rules": len(getattr(sim.prover, "omega_rules", [])) if sim.prover else 0,
      "omega_plus_1_rules": len(getattr(sim.prover, "omega_plus_1_rules", [])) if sim.prover else 0,
      "structural_lemmas": len(seen_sl) if sim.prover else len(getattr(sim, "structural_lemmas", [])),
      "proof_classification": (
        "FORMAL_INDUCTIVE_PROOF" if total_heur == 0 else "HEURISTIC_EXTRAPOLATION"
      ) if status_name in ("HALT", "UNDEFINED", "INF_REPEAT") else "UNDECIDED",
      "heuristic_breakdown": {"total": total_heur, "omega": heur_om, "omega_plus_1": heur_w1, "structural": heur_struct, "compositional": heur_comp},
    }
    if sim.op_state == Turing_Machine.INF_REPEAT:
      summary["inf_reason"] = io_pb2.InfReason.Name(sim.inf_reason)
    print(json.dumps(summary, ensure_ascii=True))
    return exit_code

  print()
  if sim.op_state in (Turing_Machine.HALT, Turing_Machine.UNDEFINED):
    if sim.op_state == Turing_Machine.HALT:
      print("Turing Machine Halted")
    else:
      print("Turing Machine reached Undefined transition")
      if sim.op_details:
        print("State: ", sim.op_details[0][1])
        print("Symbol:", sim.op_details[0][0])
    print("Nonzeros:", approx_and_full_str(sim.get_nonzeros(), max_chars=options.max_print_chars, ordinal_floor=ordinal_floor))
    print("Max Span:", approx_and_full_str(sim.get_max_span(), max_chars=options.max_print_chars, ordinal_floor=ordinal_floor))
    if getattr(options, "latex", False):
      _nz_tex = sim.get_nonzeros()
      _nz_repr = str(_nz_tex)
      _compact_tex = (
        isinstance(_nz_tex, (int, Exp_Int.ExpInt, Exp_Int.ExpTerm))
        and len(_nz_repr) <= 300
        and "λ" not in _nz_repr
      )
      if _compact_tex:
        print()
        print(Exp_Int.tex_formula(_nz_tex))
      else:
        print(f"% --latex: no compact LaTeX form for this symbolic score; approximate score: {approx_str(_nz_tex, ordinal_floor=ordinal_floor)}")
    if sim.prover:
      if total_heur == 0:
        print("Proof classification: FORMAL_INDUCTIVE_PROOF (total=0: omega=0, omega+1=0, structural=0, compositional=0)")
      else:
        print(
          f"Proof classification: HEURISTIC_EXTRAPOLATION "
          f"(total={total_heur}: omega={heur_om}, omega+1={heur_w1}, structural={heur_struct}, compositional={heur_comp}; "
          f"omit --no-strict-proven for formal proofs only)"
        )
    return 0
  elif getattr(sim, "timed_out", False):
    print(f"Wall-clock time limit ({options.time_limit}s) reached after {sim.total_loops} loops")
    return 7
  elif sim.op_state == Turing_Machine.INF_REPEAT:
    print("Turing Machine proven Infinite")
    print("Reason:", io_pb2.InfReason.Name(sim.inf_reason))
    return 6
  elif sim.op_state == Turing_Machine.EXPRESSION_TOO_COMPLEX:
    print("Expression too complex")
    print("Info:", sim.op_details[0] if sim.op_details else "")
    return 4
  elif sim.op_state == Turing_Machine.OVER_LOOPS:
    delta_loop, remaining_loops = sim.op_details
    print(
      f"Maximum number of loops ({options.max_loops}) would be exceeded "
      f"(used {sim.total_loops}, proof needs {delta_loop})"
    )
    return 3
  elif options.max_loops and sim.total_loops >= options.max_loops:
    print(f"Maximum number of loops ({options.max_loops}) reached")
    return 3
  else:
    print("Unexpected sim exit condition:", sim.op_state, sim.op_details)
    return 1


if __name__ == "__main__":
  sys.exit(main())
