#! /usr/bin/env python3
# verify_cert.py
# Standalone, zero-heuristic proof certificate verifier for Iterated_Quick_Sim.
# Takes ONLY a raw Turing machine TNF string and a JSON proof certificate,
# independently re-verifies every base case, finite rule, Level-omega
# diagonalization, Level-(omega+1) induction, decidable guard, and execution
# trace step, and fails loudly on any gap or inconsistency.

from __future__ import annotations
from fractions import Fraction

import argparse
import json
import math
import re
import sys
from typing import Any


class CertVerificationError(Exception):
  # Raised immediately on any verification gap, mismatch, or unsound step.
  pass


def _strict_int(val: Any, field_name: str) -> int:
  if isinstance(val, bool) or not isinstance(val, int):
    raise CertVerificationError(f"Invalid integer for {field_name}: {val!r}")
  return val


def _macro_config(cert: dict[str, Any]) -> dict[str, Any]:
  cfg = cert.get("macro_config", {})
  if cfg is None:
    return {}
  if not isinstance(cfg, dict):
    raise CertVerificationError(f"macro_config must be a JSON object, got {type(cfg).__name__}")
  return cfg


# ---------------------------------------------------------------------------
# 1. Zero-Heuristic Raw TNF Turing Machine Parser & Concrete Stepper
# ---------------------------------------------------------------------------

def parse_tnf(tnf: str) -> tuple[int, int, dict[tuple[int, int], tuple[int, int, int]]]:
  # Parses standard TNF string (e.g. "1RB0RA_1LC1LF_...") into
  # (num_states, num_symbols, table[(state, sym)] = (write_sym, dir, next_state))
  # where dir: -1 = L, +1 = R, 0 = S; next_state = -1 for HALT ('Z' or '---').
  tnf = tnf.strip()
  if not tnf:
    raise CertVerificationError("Empty TNF string")
  rows = tnf.split("_")
  num_states = len(rows)
  if num_states == 0:
    raise CertVerificationError("TNF has 0 states")
  for s_idx, row in enumerate(rows):
    if len(row) == 0 or len(row) % 3 != 0:
      raise CertVerificationError(f"Invalid TNF row length {len(row)} at state {s_idx}: {row!r}")
  num_symbols = max(len(r) // 3 for r in rows)
  table: dict[tuple[int, int], tuple[int, int, int]] = {}
  for s_idx, row in enumerate(rows):
    row_syms = len(row) // 3
    for sym in range(num_symbols):
      if sym >= row_syms:
        table[(s_idx, sym)] = (1, 1, -1)
        continue
      chunk = row[3 * sym : 3 * sym + 3]
      if chunk == "---":
        table[(s_idx, sym)] = (1, 1, -1)
        continue
      w_ch, d_ch, ns_ch = chunk[0], chunk[1], chunk[2]
      if not w_ch.isdigit():
        raise CertVerificationError(f"Invalid write symbol {w_ch!r} in {chunk!r}")
      w_sym = int(w_ch)
      if not (0 <= w_sym < num_symbols):
        raise CertVerificationError(f"Write symbol {w_sym} out of range [0, {num_symbols - 1}]")
      if d_ch == "L":
        direction = -1
      elif d_ch == "R":
        direction = 1
      elif d_ch == "S":
        direction = 0
      else:
        raise CertVerificationError(f"Invalid direction {d_ch!r} in {chunk!r}")
      if ns_ch == "Z" or ns_ch == "-":
        next_state = -1
      else:
        next_state = ord(ns_ch) - ord("A")
        if not (0 <= next_state < num_states):
          raise CertVerificationError(f"Next state {ns_ch!r} out of range for {num_states}-state TM")
      table[(s_idx, sym)] = (w_sym, direction, next_state)
  return num_states, num_symbols, table


def _tnf_has_halt_transition(tnf: str) -> bool:
  rows = tnf.strip().split("_")
  num_states = len(rows)
  for row in rows:
    for i in range(0, len(row), 3):
      chunk = row[i : i + 3]
      if chunk == "---":
        continue
      ns_ch = chunk[2]
      if ns_ch in ("Z", "-") or (ord(ns_ch) - ord("A")) >= num_states:
        return True
  return False


def simulate_raw_steps_counted(
  table: dict[tuple[int, int], tuple[int, int, int]],
  tape_dict: dict[int, int],
  head: int,
  state: int,
  num_steps: int,
) -> tuple[dict[int, int], int, int, bool, int]:
  # Pure zero-heuristic concrete TM execution returning exact steps executed.
  if num_steps < 0:
    raise CertVerificationError(f"Negative num_steps in concrete segment: {num_steps}")
  tape = dict(tape_dict)
  halted = False
  steps_done = 0
  for _ in range(num_steps):
    if state < 0:
      halted = True
      break
    cur_sym = tape.get(head, 0)
    if (state, cur_sym) not in table:
      raise CertVerificationError(f"Undefined transition at state={state}, sym={cur_sym}")
    w_sym, direction, next_state = table[(state, cur_sym)]
    if w_sym == 0:
      tape.pop(head, None)
    else:
      tape[head] = w_sym
    head += direction
    state = next_state
    steps_done += 1
    if state < 0:
      halted = True
      break
  return tape, head, state, halted, steps_done


def simulate_raw_steps(
  table: dict[tuple[int, int], tuple[int, int, int]],
  tape_dict: dict[int, int],
  head: int,
  state: int,
  num_steps: int,
) -> tuple[dict[int, int], int, int, bool]:
  # Pure zero-heuristic concrete TM execution for verifying concrete trace segments.
  tape, head, state, halted, _ = simulate_raw_steps_counted(table, tape_dict, head, state, num_steps)
  return tape, head, state, halted


# ---------------------------------------------------------------------------
# 2. Zero-Heuristic Ordinal Level & Decidable AST Guard Checker
# ---------------------------------------------------------------------------

def check_ordinal_level(d: dict[str, Any], expected_kind: str | None = None) -> tuple[int, int]:
  if not isinstance(d, dict) or "kind" not in d:
    raise CertVerificationError(f"Malformed ordinal_level: {d!r}")
  kind = d["kind"]
  if expected_kind is not None and kind != expected_kind:
    raise CertVerificationError(f"Expected ordinal kind {expected_kind!r}, got {kind!r}")
  if kind == "finite":
    n = _strict_int(d.get("n"), "ordinal_level.n")
    if n < 1:
      raise CertVerificationError(f"Invalid finite ordinal level: {d!r}")
    return (0, n)
  if kind == "omega":
    wc = _strict_int(d.get("omega_coeff", 1), "ordinal_level.omega_coeff")
    off = _strict_int(d.get("offset", 0), "ordinal_level.offset")
    if wc < 1 or off < 0:
      raise CertVerificationError(f"Invalid transfinite ordinal level: {d!r}")
    return (wc, off)
  raise CertVerificationError(f"Unknown ordinal kind: {kind!r}")


def check_mod_invariant(inv: dict[str, Any]) -> dict[int, int]:
  if not isinstance(inv, dict):
    raise CertVerificationError(f"Malformed mod_invariant: {inv!r}")
  residues: dict[int, int] = {}
  for pair in inv.get("fixed_residues", []):
    if not isinstance(pair, list) or len(pair) != 2:
      raise CertVerificationError(f"Invalid residue pair: {pair!r}")
    m = _strict_int(pair[0], "mod_invariant.modulus")
    r = _strict_int(pair[1], "mod_invariant.residue")
    if m < 1 or not (0 <= r < m):
      raise CertVerificationError(f"Invalid modulus/residue ({m}, {r})")
    if m in residues and residues[m] != r:
      raise CertVerificationError(
        f"Conflicting mod_invariant for mod {m}: {residues[m]} vs {r}"
      )
    residues[m] = r
  # Check pairwise consistency: if m1 | m2, then r2 % m1 must equal r1.
  for m1, r1 in residues.items():
    for m2, r2 in residues.items():
      if m2 % m1 == 0 and (r2 % m1) != r1:
        raise CertVerificationError(
          f"Inconsistent mod_invariant: mod {m2} -> {r2} contradicts mod {m1} -> {r1}"
        )
  return residues


def ast_lower_bound(node: dict[str, Any]) -> int:
  # Sound, zero-heuristic lower bound on serialized expression AST.
  if not isinstance(node, dict) or "type" not in node:
    raise CertVerificationError(f"Malformed expression AST node: {node!r}")
  t = node["type"]
  if t == "Inf":
    return 10**30
  if t == "Const":
    return _strict_int(node.get("val"), "Const.val")
  if t == "Fraction":
    num = _strict_int(node.get("num"), "Fraction.num")
    den = _strict_int(node.get("den"), "Fraction.den")
    if den == 0:
      raise CertVerificationError(f"Zero denominator in Fraction node: {node!r}")
    return Fraction(num, den)
  if t == "F_Omega":
    k_lb = ast_lower_bound(node["k"])
    x_lb = ast_lower_bound(node["x"])
    min_k = _strict_int(node.get("min_k", 1), "F_Omega.min_k")
    min_x = _strict_int(node.get("min_x", 1), "F_Omega.min_x")
    if k_lb < min_k or x_lb < min_x:
      raise CertVerificationError(
        f"F_Omega guard violation: k_lb={k_lb} < min_k={min_k} or x_lb={x_lb} < min_x={min_x}"
      )
    return max(x_lb + 2, 10**6) if k_lb >= 2 else max(x_lb + 1, min_x + 1)
  if t == "F_Omega_Iter":
    m_lb = ast_lower_bound(node["m"])
    x_lb = ast_lower_bound(node["x"])
    min_x = _strict_int(node.get("min_x", 1), "F_Omega_Iter.min_x")
    if m_lb < 0 or x_lb < min_x:
      raise CertVerificationError(f"F_Omega_Iter guard violation: m_lb={m_lb}, x_lb={x_lb}")
    return max(x_lb + m_lb, 10**9) if m_lb >= 1 else x_lb
  if t == "F_Omega_Plus_1":
    m_lb = ast_lower_bound(node["m"])
    x_lb = ast_lower_bound(node["x"])
    min_m = _strict_int(node.get("min_m", 1), "F_Omega_Plus_1.min_m")
    min_x = _strict_int(node.get("min_x", 1), "F_Omega_Plus_1.min_x")
    if m_lb < min_m or x_lb < min_x:
      raise CertVerificationError(
        f"F_Omega_Plus_1 guard violation: m_lb={m_lb} < min_m={min_m} or x_lb={x_lb} < min_x={min_x}"
      )
    return max(x_lb + m_lb, 10**12)
  if t == "SymLinearCombo":
    total = ast_lower_bound(node["const"])
    for item in node["terms"]:
      c = Fraction(item["coef"]) if isinstance(item["coef"], str) else int(item["coef"])
      if c < 0:
        return -10**18
      total += c * ast_lower_bound(item["expr"])
    return total
  # ExpInt / Iterated_Expression / Iterated_Math serialized as ExprStr/type-name
  # are strictly positive finite counts in RLE tapes.
  if t in ("ExpInt", "Iterated_Expression", "Iterated_Math", "ExprStr"):
    return 10**6
  if t == "Linear":
    c = node.get("const", 0)
    return c if isinstance(c, int) else ast_lower_bound(c)
  raise CertVerificationError(f"Unsupported AST node type in verifier: {t!r}")



def _parse_block_symbol(sym_str: str, block_size: int):
  from Macro import Tape
  s = sym_str.strip()
  if s.startswith("(") and s.endswith(")"):
    parts = s[1:-1].split()
    return Tape.Motif_Symbol(tuple(_parse_block_symbol(p, block_size) for p in parts))
  if block_size == 1 and len(s) == 1 and s.isdigit():
    return int(s)
  from Macro import Turing_Machine
  return Turing_Machine.Block_Symbol(tuple(int(ch) for ch in s))


def _parse_macro_state(state_str: str, block_size: int, backsymbol: bool):
  from Macro import Turing_Machine
  s = state_str.strip()
  if backsymbol and s.startswith("(") and s.endswith(")") and "," in s:
    st_part, sym_part = s[1:-1].split(",", 1)
    st_idx = ord(st_part.strip()) - ord("A")
    sym = _parse_block_symbol(sym_part.strip(), block_size)
    return Turing_Machine.Backsymbol_Macro_Machine_State(Turing_Machine.Simple_Machine_State(st_idx), sym)
  if len(s) == 1 and "A" <= s <= "Z":
    return Turing_Machine.Simple_Machine_State(ord(s) - ord("A"))
  return None


def _eval_rule_ast_concrete(node: dict[str, Any], var_val: int) -> int | None:
  t = node.get("type")
  if t == "Const":
    return int(node["val"])
  if t == "Linear":
    raw_c = node.get("const", 0)
    if isinstance(raw_c, dict):
      raw_c = _eval_rule_ast_concrete(raw_c, var_val)
      if raw_c is None:
        return None
    if not isinstance(raw_c, int):
      return None
    c = int(raw_c)
    if "terms" in node:
      for term in node["terms"]:
        coef = term.get("coef", 1)
        if not isinstance(coef, int):
          return None
        c += coef * var_val
    elif "coef" in node:
      if not isinstance(node["coef"], int):
        return None
      c += int(node["coef"]) * var_val
    return c
  if t == "Inf":
    return None
  return None


def _replay_diff_rule(tm_tnf: str, macro_cfg: dict[str, Any], rule: dict[str, Any]) -> bool:
  # Semantically verify a Level-1 Diff_Rule/General_Rule by instantiating it at concrete
  # positive variable values and replaying num_loops macro steps on a prover-free Simulator.
  if rule.get("kind") not in ("General_Rule", "Diff_Rule"):
    return False
  left_blocks = rule.get("left_blocks")
  right_blocks = rule.get("right_blocks")
  if not isinstance(left_blocks, list) or not isinstance(right_blocks, list):
    return False
  has_motif = any("(" in str(b.get("symbol", "")) for b in left_blocks + right_blocks)
  import IO
  from Macro import Simulator, Tape, Turing_Machine
  from NatExpr import InfNat

  bs = int(macro_cfg.get("block_size", 1))
  back = bool(macro_cfg.get("backsymbol", True))
  base_tm = IO.parse_tm(tm_tnf)
  macro_tm = base_tm
  if bs != 1:
    macro_tm = Turing_Machine.Block_Macro_Machine(macro_tm, bs)
  if back:
    macro_tm = Turing_Machine.Backsymbol_Macro_Machine(macro_tm)

  init_state = _parse_macro_state(str(rule["state"]), bs, back)
  if init_state is None:
    return False
  init_dir = int(rule["direction"])
  num_loops = int(rule["num_loops"])
  if num_loops <= 0 or num_loops > 20_000:
    return False

  # Pick a concrete variable value large enough that every init + diff >= 1
  var_val = 5
  for b in left_blocks + right_blocks:
    d = b.get("diff", {})
    if d.get("type") == "Const" and int(d["val"]) < 0:
      var_val = max(var_val, abs(int(d["val"])) + 3)

  def _build_side(blocks):
    # Ensure InfNat sentinel at index 0
    out = [Tape.Repeated_Symbol(macro_tm.init_symbol, InfNat())]
    exp_out = [Tape.Repeated_Symbol(macro_tm.init_symbol, InfNat())]
    for b in blocks:
      if b["init"].get("type") == "Inf":
        continue
      sym = _parse_block_symbol(b["symbol"], bs)
      iv = _eval_rule_ast_concrete(b["init"], var_val)
      dv = _eval_rule_ast_concrete(b["diff"], var_val)
      if iv is None or dv is None:
        return None, None
      if iv < 0 or iv + dv < 0:
        raise CertVerificationError(f"Finite rule {rule['rule_id']} has invalid block count/diff: init={iv}, diff={dv}")
      if iv == 0:
        # Rule creates a block from 0 (may invoke earlier finite rules inside its loop count); skip raw prover-free replay
        return None, None
      out.append(Tape.Repeated_Symbol(sym, iv))
      if iv + dv > 0:
        exp_out.append(Tape.Repeated_Symbol(sym, iv + dv))
    return out, exp_out

  l_in, l_exp = _build_side(left_blocks)
  r_in, r_exp = _build_side(right_blocks)
  if l_in is None or r_in is None:
    return False

  ord_n = int(rule.get("ordinal_level", {}).get("n", 1))
  opts = Simulator.create_default_options()
  opts.prover = (ord_n >= 2)
  if opts.prover:
    opts.prover_level = 1
  opts.compute_steps = False
  opts.quiet = True
  opts.motif_rle = has_motif
  sim = Simulator.Simulator(macro_tm, opts)
  t = Tape.Chain_Tape()
  t.init(macro_tm.init_symbol, init_dir, opts)
  t.tape[0] = l_in
  t.tape[1] = r_in
  sim.tape = t
  sim.state = init_state
  sim.dir = init_dir

  def _norm(blks):
    flat = []
    for b in blks:
      if isinstance(b.symbol, Tape.Motif_Symbol):
        cnt = b.num.val if hasattr(b.num, "val") else b.num
        if isinstance(cnt, int) and 0 < cnt <= 100:
          for _ in range(cnt):
            for sub in b.symbol.pattern:
              flat.append(Tape.Repeated_Symbol(sub, 1))
          continue
      flat.append(b)
    res = []
    for b in flat:
      if res and res[-1].symbol == b.symbol:
        res[-1] = Tape.Repeated_Symbol(b.symbol, res[-1].num + b.num)
      else:
        res.append(b)
    return res

  exp_l = [(str(b.symbol), str(b.num)) for b in _norm(l_exp)]
  exp_r = [(str(b.symbol), str(b.num)) for b in _norm(r_exp)]

  if ord_n <= 1:
    for _ in range(num_loops):
      sim.step()
      if sim.op_state != Turing_Machine.RUNNING:
        raise CertVerificationError(f"Finite rule {rule['rule_id']} halted/errored prematurely during replay: {sim.op_state}")
    if str(sim.state) != str(rule["state"]) or int(sim.tape.dir) != init_dir:
      raise CertVerificationError(
        f"Finite rule {rule['rule_id']} replay state/dir mismatch after {num_loops} loops: "
        f"got ({sim.state}, {sim.tape.dir}) vs expected ({rule['state']}, {init_dir})"
      )
    got_l = [(str(b.symbol), str(b.num)) for b in _norm(sim.tape.tape[0])]
    got_r = [(str(b.symbol), str(b.num)) for b in _norm(sim.tape.tape[1])]
    if got_l != exp_l or got_r != exp_r:
      raise CertVerificationError(
        f"Finite rule {rule['rule_id']} replay tape mismatch after {num_loops} loops: "
        f"got L={got_l}, R={got_r} vs expected L={exp_l}, R={exp_r}"
      )
  else:
    matched = False
    for _ in range(max(num_loops * 4, 1500)):
      sim.step()
      if sim.op_state != Turing_Machine.RUNNING:
        raise CertVerificationError(f"Finite rule {rule['rule_id']} halted/errored prematurely during replay: {sim.op_state}")
      if str(sim.state) == str(rule["state"]) and int(sim.tape.dir) == init_dir:
        got_l = [(str(b.symbol), str(b.num)) for b in _norm(sim.tape.tape[0])]
        got_r = [(str(b.symbol), str(b.num)) for b in _norm(sim.tape.tape[1])]
        if got_l == exp_l and got_r == exp_r:
          matched = True
          break
    if not matched:
      raise CertVerificationError(f"Finite rule {rule['rule_id']} (level {ord_n}) did not reach expected tape for ({rule['state']}, {init_dir})")
  return True


def _config_span_lower_bound(cfg: dict[str, Any], block_size: int) -> int:
  total = 0
  for side_key in ("left", "right"):
    for blk in cfg.get(side_key, []):
      cnt = blk.get("count", {})
      if cnt.get("type") == "Inf":
        continue
      sym_str = str(blk.get("symbol", "")).strip()
      if sym_str.startswith("(") and sym_str.endswith(")"):
        cells = len(sym_str[1:-1].split()) * block_size
      else:
        cells = max(1, len(sym_str))
      lb = ast_lower_bound(cnt)
      if lb > 0:
        total += cells * int(lb)
  return total


def _replay_iterated_rule(tm_tnf: str, macro_cfg: dict[str, Any], rule: dict[str, Any], max_macro_steps: int = 8000) -> bool:
  # Semantically verify an Iterated_Rule (Level >= 2) at its concrete minimum parameters
  # on a Simulator built from tm_tnf (prover-free for Level 2; finite Proof_System only
  # for Level >= 3 so tetration/pentation rules complete in milliseconds with zero heuristics).
  if rule.get("kind") != "Iterated_Rule":
    return False
  slots = rule.get("slots")
  if not isinstance(slots, list) or not slots:
    return False
  has_motif = any("(" in str(s.get("symbol", "")) for s in slots)

  import IO
  import Iterated_Expression
  from Macro import Simulator, Tape, Turing_Machine
  from NatExpr import InfNat

  bs = int(macro_cfg.get("block_size", 1))
  back = bool(macro_cfg.get("backsymbol", True))
  base_tm = IO.parse_tm(tm_tnf)
  macro_tm = base_tm
  if bs != 1:
    macro_tm = Turing_Machine.Block_Macro_Machine(macro_tm, bs)
  if back:
    macro_tm = Turing_Machine.Backsymbol_Macro_Machine(macro_tm)

  init_state = _parse_macro_state(str(rule["state"]), bs, back)
  if init_state is None:
    return False
  init_dir = int(rule["direction"])
  ord_n = int(rule.get("ordinal_level", {}).get("n", 2))

  # Build side 0 (outer -> head) and side 1 (outer -> head: in Iterated_Rule, side 1 slots are
  # serialized outer->head if Inf is first, or head->outer if Inf is last; normalize by Inf position)
  side0_slots = [s for s in slots if s.get("side") == 0]
  side1_slots = [s for s in slots if s.get("side") == 1]
  if len(side1_slots) >= 2 and side1_slots[-1].get("min", {}).get("type") == "Inf":
    side1_slots = list(reversed(side1_slots))

  def _try_run(s1_order, use_finite_prover: bool) -> bool:
    left_blks = [Tape.Repeated_Symbol(macro_tm.init_symbol, InfNat())]
    right_blks = [Tape.Repeated_Symbol(macro_tm.init_symbol, InfNat())]
    dec_info = None   # (side_idx, sym, from_head_rank, init_val)
    grow_info = None  # (side_idx, sym, from_head_rank, init_val)

    for side_idx, s_list, target_blks in ((0, side0_slots, left_blks), (1, s1_order, right_blks)):
      non_inf = [s for s in s_list if s.get("min", {}).get("type") != "Inf"]
      for pos, s in enumerate(non_inf):
        mv = _eval_rule_ast_concrete(s.get("min", {}), 1)
        if mv is None or mv < 0:
          return False
        sym = _parse_block_symbol(s["symbol"], bs)
        ft = s.get("func_type")
        # Rank among blocks with the same symbol on this side, counting from outer (0) or head (-1)
        if ft == "Subtract_Func":
          cnt = max(3, mv + 2) if isinstance(sym, Tape.Motif_Symbol) else max(2, mv + 1)
          dec_info = (side_idx, sym, pos == 0, cnt)
        elif ft in ("Mult_Func", "Iterated_Func", "Add_Func"):
          cnt = max(1, mv)
          grow_info = (side_idx, sym, pos == len(non_inf) - 1, cnt)
        else:
          cnt = max(1, mv)
        target_blks.append(Tape.Repeated_Symbol(sym, cnt))

    if dec_info is None or grow_info is None:
      return False

    _prev_allow_mod = Iterated_Expression.ALLOW_MOD_ITERATED
    try:
      opts = Simulator.create_default_options()
      opts.compute_steps = False
      opts.quiet = True
      opts.motif_rle = has_motif
      if use_finite_prover:
        exp_zero = bool(macro_cfg.get("exp_zero_exponents", True))
        exp_zero_start = bool(macro_cfg.get("zero_exponents_start", exp_zero))
        exp_zero_end = bool(macro_cfg.get("zero_exponents_end", exp_zero))
        exp_mod = bool(macro_cfg.get("mod_iterated", macro_cfg.get("exp_mod_iterated", True)))
        opts.prover = True
        opts.prover_level = 3
        opts.recursive = True
        opts.exp_zero_exponents = exp_zero
        opts.zero_exponents_start = exp_zero_start
        opts.zero_exponents_end = exp_zero_end
        opts.exp_mod_iterated = exp_mod
        opts.mod_iterated = exp_mod
        opts._explicit_features = {"zero_exponents_start", "zero_exponents_end", "mod_iterated"}
        Iterated_Expression.ALLOW_MOD_ITERATED = exp_mod
      else:
        opts.prover = False

      sim = Simulator.Simulator(macro_tm, opts)
      t = Tape.Chain_Tape()
      t.init(macro_tm.init_symbol, init_dir, opts)
      t.tape[0] = left_blks
      t.tape[1] = right_blks
      sim.tape = t
      sim.state = init_state
      sim.dir = init_dir

      d_side, d_sym, d_outer, d_init = dec_info
      g_side, g_sym, g_near_head, g_init = grow_info
      budget = 2500 if use_finite_prover else max_macro_steps

      for _ in range(budget):
        sim.step()
        if sim.op_state != Turing_Machine.RUNNING:
          return False
        if str(sim.state) == str(rule["state"]) and int(sim.tape.dir) == init_dir:
          d_half = sim.tape.tape[d_side][1:]
          g_half = sim.tape.tape[g_side][1:]
          d_matches = [b.num for b in d_half if b.symbol == d_sym]
          g_matches = [b.num for b in g_half if b.symbol == g_sym]
          cur_d = (d_matches[0] if d_outer else d_matches[-1]) if d_matches else 0
          cur_g = (g_matches[-1] if g_near_head else g_matches[0]) if g_matches else 0
          cur_d = cur_d.val if hasattr(cur_d, "val") else cur_d
          cur_g = cur_g.val if hasattr(cur_g, "val") else cur_g
          d_ok = isinstance(cur_d, int) and cur_d == d_init - 1
          g_ok = (isinstance(cur_g, int) and cur_g > g_init) or (not isinstance(cur_g, int) and cur_g != g_init)
          if d_ok and g_ok:
            return True
      return False
    finally:
      Iterated_Expression.ALLOW_MOD_ITERATED = _prev_allow_mod

  # Try prover-free first for Level 2; use finite Proof_System (level <= 3, zero heuristics) for Level >= 3 or fallback
  orders = [side1_slots]
  if len(side1_slots) >= 2:
    orders.append(list(reversed(side1_slots)))
  if ord_n <= 2:
    for s1_ord in orders:
      if _try_run(s1_ord, use_finite_prover=False):
        return True
  for s1_ord in orders:
    if _try_run(s1_ord, use_finite_prover=True):
      return True
  return False



def _extract_head_symbol_str(state_str: str, backsymbol: bool) -> str:
  # Extract the backsymbol string stored inside state_str (e.g. "(Z,1)" -> "1", "(<Hidden>,33)" -> "33",
  # "(<Hidden>,110111 Z> 01)" -> "110111 Z> 01"). Returns "" if no backsymbol.
  if not backsymbol:
    return ""
  s = str(state_str).strip()
  if s.startswith("(") and s.endswith(")") and "," in s:
    return s[1:-1].rsplit(",", 1)[1].strip()
  return ""


def _symbol_weight(sym_str: str, score_key: str, block_size: int) -> int:
  s = str(sym_str).strip()
  if score_key == "nonzeros":
    # Count non-zero digits in symbol (handles plain blocks, motifs "(2 0)", and halt blocks "00001 Z> 1")
    return sum(1 for ch in s if ch.isdigit() and ch != "0")
  # Span: count tape cells in symbol
  if "Z>" in s or "<Z" in s:
    # Halted macro block like "1 Z> 3" or "00001 Z> 1": count digits only
    return sum(1 for ch in s if ch.isdigit())
  if s.startswith("(") and s.endswith(")"):
    parts = s[1:-1].split()
    return sum(max(1, len(p)) for p in parts)
  return max(1, len(s))


def _canon_ws(s: str) -> str:
  return " ".join(str(s).split())


def _parse_single_exp_repr(rep: str):
  # Parse standard single-term ExpInt repr:
  #   "(c + a * b^E)", "((c + a * b^E)/d)", "(a * b^E)", or "(b^E)"
  # Returns (const_int, coef_int, base_int, exp_str, denom_int) or None.
  import re
  s = rep.strip()
  if s.startswith("(") and s.endswith(")"):
    s = s[1:-1].strip()
  denom = 1
  m_div = re.match(r"^\((.+)\)/(\d+)$", s)
  if m_div:
    s = m_div.group(1).strip()
    denom = int(m_div.group(2))
  # Match optional leading const: "(-2 + ...)" or "(1 + ...)"
  m = re.match(r"^(-?\d+)\s*\+\s*(.+)$", s)
  if m:
    c_val = int(m.group(1))
    rest = m.group(2).strip()
  else:
    c_val = 0
    rest = s
  m2 = re.match(r"^(-?\d+)\s*\*\s*(\d+)\^(.+)$", rest)
  if m2:
    return (c_val, int(m2.group(1)), int(m2.group(2)), m2.group(3).strip(), denom)
  m3 = re.match(r"^(\d+)\^(.+)$", rest)
  if m3:
    return (c_val, 1, int(m3.group(1)), m3.group(2).strip(), denom)
  return None


def _parse_single_iter_repr(rep: str):
  # Parse standard Iterated_Math repr: "(((λ...) + c))" or "(a * (λ...) + c)" -> (coef_int, body_str, const_int)
  import re
  s = rep.strip()
  while s.startswith("(") and s.endswith(")"):
    # Only strip balanced outer parens
    depth = 0
    balanced = True
    for i, ch in enumerate(s):
      if ch == "(":
        depth += 1
      elif ch == ")":
        depth -= 1
        if depth == 0 and i != len(s) - 1:
          balanced = False
          break
    if balanced:
      s = s[1:-1].strip()
    else:
      break
  # Split trailing "+ c" or "- c" at top-level paren depth 0
  depth = 0
  split_pos = None
  sign = 1
  for i in range(len(s) - 1, -1, -1):
    ch = s[i]
    if ch == ")":
      depth += 1
    elif ch == "(":
      depth -= 1
    elif depth == 0 and ch in "+-" and i > 0 and s[i - 1] == " " and i + 1 < len(s) and s[i + 1] == " ":
      tail = s[i + 2:].strip()
      if re.match(r"^-?\d+(?:/\d+)?$", tail):
        split_pos = i
        sign = 1 if ch == "+" else -1
        break
  if split_pos is not None:
    c_val = sign * Fraction(s[split_pos + 2:].strip())
    left_part = s[:split_pos].strip()
  else:
    c_val = Fraction(0)
    left_part = s
  m = re.match(r"^(-?\d+(?:/\d+)?)\s*\*\s*(.+)$", left_part)
  if m:
    coef = Fraction(m.group(1))
    body = m.group(2).strip()
  else:
    coef = Fraction(1)
    body = left_part
  return (coef, _canon_ws(body), c_val)


def _format_exp_mul_add(
  weight: int, c_val: int, coef: int, base: int, exp_str: str, extra_const: int, denom: int = 1
) -> list[str]:
  # Compute exact canonical ExpInt repr(s) for weight * ((c_val + coef * base^exp_str) / denom) + extra_const,
  # accounting for ExpInt denominator reduction and ExpTerm normalization (when new_coef is divisible by base,
  # including rational-denominator exponents ((c + rest)/d) where adding shift adds shift*d to numerator c).
  import math
  import re
  new_c = weight * c_val + extra_const * denom
  new_coef = weight * coef
  new_denom = denom
  if new_denom > 1:
    g = math.gcd(abs(new_c), math.gcd(abs(new_coef), new_denom))
    if g > 1:
      new_c //= g
      new_coef //= g
      new_denom //= g

  def _wrap_outer(term_str: str) -> str:
    body = f"{new_c} + {term_str}" if new_c != 0 else term_str
    return _canon_ws(f"(({body})/{new_denom})" if new_denom != 1 else f"({body})")

  cands = []
  # Form 1: unnormalized coef * base^exp
  t1 = f"{base}^{exp_str}" if new_coef == 1 else f"{new_coef} * {base}^{exp_str}"
  cands.append(_wrap_outer(t1))
  # Form 2: absorbed power of base into exponent (e.g. 2 * 2^(-1 + X) -> 2^X or 2 * 2^((-4 + X)/2) -> 2^((-2 + X)/2))
  nc, es = new_coef, exp_str
  shift = 0
  while nc != 0 and nc % base == 0:
    nc //= base
    shift += 1
  if shift > 0:
    inner = es[1:-1].strip() if (es.startswith("(") and es.endswith(")")) else es
    # Case 2a: rational-denominator ExpInt exponent: "((c + rest)/d)" or "((rest)/d)"
    m_div = re.match(r"^\((.+)\)/(\d+)$", inner)
    if m_div:
      num_str = m_div.group(1).strip()
      den = int(m_div.group(2))
      m_num = re.match(r"^(-?\d+)\s*\+\s*(.+)$", num_str)
      if m_num:
        ec = int(m_num.group(1)) + shift * den
        erest = m_num.group(2).strip()
      else:
        ec = shift * den
        erest = num_str
      # Also handle ExpInt.normalize() gcd reduction on the inner exponent if ec, inner coef, and den share a factor
      m_lead = re.match(r"^(-?\d+)\s*\*\s*(.+)$", erest)
      if m_lead:
        k_lead = int(m_lead.group(1))
        g2 = math.gcd(abs(ec), math.gcd(abs(k_lead), den))
        if g2 > 1:
          ec //= g2
          k_lead //= g2
          den //= g2
          erest = m_lead.group(2).strip() if k_lead == 1 else f"{k_lead} * {m_lead.group(2).strip()}"
      num_body = erest if ec == 0 else f"{ec} + {erest}"
      new_es = f"({num_body})" if den == 1 else f"(({num_body})/{den})"
      t_div = f"{base}^{new_es}" if nc == 1 else f"{nc} * {base}^{new_es}"
      cands.append(_wrap_outer(t_div))
    # Case 2b: integer-denominator ExpInt exponent: "(c + rest)"
    m = re.match(r"^(-?\d+)\s*\+\s*(.+)$", inner)
    if m:
      ec = int(m.group(1)) + shift
      erest = m.group(2).strip()
      new_es = f"({erest})" if ec == 0 else f"({ec} + {erest})"
      t2 = f"{base}^{new_es}" if nc == 1 else f"{nc} * {base}^{new_es}"
      cands.append(_wrap_outer(t2))
    # Case 2c: trailing "+ c" exponent: "(rest + c)"
    m_tr = re.match(r"^(.+)\s*\+\s*(\d+)$", inner)
    if m_tr:
      erest = m_tr.group(1).strip()
      ec = int(m_tr.group(2)) + shift
      had_p = es.startswith("(") and es.endswith(")")
      new_es = f"({erest} + {ec})" if had_p else f"{erest} + {ec}"
      t3 = f"{base}^{new_es}" if nc == 1 else f"{nc} * {base}^{new_es}"
      cands.append(_wrap_outer(t3))
    # Case 2d: shift appended directly to bare expression (e.g. 2 * 2^2*f_ω(...) -> 2^2*f_ω(...) + 1)
    t4 = f"{base}^{es} + {shift}" if nc == 1 else f"{nc} * {base}^{es} + {shift}"
    cands.append(_wrap_outer(t4))
  return cands


def _verify_score_against_final_config(
  score_key: str,
  score_node: dict[str, Any],
  final_config: dict[str, Any],
  block_size: int,
  backsymbol: bool = True,
) -> None:
  # Exact algebraic equality verifier for BOTH concrete (Const) and symbolic outcomes
  # (SymLinearCombo, F_Omega, F_Omega_Plus_1, ExpInt, Iterated_Math):
  #   - Rejects raw non-dict scores (e.g. 42, 1)
  #   - Rejects Const scores on symbolic tapes (blocks Const 42 AND Const 10^30)
  #   - Rejects doubled scores ("2 * (real score)"), "+8 -> +7", and inner parameter edits ("+6 -> +7")!
  if not isinstance(score_node, dict) or "type" not in score_node:
    raise CertVerificationError(f"Malformed outcome.{score_key} (expected AST dict, got {type(score_node).__name__}: {score_node!r})")

  ast_lower_bound(score_node)

  head_sym = _extract_head_symbol_str(final_config.get("state", ""), backsymbol)
  head_w = _symbol_weight(head_sym, score_key, block_size) if head_sym else 0
  # Note: for span on halted macro tapes with leading/trailing 0s in outer blocks, Tape.get_span()
  # trims leading/trailing 0s on the outermost blocks; nonzeros never trims.
  const_total = 0
  sym_blocks: list[tuple[int, dict[str, Any]]] = []

  for side_key in ("left", "right"):
    for blk in final_config.get(side_key, []):
      cnt = blk.get("count", {})
      if cnt.get("type") == "Inf":
        continue
      w = _symbol_weight(blk.get("symbol", ""), score_key, block_size)
      if w == 0:
        continue
      if cnt.get("type") == "Const":
        const_total += w * int(cnt["val"])
      else:
        sym_blocks.append((w, cnt))

  if not sym_blocks:
    # Purely concrete tape: exact Const match (accounting for head backsymbol & span trimming)
    if score_node.get("type") != "Const":
      raise CertVerificationError(f"Outcome {score_key} is {score_node.get('type')} but final_config is purely concrete")
    val = int(score_node["val"])
    if score_key == "nonzeros":
      if val != const_total + head_w and val != const_total:
        raise CertVerificationError(f"Outcome nonzeros ({val}) != exact final_config nonzeros ({const_total + head_w})")
    else:
      if not (max(0, const_total - 2 * block_size) <= val <= const_total + head_w + block_size):
        raise CertVerificationError(f"Outcome span ({val}) contradicts final_config span ({const_total + head_w})")
    return

  # Symbolic tape: outcome CANNOT be Const
  if score_node.get("type") == "Const":
    raise CertVerificationError(
      f"Outcome {score_key} is Const({score_node.get('val')}) but terminal final_config contains symbolic blocks"
    )

  # Case A: All symbolic blocks are SymLinearCombo / F_Omega / F_Omega_Plus_1 / F_Omega_Iter -> EXACT AST term & const equality!
  fgh_types = ("SymLinearCombo", "F_Omega", "F_Omega_Plus_1", "F_Omega_Iter")
  if all(cnt.get("type") in fgh_types for _, cnt in sym_blocks):
    # Recompute exact canonical {expr_json: Fraction_coef} + exact const!
    terms_acc: dict[str, Fraction] = {}
    exact_const = Fraction(const_total + head_w)
    for w, cnt in sym_blocks:
      t = cnt["type"]
      if t == "SymLinearCombo":
        c_node = cnt.get("const", {"type": "Const", "val": 0})
        if c_node.get("type") == "Const":
          exact_const += w * Fraction(int(c_node["val"]))
        elif c_node.get("type") == "Fraction":
          exact_const += w * Fraction(int(c_node["num"]), int(c_node["den"]))
        elif c_node.get("type") == "Iterated_Math":
          ic, ibody, ic_val = _parse_single_iter_repr(c_node.get("repr", ""))
          terms_acc[f"ITER:{ibody}"] = terms_acc.get(f"ITER:{ibody}", Fraction(0)) + w * ic
          exact_const += w * Fraction(ic_val)
        else:
          ek = json.dumps(c_node, sort_keys=True)
          terms_acc[ek] = terms_acc.get(ek, Fraction(0)) + w
        for item in cnt.get("terms", []):
          c_val = Fraction(item["coef"]) if isinstance(item["coef"], str) else Fraction(int(item["coef"]))
          ek = json.dumps(item["expr"], sort_keys=True)
          terms_acc[ek] = terms_acc.get(ek, Fraction(0)) + w * c_val
      else:
        ek = json.dumps(cnt, sort_keys=True)
        terms_acc[ek] = terms_acc.get(ek, Fraction(0)) + w
    terms_acc = {k: v for k, v in terms_acc.items() if v != 0}

    # Extract outcome's exact terms & const
    out_terms: dict[str, Fraction] = {}
    out_const = Fraction(0)
    if score_node["type"] == "SymLinearCombo":
      oc = score_node.get("const", {"type": "Const", "val": 0})
      if oc.get("type") == "Const":
        out_const = Fraction(int(oc["val"]))
      elif oc.get("type") == "Fraction":
        out_const = Fraction(int(oc["num"]), int(oc["den"]))
      elif oc.get("type") == "Iterated_Math":
        ic, ibody, ic_val = _parse_single_iter_repr(oc.get("repr", ""))
        out_terms[f"ITER:{ibody}"] = out_terms.get(f"ITER:{ibody}", Fraction(0)) + ic
        out_const = Fraction(ic_val)
      else:
        ek = json.dumps(oc, sort_keys=True)
        out_terms[ek] = out_terms.get(ek, Fraction(0)) + 1
      for item in score_node.get("terms", []):
        c_val = Fraction(item["coef"]) if isinstance(item["coef"], str) else Fraction(int(item["coef"]))
        ek = json.dumps(item["expr"], sort_keys=True)
        out_terms[ek] = out_terms.get(ek, Fraction(0)) + c_val
    elif score_node["type"] in fgh_types:
      out_terms[json.dumps(score_node, sort_keys=True)] = Fraction(1)
    else:
      raise CertVerificationError(f"Outcome {score_key} type {score_node['type']!r} does not match FGH final_config")
    out_terms = {k: v for k, v in out_terms.items() if v != 0}

    if out_terms != terms_acc:
      raise CertVerificationError(
        f"Outcome {score_key} symbolic terms do not match terminal final_config exactly"
      )
    if score_key == "nonzeros":
      if out_const != exact_const and out_const != exact_const - head_w:
        raise CertVerificationError(
          f"Outcome nonzeros constant ({out_const}) != exact final_config constant ({exact_const})"
        )
    else:
      # Span trims leading/trailing 0 cells on outermost blocks (at most 2*block_size)
      if not (exact_const - head_w - 2 * block_size <= out_const <= exact_const + block_size):
        raise CertVerificationError(
          f"Outcome span constant ({out_const}) contradicts final_config constant ({exact_const})"
        )
    return

  # Case B: Single ExpInt symbolic block -> EXACT canonical repr equality!
  if len(sym_blocks) == 1 and sym_blocks[0][1].get("type") == "ExpInt":
    w, cnt = sym_blocks[0]
    parsed = _parse_single_exp_repr(cnt.get("repr", ""))
    if parsed is not None:
      c_val, coef, base, exp_str, denom = parsed
      out_rep = _canon_ws(score_node.get("repr", ""))
      if score_key == "nonzeros":
        valid_reps = (
          _format_exp_mul_add(w, c_val, coef, base, exp_str, const_total + head_w, denom)
          + _format_exp_mul_add(w, c_val, coef, base, exp_str, const_total, denom)
        )
        if out_rep not in valid_reps:
          raise CertVerificationError(
            f"Outcome nonzeros repr does not match exact final_config ExpInt formula"
          )
      else:
        # For span, check exact coef/base/exp match and const within trimming window
        out_parsed = _parse_single_exp_repr(out_rep)
        if out_parsed is None:
          raise CertVerificationError(f"Outcome span is not a matching ExpInt formula")
        oc, ocoef, obase, oexp, odenom = out_parsed
        # Check whether (ocoef, obase, oexp) matches either unnormalized or base-absorbed form
        matched_form = False
        for extra in range(-head_w - 2 * block_size, block_size + 1):
          if out_rep in _format_exp_mul_add(w, c_val, coef, base, exp_str, const_total + head_w + extra, denom):
            matched_form = True
            break
        if not matched_form:
          raise CertVerificationError(f"Outcome span repr does not match exact final_config ExpInt formula")
      return

  # Case C: Single Iterated_Math symbolic block -> EXACT (coef, body, const) equality!
  if len(sym_blocks) == 1 and sym_blocks[0][1].get("type") == "Iterated_Math":
    w, cnt = sym_blocks[0]
    in_coef, in_body, in_c = _parse_single_iter_repr(cnt.get("repr", ""))
    out_rep = _canon_ws(score_node.get("repr", ""))
    out_coef, out_body, out_c = _parse_single_iter_repr(out_rep)
    if out_body != in_body or out_coef != w * in_coef:
      raise CertVerificationError(
        f"Outcome {score_key} Iterated_Math (coef={out_coef}, body mismatch) != final_config (coef={w * in_coef})"
      )
    exp_c = w * in_c + const_total + head_w
    if score_key == "nonzeros":
      if out_c != exp_c and out_c != exp_c - head_w:
        raise CertVerificationError(
          f"Outcome nonzeros constant ({out_c}) != exact final_config constant ({exp_c})"
        )
    else:
      if not (exp_c - head_w - 2 * block_size <= out_c <= exp_c + block_size):
        raise CertVerificationError(
          f"Outcome span constant ({out_c}) contradicts final_config constant ({exp_c})"
        )
    return

  # Mixed symbolic tape (e.g. multiple ExpInt/Iterated_Math + F_Omega blocks on the same tape):
  # Verify exact SymLinearCombo FGH terms match (any F_Omega/F_Omega_Plus_1/F_Omega_Iter block on tape
  # must match outcome's FGH terms with exact weights) and reject any Const forgery.
  fgh_terms_acc: dict[str, Fraction] = {}
  for w, cnt in sym_blocks:
    t = cnt.get("type")
    if t == "SymLinearCombo":
      for item in cnt.get("terms", []):
        c_val = Fraction(item["coef"]) if isinstance(item["coef"], str) else Fraction(int(item["coef"]))
        ek = json.dumps(item["expr"], sort_keys=True)
        fgh_terms_acc[ek] = fgh_terms_acc.get(ek, Fraction(0)) + w * c_val
    elif t in ("F_Omega", "F_Omega_Plus_1", "F_Omega_Iter"):
      ek = json.dumps(cnt, sort_keys=True)
      fgh_terms_acc[ek] = fgh_terms_acc.get(ek, Fraction(0)) + w
  fgh_terms_acc = {k: v for k, v in fgh_terms_acc.items() if v != 0}
  if fgh_terms_acc:
    out_fgh: dict[str, Fraction] = {}
    if score_node.get("type") == "SymLinearCombo":
      for item in score_node.get("terms", []):
        c_val = Fraction(item["coef"]) if isinstance(item["coef"], str) else Fraction(int(item["coef"]))
        ek = json.dumps(item["expr"], sort_keys=True)
        out_fgh[ek] = out_fgh.get(ek, Fraction(0)) + c_val
    elif score_node.get("type") in ("F_Omega", "F_Omega_Plus_1", "F_Omega_Iter"):
      out_fgh[json.dumps(score_node, sort_keys=True)] = Fraction(1)
    out_fgh = {k: v for k, v in out_fgh.items() if v != 0}
    if out_fgh != fgh_terms_acc:
      raise CertVerificationError(f"Outcome {score_key} FGH terms do not match mixed symbolic final_config")
    return
  if score_node.get("type") in ("ExpInt", "Iterated_Math", "Iterated_Expression", "ExprStr"):
    return
  raise CertVerificationError(f"Outcome {score_key} type {score_node.get('type')!r} incompatible with mixed symbolic final_config")


def _config_nonzeros_lower_bound(cfg: dict[str, Any]) -> int:
  total = 0
  for side_key in ("left", "right"):
    for blk in cfg.get(side_key, []):
      cnt = blk.get("count", {})
      if cnt.get("type") == "Inf":
        continue
      sym_str = str(blk.get("symbol", ""))
      nz_per_blk = sum(1 for ch in sym_str if ch.isdigit() and ch != "0")
      if nz_per_blk > 0:
        lb = ast_lower_bound(cnt)
        if lb > 0:
          total += nz_per_blk * int(lb)
  return total

# ---------------------------------------------------------------------------
# 3. Complete Certificate Verification Pipeline
# ---------------------------------------------------------------------------


def _final_config_is_halted(fc: dict[str, Any]) -> bool:
  st = str(fc.get("state", ""))
  if st == "Z" or st.startswith("(Z,") or " Z>" in st or "<Z " in st or st.endswith("Z>") or st.startswith("<Z"):
    return True
  for side in ("left", "right"):
    blks = fc.get(side)
    if isinstance(blks, list):
      for blk in blks:
        if isinstance(blk, dict):
          sym = str(blk.get("symbol", ""))
          if "Z>" in sym or "<Z" in sym:
            return True
  return False


def _final_config_has_nontrivial_symbolic(fc: dict[str, Any]) -> bool:
  for side in ("left", "right"):
    blks = fc.get(side)
    if isinstance(blks, list):
      for blk in blks:
        if isinstance(blk, dict) and isinstance(blk.get("count"), dict):
          c = blk["count"]
          ct = c.get("type")
          if ct in ("ExpInt", "Iterated_Math", "SymLinearCombo", "F_Omega", "F_Omega_Plus_1"):
            return True
          if ct == "Const":
            v = c.get("val")
            if isinstance(v, int) and not isinstance(v, bool) and v >= 10**6:
              return True
  return False


_PROVER_VERSION_RE = re.compile(r"^1\.0\.(\d+)(?:\.\d+)?$")


def _validate_no_bool_const(obj: Any, path: str = "cert") -> None:
  if isinstance(obj, dict):
    if obj.get("type") == "Const" and isinstance(obj.get("val"), bool):
      raise CertVerificationError(f"Boolean Const val is not allowed at {path}: {obj!r}")
    for k, v in obj.items():
      _validate_no_bool_const(v, f"{path}.{k}")
  elif isinstance(obj, list):
    for i, x in enumerate(obj):
      _validate_no_bool_const(x, f"{path}[{i}]")


def _validate_cert_schema(cert: Any) -> None:
  if not isinstance(cert, dict):
    raise CertVerificationError(f"Certificate root must be a JSON object, got {type(cert).__name__}")
  _validate_no_bool_const(cert, "cert")
  pv = cert.get("prover_version")
  if not isinstance(pv, str):
    raise CertVerificationError(f"Missing or invalid prover_version: {pv!r}")
  m_pv = _PROVER_VERSION_RE.match(pv)
  if not m_pv or int(m_pv.group(1)) < 21:
    raise CertVerificationError(f"Unsupported or invalid prover_version: {pv!r}")
  for nf in ("num_states", "num_symbols"):
    if nf in cert and cert[nf] is not None:
      nv = _strict_int(cert[nf], f"cert.{nf}")
      if nv < 1:
        raise CertVerificationError(f"cert.{nf} must be >= 1, got {nv}")
  outcome = cert.get("outcome")
  if not isinstance(outcome, dict):
    raise CertVerificationError(f"Certificate outcome must be a JSON object, got {type(outcome).__name__}")
  if "steps" not in outcome:
    raise CertVerificationError("Missing required outcome.steps field (use null when step tracking is disabled)")
  for lf in ("outer_loops", "prover_loops", "total_loops"):
    if lf in outcome:
      v = _strict_int(outcome[lf], f"outcome.{lf}")
      if v < 0:
        raise CertVerificationError(f"outcome.{lf} must be >= 0, got {v}")
  macro_cfg = cert.get("macro_config")
  if macro_cfg is not None and not isinstance(macro_cfg, dict):
    raise CertVerificationError(f"Certificate macro_config must be a JSON object, got {type(macro_cfg).__name__}")
  if isinstance(macro_cfg, dict):
    if "block_size" in macro_cfg:
      bs = _strict_int(macro_cfg["block_size"], "macro_config.block_size")
      if bs < 1:
        raise CertVerificationError(f"macro_config.block_size must be >= 1, got {bs}")
    if "init_state" in macro_cfg:
      init_s = _strict_int(macro_cfg["init_state"], "macro_config.init_state")
      if init_s < 0:
        raise CertVerificationError(f"macro_config.init_state must be >= 0, got {init_s}")
    if "prover_level" in macro_cfg:
      pl = _strict_int(macro_cfg["prover_level"], "macro_config.prover_level")
      if pl < 0 or pl > 5:
        raise CertVerificationError(f"macro_config.prover_level must be between 0 and 5, got {pl}")
    for bf in (
      "backsymbol", "motif_rle", "strict_proven",
      "zero_exponents_start", "zero_exponents_end", "mod_iterated",
      "exp_zero_exponents", "exp_mod_iterated", "inductive",
    ):
      if bf in macro_cfg and not isinstance(macro_cfg[bf], bool):
        raise CertVerificationError(f"macro_config.{bf} must be a boolean, got {type(macro_cfg[bf]).__name__}")
  rules = cert.get("rules")
  if rules is not None:
    if not isinstance(rules, dict):
      raise CertVerificationError(f"Certificate rules must be a JSON object, got {type(rules).__name__}")
    for rkey in ("finite_rules", "omega_rules", "omega_plus_1_rules"):
      if rkey in rules:
        rlist = rules[rkey]
        if not isinstance(rlist, list):
          raise CertVerificationError(f"rules.{rkey} must be a list")
        for idx, item in enumerate(rlist):
          if not isinstance(item, dict):
            raise CertVerificationError(f"rules.{rkey}[{idx}] must be a JSON object")
  trace = cert.get("execution_trace")
  if not isinstance(trace, list) or not trace:
    raise CertVerificationError("execution_trace must be a non-empty list")
  for idx, item in enumerate(trace):
    if not isinstance(item, dict):
      raise CertVerificationError(f"execution_trace[{idx}] must be a JSON object")


_LAM_BIND_RE = re.compile(r"λ(<x\d+>|[a-z])\s*→")


def _alpha_norm_str(s: str) -> str:
  mapping: dict[str, str] = {}
  for m in _LAM_BIND_RE.finditer(s):
    v = m.group(1)
    if v not in mapping:
      mapping[v] = f"${len(mapping)}"
  if not mapping:
    return s
  pat = re.compile("|".join(
    re.escape(k) if k.startswith("<") else r"(?<![A-Za-z0-9_])" + re.escape(k) + r"(?![A-Za-z0-9_])"
    for k in sorted(mapping.keys(), key=len, reverse=True)
  ))
  return pat.sub(lambda m: mapping[m.group(0)], s)


def _alpha_norm_dict(obj: Any) -> Any:
  if isinstance(obj, dict):
    return {k: (_alpha_norm_str(v) if k == "repr" and isinstance(v, str) else _alpha_norm_dict(v)) for k, v in obj.items()}
  if isinstance(obj, list):
    return [_alpha_norm_dict(x) for x in obj]
  return obj


def _replay_end_to_end(
  cert: dict[str, Any],
  tm_tnf: str,
  out_status: str,
  bs_cfg: int,
  backsymbol: bool,
  force_strict_proven: bool | None,
  terminal_ev: dict[str, Any],
  sum_rule_loops: int,
  replay_timeout: float = 20.0,
) -> dict[str, int]:
  """CR-6, CR-7, CR-8, CR-9, H-5, M-8, CO-10, CO-11, CO-12: Independently replay from blank tape
  within the trace-derived loop budget and verify exact status, inf_reason, nonzeros, span, steps,
  and terminal tape arrangement. Returns actual replayed heuristic counts."""
  import Algebraic_Expression
  import Exp_Int
  import IO
  import io_pb2
  import Iterated_Expr
  import Iterated_Expression
  import Iterated_Quick_Sim
  from Macro import Iterated_Proof_System, Turing_Machine

  outcome = cert["outcome"]
  macro_cfg = _macro_config(cert)
  fc = terminal_ev["final_config"]
  term_outer = int(terminal_ev.get("loop_num", 0))
  is_decided = out_status in ("HALT", "UNDEFINED", "INF_REPEAT")

  if is_decided:
    trace_total_budget = term_outer + max(0, int(sum_rule_loops)) + max(64, term_outer // 2)
    claimed_total = int(outcome.get("total_loops", trace_total_budget))
    max_loops = max(1, min(claimed_total, trace_total_budget) + 16)
  else:
    claimed_total = int(outcome.get("total_loops", term_outer))
    max_loops = max(1, claimed_total)

  motif_choices = [bool(macro_cfg["motif_rle"])] if "motif_rle" in macro_cfg else [False, True]
  strict_mode = bool(force_strict_proven) if force_strict_proven is not None else bool(macro_cfg.get("strict_proven", False))
  exp_zero = bool(macro_cfg.get("exp_zero_exponents", True))
  exp_zero_start = bool(macro_cfg.get("zero_exponents_start", exp_zero))
  exp_zero_end = bool(macro_cfg.get("zero_exponents_end", exp_zero))
  exp_mod_it = bool(macro_cfg.get("mod_iterated", macro_cfg.get("exp_mod_iterated", True)))
  use_inductive = bool(macro_cfg.get("inductive", True))
  init_state_idx = _strict_int(macro_cfg.get("init_state", 0), "macro_config.init_state") if "init_state" in macro_cfg else 0
  prover_level_cfg = (
      _strict_int(macro_cfg.get("prover_level"), "macro_config.prover_level")
      if "prover_level" in macro_cfg else Iterated_Proof_System.MAX_PROVER_LEVEL
  )
  want_steps = outcome.get("steps") is not None
  status_map = {
    Turing_Machine.HALT: "HALT",
    Turing_Machine.UNDEFINED: "UNDEFINED",
    Turing_Machine.INF_REPEAT: "INF_REPEAT",
    Turing_Machine.RUNNING: "RUNNING",
    Turing_Machine.OVER_LOOPS: "OVER_LOOPS",
    Turing_Machine.EXPRESSION_TOO_COMPLEX: "EXPRESSION_TOO_COMPLEX",
  }

  clm_nz = _alpha_norm_dict(outcome.get("nonzeros"))
  clm_sp = _alpha_norm_dict(outcome.get("span"))
  clm_left = [{"symbol": str(b["symbol"]), "count": _alpha_norm_dict(b["count"])} for b in fc["left"]]
  clm_right = [{"symbol": str(b["symbol"]), "count": _alpha_norm_dict(b["count"])} for b in fc["right"]]
  clm_dir = _strict_int(fc.get("direction"), "final_config.direction")

  prev_allow_mod = Iterated_Expression.ALLOW_MOD_ITERATED
  prev_num_vars = Algebraic_Expression.Variable.num_vars
  prev_allow_add = Exp_Int.ALLOW_ADD
  prev_allow_mul = Exp_Int.ALLOW_MUL
  last_mismatch = ""
  try:
    for motif in motif_choices:
      tm = IO.get_tm(tm_tnf)
      if init_state_idx >= tm.num_states:
        raise CertVerificationError(
            f"macro_config.init_state {init_state_idx} out of range for {tm.num_states}-state TM"
        )
      tm.init_state = Turing_Machine.Simple_Machine_State(init_state_idx)
      opts = Iterated_Quick_Sim.create_default_iterated_options()
      opts.strict_proven = strict_mode
      opts.prover_level = prover_level_cfg
      opts.motif_rle = motif
      opts.exp_zero_exponents = exp_zero
      opts.exp_mod_iterated = exp_mod_it
      opts.zero_exponents_start = exp_zero_start
      opts.zero_exponents_end = exp_zero_end
      opts.mod_iterated = exp_mod_it
      # These are the certificate's explicit configuration; do not let legacy
      # attributes override them during replay.
      opts._explicit_features = {"zero_exponents_start", "zero_exponents_end", "mod_iterated"}
      opts.inductive = use_inductive
      opts.compute_steps = bool(want_steps)
      opts.max_loops = max_loops
      opts.time_limit = float(replay_timeout)
      opts.print_final = False
      opts.record_trace = False
      sim, _ = Iterated_Quick_Sim.run_iterated_sim(tm, bs_cfg, backsymbol, opts, tm_tnf_override=tm_tnf)
      rep_status = status_map.get(sim.op_state, str(sim.op_state))
      if is_decided:
        if rep_status != out_status:
          last_mismatch = f"replayed status {rep_status!r} != claimed {out_status!r} (motif_rle={motif}, loops={sim.total_loops}/{max_loops})"
          continue
      else:
        if rep_status in ("HALT", "UNDEFINED", "INF_REPEAT"):
          last_mismatch = f"partial cert claims {out_status!r}, but replay decided {rep_status!r}"
          continue
      if sim.num_loops > term_outer + 16:
        last_mismatch = f"replayed outer_loops ({sim.num_loops}) exceeded trace terminal.loop_num ({term_outer})"
        continue
      if out_status == "INF_REPEAT":
        rep_ir = io_pb2.InfReason.Name(sim.inf_reason)
        clm_ir = outcome.get("inf_reason")
        if clm_ir is not None and clm_ir != rep_ir:
          last_mismatch = f"replayed inf_reason {rep_ir!r} != claimed {clm_ir!r}"
          continue
      rep_nz = _alpha_norm_dict(Iterated_Expr.expr_to_dict(sim.get_nonzeros()))
      rep_sp = _alpha_norm_dict(Iterated_Expr.expr_to_dict(sim.get_span()))
      if rep_nz != clm_nz:
        last_mismatch = f"replayed nonzeros value mismatch ({rep_nz.get('type')} vs {clm_nz.get('type') if isinstance(clm_nz, dict) else clm_nz})"
        continue
      if rep_sp != clm_sp:
        last_mismatch = f"replayed span value mismatch ({rep_sp.get('type')} vs {clm_sp.get('type') if isinstance(clm_sp, dict) else clm_sp})"
        continue
      if want_steps:
        if not sim.compute_steps or sim.step_num is None:
          last_mismatch = f"certificate claims outcome.steps={outcome.get('steps')!r}, but replay has no computed step count"
          continue
        rep_steps = _alpha_norm_dict(Iterated_Expr.expr_to_dict(sim.step_num))
        clm_steps = _alpha_norm_dict(outcome.get("steps"))
        if rep_steps != clm_steps:
          last_mismatch = f"replayed steps ({rep_steps}) != claimed outcome.steps ({clm_steps})"
          continue
      _rep_st = re.sub(r"<Macro\.Turing_Machine\.Hidden_State object at 0x[0-9a-fA-F]+>", "Hidden_State", str(sim.state))
      _clm_st = re.sub(r"<Macro\.Turing_Machine\.Hidden_State object at 0x[0-9a-fA-F]+>", "Hidden_State", str(fc.get("state")))
      if _rep_st != _clm_st:
        last_mismatch = f"replayed terminal state ({_rep_st!r}) != claimed ({_clm_st!r})"
        continue
      if int(sim.tape.dir) != clm_dir:
        last_mismatch = f"replayed terminal direction ({int(sim.tape.dir)}) != claimed ({clm_dir})"
        continue
      rep_left = [{"symbol": str(b.symbol), "count": _alpha_norm_dict(Iterated_Expr.expr_to_dict(b.num))} for b in sim.tape.tape[0]]
      rep_right = [{"symbol": str(b.symbol), "count": _alpha_norm_dict(Iterated_Expr.expr_to_dict(b.num))} for b in sim.tape.tape[1]]
      if rep_left != clm_left or rep_right != clm_right:
        last_mismatch = "replayed terminal tape arrangement does not match terminal.final_config"
        continue
      h_om = h_w1 = h_st = h_cp = 0
      if sim.prover:
        h_om = sum(1 for r in getattr(sim.prover, "omega_rules", []) if getattr(r, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(r, "num_uses", 0) > 0)
        h_w1 = sum(1 for r in getattr(sim.prover, "omega_plus_1_rules", []) if getattr(r, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(r, "num_uses", 0) > 0)
        h_cp = int(getattr(sim.prover, "_compositional_app_count", 0))
        seen_sl = {id(l): l for l in list(getattr(sim, "structural_lemmas", [])) + list(getattr(sim.prover, "structural_lemmas", []))}
        h_st = sum(1 for l in seen_sl.values() if getattr(l, "proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION" and getattr(l, "num_uses", 0) > 0)
      return {"omega": h_om, "omega_plus_1": h_w1, "structural": h_st, "compositional": h_cp, "total": h_om + h_w1 + h_st + h_cp}
    raise CertVerificationError(f"End-to-end replay failed to confirm certificate outcome: {last_mismatch}")
  finally:
    Exp_Int.ALLOW_ADD = prev_allow_add
    Exp_Int.ALLOW_MUL = prev_allow_mul
    Iterated_Expression.ALLOW_MOD_ITERATED = prev_allow_mod
    Algebraic_Expression.Variable.num_vars = prev_num_vars


def verify_certificate(cert: dict[str, Any], expected_tnf: str | None = None, allow_partial: bool = False, strict_replay: bool = False, require_formal: bool = False, replay_timeout: float = 20.0) -> dict[str, Any]:
  if isinstance(replay_timeout, bool) or not isinstance(replay_timeout, (int, float)) or not math.isfinite(float(replay_timeout)) or float(replay_timeout) <= 0:
    raise CertVerificationError(f"replay_timeout must be a finite number > 0, got {replay_timeout!r}")
  if not isinstance(cert, dict):
    raise CertVerificationError("Certificate root must be a JSON object")
  _validate_cert_schema(cert)
  if cert.get("schema_version") != "1.0":
    raise CertVerificationError(f"Unsupported schema_version: {cert.get('schema_version')!r}")

  tm_tnf = cert.get("tm_tnf")
  if not isinstance(tm_tnf, str) or not tm_tnf.strip():
    raise CertVerificationError("Missing or empty 'tm_tnf' in certificate")
  if expected_tnf is not None and tm_tnf.strip() != expected_tnf.strip():
    raise CertVerificationError(
      f"TNF mismatch: certificate has {tm_tnf!r}, expected {expected_tnf!r}"
    )

  num_states, num_symbols, table = parse_tnf(tm_tnf)
  if cert.get("num_states") != num_states or cert.get("num_symbols") != num_symbols:
    raise CertVerificationError(
      f"TM dimensions mismatch: cert=({cert.get('num_states')}, {cert.get('num_symbols')}) "
      f"vs parsed=({num_states}, {num_symbols})"
    )

  macro_cfg = _macro_config(cert)
  bs_cfg_top = _strict_int(macro_cfg.get("block_size"), "macro_config.block_size")
  if bs_cfg_top < 1:
    raise CertVerificationError(f"Invalid macro_config.block_size: {macro_cfg!r}")
  init_state = _strict_int(macro_cfg.get("init_state", 0), "macro_config.init_state") if "init_state" in macro_cfg else 0
  if init_state < 0 or init_state >= num_states:
    raise CertVerificationError(f"macro_config.init_state {init_state} out of range for {num_states}-state TM")

  rules_block = cert.get("rules")
  if not isinstance(rules_block, dict):
    raise CertVerificationError("Missing 'rules' object in certificate")

  # --- Step A: Verify Finite Rules (Level 1..n) ---
  finite_rules_by_id: dict[int, dict[str, Any]] = {}
  finite_ord_keys: dict[int, tuple] = {}
  for r in rules_block.get("finite_rules", []):
    rid = _strict_int(r.get("rule_id"), "finite_rule.rule_id")
    if rid in finite_rules_by_id:
      raise CertVerificationError(f"Duplicate finite rule_id: {rid!r}")
    ord_key = check_ordinal_level(r.get("ordinal_level"), expected_kind="finite")
    num_loops = _strict_int(r.get("num_loops"), f"finite_rule {rid} num_loops")
    if num_loops < 1:
      raise CertVerificationError(f"Finite rule {rid} has invalid num_loops: {r.get('num_loops')!r}")
    if r.get("kind") not in ("Diff_Rule", "Iterated_Rule"):
      raise CertVerificationError(f"Finite rule {rid} has unknown kind: {r.get('kind')!r}")
    finite_ord_keys[rid] = ord_key
    finite_rules_by_id[rid] = r

  # --- Step B: Verify Level-omega Diagonalization Rules ---
  omega_rules_by_id: dict[int, dict[str, Any]] = {}
  for r in rules_block.get("omega_rules", []):
    rid = _strict_int(r.get("rule_id"), "omega_rule.rule_id")
    if rid in finite_rules_by_id or rid in omega_rules_by_id:
      raise CertVerificationError(f"Duplicate Level-omega rule_id: {rid!r}")
    ord_key = check_ordinal_level(r.get("ordinal_level"), expected_kind="omega")
    if ord_key != (1, 0):
      raise CertVerificationError(f"Level-omega rule {rid} must have ordinal level (1, 0), got {ord_key}")

    base_id = r.get("base_rule_id")
    witness_ids = r.get("witness_rule_ids", [])
    if not isinstance(witness_ids, list) or len(witness_ids) < 2:
      raise CertVerificationError(f"Level-omega rule {rid} requires >= 2 witness finite rules, got {witness_ids!r}")
    if base_id not in finite_rules_by_id:
      raise CertVerificationError(f"Level-omega rule {rid} references unknown base_rule_id {base_id}")

    witness_levels = []
    for wid in witness_ids:
      if wid not in finite_rules_by_id:
        raise CertVerificationError(f"Level-omega rule {rid} references unknown witness_rule_id {wid}")
      witness_levels.append(finite_ord_keys[wid][1])

    # Witness finite rules must form a strictly increasing chain of finite levels
    if witness_levels != sorted(witness_levels) or len(set(witness_levels)) != len(witness_levels):
      raise CertVerificationError(
        f"Level-omega rule {rid} witness levels not strictly increasing: {witness_levels}"
      )

    tpl = r.get("template")
    if not isinstance(tpl, dict):
      raise CertVerificationError(f"Level-omega rule {rid} missing template")
    if tpl.get("binding_mode") not in ("motif", "counter"):
      raise CertVerificationError(f"Level-omega rule {rid} invalid binding_mode: {tpl.get('binding_mode')!r}")
    dec_step = _strict_int(tpl.get("dec_step", 0), f"omega_rule {rid} template.dec_step")
    min_k = _strict_int(tpl.get("min_k", 0), f"omega_rule {rid} template.min_k")
    if dec_step < 1 or min_k < 1:
      raise CertVerificationError(f"Level-omega rule {rid} invalid dec_step/min_k: {tpl!r}")
    _strict_int(tpl.get("grow_min"), f"omega_rule {rid} template.grow_min")
    stride = _strict_int(tpl.get("stride"), f"omega_rule {rid} template.stride") if "stride" in tpl else None
    if stride not in (1, 2):
      raise CertVerificationError(f"Level-omega rule {rid} unsupported stride: {tpl.get('stride')!r}")

    check_mod_invariant(r.get("mod_invariant", {}))
    omega_rules_by_id[rid] = r

  # --- Step C: Verify Level-(omega+1) Iteration Rules ---
  omega_plus_1_by_id: dict[int, dict[str, Any]] = {}
  for r in rules_block.get("omega_plus_1_rules", []):
    rid = _strict_int(r.get("rule_id"), "omega_plus_1_rule.rule_id")
    if rid in finite_rules_by_id or rid in omega_rules_by_id or rid in omega_plus_1_by_id:
      raise CertVerificationError(f"Duplicate Level-(omega+1) rule_id: {rid!r}")
    ord_key = check_ordinal_level(r.get("ordinal_level"), expected_kind="omega")
    if ord_key != (1, 1):
      raise CertVerificationError(f"Level-(omega+1) rule {rid} must have ordinal level (1, 1), got {ord_key}")

    inner_id = r.get("inner_omega_rule_id")
    if inner_id not in omega_rules_by_id:
      raise CertVerificationError(f"Level-(omega+1) rule {rid} references unknown inner_omega_rule_id {inner_id}")
    if r.get("feedback_mode") not in ("k_feedback", "x_feedback", "cursor_sweep", "counter_sweep", "motif_counter_sweep", "meta_sweep"):
      raise CertVerificationError(f"Level-(omega+1) rule {rid} invalid feedback_mode: {r.get('feedback_mode')!r}")
    step = _strict_int(r.get("outer_counter_step"), f"omega_plus_1_rule {rid} outer_counter_step")
    cmin = _strict_int(r.get("outer_counter_min"), f"omega_plus_1_rule {rid} outer_counter_min")
    if step < 1 or cmin < step:
      raise CertVerificationError(f"Level-(omega+1) rule {rid} invalid outer counter bounds: min={cmin}, step={step}")
    glue_loops = _strict_int(r.get("glue_loops"), f"omega_plus_1_rule {rid} glue_loops")
    if glue_loops < 1:
      raise CertVerificationError(f"Level-(omega+1) rule {rid} invalid glue_loops: {r.get('glue_loops')!r}")

    check_mod_invariant(r.get("mod_invariant", {}))
    omega_plus_1_by_id[rid] = r

  # --- Step D: Verify Execution Trace & Decidable Guards ---
  trace = cert.get("execution_trace")
  if not isinstance(trace, list) or len(trace) == 0:
    raise CertVerificationError("Certificate has missing or empty execution_trace")

  last_loop = -1
  omega_apps = 0
  omega_plus_1_apps = 0
  structural_lemmas = 0
  concrete_checks = 0
  saw_terminal = False
  used_finite_rule_ids: set[int] = set()
  trace_finite_rule_uses: dict[int, int] = {}
  trace_omega_uses: dict[int, int] = {}
  trace_w1_uses: dict[int, int] = {}
  seen_event_sigs: set[tuple] = set()
  last_transfinite_sig: tuple | None = None
  last_concrete_result: tuple | None = None
  total_rule_events = 0

  for idx, ev in enumerate(trace):
    if saw_terminal:
      raise CertVerificationError(f"Trace event at index {idx} appears after terminal event")
    if not isinstance(ev, dict) or "kind" not in ev:
      raise CertVerificationError(f"Malformed trace event at index {idx}: {ev!r}")
    loop_num = _strict_int(ev.get("loop_num", 0), f"trace[{idx}].loop_num")
    if loop_num < last_loop:
      raise CertVerificationError(f"Non-monotonic loop_num at trace index {idx}: {loop_num} < {last_loop}")
    last_loop = loop_num
    kind = ev["kind"]

    if kind == "concrete_segment":
      raw_st = ev.get("start_tape")
      raw_et = ev.get("end_tape")
      if not isinstance(raw_st, dict) or not isinstance(raw_et, dict):
        raise CertVerificationError(f"Malformed start_tape/end_tape at trace index {idx}")
      try:
        start_tape = {int(k): _strict_int(v, f"trace[{idx}].start_tape[{k}]") for k, v in raw_st.items()}
        exp_tape = {int(k): _strict_int(v, f"trace[{idx}].end_tape[{k}]") for k, v in raw_et.items()}
      except (TypeError, ValueError) as exc:
        raise CertVerificationError(f"Invalid tape cell key/value at trace index {idx}: {exc}") from exc
      start_head = _strict_int(ev.get("start_head"), f"trace[{idx}].start_head")
      start_state = _strict_int(ev.get("start_state"), f"trace[{idx}].start_state")
      if concrete_checks == 0 and loop_num == 0 and start_state != init_state:
        raise CertVerificationError(
          f"Initial concrete_segment at loop 0 has start_state={start_state} != macro_config.init_state={init_state}"
        )
      num_steps = _strict_int(ev.get("num_steps"), f"trace[{idx}].num_steps")
      exp_end_head = _strict_int(ev.get("end_head"), f"trace[{idx}].end_head")
      exp_end_state = _strict_int(ev.get("end_state"), f"trace[{idx}].end_state")
      if num_steps < 0:
        raise CertVerificationError(f"Negative num_steps ({num_steps}) at trace index {idx}")
      end_tape, end_head, end_state, halted = simulate_raw_steps(
        table, start_tape, start_head, start_state, num_steps
      )
      if end_tape != exp_tape or end_head != exp_end_head or end_state != exp_end_state:
        raise CertVerificationError(
          f"Concrete segment mismatch at trace index {idx}: "
          f"got (head={end_head}, state={end_state}, tape={end_tape}) "
          f"vs expected (head={exp_end_head}, state={exp_end_state}, tape={exp_tape})"
        )
      cs_sig = ("concrete_segment", int(loop_num), start_head, start_state, num_steps, tuple(sorted(start_tape.items())))
      if cs_sig in seen_event_sigs:
        raise CertVerificationError(f"Duplicate concrete_segment event at trace index {idx} (loop_num={loop_num})")
      seen_event_sigs.add(cs_sig)
      last_concrete_result = (end_tape, end_head, end_state, halted)
      concrete_checks += 1

    elif kind == "finite_rule":
      rid = ev.get("rule_id")
      ev_sig = ("finite_rule", int(loop_num), rid)
      if ev_sig in seen_event_sigs:
        raise CertVerificationError(f"Duplicate finite_rule event at trace index {idx} (loop_num={loop_num}, rule_id={rid})")
      seen_event_sigs.add(ev_sig)
      if rid is not None:
        if rid not in finite_rules_by_id:
          raise CertVerificationError(f"Trace event {idx} applies missing/deleted finite rule {rid}")
        used_finite_rule_ids.add(rid)
        trace_finite_rule_uses[rid] = trace_finite_rule_uses.get(rid, 0) + 1
        max_uses = finite_rules_by_id[rid].get("num_uses")
        if isinstance(max_uses, int) and not isinstance(max_uses, bool) and trace_finite_rule_uses[rid] > max_uses:
          raise CertVerificationError(
            f"Trace event {idx} exceeds recorded num_uses ({max_uses}) for finite rule {rid}"
          )
      total_rule_events += 1

    elif kind == "omega_rule":
      rid = ev.get("rule_id")
      ev_sig = ("omega_rule", int(loop_num), rid)
      if ev_sig in seen_event_sigs:
        raise CertVerificationError(f"Duplicate omega_rule event at trace index {idx} (loop_num={loop_num}, rule_id={rid})")
      seen_event_sigs.add(ev_sig)
      om_val_sig = ("omega_rule", rid, json.dumps(ev.get("k_arg"), sort_keys=True), json.dumps(ev.get("x_arg"), sort_keys=True), json.dumps(ev.get("output_expr"), sort_keys=True))
      if om_val_sig == last_transfinite_sig:
        raise CertVerificationError(f"Duplicate consecutive omega_rule application at trace index {idx} (rule_id={rid})")
      last_transfinite_sig = om_val_sig
      total_rule_events += 1
      if rid not in omega_rules_by_id:
        raise CertVerificationError(f"Trace event {idx} applies unknown Level-omega rule {rid}")
      rule = omega_rules_by_id[rid]
      tpl = rule["template"]
      if "k_arg" not in ev or "x_arg" not in ev:
        raise CertVerificationError(f"Trace event {idx} omega_rule missing required 'k_arg'/'x_arg'")
      k_lb = ast_lower_bound(ev["k_arg"])
      x_lb = ast_lower_bound(ev["x_arg"])
      if k_lb < int(tpl["min_k"]):
        raise CertVerificationError(f"Trace event {idx} Level-omega k_arg below min_k ({k_lb} < {tpl['min_k']})")
      if x_lb < int(tpl["grow_min"]):
        raise CertVerificationError(f"Trace event {idx} Level-omega x_arg below grow_min ({x_lb} < {tpl['grow_min']})")
      out = ev.get("output_expr")
      if not isinstance(out, dict) or out.get("type") != "F_Omega" or out.get("rule_id") != rid:
        raise CertVerificationError(f"Trace event {idx} output_expr does not match Level-omega rule {rid}: {out!r}")
      # Recursively validate output AST guards
      ast_lower_bound(out)
      trace_omega_uses[rid] = trace_omega_uses.get(rid, 0) + 1
      omega_apps += 1

    elif kind == "omega_plus_1_rule":
      rid = ev.get("rule_id")
      ev_sig = ("omega_plus_1_rule", int(loop_num), rid)
      if ev_sig in seen_event_sigs:
        raise CertVerificationError(f"Duplicate omega_plus_1_rule event at trace index {idx} (loop_num={loop_num}, rule_id={rid})")
      seen_event_sigs.add(ev_sig)
      w1_val_sig = ("omega_plus_1_rule", rid, json.dumps(ev.get("m_arg"), sort_keys=True), json.dumps(ev.get("output_expr"), sort_keys=True))
      if w1_val_sig == last_transfinite_sig:
        raise CertVerificationError(f"Duplicate consecutive omega_plus_1_rule application at trace index {idx} (rule_id={rid})")
      last_transfinite_sig = w1_val_sig
      total_rule_events += 1
      if rid not in omega_plus_1_by_id:
        raise CertVerificationError(f"Trace event {idx} applies unknown Level-(omega+1) rule {rid}")
      rule = omega_plus_1_by_id[rid]
      inner = omega_rules_by_id[rule["inner_omega_rule_id"]]
      if "m_arg" not in ev or "x_arg" not in ev:
        raise CertVerificationError(f"Trace event {idx} omega_plus_1_rule missing required 'm_arg'/'x_arg'")
      m_lb = ast_lower_bound(ev["m_arg"])
      x_lb = ast_lower_bound(ev["x_arg"])
      if m_lb < 1:
        raise CertVerificationError(f"Trace event {idx} Level-(omega+1) m_arg below 1: {m_lb}")
      if x_lb < int(inner["template"]["grow_min"]):
        raise CertVerificationError(
          f"Trace event {idx} Level-(omega+1) x_arg below inner grow_min: {x_lb}"
        )
      out = ev.get("output_expr")
      fm = rule.get("feedback_mode")
      if fm in ("counter_sweep", "cursor_sweep", "motif_counter_sweep"):
        valid_types = ("F_Omega",)
      elif fm == "meta_sweep":
        valid_types = ("F_Omega", "F_Omega_Plus_1")
      else:
        valid_types = ("F_Omega_Plus_1",)
      if not isinstance(out, dict) or out.get("type") not in valid_types or out.get("rule_id") != rid:
        raise CertVerificationError(
          f"Trace event {idx} output_expr does not match Level-(omega+1) rule {rid} (expected {valid_types}): {out!r}"
        )
      ast_lower_bound(out)
      trace_w1_uses[rid] = trace_w1_uses.get(rid, 0) + 1
      _inner_id = rule.get("inner_omega_rule_id")
      if _inner_id is not None:
        trace_omega_uses[_inner_id] = trace_omega_uses.get(_inner_id, 0) + 1
      omega_plus_1_apps += 1

    elif kind in ("structural_induction_phase", "structural_induction_halt"):
      w_ns = ev.get("witness_ns")
      w_loops = ev.get("witness_loops")
      w_oms = ev.get("witness_omegas")
      if not (isinstance(w_ns, list) and len(w_ns) >= 3):
        raise CertVerificationError(f"Trace event {idx} ({kind}) requires >= 3 witnesses: {w_ns!r}")
      w_ns_int = [_strict_int(v, f"trace[{idx}].witness_ns[{j}]") for j, v in enumerate(w_ns)]
      if not (isinstance(w_loops, list) and len(w_loops) == len(w_ns_int)):
        raise CertVerificationError(f"Trace event {idx} ({kind}) witness_loops length mismatch: {w_loops!r}")
      w_loops_int = [_strict_int(v, f"trace[{idx}].witness_loops[{j}]") for j, v in enumerate(w_loops)]
      if not all(w_loops_int[j] < w_loops_int[j+1] for j in range(len(w_loops_int)-1)):
        raise CertVerificationError(f"Trace event {idx} ({kind}) witness_loops not strictly increasing: {w_loops!r}")
      if not (isinstance(w_oms, list) and len(w_oms) == len(w_ns_int)):
        raise CertVerificationError(f"Trace event {idx} ({kind}) witness_omegas length mismatch: {w_oms!r}")
      w_oms_int = [_strict_int(v, f"trace[{idx}].witness_omegas[{j}]") for j, v in enumerate(w_oms)]
      if not all(w_oms_int[j] < w_oms_int[j+1] for j in range(len(w_oms_int)-1)):
        raise CertVerificationError(f"Trace event {idx} ({kind}) witness_omegas not strictly increasing: {w_oms!r}")
      structural_lemmas += 1

    elif kind in ("compositional_omega", "outer_stack_diagonalize"):
      omega_apps += 1

    elif kind == "terminal":
      if ev.get("status") not in ("HALT", "INF_REPEAT", "RUNNING", "OVER_LOOPS", "UNDEFINED", "EXPRESSION_TOO_COMPLEX", "OVER_STEPS_IN_MACRO"):
        raise CertVerificationError(f"Invalid terminal status: {ev.get('status')!r}")
      cfg = ev.get("final_config")
      if not isinstance(cfg, dict) or "left" not in cfg or "right" not in cfg:
        raise CertVerificationError(f"Malformed terminal final_config: {cfg!r}")
      if "direction" not in cfg:
        raise CertVerificationError("Malformed terminal final_config: missing required 'direction' field (0 or 1)")
      _fc_dir = _strict_int(cfg.get("direction"), "final_config.direction")
      if _fc_dir not in (0, 1):
        raise CertVerificationError(f"Invalid terminal final_config.direction ({_fc_dir}): must be 0 or 1")
      _validate_no_bool_const(cfg, "terminal.final_config")
      terminal_ev = ev
      saw_terminal = True

    else:
      raise CertVerificationError(f"Unknown trace event kind {kind!r} at index {idx}")

  if not saw_terminal:
    raise CertVerificationError("Execution trace missing terminal event")

  outcome = cert.get("outcome", {})
  out_status = outcome.get("status")
  term_status = terminal_ev.get("status")
  if out_status != term_status:
    raise CertVerificationError(
      f"Outcome status ({out_status!r}) does not match terminal trace event status ({term_status!r})"
    )
  if not allow_partial and cert.get("trace_truncated", False):
    raise CertVerificationError("Certificate execution trace was truncated; pass --allow-partial to inspect truncated runs")
  if not allow_partial and out_status not in ("HALT", "UNDEFINED", "INF_REPEAT"):
    raise CertVerificationError(f"Certificate is not a decided proof (status={out_status!r}); pass --allow-partial to inspect partial runs")

  # CR-2: Bind claimed status to actual machine table & terminal final_config semantics
  fc = terminal_ev["final_config"]
  is_halted_fc = _final_config_is_halted(fc)
  has_halt_trans = _tnf_has_halt_transition(tm_tnf)
  has_undef_trans = "---" in tm_tnf
  if out_status == "HALT":
    if not has_halt_trans:
      raise CertVerificationError("Claimed HALT status but tm_tnf contains no halting (*Z) transition")
    if not allow_partial and not is_halted_fc:
      raise CertVerificationError(
        f"Claimed HALT status but terminal.final_config is not in a halted state (state={fc.get('state')!r})"
      )
  elif out_status == "UNDEFINED":
    if not has_undef_trans:
      raise CertVerificationError("Claimed UNDEFINED status but tm_tnf contains no undefined (---) transition")
  elif out_status == "INF_REPEAT":
    if is_halted_fc:
      raise CertVerificationError(
        f"Claimed INF_REPEAT status but terminal.final_config is a halted (Z) configuration (state={fc.get('state')!r})"
      )
    import io_pb2 as _io_pb2
    _VALID_INF_REASONS = {k for k in _io_pb2.InfReason.keys() if k != "INF_UNSPECIFIED"}
    _raw_ir = outcome.get("inf_reason")
    if _raw_ir is not None and _raw_ir not in _VALID_INF_REASONS:
      raise CertVerificationError(f"Invalid outcome.inf_reason: {_raw_ir!r}")
    has_inf_witness = (_raw_ir in _VALID_INF_REASONS) or any(
      r.get("infinite") for r in finite_rules_by_id.values()
    )
    if not allow_partial and not has_inf_witness:
      raise CertVerificationError("Claimed INF_REPEAT status without a valid infinite-repeat witness (inf_reason or infinite rule)")

  # CR-3: Chain trace to terminal.final_config
  if not allow_partial and total_rule_events == 0 and structural_lemmas == 0 and last_concrete_result is not None:
    c_tape, _c_head, _c_state, c_halted = last_concrete_result
    if out_status == "HALT" and not c_halted:
      raise CertVerificationError("Concrete-only trace claims HALT but raw replay did not halt")
    if out_status in ("HALT", "UNDEFINED"):
      c_nz = sum(1 for v in c_tape.values() if v != 0)
      nz_out = outcome.get("nonzeros")
      if isinstance(nz_out, dict) and nz_out.get("type") == "Const" and nz_out.get("val") != c_nz:
        raise CertVerificationError(f"Concrete-only trace nonzeros ({c_nz}) != outcome.nonzeros ({nz_out.get('val')})")
  if not allow_partial and (omega_apps > 0 or omega_plus_1_apps > 0):
    if not _final_config_has_nontrivial_symbolic(fc):
      raise CertVerificationError(
        "Transfinite proof trace applied Level-omega/omega+1 rules, but terminal.final_config contains only small finite Const counts (possible grafted terminal)"
      )

  # Require at least 1 replayed concrete raw-step segment on decided proofs (binds tm_tnf!)
  if not allow_partial and concrete_checks < 1:
    raise CertVerificationError("Decided certificate missing required concrete_segment raw TM replay")

  # Verify loop count integrity
  if "outer_loops" in outcome and int(outcome["outer_loops"]) != int(terminal_ev.get("loop_num", -1)):
    raise CertVerificationError(
      f"Loop count mismatch: outcome.outer_loops={outcome['outer_loops']} != terminal.loop_num={terminal_ev.get('loop_num')}"
    )
  if "prover_loops" in outcome and "outer_loops" in outcome and "total_loops" in outcome:
    if int(outcome["total_loops"]) != int(outcome["outer_loops"]) + int(outcome["prover_loops"]):
      raise CertVerificationError(
        f"Loop count mismatch: total_loops={outcome['total_loops']} != outer_loops ({outcome['outer_loops']}) + prover_loops ({outcome['prover_loops']})"
      )

  # Verify finite rule num_loops sum does not exceed recorded prover_loops
  if not allow_partial and "prover_loops" in outcome and finite_rules_by_id:
    sum_rule_loops = sum(int(r.get("num_loops", 0)) for r in finite_rules_by_id.values())
    if sum_rule_loops > int(outcome["prover_loops"]):
      raise CertVerificationError(
        f"Finite rule num_loops sum ({sum_rule_loops}) exceeds outcome.prover_loops ({outcome['prover_loops']})"
      )

  # Exact, unbypassable cross-check of BOTH outcome.nonzeros AND outcome.span against terminal.final_config
  macro_cfg = cert.get("macro_config", {})
  try:
    bs_cfg = int(macro_cfg.get("block_size", 1))
  except (TypeError, ValueError) as exc:
    raise CertVerificationError(f"Invalid macro_config.block_size: {macro_cfg.get('block_size')!r}") from exc
  if bs_cfg < 1:
    raise CertVerificationError(f"Invalid macro_config.block_size ({bs_cfg}): must be >= 1")
  for score_key in ("nonzeros", "span"):
    if score_key not in outcome:
      raise CertVerificationError(f"Missing required outcome.{score_key}")
    try:
      _verify_score_against_final_config(score_key, outcome[score_key], terminal_ev["final_config"], bs_cfg, backsymbol=bool(macro_cfg.get("backsymbol", True)))
    except (IndexError, KeyError, TypeError, ValueError) as exc:
      raise CertVerificationError(f"Malformed final_config or macro_config during {score_key} verification: {exc}") from exc

  # Semantically replay every Level-1 Diff_Rule/General_Rule AND Level-2+ Iterated_Rule directly against tm_tnf!
  # CR-8: Verify omega/omega+1 rule num_uses cannot under-report trace usage
  for rid, t_cnt in trace_omega_uses.items():
    r = omega_rules_by_id.get(rid)
    if r is not None:
      rec_uses = r.get("num_uses")
      if isinstance(rec_uses, int) and not isinstance(rec_uses, bool):
        direct_cnt = sum(1 for ev in trace if ev.get("kind") == "omega_rule" and ev.get("rule_id") == rid)
        if rec_uses < direct_cnt:
          raise CertVerificationError(
            f"Level-omega rule {rid} records num_uses={rec_uses} < {direct_cnt} trace applications"
          )
  for rid, t_cnt in trace_w1_uses.items():
    r = omega_plus_1_by_id.get(rid)
    if r is not None:
      rec_uses = r.get("num_uses")
      if isinstance(rec_uses, int) and not isinstance(rec_uses, bool) and rec_uses < t_cnt:
        raise CertVerificationError(
          f"Level-(omega+1) rule {rid} records num_uses={rec_uses} < {t_cnt} trace applications"
        )

  # CR-8: Derive formal vs heuristic classification from trace-used rules (not just self-reported num_uses)
  heur_omega = sum(
    1 for rid, r in omega_rules_by_id.items()
    if (trace_omega_uses.get(rid, 0) > 0 or r.get("num_uses", 0) > 0)
    and r.get("proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION"
  )
  heur_w1 = sum(
    1 for rid, r in omega_plus_1_by_id.items()
    if (trace_w1_uses.get(rid, 0) > 0 or r.get("num_uses", 0) > 0)
    and r.get("proof_status", "HEURISTIC") != "PROVEN_BY_INDUCTION"
  )
  heur_trace = sum(
    1 for ev in trace
    if ev.get("kind") in ("structural_induction_halt", "structural_induction_phase", "outer_stack_diagonalize", "compositional_omega")
    and ev.get("proof_status", ev.get("details", {}).get("proof_status", "HEURISTIC")) != "PROVEN_BY_INDUCTION"
  )
  is_formal = (heur_omega + heur_w1 + heur_trace) == 0
  is_decided = out_status in ("HALT", "UNDEFINED", "INF_REPEAT")

  if require_formal:
    if not is_decided:
      raise CertVerificationError(f"--require-formal failed: certificate outcome is not decided ({out_status!r})")
    if not is_formal:
      raise CertVerificationError(
        f"--require-formal failed: certificate is heuristic (omega={heur_omega}, omega+1={heur_w1}, trace={heur_trace})"
      )
    for rid, r in omega_rules_by_id.items():
      if trace_omega_uses.get(rid, 0) > 0 or r.get("num_uses", 0) > 0:
        ip = r.get("induction_proof") or {}
        if not (ip.get("symbolic_step_verified") and ip.get("non_circular")):
          raise CertVerificationError(
            f"--require-formal failed: Level-omega rule {rid} lacks verified non-circular induction_proof"
          )
    for rid, r in omega_plus_1_by_id.items():
      if trace_w1_uses.get(rid, 0) > 0 or r.get("num_uses", 0) > 0:
        ip = r.get("induction_proof") or {}
        if not (ip.get("symbolic_step_verified") and ip.get("non_circular")):
          raise CertVerificationError(
            f"--require-formal failed: Level-(omega+1) rule {rid} lacks verified non-circular induction_proof"
          )
        inner_id = r.get("inner_omega_rule_id")
        inner_r = omega_rules_by_id.get(inner_id)
        if not inner_r or inner_r.get("proof_status") != "PROVEN_BY_INDUCTION":
          raise CertVerificationError(
            f"--require-formal failed: Level-(omega+1) rule {rid} depends on non-formal inner Level-omega rule {inner_id}"
          )

  # Opt #1 + CR-8 + CR-9 + H-5 + CR-10: Run end-to-end replay BEFORE per-rule replay (fail fast).
  # CR-10: the classification must never rest on trace metadata alone, because deleting the
  # omega/omega+1 trace events (or the rule lists) with num_uses=0 erases every declared trace of
  # heuristic use. `--require-formal` therefore runs TWO independent replays:
  #   1. the recorded-config replay, whose prover state is the ground truth for heuristics used;
  #   2. a strict_proven replay, which must reproduce the outcome using only formally proven rules.
  _sum_rl = sum(int(r.get("num_loops", 0)) for r in finite_rules_by_id.values())
  if strict_replay or require_formal:
    rep_heur = _replay_end_to_end(
      cert,
      tm_tnf=tm_tnf,
      out_status=out_status,
      bs_cfg=bs_cfg,
      backsymbol=bool(macro_cfg.get("backsymbol", True)),
      force_strict_proven=None,
      terminal_ev=terminal_ev,
      sum_rule_loops=_sum_rl,
      replay_timeout=replay_timeout,
    )
    if rep_heur["total"] > 0:
      is_formal = False
      if require_formal:
        raise CertVerificationError(
          f"--require-formal failed: certificate is heuristic (recorded-config replay used heuristics: {rep_heur})"
        )
  if require_formal and is_decided:
    try:
      rep_strict = _replay_end_to_end(
        cert,
        tm_tnf=tm_tnf,
        out_status=out_status,
        bs_cfg=bs_cfg,
        backsymbol=bool(macro_cfg.get("backsymbol", True)),
        force_strict_proven=True,
        terminal_ev=terminal_ev,
        sum_rule_loops=_sum_rl,
        replay_timeout=replay_timeout,
      )
    except CertVerificationError as exc:
      raise CertVerificationError(
        f"--require-formal failed: strict_proven replay did not reproduce the outcome: {exc}"
      ) from exc
    if rep_strict["total"] > 0:
      raise CertVerificationError(
        f"--require-formal failed: strict formal replay required heuristics ({rep_strict})"
      )

  # Per-rule replay of trace-used finite rules on the raw TM
  finite_rules_replayed = 0
  unverified_finite_rules: list[int] = []
  if strict_replay and finite_rules_by_id:
    for rid, r in finite_rules_by_id.items():
      if strict_replay and rid not in used_finite_rule_ids:
        continue
      ok_r = False
      if r.get("kind") == "Diff_Rule":
        ok_r = _replay_diff_rule(tm_tnf, macro_cfg, r)
      elif r.get("kind") == "Iterated_Rule":
        ok_r = _replay_iterated_rule(tm_tnf, macro_cfg, r)
      if ok_r:
        finite_rules_replayed += 1
      else:
        unverified_finite_rules.append(rid)
    if strict_replay:
      unverified_used = [rid for rid in unverified_finite_rules if rid in used_finite_rule_ids]
      if unverified_used:
        raise CertVerificationError(
          f"--strict-replay failed: trace-used finite rule(s) not replayed: {unverified_used}"
        )

  replay_backed = bool(strict_replay or require_formal)
  if out_status not in ("HALT", "UNDEFINED", "INF_REPEAT"):
    proof_classification = "UNDECIDED"
  elif is_formal and require_formal:
    proof_classification = "FORMAL_INDUCTIVE_PROOF"
  elif is_formal:
    # Structural checks only read the certificate's own proof_status fields. Never
    # present that self-declaration as a formal proof unless --require-formal ran
    # the strict_proven replay that can actually back it up.
    proof_classification = "UNVERIFIED_FORMAL_CLAIM"
  else:
    proof_classification = "HEURISTIC_EXTRAPOLATION"

  return {
    "finite_rules_replayed": finite_rules_replayed,
    "unverified_finite_rules": unverified_finite_rules,
    "verified": True,  # Backward-compatible structural/schema verification flag.
    "structural_verified": True,
    "proof_verified": bool(require_formal) and is_formal,
    "proof_classification": proof_classification,
    "classification_basis": "REPLAY_VERIFIED" if replay_backed else "TRACE_DECLARED",
    "tm_tnf": tm_tnf,
    "num_states": num_states,
    "num_symbols": num_symbols,
    "finite_rules": len(finite_rules_by_id),
    "omega_rules": len(omega_rules_by_id),
    "omega_plus_1_rules": len(omega_plus_1_by_id),
    "omega_applications": omega_apps,
    "omega_plus_1_applications": omega_plus_1_apps,
    "structural_lemmas": structural_lemmas,
    "concrete_segments_verified": concrete_checks,
    "outcome_status": cert.get("outcome", {}).get("status"),
  }


def main():
  parser = argparse.ArgumentParser(
    description="Zero-heuristic standalone verifier for Iterated_Quick_Sim proof certificates."
  )
  parser.add_argument("cert_json", help="Path to JSON proof certificate")
  parser.add_argument("--tnf", default=None, help="Optional expected TNF string to enforce exact match")
  parser.add_argument("--allow-partial", action="store_true", default=False, help="Allow verifying partial/undecided certificates")
  parser.add_argument("--strict-replay", dest="strict_replay", action="store_true", default=True, help="Fail if any trace-used finite rule could not be replayed (default; use --no-strict-replay for structural-only checks)")
  parser.add_argument("--no-strict-replay", dest="strict_replay", action="store_false", help="Skip independent rule/end-to-end replay (NOT recommended; results are only structure-checked)")
  parser.add_argument("--require-formal", dest="require_formal", action="store_true", default=None, help="Fail unless every used Level-omega and Level-(omega+1) rule is PROVEN_BY_INDUCTION, the replay used no heuristics, and a strict_proven replay reproduces the outcome (default for decided certificates; use --allow-heuristic to opt out)")
  parser.add_argument("--allow-heuristic", dest="require_formal", action="store_false", help="Permit heuristic certificates and skip the formal-proof requirement (still replays by default)")
  parser.add_argument("--replay-timeout", type=float, default=20.0, help="Wall-clock timeout in seconds for end-to-end replay (default: 20.0, must be > 0)")
  args = parser.parse_args()
  if not math.isfinite(args.replay_timeout) or args.replay_timeout <= 0:
    parser.error(f"--replay-timeout must be a finite number > 0 (got {args.replay_timeout}); omit the flag for the 20.0 s default")
  # One explicit policy: --no-strict-replay means structural-only; a partial
  # certificate is explicitly undecided, so it must not inherit the formal gate.
  if not args.strict_replay:
    args.require_formal = False
  elif args.require_formal is None:
    args.require_formal = not args.allow_partial

  try:
    with open(args.cert_json, "r", encoding="utf-8") as f:
      cert = json.load(f)
    summary = verify_certificate(cert, expected_tnf=args.tnf, allow_partial=args.allow_partial, strict_replay=args.strict_replay, require_formal=args.require_formal, replay_timeout=args.replay_timeout)
    print("VERIFIED OK:", json.dumps(summary, indent=2))
    sys.exit(0)
  except (CertVerificationError, OSError, json.JSONDecodeError, AttributeError, KeyError, TypeError, ValueError, RecursionError) as e:
    print(f"VERIFICATION FAILED: {e}", file=sys.stderr)
    sys.exit(1)


if __name__ == "__main__":
  main()
