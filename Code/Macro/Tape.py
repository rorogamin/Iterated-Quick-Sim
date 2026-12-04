"""
Turing Machine tape which compresses repeating symbols.

Combined with the k-block macro machine, this is very powerful compression.
Combined with an automated prover, this can prove Xmas Trees.
"""

import sys

sys.path.append("..")
from Big_Interval import BigInterval
from Exp_Int import ExpIntGaveUp, sum_exp_ints
from Iterated_Expression import IteratedExprGaveUp
from NatExpr import (
  _CONST_INT_CACHE,
  _CONST_INT_CACHE_MAX,
  ConstInt,
  InfNat,
  NatExpr,
  short_approx_or_full_str,
  to_BigInterval,
)
from Macro.Turing_Machine import block_size


def _safe_big_interval_sum(terms):
  """Lower-bound a symbolic sum when exact arithmetic gives up."""
  total = BigInterval(0)
  for term in terms:
    try:
      total = total + to_BigInterval(term)
    except (ExpIntGaveUp, IteratedExprGaveUp, NotImplementedError, TypeError, ValueError):
      # A term with no BigInterval form cannot be bounded; skipping it keeps the
      # result a lower bound, which is all the fallback promises.
      continue
  return total


# Useful Tool
def reverse(in_list):
  reversed_in_list = list(in_list)
  reversed_in_list.reverse()
  return reversed_in_list



class Motif_Symbol:
  # Multi-block RLE motif symbol representing a contiguous repeating tuple of
  # macro symbols (e.g. (A, B, C)^N on Chain_Tape), with optional per-slot counts.
  # Lazily unpacks 1 copy when the TM head accesses it so transition semantics remain exact.
  __slots__ = ("pattern", "counts")

  def __init__(self, pattern, counts=None):
    self.pattern = tuple(pattern)
    self.counts = None if counts is None else tuple(counts)

  def __eq__(self, other):
    return isinstance(other, Motif_Symbol) and self.pattern == other.pattern and self.counts == other.counts

  def __hash__(self):
    return hash(("Motif_Symbol", self.pattern, self.counts))

  @property
  def depth(self):
    return 1 + max((s.depth for s in self.pattern if isinstance(s, Motif_Symbol)), default=0)

  def __repr__(self):
    if self.counts is None:
      return "(" + " ".join(str(x) for x in self.pattern) + ")"
    parts = []
    for sym, cnt in zip(self.pattern, self.counts):
      if cnt == 1:
        parts.append(str(sym))
      else:
        cs = cnt.approx_str() if hasattr(cnt, "approx_str") else str(cnt)
        parts.append(f"{sym}^({cs})")
    return "(" + " ".join(parts) + ")"

  __str__ = __repr__


def eval_motif_symbol(sym, eval_symbol):
  """Evaluate nonzero count of a plain macro symbol or Motif_Symbol."""
  if isinstance(sym, Motif_Symbol):
    if sym.counts is None:
      return sum((eval_motif_symbol(sub, eval_symbol) for sub in sym.pattern), 0)
    tot = 0
    for sub, cnt in zip(sym.pattern, sym.counts):
      sv = eval_motif_symbol(sub, eval_symbol)
      if sv:
        tot = tot + sv * cnt
    return tot
  return eval_symbol(sym)


def motif_block_size(sym):
  """Compute cell span of a plain macro symbol or Motif_Symbol."""
  if isinstance(sym, Motif_Symbol):
    if sym.counts is None:
      return sum((motif_block_size(sub) for sub in sym.pattern), 0)
    tot = 0
    for sub, cnt in zip(sym.pattern, sym.counts):
      tot = tot + motif_block_size(sub) * cnt
    return tot
  return block_size(sym)


from NatExpr import ConstInt as _CONST_INT_CLS


def _blk_is_one(blk) -> bool:
  n = blk._num
  tn = type(n)
  if tn is _CONST_INT_CLS:
    return n.val == 1
  if tn is int:
    return n == 1
  return n == 1


def compress_half_tape_motifs(half_tape, min_reps=3, return_mod=False):
  # Fold contiguous unit-count repetitions of 2- or 3-block motifs (and merge
  # adjacent matching Motif_Symbol blocks) on a half-tape. Preserves tape[0] (inf).
  n = len(half_tape)
  if n < 4:
    return (half_tape, None) if return_mod else half_tape
  res = [half_tape[0]]
  first_mod = None
  i = 1
  while i < n:
    blk = half_tape[i]
    bsym = blk.symbol
    # Merge adjacent identical Motif_Symbol blocks
    if type(bsym) is Motif_Symbol:
      if len(res) > 1 and res[-1].symbol == bsym:
        res[-1].num += blk._num
        idx = len(res) - 1
        first_mod = idx if first_mod is None else min(first_mod, idx)
      else:
        res.append(blk)
      i += 1
      continue

    # Non-unit blocks cannot extend a unit-count motif or start a new unit-count motif
    if not _blk_is_one(blk):
      res.append(blk)
      i += 1
      continue

    # Check if the previous block in res is a Motif_Symbol whose pattern matches right here!
    if len(res) > 1:
      prev_sym = res[-1].symbol
      if type(prev_sym) is Motif_Symbol and prev_sym.counts is None:
        pat = prev_sym.pattern
        L = len(pat)
        if i + L <= n and bsym == pat[0]:
          ok = True
          for j in range(1, L):
            bj = half_tape[i + j]
            if bj.symbol != pat[j] or not _blk_is_one(bj):
              ok = False
              break
          if ok:
            res[-1].num += 1
            idx = len(res) - 1
            first_mod = idx if first_mod is None else min(first_mod, idx)
            i += L
            continue

    # Try to form a new Motif_Symbol of period L in (2, 3) when >= min_reps copies appear
    matched = False
    for L in (2, 3):
      if i + L * min_reps <= n:
        # Must be unit-count blocks (allowing depth-1 Motif_Symbol) with at least 2 distinct symbols
        valid_pat = True
        for j in range(1, L):
          bj = half_tape[i + j]
          if not _blk_is_one(bj):
            valid_pat = False
            break
          s_j = bj.symbol
          if type(s_j) is Motif_Symbol and (s_j.depth >= 2 or s_j.counts is not None):
            valid_pat = False
            break
        if not valid_pat:
          continue
        if L == 2:
          p0, p1 = bsym, half_tape[i + 1].symbol
          if p0 == p1:
            continue
          pat = (p0, p1)
        else:
          p0, p1, p2 = bsym, half_tape[i + 1].symbol, half_tape[i + 2].symbol
          if p0 == p1 == p2:
            continue
          pat = (p0, p1, p2)
        reps = 1
        pos = i + L
        while pos + L <= n:
          ok = True
          for j in range(L):
            bj = half_tape[pos + j]
            if bj.symbol != pat[j] or not _blk_is_one(bj):
              ok = False
              break
          if ok:
            reps += 1
            pos += L
          else:
            break
        if reps >= min_reps:
          ms = Motif_Symbol(pat)
          if len(res) > 1 and res[-1].symbol == ms:
            res[-1].num += reps
          else:
            res.append(Repeated_Symbol(ms, reps))
          idx = len(res) - 1
          first_mod = idx if first_mod is None else min(first_mod, idx)
          i = pos
          matched = True
          break
    if not matched:
      res.append(blk)
      i += 1
  return (res, first_mod) if return_mod else res


def _is_parenthesized(s: str) -> bool:
  if not (s.startswith("(") and s.endswith(")")):
    return False
  depth = 0
  for i, ch in enumerate(s):
    if ch == "(":
      depth += 1
    elif ch == ")":
      depth -= 1
      if depth == 0:
        return i == len(s) - 1
  return False


class Repeated_Symbol:
  """Slice of tape with repetitions."""

  __slots__ = ("symbol", "_num", "_stripped")

  def __init__(self, symbol, number_of_repetitions):
    self.symbol = symbol
    self.num = number_of_repetitions

  @property
  def num(self):
    return self._num

  @num.setter
  def num(self, number_of_repetitions):
    num = NatExpr.wrap(number_of_repetitions)
    self._num = num
    if type(num) is ConstInt:
      self._stripped = (self.symbol, 1) if num.val == 1 else self.symbol
    elif num.is_inf:
      self._stripped = (self.symbol, -1)
    elif num == 1:
      self._stripped = (self.symbol, 1)
    else:
      self._stripped = self.symbol

  def __eq__(self, other):
    return isinstance(other, self.__class__) and other.symbol == self.symbol and other.num == self.num

  def __hash__(self):
    return hash((self.symbol, self.num))

  def to_string(self, html_format, full_reps, use_big_interval=True):
    if hasattr(self.symbol, "is_embedded"):
      return str(self.symbol)

    num_str = short_approx_or_full_str(
      self.num,
      max_chars=0 if full_reps else 100,
    )
    if (num_str.startswith("~") or " " in num_str) and not _is_parenthesized(num_str):
      num_str = f"({num_str})"

    if html_format:
      return "%s<sup>%s</sup>" % (str(self.symbol), num_str)
    else:
      return "%s^%s" % (str(self.symbol), num_str)

  def __repr__(self):
    return self.to_string(html_format=False, full_reps=False)

  def copy(self):
    new = Repeated_Symbol.__new__(Repeated_Symbol)
    new.symbol = self.symbol
    new._num = self._num
    new._stripped = self._stripped
    return new


def format_state_dir(state, dir, html_format=False):
  if state is None:
    state_str = "-"
  else:
    state_str = state.print_with_dir(dir)

  if getattr(state, "is_embedded_in_tape", False):
    dir_str = state_str
  else:
    if dir:
      dir_str = "%s>" % state_str
    else:
      dir_str = "<%s" % state_str

  if html_format:
    dir_str = "<b>%s</b>" % dir_str

  return dir_str


class Chain_Tape:
  """Stores the turing machine tape with repetition compression."""

  # Total number of times tapes are copied. Copies are expensive.
  num_copies = 0

  def init(self, init_symbol, init_dir, options):
    self.dir = init_dir
    self.tape = [[], []]
    self.tape[0].append(Repeated_Symbol(init_symbol, InfNat()))
    self.tape[1].append(Repeated_Symbol(init_symbol, InfNat()))
    self.options = options
    self.score_is_fallback = False

  def compressed_size(self):
    """Get compressed length of tape."""
    return len(self.tape[0]) + len(self.tape[1])

  def get_macro_size(self):
    """Get total number of finite macro cells on the tape."""
    blocks = [block._num for block in self.tape[0][1:]] + [block._num for block in self.tape[1][1:]]
    try:
      return sum_exp_ints(blocks)
    except (ExpIntGaveUp, IteratedExprGaveUp):
      try:
        return max(blocks, default=0)
      except (TypeError, ExpIntGaveUp, IteratedExprGaveUp):
        return blocks[0] if blocks else 0

  def __eq__(self, other):
    return isinstance(other, self.__class__) and other.dir == self.dir and other.tape == self.tape

  def __repr__(self):
    return self.print_with_state(None)

  def print_with_state(self, state, use_big_interval=None):
    if use_big_interval is None:
      use_big_interval = getattr(self.options, "big_interval", True)
    left_tape = " ".join(
      sym.to_string(self.options.html_format, self.options.full_reps, use_big_interval=use_big_interval)
      for sym in self.tape[0]
    )
    right_tape = " ".join(
      sym.to_string(self.options.html_format, self.options.full_reps, use_big_interval=use_big_interval)
      for sym in reverse(self.tape[1])
    )

    dir_str = format_state_dir(state, self.dir, self.options.html_format)

    return left_tape + " " + dir_str + " " + right_tape

  def copy(self):
    Chain_Tape.num_copies += 1
    new = Chain_Tape()
    new.dir = self.dir
    s0 = [x.copy() for x in self.tape[0]]
    s1 = [x.copy() for x in self.tape[1]]
    new.tape = [s0, s1]
    new.options = self.options
    new.score_is_fallback = getattr(self, "score_is_fallback", False)
    return new

  def get_nonzeros(self, eval_symbol, state_value):
    """Return number of nonzero symbols on the tape."""
    terms = [state_value]
    try:
      for dir in range(2):
        for block in self.tape[dir]:
          val = eval_motif_symbol(block.symbol, eval_symbol)
          if val:
            terms.append(val * block.num)
      return sum(terms, 0)
    except (ExpIntGaveUp, IteratedExprGaveUp):
      self.score_is_fallback = True
      return _safe_big_interval_sum(terms)

  def get_span(self, machine, state):
    """Return the number of base symbols from the first non-zero to the last."""
    # TODO: Tweak this by not counting leading 0s or trailing 0s
    terms = []
    try:
      for half in (self.tape[0][1:], self.tape[1][1:]):
        for block in half:
          bs = motif_block_size(block.symbol)
          terms.append(bs * block.num)
      if state and hasattr(state, "back_symbol"):
        terms.append(block_size(state.back_symbol))
      return sum(terms, 0)
    except (ExpIntGaveUp, IteratedExprGaveUp):
      self.score_is_fallback = True
      return _safe_big_interval_sum(terms)

  def _record_motif_mod(self, side, idx):
    if idx is None:
      return
    mods = getattr(self, "_motif_mod", None)
    if mods is None:
      mods = [None, None]
      self._motif_mod = mods
    mods[side] = idx if mods[side] is None else min(mods[side], idx)

  def consume_motif_mod(self):
    mods = getattr(self, "_motif_mod", None)
    if mods is None:
      return (None, None)
    res = (mods[0], mods[1])
    mods[0] = None
    mods[1] = None
    return res

  def _unpack_top_if_motif(self, side=None):
    if side is None:
      side = self.dir
    half = self.tape[side]
    if not half:
      return
    while half and isinstance(half[-1].symbol, Motif_Symbol):
      top = half[-1]
      pat = top.symbol.pattern
      cnts = top.symbol.counts
      mod_idx = len(half) - 1
      # Unpack one copy of the motif onto the head-adjacent end of half-tape
      if top.num == 1:
        half.pop()
        if half and half[-1].symbol == pat[0]:
          mod_idx = len(half) - 1
      else:
        top.num -= 1
      for idx_p, sym in enumerate(pat):
        c = 1 if cnts is None else cnts[idx_p]
        if half and half[-1].symbol == sym:
          half[-1].num += c
        else:
          half.append(Repeated_Symbol(sym, c))
      self._record_motif_mod(side, mod_idx)

  def compress_motifs(self, min_reps=3):
    # Compress repeating multi-block motifs on both half-tapes (never touching tape[dir][-1] head block).
    for side in (0, 1):
      half = self.tape[side]
      if len(half) <= 4:
        continue
      if side == self.dir:
        # Leave the head-adjacent top block untouched so the current symbol stays atomic
        head_blk = half[-1]
        comp, mod_idx = compress_half_tape_motifs(half[:-1], min_reps=min_reps, return_mod=True)
        comp.append(head_blk)
        self.tape[side] = comp
        self._record_motif_mod(side, mod_idx)
      else:
        comp, mod_idx = compress_half_tape_motifs(half, min_reps=min_reps, return_mod=True)
        self.tape[side] = comp
        self._record_motif_mod(side, mod_idx)

  def get_top_block(self):
    self._unpack_top_if_motif()
    return self.tape[self.dir][-1]

  def get_top_symbol(self):
    """Simply returns the current symbol"""
    self._unpack_top_if_motif()
    return self.tape[self.dir][-1].symbol

  def apply_single_move(self, new_symbol, new_dir):
    """Apply a single macro step. Delete old symbol, push new one."""
    ## Delete old symbol
    half_tape = self.tape[self.dir]
    top = half_tape[-1]
    top_num = top._num
    if type(top_num) is ConstInt:
      new_val = top_num.val - 1
      if new_val == 0:
        half_tape.pop()
      else:
        top._num = _CONST_INT_CACHE[new_val] if 0 <= new_val <= _CONST_INT_CACHE_MAX else ConstInt(new_val)
        top._stripped = (top.symbol, 1) if new_val == 1 else top.symbol
    else:
      # If not infinity, decrement (delete one symbol)
      top.num = top_num - 1
      # If there are none left, remove from the tape
      if top._num == 0:
        half_tape.pop()
    ## Push new symbol
    half_tape = self.tape[not new_dir]
    top = half_tape[-1]
    # If it is identical to the top symbol, combine them.
    if top.symbol == new_symbol:
      top_num = top._num
      if type(top_num) is ConstInt:
        new_val = top_num.val + 1
        top._num = _CONST_INT_CACHE[new_val] if 0 <= new_val <= _CONST_INT_CACHE_MAX else ConstInt(new_val)
        top._stripped = (top.symbol, 1) if new_val == 1 else top.symbol
      else:
        top.num = top_num + 1
    # Otherwise, just add it separately.
    else:
      block = Repeated_Symbol.__new__(Repeated_Symbol)
      block.symbol = new_symbol
      block._num = _CONST_INT_CACHE[1]
      block._stripped = (new_symbol, 1)
      half_tape.append(block)
    # Update direction
    self.dir = new_dir
    if getattr(self.options, "motif_rle", False):
      self.compress_motifs(min_reps=3)

  def apply_chain_move(self, new_symbol):
    """Apply a chain step which replaces an entire string of symbols.
    Returns the number of symbols replaced."""
    # Pop off old sequence
    num = self.tape[self.dir][-1].num
    # Can't pop off infinite symbols, TM will never halt
    if num.is_inf:
      return num
    self.tape[self.dir].pop()
    # Push on new one behind us
    half_tape = self.tape[not self.dir]
    top = half_tape[-1]
    if top.symbol == new_symbol:
      top.num += num
    else:
      half_tape.append(Repeated_Symbol(new_symbol, num))
    if getattr(self.options, "motif_rle", False):
      self.compress_motifs(min_reps=3)
    return num
