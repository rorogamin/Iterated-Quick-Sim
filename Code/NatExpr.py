from __future__ import annotations
from fractions import Fraction

import fractions
import math

from Big_Interval import BigInterval, _arrows_str
_EMPTY_VAR_LEVELS: dict = {}
_SCALAR_TYPES = (int, float, fractions.Fraction)


def is_scalar(value) -> bool:
  if type(value) in _SCALAR_TYPES:
    return True
  return isinstance(value, bool)


def is_const(value) -> bool:
  t = type(value)
  if t is int or t is float or t is fractions.Fraction:
    return True
  if isinstance(value, (int, float, fractions.Fraction)):
    return True
  return value.is_const


def get_var_levels(value) -> dict:
  """Return `{var: fgh_level}` for `value` (empty dict for constants)."""
  return getattr(value, "var_levels", _EMPTY_VAR_LEVELS)


_SMALL_BI_MAX = 256
_SMALL_BI_CACHE: tuple[BigInterval, ...] = tuple(BigInterval(i) for i in range(_SMALL_BI_MAX + 1))


def to_BigInterval(value, env=None):
  """Convert a BigInterval, NatExpr, Variable, or int into a BigInterval iteratively."""

  def resolve_leaf(v):
    t = type(v)
    if t is BigInterval:
      return v
    if t is int:
      return _SMALL_BI_CACHE[v] if 0 <= v <= _SMALL_BI_MAX else BigInterval(v)
    if t is ConstInt:
      iv = v.val
      return _SMALL_BI_CACHE[iv] if 0 <= iv <= _SMALL_BI_MAX else BigInterval(iv)
    if t in _SCALAR_TYPES:
      return BigInterval(v)
    return None

  def unwrap_var(v):
    while type(v).__name__ == "Variable":
      assert env is not None and v in env, f"Unbound variable {v}"
      v = env[v]
    return v

  def get_cached(v):
    if getattr(v, "is_const", False):
      return getattr(v, "__dict__", {}).get("_cached_big_interval")
    return None

  root = unwrap_var(value)
  leaf = resolve_leaf(root)
  if leaf is not None:
    return leaf
  cached = get_cached(root)
  if cached is not None:
    return cached

  memo: dict[int, BigInterval] = {}
  stack: list[tuple[object, bool]] = [(root, False)]

  def resolve(x):
    x = unwrap_var(x)
    res = resolve_leaf(x)
    if res is not None:
      return res
    return memo[id(x)]

  while stack:
    node, visited = stack.pop()
    nid = id(node)
    if nid in memo:
      continue
    cached = get_cached(node)
    if cached is not None:
      memo[nid] = cached
      continue
    if visited:
      res = node._bi_combine(resolve, env)
      memo[nid] = res
      if getattr(node, "is_const", False) and hasattr(node, "__dict__"):
        node._cached_big_interval = res
    else:
      if not hasattr(node, "_bi_children"):
        if isinstance(node, NatExpr):
          raise NotImplementedError(f"to_BigInterval not implemented for {type(node)}")
        memo[nid] = BigInterval(node)
        continue
      stack.append((node, True))
      for child in node._bi_children(env):
        c = unwrap_var(child)
        if resolve_leaf(c) is not None:
          continue
        cid = id(c)
        if cid in memo:
          continue
        cached = get_cached(c)
        if cached is not None:
          memo[cid] = cached
          continue
        stack.append((c, False))

  return memo[id(root)]


def _str_or_len(value, compute_len: bool):
  """Iteratively compute str(value) or len(str(value)) over expression DAGs."""

  def cached_or_leaf(v):
    d = getattr(v, "__dict__", None)
    if d is not None and "formula_str" in d:
      s = d["formula_str"]
      return len(s) if compute_len else s
    if isinstance(v, int) and abs(v).bit_length() > MAX_RENDER_BITS:
      # Raw int tokens (F_Omega.k/x, SymLinearCombo.const) never pass through
      # ConstInt, so the leaf gate must cover plain ints too.
      if compute_len:
        return int(abs(v).bit_length() * 0.3010299956639812) + 1
      return _huge_int_str(v)
    if type(v).__name__ == "ConstInt":
      raw = getattr(v, "val", 0)
      if isinstance(raw, int) and abs(raw).bit_length() > MAX_RENDER_BITS:
        # str() on this would allocate the whole decimal expansion; a level
        # probe reached 1.05 GB through this leaf (expr_str_len / expr_str).
        if compute_len:
          return int(abs(raw).bit_length() * 0.3010299956639812) + 1
        return _huge_int_str(raw)
    if not hasattr(v, "_str_tokens"):
      s = str(v)
      return len(s) if compute_len else s
    return None

  leaf = cached_or_leaf(value)
  if leaf is not None:
    return leaf

  memo = {}
  stack = [(value, False, None)]
  while stack:
    node, visited, tokens = stack.pop()
    nid = id(node)
    if nid in memo:
      continue
    leaf = cached_or_leaf(node)
    if leaf is not None:
      memo[nid] = leaf
      continue
    if visited:
      if compute_len:
        memo[nid] = sum(len(part) if isinstance(part, str) else memo[id(part)] for part in tokens)
      else:
        memo[nid] = "".join(part if isinstance(part, str) else memo[id(part)] for part in tokens)
    else:
      tokens = node._str_tokens()
      stack.append((node, True, tokens))
      for part in tokens:
        if isinstance(part, str):
          continue
        pid = id(part)
        if pid in memo:
          continue
        p_leaf = cached_or_leaf(part)
        if p_leaf is not None:
          memo[pid] = p_leaf
        else:
          stack.append((part, False, None))

  return memo[id(value)]


# Hard ceiling on materialized formula strings to prevent exponential DAG-to-string RAM explosions.
MAX_EXPR_STR_CHARS = 250_000


def expr_str(value, max_chars: int = MAX_EXPR_STR_CHARS) -> str:
  if max_chars > 0:
    slen = _str_or_len(value, compute_len=True)
    if slen > max_chars:
      try:
        return f"{approx_str(value)} (_truncated_len={slen}_)"
      except Exception:
        return f"<{type(value).__name__} len={slen}>"
  return _str_or_len(value, compute_len=False)


def expr_str_len(value) -> int:
  return _str_or_len(value, compute_len=True)


def big_interval_str(value) -> str:
  if value is None:
    return "N/A"
  if isinstance(value, BigInterval):
    s = str(value)
    return s if len(s) <= 80 else value.approx_str()
  if type(value).__name__ == "Variable":
    return str(value)
  expr = NatExpr.wrap(value)
  if expr.is_inf or not expr.is_const:
    return expr.approx_str()
  val_int = expr.try_eval()
  if val_int is not None and abs(val_int).bit_length() > MAX_RENDER_BITS:
    return _huge_int_str(val_int)
  if val_int is not None and abs(val_int) < 10**10:
    return f"{val_int:_}"
  try:
    bi = expr.to_BigInterval()
  except (NotImplementedError, AssertionError, ValueError):
    return expr.approx_str()
  s = str(bi)
  if len(s) <= 80:
    return s
  return bi.approx_str()


MAX_RENDER_BITS = 4096


def _huge_int_str(value: int) -> str:
  """Approximate an int too large to print without its decimal expansion."""
  bits = abs(value).bit_length()
  sign = "-" if value < 0 else ""
  return f"{sign}~ 10^{bits * 0.3010299956639812:,.0f}"


def approx_str(value, ordinal_floor: int = 0) -> str:
  if isinstance(value, Fraction):
    if value.denominator == 1:
      return _huge_int_str(value.numerator) if abs(value.numerator).bit_length() > MAX_RENDER_BITS else str(value.numerator)
    return f'{float(value):.4g}'
  if value is None:
    return "N/A"
  if isinstance(value, BigInterval):
    return value.approx_str()
  if type(value).__name__ == "Variable":
    return str(value)
  return NatExpr.wrap(value).approx_str(ordinal_floor=ordinal_floor)


def approx_and_full_str(value, max_chars: int = 100, use_big_interval: bool = True, ordinal_floor: int = 0) -> str:
  if value is None:
    return "N/A"
  if isinstance(value, BigInterval):
    return big_interval_str(value) if use_big_interval else value.approx_str()
  if type(value).__name__ == "Variable":
    return str(value)
  if ordinal_floor:
    # Transfinite scores: report the monotone ordinal level, never a BigInterval rendering.
    approx = approx_str(value, ordinal_floor=ordinal_floor)
  else:
    approx = big_interval_str(value) if use_big_interval else approx_str(value)
  full_len = expr_str_len(value)
  if max_chars and full_len > max_chars:
    return f"{approx} (_{full_len} chars_)"
  full = expr_str(value)
  if approx == full:
    return approx
  return f"{approx} ({full})"


def approx_or_full_str(value, max_chars: int = 100, use_big_interval: bool = True) -> str:
  if value is None:
    return "N/A"
  if type(value).__name__ == "Variable":
    return str(value)
  if max_chars and expr_str_len(value) > max_chars:
    return big_interval_str(value) if use_big_interval else approx_str(value)
  return expr_str(value)


def _short_knuth10_str(k) -> str:
  if len(k.args) == 1:
    a0 = k.args[0]
    if a0 < 10**6:
      return f"{a0:_}"
    return f"~10^{len(str(a0)) - 1}"
  top_level = len(k.args) - 1
  ak = k.args[top_level]
  arrows = _arrows_str(top_level)
  if top_level == 1:
    return f"~10↑↑{ak}"
  if ak == 1:
    return f"10{arrows} ..."
  return f"(10{arrows})^{ak} ..."


def short_approx_str(value) -> str:
  """Return a very short approximation of `value` (e.g. '10↑¹⁰ ...') for compact tape display."""
  if value is None:
    return "N/A"
  if isinstance(value, BigInterval):
    return _short_knuth10_str(value.upper)
  if type(value).__name__ == "Variable":
    return str(value)
  expr = NatExpr.wrap(value)
  if expr.is_inf or not expr.is_const:
    return expr_str(expr)

  val_int = expr.try_eval()
  if val_int is not None and abs(val_int) < 10**10:
    return f"{val_int:_}"

  val = expr.uparrow_size_approx
  if isinstance(val[0], str):
    # Transfinite F_Omega tags have no Knuth-10 expansion; keep the compact f_ω form.
    return approx_str(expr)
  if val[0] >= 3:
    arrows = _arrows_str(val[0])
    arg = val[1]
    arg_int = arg.try_eval() if hasattr(arg, "try_eval") else (arg if isinstance(arg, int) else None)
    if arg_int is not None and abs(arg_int) < 10**10:
      return f"~10{arrows} {arg_int:_}"
    return f"10{arrows} ..."

  assert val[0] == 2, val
  height, top = val[1], val[2]
  if isinstance(height, ConstInt):
    height = height.val
  if isinstance(top, ConstInt):
    top = top.val

  if not isinstance(height, (int, float)):
    h_int = height.try_eval() if hasattr(height, "try_eval") else None
    if h_int is None:
      return "10↑↑ ..."
    height = h_int

  if height == 0 and top < 10**10:
    return f"{val_int:_}" if val_int is not None else expr_str(expr)
  while top >= 10**10:
    top = math.log10(top)
    height += 1
  if height <= 1:
    exp = math.log10(top) if height == 0 else top
    return f"~10^{exp:_.1f}"

  if height >= 10**10:
    return f"~10↑↑10^{math.log10(height):.1f}"
  while top >= 1:
    top = math.log10(top)
    height += 1
  height = height - 1 + top
  return f"~10↑↑{height:_.1f}"


def short_approx_or_full_str(value, max_chars: int = 100) -> str:
  if value is None:
    return "N/A"
  if type(value).__name__ == "Variable":
    return str(value)
  if max_chars and expr_str_len(value) > max_chars:
    return short_approx_str(value)
  return expr_str(value)


def _expr_sign(x) -> int:
  while type(x).__name__ == "Expression":
    x = x.const
  if isinstance(x, (int, float)):
    return (x > 0) - (x < 0)
  if isinstance(x, ConstInt):
    return (x.val > 0) - (x.val < 0)
  if getattr(x, "is_inf", False):
    return 1
  if hasattr(x, "sign"):
    return x.sign
  if type(x).__name__ == "Iterated_Math" and not x.terms:
    return _expr_sign(x.const)
  return 1



_ORD_TAG_RANK = {"f_ω": 1, "f_ω^m": 2, "f_{ω+1}": 3}


def uparrow_sort_key(
  u: tuple,
  _depth: int = 0,
  _memo_rank: dict | None = None,
  _memo_sk: dict | None = None,
) -> tuple:
  # Total-order sort key for uparrow_size_approx tuples mixing finite ints and ordinal str tags.
  if not u:
    return (0, 0, (0, 0), (0, 0))
  if _memo_rank is None:
    _memo_rank = {}
  if _memo_sk is None:
    _memo_sk = {}

  def _scalar_key(v):
    if isinstance(v, ConstInt):
      return (0, v.val)
    if isinstance(v, (int, float, Fraction)):
      return (0, v)
    if hasattr(v, "uparrow_size_approx"):
      if _depth >= 6:
        r_v, n_v = _ord_rank_and_nest(v)
        return (1, (1, r_v, n_v) if r_v > 0 else (0, 0))
      sk_key = (id(v), _depth)
      cached_sk = _memo_sk.get(sk_key)
      if cached_sk is not None:
        return cached_sk
      res = (1, uparrow_sort_key(v.uparrow_size_approx, _depth + 1, _memo_rank, _memo_sk))
      _memo_sk[sk_key] = res
      return res
    return (0, 0)

  def _ord_rank_and_nest(v):
    cached_attr = getattr(v, "_cached_ord_rank_nest", None)
    if cached_attr is not None:
      return cached_attr
    vid = id(v)
    cached_m = _memo_rank.get(vid)
    if cached_m is not None:
      return cached_m
    res = (0, 0)
    if hasattr(v, "uparrow_size_approx"):
      uv = v.uparrow_size_approx
      if uv and isinstance(uv[0], str):
        r_v = _ORD_TAG_RANK.get(uv[0], 1)
        c1, n1 = _ord_rank_and_nest(uv[1]) if len(uv) > 1 else (0, 0)
        c2, n2 = _ord_rank_and_nest(uv[2]) if len(uv) > 2 else (0, 0)
        res = (max(r_v, c1, c2), 1 + max(n1, n2))
    _memo_rank[vid] = res
    try:
      v._cached_ord_rank_nest = res
    except (AttributeError, TypeError):
      pass
    return res

  head = u[0]
  if isinstance(head, str):
    r = _ORD_TAG_RANK.get(head, 1)
    cr1, cn1 = _ord_rank_and_nest(u[1]) if len(u) > 1 else (0, 0)
    cr2, cn2 = _ord_rank_and_nest(u[2]) if len(u) > 2 else (0, 0)
    max_r = max(r, cr1, cr2)
    nest = max(cn1, cn2)
    return (
      1,
      max_r,
      nest,
      _scalar_key(u[1] if len(u) > 1 else 0),
      _scalar_key(u[2] if len(u) > 2 else 0),
    )
  if isinstance(head, float) and math.isinf(head):
    return (2,)
  h = u[1] if len(u) > 1 else 0
  top = u[2] if len(u) > 2 else 0
  if head == 2 and h == 0 and isinstance(top, int) and top.bit_length() >= 333:
    return (0, 2, (0, 1), (0, math.log10(top)))
  head_num = head if isinstance(head, (int, float)) else 0
  return (0, head_num, _scalar_key(h), _scalar_key(top))

def cmp_expr(a, b) -> int:
  """Compare two constant values/NatExprs iteratively (-1, 0, or 1)."""
  stack = [(a, b, False)]
  while stack:
    x, y, flip = stack.pop()
    if x is y:
      continue
    if isinstance(x, (int, float, ConstInt)) and isinstance(y, (int, float, ConstInt)):
      vx = x.val if isinstance(x, ConstInt) else x
      vy = y.val if isinstance(y, ConstInt) else y
      if vx != vy:
        res = -1 if vx < vy else 1
        return -res if flip else res
      continue

    x_inf = getattr(x, "is_inf", False)
    y_inf = getattr(y, "is_inf", False)
    if x_inf or y_inf:
      if x_inf and y_inf:
        continue
      res = 1 if x_inf else -1
      return -res if flip else res

    sx = _expr_sign(x)
    sy = _expr_sign(y)
    if sx != sy:
      res = -1 if sx < sy else 1
      return -res if flip else res
    if sx < 0:
      flip = not flip

    tx = x.uparrow_size_approx if hasattr(x, "uparrow_size_approx") else (2, 0, abs(x))
    ty = y.uparrow_size_approx if hasattr(y, "uparrow_size_approx") else (2, 0, abs(y))
    if len(tx) == 3 and tx[0] == 2 and tx[1] == 0 and isinstance(tx[2], int) and tx[2].bit_length() >= 333:
      tx = (2, 1, math.log10(tx[2]))
    if len(ty) == 3 and ty[0] == 2 and ty[1] == 0 and isinstance(ty[2], int) and ty[2].bit_length() >= 333:
      ty = (2, 1, math.log10(ty[2]))
    _ORD_RANK = {"f_ω": 1, "f_ω^m": 2, "f_{ω+1}": 3}
    ox = _ORD_RANK.get(tx[0], 0) if isinstance(tx[0], str) else 0
    oy = _ORD_RANK.get(ty[0], 0) if isinstance(ty[0], str) else 0
    if ox or oy:
      if ox != oy:
        res = -1 if ox < oy else 1
        return -res if flip else res
      # Same ordinal tag (e.g. both f_ω): compare (k, x) lexicographically!
      if len(tx) >= 3 and len(ty) >= 3:
        stack.append((tx[2], ty[2], flip))
        stack.append((tx[1], ty[1], flip))
      continue
    n = min(len(tx), len(ty))
    if len(tx) != len(ty):
      stack.append((len(tx), len(ty), flip))
    for i in range(n - 1, -1, -1):
      stack.append((tx[i], ty[i], flip))
  return 0


class NatExpr:
  """Base class for all symbolic counts and expressions."""

  var_levels: dict = _EMPTY_VAR_LEVELS
  is_inf: bool = False
  is_const: bool = False

  @classmethod
  def wrap(cls, val):
    t = type(val)
    if t is ConstInt:
      return val
    if t is int:
      if 0 <= val <= _CONST_INT_CACHE_MAX:
        return _CONST_INT_CACHE[val]
      return ConstInt(val)
    if isinstance(val, NatExpr):
      return val
    if isinstance(val, int):
      return ConstInt(val)
    if isinstance(val, Fraction) and val.denominator == 1:
      return ConstInt(val.numerator)
    if math.isinf(val):
      return _INF_NAT
    raise TypeError(f"Cannot wrap {type(val)} as NatExpr")

  @property
  def uparrow_size_approx(self) -> tuple:
    raise NotImplementedError(f"uparrow_size_approx not implemented for {type(self)}")

  def try_eval(self) -> int | None:
    raise NotImplementedError(f"try_eval not implemented for {type(self)}")

  def try_simplify(self) -> NatExpr:
    val = self.try_eval()
    if val is not None:
      return _CONST_INT_CACHE[val] if 0 <= val <= _CONST_INT_CACHE_MAX else ConstInt(val)
    return self

  def approx_str(self, ordinal_floor: int = 0) -> str:
    if not self.is_const:
      return str(self)
    if isinstance(getattr(self, "val", None), int) and abs(self.val).bit_length() > MAX_RENDER_BITS:
      return _huge_int_str(self.val)
    # Do not render an astronomically large count in decimal: a deep run can
    # reach a level with millions of digits, and str()/log10() on it allocates
    # the whole decimal expansion (the 50k candidate probe reached 1.05 GB).
    raw = getattr(self, "val", None)
    if isinstance(raw, int) and abs(raw).bit_length() > MAX_RENDER_BITS:
      return _huge_int_str(raw)

    val = self.uparrow_size_approx
    if isinstance(val[0], str):
      # Unwrap nested F_Omega wrappers to report the clean leading-order f_ω(n) or f^m_ω(n).
      cur = val
      while isinstance(cur[0], str) and cur[0] == "f_ω":
        arg_x = cur[2]
        if hasattr(arg_x, "uparrow_size_approx"):
          ux = arg_x.uparrow_size_approx
          if isinstance(ux[0], str):
            if ux[0] != "f_ω":
              cur = ux
              continue
            # Compare k_inner vs k_outer directly without letting arg_x inflate cur's nest depth
            uk_in = ux[1].uparrow_size_approx if hasattr(ux[1], "uparrow_size_approx") else (2, 0, abs(ux[1]) if isinstance(ux[1], (int, float)) else 0)
            uk_out = cur[1].uparrow_size_approx if hasattr(cur[1], "uparrow_size_approx") else (2, 0, abs(cur[1]) if isinstance(cur[1], (int, float)) else 0)
            if uparrow_sort_key(uk_in) > uparrow_sort_key(uk_out):
              cur = ux
              continue
        break
      tag = cur[0]
      if tag == "f_ω":
        # Count diagonal nesting depth when k itself is f_ω(f_ω(...)): depth d >= 2 prints as ~ f^d_ω(n)!
        depth = 1
        inner_k = cur[1]
        while hasattr(inner_k, "uparrow_size_approx"):
          uk = inner_k.uparrow_size_approx
          if isinstance(uk[0], str) and uk[0] == "f_ω":
            depth += 1
            inner_k = uk[1]
          else:
            break
        if depth >= 2:
          return f"~ f^{depth}_ω({approx_str(inner_k)})"
        # Monotone ordinal floor: f_k applied to a value already known to be at level L
        # is still at level max(k, L), so the printed index must never regress below L.
        k_val = cur[1]
        k_int = k_val if isinstance(k_val, int) else None
        if k_int is None and hasattr(k_val, "try_eval"):
          try:
            k_int = k_val.try_eval()
          except Exception:  # noqa: BLE001
            k_int = None
        if ordinal_floor and (not isinstance(k_int, int) or k_int < ordinal_floor):
          k_val = ordinal_floor
        return f"~ f_ω({approx_str(k_val)})"
      elif tag in ("f_ω^m", "f_{ω+1}"):
        # Collapse nested f^1_ω(f^1_ω(...(x))) and f^1_ω(f_ω(n)) chains cleanly
        m_val = cur[1]
        x_val = cur[2]
        if isinstance(m_val, int) and m_val == 1 and hasattr(x_val, "uparrow_size_approx"):
          total_m = 1
          cur_x = x_val
          while hasattr(cur_x, "uparrow_size_approx"):
            ux = cur_x.uparrow_size_approx
            if isinstance(ux[0], str) and ux[0] in ("f_ω^m", "f_{ω+1}") and isinstance(ux[1], int):
              total_m += ux[1]
              cur_x = ux[2]
            elif isinstance(ux[0], str) and ux[0] == "f_ω":
              total_m += 1
              cur_x = ux[1]
              while hasattr(cur_x, "uparrow_size_approx"):
                uk = cur_x.uparrow_size_approx
                if isinstance(uk[0], str) and uk[0] == "f_ω":
                  total_m += 1
                  cur_x = uk[1]
                else:
                  break
              break
            else:
              break
          m_val = total_m
          x_val = cur_x
        m_s = approx_str(m_val)
        x_s = approx_str(x_val)
        if m_s.startswith("~ "):
          m_s = m_s[2:]
        if x_s.startswith("~ "):
          x_s = x_s[2:]
        if any(ch in m_s for ch in (" ", "_", "^", "(")):
          m_s = f"({m_s})"
        return f"~ f^{m_s}_ω({x_s})"
      return f"~ f_ω({approx_str(cur[1])})"
    if val[0] >= 4:
      return f"~ 10 ↑^{val[0]} {approx_str(val[1])}"
    elif val[0] > 2:
      arrows = "↑" * val[0]
      return f"~ 10 {arrows} {approx_str(val[1])}"

    assert val[0] == 2, val
    height, top = val[1], val[2]

    if not isinstance(height, (int, float)):
      if height == 0:
        return f"{top}"
      elif height == 1:
        return f"~ 10^{top}"
      else:
        height = approx_str(height)
        return f"~ 10^^{height}"

    # Compute "fractional heights"
    if height == 0 and top == 0:
      return "0"
    assert top > 0, val
    if height == 0 and top < 10**10:
      val_int = self.try_eval()
      return f"{val_int:_}" if val_int is not None else str(self)
    while top >= 10**10:
      top = math.log10(top)
      height += 1
    if height <= 1:
      exp = math.log10(top) if height == 0 else top
      return f"~ 10^{exp:_.1f}"

    while top >= 1:
      top = math.log10(top)
      height += 1
    height = height - 1 + top
    return f"~ 10^^{height:_.1f}"

  def to_BigInterval(self, env=None):
    raise NotImplementedError(f"to_BigInterval not implemented for {type(self)}")


class ConstInt(NatExpr):
  """Wraps a standard Python integer."""

  __slots__ = ["val"]

  def __init__(self, val: int):
    self.val = val

  def try_eval(self) -> int:
    return self.val

  is_const: bool = True

  @property
  def uparrow_size_approx(self) -> tuple:
    return (2, 0, abs(self.val))

  def min_val(self):
    return self

  def variables(self) -> set:
    return set()

  def substitute(self, assignment: dict):
    return self

  def approx_str(self, ordinal_floor: int = 0) -> str:
    if abs(self.val).bit_length() > MAX_RENDER_BITS:
      return _huge_int_str(self.val)
    if self.val < 10**10:
      return f"{self.val:_}"
    return super().approx_str(ordinal_floor=ordinal_floor)

  def to_BigInterval(self, env=None):
    return BigInterval(self.val)

  # Standard Magic Methods
  def __add__(self, other):
    if type(other) is ConstInt:
      v = self.val + other.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    if type(other) is int:
      v = self.val + other
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    # Note: NatExpr subtypes handle reverse ops
    return NotImplemented

  def __radd__(self, other):
    if type(other) is int:
      v = other + self.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    return NotImplemented

  def __sub__(self, other):
    if type(other) is ConstInt:
      v = self.val - other.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    if type(other) is int:
      v = self.val - other
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    return NotImplemented

  def __rsub__(self, other):
    if type(other) is int:
      v = other - self.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    return NotImplemented

  def __mul__(self, other):
    if type(other) is ConstInt:
      v = self.val * other.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    if type(other) is int:
      v = self.val * other
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    return NotImplemented

  def __rmul__(self, other):
    if type(other) is int:
      v = other * self.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    return NotImplemented

  def __floordiv__(self, other):
    if type(other) is ConstInt:
      v = self.val // other.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    if type(other) is int:
      v = self.val // other
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    return NotImplemented

  def __mod__(self, other):
    if type(other) is ConstInt:
      v = self.val % other.val
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    if type(other) is int:
      v = self.val % other
      return _CONST_INT_CACHE[v] if 0 <= v <= _CONST_INT_CACHE_MAX else ConstInt(v)
    return NotImplemented

  def __eq__(self, other):
    t = type(other)
    if t is int:
      return self.val == other
    if t is ConstInt:
      return self.val == other.val
    if t is float:
      return self.val == other
    return NotImplemented

  def __lt__(self, other):
    if type(other) is ConstInt:
      return self.val < other.val
    if type(other) in (int, float):
      return self.val < other
    return NotImplemented

  def __le__(self, other):
    if type(other) is ConstInt:
      return self.val <= other.val
    if type(other) in (int, float):
      return self.val <= other
    return NotImplemented

  def __gt__(self, other):
    if type(other) is ConstInt:
      return self.val > other.val
    if type(other) in (int, float):
      return self.val > other
    return NotImplemented

  def __ge__(self, other):
    if type(other) is ConstInt:
      return self.val >= other.val
    if type(other) in (int, float):
      return self.val >= other
    return NotImplemented

  def __hash__(self):
    return hash(self.val)

  def __int__(self):
    return self.val

  def __index__(self):
    return self.val

  def __abs__(self):
    return ConstInt(abs(self.val))

  def __neg__(self):
    return ConstInt(-self.val)

  def __divmod__(self, other):
    if type(other) is ConstInt:
      d, m = divmod(self.val, other.val)
      return ConstInt(d), ConstInt(m)
    if type(other) is int:
      d, m = divmod(self.val, other)
      return ConstInt(d), ConstInt(m)
    return NotImplemented

  def __rdivmod__(self, other):
    if type(other) is int:
      d, m = divmod(other, self.val)
      return ConstInt(d), ConstInt(m)
    return NotImplemented

  def __truediv__(self, other):
    if type(other) is ConstInt:
      return self.val / other.val
    if type(other) is int:
      return self.val / other
    return NotImplemented

  def __pow__(self, other):
    if type(other) is ConstInt:
      return ConstInt(self.val**other.val)
    if type(other) is int:
      return ConstInt(self.val**other)
    return NotImplemented

  def __rtruediv__(self, other):
    if type(other) is int:
      return other / self.val
    return NotImplemented

  def __repr__(self):
    return repr(self.val)

  def __str__(self):
    return str(self.val)

  def __bool__(self):
    return bool(self.val)


class InfNat(NatExpr):
  """Represents positive infinity."""

  __slots__ = []

  def try_eval(self):
    return None

  is_inf: bool = True
  is_const: bool = True

  def min_val(self):
    return self

  def variables(self):
    return set()

  def substitute(self, assignment: dict):
    return self

  @property
  def uparrow_size_approx(self) -> tuple:
    return (math.inf, math.inf, math.inf)

  def approx_str(self) -> str:
    return "inf"

  def _is_valid_type(self, other):
    return isinstance(other, (NatExpr, int))

  def __add__(self, other: NatExpr):
    if not self._is_valid_type(other):
      return NotImplemented
    return self

  def __radd__(self, other: NatExpr):
    return self.__add__(other)

  def __sub__(self, other: NatExpr):
    if not self._is_valid_type(other):
      return NotImplemented
    if isinstance(other, InfNat):
      raise ValueError("inf - inf is undefined")
    return self

  def __eq__(self, other):
    if isinstance(other, InfNat):
      return True
    return False

  def __lt__(self, other):
    return False

  def __le__(self, other):
    return self.__eq__(other)

  def __gt__(self, other):
    return not self.__le__(other)

  def __ge__(self, other):
    return True

  def __hash__(self):
    return hash(math.inf)

  def __repr__(self):
    return "inf"

  def __str__(self):
    return "inf"


_CONST_INT_CACHE_MAX = 1024
_CONST_INT_CACHE: tuple[ConstInt, ...] = tuple(ConstInt(i) for i in range(_CONST_INT_CACHE_MAX + 1))
_INF_NAT = InfNat()


def const_int(val: int) -> ConstInt:
  """Return an interned ConstInt for small non-negative ints, else a new ConstInt."""
  if 0 <= val <= _CONST_INT_CACHE_MAX:
    return _CONST_INT_CACHE[val]
  return ConstInt(val)
