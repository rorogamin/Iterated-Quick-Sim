# Iterated_Expr.py
# Symbolic Expression AST and Decidable Guards up to f_omega, f_omega^(m), and f_{omega+1}.
# Designed to interoperate cleanly with NatExpr, ConstInt, InfNat, Algebraic_Expression,
# Exp_Int, and Iterated_Expression without ever evaluating transfinite counts to Python ints.

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any

from Algebraic_Expression import Expression, Variable, VariableToExpression, min_val, substitute, variables
from Exp_Int import ExpInt, try_eval
from Iterated_Expression import IteratedExprGaveUp, Iterated_Expression, Iterated_Math
from NatExpr import ConstInt, InfNat, NatExpr, expr_str, is_const, uparrow_sort_key


# ---------------------------------------------------------------------------
# Ordinal Level Indexing (Phase 1.1)
# Represents finite levels n (0, 1, 2, ...), limit level omega, and successor
# levels omega + k (omega+1, omega+2, ...).
# ---------------------------------------------------------------------------

class OrdinalLevel:
  __slots__ = ("omega_coeff", "finite_part")

  def __init__(self, finite_part: int = 0, omega_coeff: int = 0):
    if omega_coeff < 0 or finite_part < 0:
      raise ValueError(f"OrdinalLevel components must be non-negative: ({omega_coeff}, {finite_part})")
    self.omega_coeff = int(omega_coeff)
    self.finite_part = int(finite_part)

  @classmethod
  def finite(cls, n: int) -> "OrdinalLevel":
    return cls(finite_part=int(n), omega_coeff=0)

  @classmethod
  def omega(cls, offset: int = 0) -> "OrdinalLevel":
    return cls(finite_part=int(offset), omega_coeff=1)

  @classmethod
  def omega_plus_one(cls) -> "OrdinalLevel":
    return cls(finite_part=1, omega_coeff=1)

  @classmethod
  def from_value(cls, val: Any) -> "OrdinalLevel":
    if isinstance(val, OrdinalLevel):
      return val
    if isinstance(val, int):
      return cls.finite(val)
    if isinstance(val, str):
      s = val.strip().lower().replace(" ", "")
      if s in ("omega", "ω"):
        return cls.omega(0)
      if s.startswith("omega*") or s.startswith("ω*"):
        rest = s.split("*", 1)[1]
        if "+" in rest:
          coeff_str, off_str = rest.split("+", 1)
          return cls(finite_part=int(off_str), omega_coeff=int(coeff_str))
        return cls(finite_part=0, omega_coeff=int(rest))
      if s.startswith("omega+") or s.startswith("ω+"):
        return cls.omega(int(s.split("+", 1)[1]))
      return cls.finite(int(s))
    if isinstance(val, dict):
      kind = val.get("kind", "finite")
      if kind == "finite":
        return cls.finite(int(val["n"]))
      if kind == "omega":
        return cls(finite_part=int(val.get("offset", 0)), omega_coeff=int(val.get("omega_coeff", 1)))
    raise ValueError(f"Cannot convert {val!r} to OrdinalLevel")

  @property
  def is_finite(self) -> bool:
    return self.omega_coeff == 0

  @property
  def is_omega(self) -> bool:
    return self.omega_coeff == 1 and self.finite_part == 0

  @property
  def is_omega_plus_one(self) -> bool:
    return self.omega_coeff == 1 and self.finite_part == 1

  @property
  def is_transfinite(self) -> bool:
    return self.omega_coeff > 0

  def succ(self) -> "OrdinalLevel":
    return OrdinalLevel(finite_part=self.finite_part + 1, omega_coeff=self.omega_coeff)

  def _key(self) -> tuple[int, int]:
    return (self.omega_coeff, self.finite_part)

  def __eq__(self, other: object) -> bool:
    if isinstance(other, int):
      return self.omega_coeff == 0 and self.finite_part == other
    if isinstance(other, OrdinalLevel):
      return self._key() == other._key()
    return NotImplemented

  def __lt__(self, other: object) -> bool:
    if isinstance(other, int):
      return self._key() < (0, other)
    if isinstance(other, OrdinalLevel):
      return self._key() < other._key()
    return NotImplemented

  def __le__(self, other: object) -> bool:
    return self == other or self < other

  def __gt__(self, other: object) -> bool:
    if isinstance(other, int):
      return self._key() > (0, other)
    if isinstance(other, OrdinalLevel):
      return self._key() > other._key()
    return NotImplemented

  def __ge__(self, other: object) -> bool:
    return self == other or self > other

  def __hash__(self) -> int:
    if self.omega_coeff == 0:
      return hash(self.finite_part)
    return hash(("ord", self.omega_coeff, self.finite_part))

  def __str__(self) -> str:
    if self.omega_coeff == 0:
      return str(self.finite_part)
    w = "ω" if self.omega_coeff == 1 else f"ω*{self.omega_coeff}"
    if self.finite_part == 0:
      return w
    return f"{w}+{self.finite_part}"

  def __repr__(self) -> str:
    return f"OrdinalLevel({str(self)})"

  def to_dict(self) -> dict[str, Any]:
    if self.omega_coeff == 0:
      return {"kind": "finite", "n": self.finite_part}
    return {"kind": "omega", "omega_coeff": self.omega_coeff, "offset": self.finite_part}


# ---------------------------------------------------------------------------
# Modular / Parity Invariant Specification for Symbolic FGH Nodes
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ModInvariant:
  # Maps modulus m -> guaranteed residue r in [0, m-1] for all valid inputs (k >= min_k, x >= min_x).
  # Example: {2: 0, 4: 2} means the output is always 0 mod 2 and 2 mod 4.
  fixed_residues: tuple[tuple[int, int], ...] = ()
  min_k: int = 1
  min_x: int = 1

  def get_residue(self, modulus: int) -> int | None:
    if modulus == 1:
      return 0
    for m, r in self.fixed_residues:
      if m == modulus:
        return r % modulus
      if m % modulus == 0:
        return r % modulus
    return None

  def to_dict(self) -> dict[str, Any]:
    return {
      "fixed_residues": [[m, r] for m, r in self.fixed_residues],
      "min_k": self.min_k,
      "min_x": self.min_x,
    }

  @classmethod
  def from_dict(cls, d: dict[str, Any] | None) -> "ModInvariant":
    if not d:
      return cls()
    return cls(
      fixed_residues=tuple((int(m), int(r)) for m, r in d.get("fixed_residues", [])),
      min_k=int(d.get("min_k", 1)),
      min_x=int(d.get("min_x", 1)),
    )


# ---------------------------------------------------------------------------
# Helper: unwrap constants and inspect lower bounds safely without evaluation
# ---------------------------------------------------------------------------

def _unwrap(x: Any) -> Any:
  while isinstance(x, Expression) and x.is_const:
    x = x.const
  if isinstance(x, ConstInt):
    return x.val
  return x


def _as_int_or_none(x: Any) -> int | None:
  x = _unwrap(x)
  if isinstance(x, int):
    return x
  if isinstance(x, SymbolicFGHExpr):
    return None
  if hasattr(x, "try_eval"):
    return x.try_eval()
  return None


def _ordinal_rank(x: Any) -> tuple[int, int]:
  # Recursive transfinite growth rank: tracks diagonal nesting depth of F_Omega!
  x = _unwrap(x)
  if isinstance(x, SymbolicFGHExpr):
    cached = getattr(x, "_cached_ordinal_rank", None)
    if cached is not None:
      return cached
  if isinstance(x, F_Omega_Plus_1):
    child = max(_ordinal_rank(x.m), _ordinal_rank(x.x))
    res = (max(3, child[0]), 1 + child[1])
  elif isinstance(x, F_Omega_Iter):
    child = max(_ordinal_rank(x.m), _ordinal_rank(x.x))
    res = (max(2, child[0]), 1 + child[1])
  elif isinstance(x, F_Omega):
    child = max(_ordinal_rank(x.k), _ordinal_rank(x.x))
    res = (max(1, child[0]), 1 + child[1])
  elif isinstance(x, SymLinearCombo):
    best = _ordinal_rank(x.const)
    for term_expr, coef in x.terms:
      if coef != 0:
        r = _ordinal_rank(term_expr)
        if r > best:
          best = r
    res = best
  else:
    return (0, 0)
  x._cached_ordinal_rank = res
  return res


def _safe_hash(v: Any) -> int:
  if isinstance(v, (int, Fraction, ConstInt, InfNat, SymbolicFGHExpr)):
    return hash(v)
  return hash(str(v))


# ---------------------------------------------------------------------------
# Symbolic FGH AST Base Class (Phase 2.1)
# ---------------------------------------------------------------------------

class SymbolicFGHExpr(NatExpr):
  # Base class for symbolic expressions at level >= omega.
  # Never attempts to evaluate to a concrete Python int.

  def try_eval(self) -> int | None:
    return None

  @property
  def const(self):
    # Compatibility shim for Expression(..., const=SymbolicFGHExpr)
    return self

  @property
  def uparrow_size_approx(self) -> tuple:
    # Native ordinal FGH tag tuple (handled directly by NatExpr.approx_str & cmp_expr;
    # never produces fake finite-arrow strings like '10 ↑^1000001000 1').
    cached = getattr(self, "_cached_uparrow_size_approx", None)
    if cached is not None:
      return cached
    if isinstance(self, F_Omega_Plus_1):
      res = ("f_{ω+1}", self.m, self.x)
    elif isinstance(self, F_Omega_Iter):
      res = ("f_ω^m", self.m, self.x)
    elif isinstance(self, F_Omega):
      res = ("f_ω", self.k, self.x)
    elif isinstance(self, SymLinearCombo):
      nonzero_terms = [e for e, c in self.terms if c != 0]
      if nonzero_terms:
        best = max(nonzero_terms, key=lambda e: uparrow_sort_key(e.uparrow_size_approx))
        res = best.uparrow_size_approx
      elif hasattr(self.const, "uparrow_size_approx"):
        res = self.const.uparrow_size_approx
      else:
        res = (2, 0, abs(self.const) if isinstance(self.const, (int, float)) else 0)
    else:
      res = ("f_ω", 1, 1)
    self._cached_uparrow_size_approx = res
    return res

  def _min_children(self):
    return ()

  def _min_combine(self, resolve):
    return self.lower_bound_int()

  def min_val(self):
    return self.lower_bound_int()

  def lower_bound_int(self) -> int:
    # Guaranteed sound finite lower bound over all valid variable assignments.
    return 1

  def guaranteed_super_finite(self) -> bool:
    # True when the expression is provably larger than any fixed concrete threshold
    # used in tape guards (e.g., f_omega(k, x) with k >= 2, x >= 1).
    return False

  def __neg__(self):
    return SymLinearCombo(((self, -1),), 0)

  def __abs__(self):
    if isinstance(self, (F_Omega, F_Omega_Iter, F_Omega_Plus_1)):
      return self
    if prove_ge(self, 0):
      return self
    if prove_ge(-self, 0):
      return -self
    raise IteratedExprGaveUp(f"Cannot determine sign of {self}")

  def __add__(self, other):
    other = _unwrap(other)
    if other == 0:
      return self
    if isinstance(other, SymLinearCombo):
      return other + self
    if isinstance(other, SymbolicFGHExpr):
      return SymLinearCombo(((self, 1), (other, 1)), 0)
    if isinstance(other, Expression):
      return Expression(other.terms, self + other.const)
    return SymLinearCombo(((self, 1),), other)

  def __radd__(self, other):
    return self.__add__(other)

  def __sub__(self, other):
    other = _unwrap(other)
    if other == 0:
      return self
    if isinstance(other, SymLinearCombo):
      return (-other) + self
    if isinstance(other, SymbolicFGHExpr):
      if self == other:
        return 0
      return SymLinearCombo(((self, 1), (other, -1)), 0)
    if isinstance(other, Expression):
      return Expression(tuple(t for t in (-other).terms), self - other.const)
    return SymLinearCombo(((self, 1),), -other)

  def __rsub__(self, other):
    other = _unwrap(other)
    if other == 0:
      return -self
    return (-self) + other

  def __mul__(self, other):
    other = _unwrap(other)
    if other == 0:
      return 0
    if other == 1:
      return self
    if isinstance(other, (int, Fraction)):
      return SymLinearCombo(((self, other),), 0)._simplify()
    if isinstance(other, Expression) and other.is_const:
      return self * other.const
    raise IteratedExprGaveUp(f"Unsupported multiplication on SymbolicFGHExpr: {self} * {other}")

  def __rmul__(self, other):
    return self.__mul__(other)

  def __truediv__(self, other):
    m = _as_int_or_none(other)
    if m == 0:
      raise ZeroDivisionError("Cannot divide SymbolicFGHExpr by 0")
    if m == 1:
      return self
    if m is not None and m > 1:
      return SymLinearCombo(((self, Fraction(1, m)),), 0)._simplify()
    raise IteratedExprGaveUp(f"Cannot divide SymbolicFGHExpr by {other}: {self}")

  def __divmod__(self, other):
    m = _as_int_or_none(other)
    if m == 1:
      return (self, 0)
    if m is not None and m > 1:
      rem = symbolic_mod(self, m)
      if rem is not None:
        q = (self - rem) / m
        return (q, rem)
    raise IteratedExprGaveUp(f"Cannot divmod SymbolicFGHExpr by {other}: {self}")

  def __mod__(self, other):
    m = _as_int_or_none(other)
    if m is None or m <= 0:
      raise IteratedExprGaveUp(f"Cannot mod SymbolicFGHExpr by non-positive/symbolic {other}")
    res = symbolic_mod(self, m)
    if res is None:
      raise IteratedExprGaveUp(f"Cannot decide ({self}) mod {m}")
    return res

  def _cmp_with(self, other) -> int:
    other = _unwrap(other)
    if isinstance(other, InfNat):
      return -1
    if self == other:
      return 0
    if isinstance(other, int):
      if self.guaranteed_super_finite():
        return 1
      lb = self.lower_bound_int()
      if lb > other:
        return 1
      raise IteratedExprGaveUp(f"Cannot decide order between {self} and {other}")
    if isinstance(other, (ExpInt, Iterated_Expression, Iterated_Math)):
      if self.guaranteed_super_finite():
        return 1
      raise IteratedExprGaveUp(f"Cannot decide order between {self} and {other}")
    if isinstance(other, SymbolicFGHExpr):
      r1 = _ordinal_rank(self)
      r2 = _ordinal_rank(other)
      if r1 != r2 and self.guaranteed_super_finite() and other.guaranteed_super_finite():
        return -1 if r1 < r2 else 1
      diff = _unwrap(self - other)
      if isinstance(diff, Iterated_Math) and not diff.terms:
        diff = _unwrap(diff.const)
      if isinstance(diff, (int, Fraction)):
        return (diff > 0) - (diff < 0)
      if isinstance(diff, SymLinearCombo):
        if prove_gt_zero(diff):
          return 1
        if prove_gt_zero(-diff):
          return -1
      else:
        try:
          if diff > 0:
            return 1
          if diff < 0:
            return -1
          if diff == 0:
            return 0
        except Exception:
          pass
    raise IteratedExprGaveUp(f"Cannot compare {self} and {other}")

  def __lt__(self, other):
    return self._cmp_with(other) < 0

  def __le__(self, other):
    return self._cmp_with(other) <= 0

  def __gt__(self, other):
    return self._cmp_with(other) > 0

  def __ge__(self, other):
    return self._cmp_with(other) >= 0

  def to_dict(self) -> dict[str, Any]:
    raise NotImplementedError


# ---------------------------------------------------------------------------
# F_Omega: represents f_omega(k, x) from a Level-omega diagonalization rule
# ---------------------------------------------------------------------------

class F_Omega(SymbolicFGHExpr):
  def __init__(
    self,
    k: Any,
    x: Any,
    rule_id: str | int = "omega",
    base_name: str = "f_ω",
    mod_invariant: ModInvariant | None = None,
    min_k: int = 1,
    min_x: int = 1,
  ):
    self.k = _unwrap(k)
    self.x = _unwrap(x)
    if getattr(self.k, 'is_inf', False) or getattr(self.x, 'is_inf', False):
      raise ValueError(f'Cannot construct F_Omega with InfNat: k={self.k}, x={self.x}')
    self.rule_id = rule_id
    self.base_name = base_name
    self.mod_invariant = mod_invariant or ModInvariant(min_k=min_k, min_x=min_x)
    self.min_k = int(min_k)
    self.min_x = int(min_x)
    self.is_const = is_const(self.k) and is_const(self.x)

  def _str_tokens(self):
    return (f"{self.base_name}(", self.k, ", ", self.x, ")")

  def __repr__(self):
    return expr_str(self)

  __str__ = __repr__

  def approx_str(self, ordinal_floor: int = 0) -> str:
    return super().approx_str(ordinal_floor=ordinal_floor)

  def _var_children(self):
    return (self.k, self.x)

  def _var_combine(self, resolve):
    return resolve(self.k) | resolve(self.x)

  def variables(self):
    return variables(self)

  def _sub_children(self):
    return (self.k, self.x)

  def _sub_combine(self, resolve, assignment):
    return F_Omega(
      resolve(self.k),
      resolve(self.x),
      rule_id=self.rule_id,
      base_name=self.base_name,
      mod_invariant=self.mod_invariant,
      min_k=self.min_k,
      min_x=self.min_x,
    )

  def substitute(self, assignment):
    return substitute(self, assignment)

  def lower_bound_int(self) -> int:
    # By induction on k >= 1: f_omega(k, x) >= x + 1, and for k >= 2, x >= 1, f_omega(k, x) >= 10^6.
    x_lb = safe_lower_bound(self.x)
    k_lb = safe_lower_bound(self.k)
    if k_lb >= 1 and isinstance(self.x, SymbolicFGHExpr) and self.x.guaranteed_super_finite():
      return max(x_lb + 2, 10**6)
    if k_lb >= self.min_k and x_lb >= self.min_x:
      if k_lb >= 2 and x_lb >= 1:
        return max(x_lb + 2, 10**6)
      return max(x_lb + 1, self.min_x + 1)
    return max(0, x_lb)

  def guaranteed_super_finite(self) -> bool:
    if isinstance(self.x, SymbolicFGHExpr) and self.x.guaranteed_super_finite() and prove_ge(self.k, 1):
      return True
    return prove_ge(self.k, max(2, self.min_k)) and prove_ge(self.x, self.min_x)

  def __eq__(self, other: object) -> bool:
    if self is other:
      return True
    other = _unwrap(other)
    if self is other:
      return True
    if not isinstance(other, F_Omega):
      return NotImplemented
    return (
      self.rule_id == other.rule_id
      and self.base_name == other.base_name
      and self.k == other.k
      and self.x == other.x
    )

  def __hash__(self) -> int:
    cached = getattr(self, "_cached_hash", None)
    if cached is not None:
      return cached
    h = hash(("F_Omega", self.rule_id, self.base_name, _safe_hash(self.k), _safe_hash(self.x)))
    self._cached_hash = h
    return h

  def to_dict(self) -> dict[str, Any]:
    return {
      "type": "F_Omega",
      "rule_id": self.rule_id,
      "base_name": self.base_name,
      "k": expr_to_dict(self.k),
      "x": expr_to_dict(self.x),
      "min_k": self.min_k,
      "min_x": self.min_x,
      "mod_invariant": self.mod_invariant.to_dict(),
    }


# ---------------------------------------------------------------------------
# F_Omega_Iter: represents f_omega^(m)(x) (m iterations of a Level-omega step)
# ---------------------------------------------------------------------------

class F_Omega_Iter(SymbolicFGHExpr):
  def __init__(
    self,
    m: Any,
    x: Any,
    rule_id: str | int = "omega",
    base_name: str = "f_ω",
    mod_invariant: ModInvariant | None = None,
    min_x: int = 1,
    mode: str = "diagonal",
  ):
    # mode == "diagonal": x -> f_omega(x, x) or (k -> f_omega(k, c0)) repeated m times
    # mode == "fixed_k": x -> f_omega(k0, x) repeated m times
    self.m = _unwrap(m)
    self.x = _unwrap(x)
    if getattr(self.m, 'is_inf', False) or getattr(self.x, 'is_inf', False):
      raise ValueError(f'Cannot construct {type(self).__name__} with InfNat: m={self.m}, x={self.x}')
    self.rule_id = rule_id
    self.base_name = base_name
    self.mod_invariant = mod_invariant or ModInvariant(min_k=1, min_x=min_x)
    self.min_x = int(min_x)
    self.mode = mode
    self.is_const = is_const(self.m) and is_const(self.x)

  def _str_tokens(self):
    return (f"{self.base_name}^(", self.m, ")(", self.x, ")")

  def __repr__(self):
    return expr_str(self)

  __str__ = __repr__

  def approx_str(self, ordinal_floor: int = 0) -> str:
    return super().approx_str(ordinal_floor=ordinal_floor)

  def _var_children(self):
    return (self.m, self.x)

  def _var_combine(self, resolve):
    return resolve(self.m) | resolve(self.x)

  def variables(self):
    return variables(self)

  def _sub_children(self):
    return (self.m, self.x)

  def _sub_combine(self, resolve, assignment):
    new_m = resolve(self.m)
    new_x = resolve(self.x)
    m_int = _as_int_or_none(new_m)
    if m_int == 0:
      return new_x
    return F_Omega_Iter(
      new_m,
      new_x,
      rule_id=self.rule_id,
      base_name=self.base_name,
      mod_invariant=self.mod_invariant,
      min_x=self.min_x,
      mode=self.mode,
    )

  def substitute(self, assignment):
    return substitute(self, assignment)

  def lower_bound_int(self) -> int:
    m_lb = safe_lower_bound(self.m)
    x_lb = safe_lower_bound(self.x)
    if m_lb >= 1 and x_lb >= self.min_x:
      return max(x_lb + m_lb, 10**9)
    return max(0, x_lb)

  def guaranteed_super_finite(self) -> bool:
    return prove_ge(self.m, 1) and prove_ge(self.x, self.min_x)

  def __eq__(self, other: object) -> bool:
    if self is other:
      return True
    other = _unwrap(other)
    if self is other:
      return True
    if not isinstance(other, F_Omega_Iter):
      return NotImplemented
    return (
      self.rule_id == other.rule_id
      and self.base_name == other.base_name
      and self.mode == other.mode
      and self.m == other.m
      and self.x == other.x
    )

  def __hash__(self) -> int:
    cached = getattr(self, "_cached_hash", None)
    if cached is not None:
      return cached
    h = hash(("F_Omega_Iter", self.rule_id, self.base_name, self.mode, _safe_hash(self.m), _safe_hash(self.x)))
    self._cached_hash = h
    return h

  def to_dict(self) -> dict[str, Any]:
    return {
      "type": "F_Omega_Iter",
      "rule_id": self.rule_id,
      "base_name": self.base_name,
      "mode": self.mode,
      "m": expr_to_dict(self.m),
      "x": expr_to_dict(self.x),
      "min_x": self.min_x,
      "mod_invariant": self.mod_invariant.to_dict(),
    }


# ---------------------------------------------------------------------------
# F_Omega_Plus_1: represents f_{omega+1}(m, x) from a Level-(omega+1) rule
# ---------------------------------------------------------------------------

class F_Omega_Plus_1(SymbolicFGHExpr):
  def __init__(
    self,
    m: Any,
    x: Any,
    rule_id: str | int = "omega+1",
    base_name: str = "f_{ω+1}",
    mod_invariant: ModInvariant | None = None,
    min_m: int = 1,
    min_x: int = 1,
  ):
    self.m = _unwrap(m)
    self.x = _unwrap(x)
    if getattr(self.m, 'is_inf', False) or getattr(self.x, 'is_inf', False):
      raise ValueError(f'Cannot construct {type(self).__name__} with InfNat: m={self.m}, x={self.x}')
    self.rule_id = rule_id
    self.base_name = base_name
    self.mod_invariant = mod_invariant or ModInvariant(min_k=min_m, min_x=min_x)
    self.min_m = int(min_m)
    self.min_x = int(min_x)
    self.is_const = is_const(self.m) and is_const(self.x)

  def _str_tokens(self):
    return (f"{self.base_name}(", self.m, ", ", self.x, ")")

  def __repr__(self):
    return expr_str(self)

  __str__ = __repr__

  def approx_str(self, ordinal_floor: int = 0) -> str:
    return super().approx_str(ordinal_floor=ordinal_floor)

  def _var_children(self):
    return (self.m, self.x)

  def _var_combine(self, resolve):
    return resolve(self.m) | resolve(self.x)

  def variables(self):
    return variables(self)

  def _sub_children(self):
    return (self.m, self.x)

  def _sub_combine(self, resolve, assignment):
    new_m = resolve(self.m)
    new_x = resolve(self.x)
    m_int = _as_int_or_none(new_m)
    if m_int == 0:
      return new_x
    return F_Omega_Plus_1(
      new_m,
      new_x,
      rule_id=self.rule_id,
      base_name=self.base_name,
      mod_invariant=self.mod_invariant,
      min_m=self.min_m,
      min_x=self.min_x,
    )

  def substitute(self, assignment):
    return substitute(self, assignment)

  def lower_bound_int(self) -> int:
    m_lb = safe_lower_bound(self.m)
    x_lb = safe_lower_bound(self.x)
    if m_lb >= self.min_m and x_lb >= self.min_x:
      return max(x_lb + m_lb, 10**12)
    return max(0, x_lb)

  def guaranteed_super_finite(self) -> bool:
    return prove_ge(self.m, self.min_m) and prove_ge(self.x, self.min_x)

  def __eq__(self, other: object) -> bool:
    if self is other:
      return True
    other = _unwrap(other)
    if self is other:
      return True
    if not isinstance(other, F_Omega_Plus_1):
      return NotImplemented
    return (
      self.rule_id == other.rule_id
      and self.base_name == other.base_name
      and self.m == other.m
      and self.x == other.x
    )

  def __hash__(self) -> int:
    cached = getattr(self, "_cached_hash", None)
    if cached is not None:
      return cached
    h = hash(("F_Omega_Plus_1", self.rule_id, self.base_name, _safe_hash(self.m), _safe_hash(self.x)))
    self._cached_hash = h
    return h

  def to_dict(self) -> dict[str, Any]:
    return {
      "type": "F_Omega_Plus_1",
      "rule_id": self.rule_id,
      "base_name": self.base_name,
      "m": expr_to_dict(self.m),
      "x": expr_to_dict(self.x),
      "min_m": self.min_m,
      "min_x": self.min_x,
      "mod_invariant": self.mod_invariant.to_dict(),
    }


# ---------------------------------------------------------------------------
# SymLinearCombo: exact linear combination sum_i (c_i * E_i) + const
# ---------------------------------------------------------------------------

class SymLinearCombo(SymbolicFGHExpr):
  def __init__(self, terms: tuple[tuple[SymbolicFGHExpr, int], ...], const: Any = 0):
    # Combine duplicate SymbolicFGHExpr terms cleanly.
    merged: list[tuple[SymbolicFGHExpr, int]] = []
    for expr, coef in terms:
      if coef == 0:
        continue
      def _norm_c(val):
        if isinstance(val, Fraction):
          return val.numerator if val.denominator == 1 else val
        return int(val)
      coef = _norm_c(coef)
      if isinstance(expr, SymLinearCombo):
        for sub_e, sub_c in expr.terms:
          sc = _norm_c(sub_c * coef)
          if sc == 0:
            continue
          placed_sub = False
          for idx, (e0, c0) in enumerate(merged):
            if e0 == sub_e:
              nc = _norm_c(c0 + sc)
              if nc == 0:
                merged.pop(idx)
              else:
                merged[idx] = (e0, nc)
              placed_sub = True
              break
          if not placed_sub:
            merged.append((sub_e, sc))
        if isinstance(coef, Fraction):
          const = const + (expr.const * coef.numerator) / coef.denominator if not isinstance(expr.const, (int, Fraction)) else const + expr.const * coef
        else:
          const = const + expr.const * coef
        continue
      placed = False
      for idx, (e0, c0) in enumerate(merged):
        if e0 == expr:
          new_c = _norm_c(c0 + coef)
          if new_c == 0:
            merged.pop(idx)
          else:
            merged[idx] = (e0, new_c)
          placed = True
          break
      if not placed:
        merged.append((expr, coef))
    self.terms: tuple[tuple[SymbolicFGHExpr, int], ...] = tuple(merged)
    c_unwrapped = _unwrap(const)
    if isinstance(c_unwrapped, Fraction) and c_unwrapped.denominator == 1:
      c_unwrapped = c_unwrapped.numerator
    self._const = c_unwrapped
    self.is_const = all(e.is_const for e, _ in self.terms) and is_const(self._const)

  @property
  def const(self):
    return self._const

  def _simplify(self):
    if not self.terms:
      return self.const
    if len(self.terms) == 1 and self.terms[0][1] == 1 and self.const == 0:
      return self.terms[0][0]
    return self

  def _str_tokens(self):
    if not self.terms:
      return (self.const,)
    toks = []
    for idx, (e, c) in enumerate(self.terms):
      if idx > 0:
        if c < 0:
          toks.append(" - ")
          c_abs = -c
        else:
          toks.append(" + ")
          c_abs = c
      else:
        if c < 0:
          toks.append("-")
          c_abs = -c
        else:
          c_abs = c
      if c_abs != 1:
        if isinstance(c_abs, int) and abs(c_abs).bit_length() > 4096:
          toks.append(f"~10^{abs(c_abs).bit_length() * 0.3010299956639812:,.0f}*")
        else:
          toks.append(f"{c_abs}*")
      toks.append(e)
    if self.const != 0:
      c_int = _as_int_or_none(self.const)
      if c_int is not None and c_int < 0:
        toks.append(f" - {-c_int}")
      else:
        toks.append(" + ")
        toks.append(self.const)
    return tuple(toks)

  def __repr__(self):
    return expr_str(self)

  __str__ = __repr__

  def approx_str(self, ordinal_floor: int = 0) -> str:
    return super().approx_str(ordinal_floor=ordinal_floor)

  def _var_children(self):
    return tuple(e for e, _ in self.terms) + (self.const,)

  def _var_combine(self, resolve):
    res = set(resolve(self.const))
    for e, _ in self.terms:
      res.update(resolve(e))
    return frozenset(res)

  def variables(self):
    return variables(self)

  def _sub_children(self):
    return tuple(e for e, _ in self.terms) + (self.const,)

  def _sub_combine(self, resolve, assignment):
    new_terms = []
    new_const = resolve(self.const)
    for e, c in self.terms:
      se = resolve(e)
      if isinstance(se, SymbolicFGHExpr):
        new_terms.append((se, c))
      else:
        new_const = new_const + se * c
    return SymLinearCombo(tuple(new_terms), new_const)._simplify()

  def substitute(self, assignment):
    return substitute(self, assignment)

  def lower_bound_int(self) -> int:
    total = safe_lower_bound(self.const)
    for e, c in self.terms:
      if c < 0:
        return -10**18
      total += c * e.lower_bound_int()
    return math.floor(total)

  def guaranteed_super_finite(self) -> bool:
    if not self.terms:
      return False
    # True if every term has positive coef and at least one is super-finite,
    # and const is finite or non-negative.
    has_sf = False
    for e, c in self.terms:
      if c < 0:
        return False
      if c > 0 and e.guaranteed_super_finite():
        has_sf = True
    if not has_sf:
      return False
    c_int = _as_int_or_none(self.const)
    if c_int is not None:
      return c_int >= -10**9
    return safe_lower_bound(self.const) >= 0

  def __neg__(self):
    return SymLinearCombo(tuple((e, -c) for e, c in self.terms), -self.const)._simplify()

  def __add__(self, other):
    other = _unwrap(other)
    if other == 0:
      return self._simplify()
    if isinstance(other, SymLinearCombo):
      return SymLinearCombo(self.terms + other.terms, self.const + other.const)._simplify()
    if isinstance(other, SymbolicFGHExpr):
      return SymLinearCombo(self.terms + ((other, 1),), self.const)._simplify()
    if isinstance(other, Expression):
      return Expression(other.terms, self + other.const)
    return SymLinearCombo(self.terms, self.const + other)._simplify()

  def __sub__(self, other):
    return self + (-other)

  def __mul__(self, other):
    other = _unwrap(other)
    if other == 0:
      return 0
    if other == 1:
      return self._simplify()
    if isinstance(other, (int, Fraction)):
      new_c = (self.const * other.numerator) / other.denominator if (isinstance(other, Fraction) and not isinstance(self.const, (int, Fraction))) else self.const * other
      return SymLinearCombo(tuple((e, c * other) for e, c in self.terms), new_c)._simplify()
    raise IteratedExprGaveUp(f"Cannot multiply SymLinearCombo by {other}")

  def __eq__(self, other: object) -> bool:
    if self is other:
      return True
    other = _unwrap(other)
    if self is other:
      return True
    if isinstance(other, SymLinearCombo):
      return self.const == other.const and frozenset(self.terms) == frozenset(other.terms)
    if not self.terms:
      return self.const == other
    if len(self.terms) == 1 and self.terms[0][1] == 1 and self.const == 0:
      return self.terms[0][0] == other
    return False

  def __hash__(self) -> int:
    cached = getattr(self, "_cached_hash", None)
    if cached is not None:
      return cached
    if not self.terms:
      h = _safe_hash(self.const)
    elif len(self.terms) == 1 and self.terms[0][1] == 1 and self.const == 0:
      h = hash(self.terms[0][0])
    else:
      h = hash(("SymLinearCombo", frozenset(self.terms), _safe_hash(self.const)))
    self._cached_hash = h
    return h

  def to_dict(self) -> dict[str, Any]:
    return {
      "type": "SymLinearCombo",
      "terms": [{"expr": e.to_dict(), "coef": c if isinstance(c, int) else str(c)} for e, c in self.terms],
      "const": expr_to_dict(self.const),
    }


# ---------------------------------------------------------------------------
# Phase 2.2: Decidable Guards on Symbolic Counts
# Exact positivity/bound checks (e > 0, e >= c) and modular arithmetic (e mod m).
# ---------------------------------------------------------------------------

def safe_lower_bound(expr: Any) -> int:
  expr = _unwrap(expr)
  if isinstance(expr, int):
    return expr
  if isinstance(expr, Fraction):
    return math.floor(expr)
  if isinstance(expr, InfNat):
    return 10**30
  if isinstance(expr, SymbolicFGHExpr):
    return expr.lower_bound_int()
  if isinstance(expr, Expression):
    mv = min_val(expr)
    mv_int = _as_int_or_none(mv)
    if mv_int is not None:
      return mv_int
    if isinstance(mv, SymbolicFGHExpr):
      return mv.lower_bound_int()
    if isinstance(mv, float) and math.isinf(mv):
      return -10**18 if mv < 0 else 10**30
    return 0
  if hasattr(expr, "min_val"):
    try:
      mv = expr.min_val()
      mv_int = _as_int_or_none(mv)
      if mv_int is not None:
        return mv_int
    except Exception:
      pass
  v = try_eval(expr)
  if v is not None:
    return v
  if getattr(expr, "sign", None) == -1:
    return -10**18
  return 0


def prove_ge(expr: Any, bound: int) -> bool:
  # Exact decidable check: proves expr >= bound for all valid variable assignments
  # without ever evaluating transfinite expressions to Python integers.
  expr = _unwrap(expr)
  bound = int(bound)
  if isinstance(expr, InfNat):
    return True
  if isinstance(expr, int):
    return expr >= bound
  if isinstance(expr, SymbolicFGHExpr):
    if expr.guaranteed_super_finite() and bound <= 10**9:
      return True
    return expr.lower_bound_int() >= bound
  if isinstance(expr, Expression):
    # Check if all variable terms have non-negative coefficients and const >= bound.
    for term in expr.terms:
      if safe_lower_bound(term.coef) < 0:
        return False
    return prove_ge(expr.const, bound)
  try:
    mv = min_val(expr)
    if isinstance(mv, SymbolicFGHExpr):
      return prove_ge(mv, bound)
    return bool(mv >= bound)
  except Exception:
    return safe_lower_bound(expr) >= bound


def prove_gt(expr: Any, bound: int) -> bool:
  return prove_ge(expr, int(bound) + 1)


def prove_gt_zero(expr: Any) -> bool:
  return prove_ge(expr, 1)


def symbolic_mod(expr: Any, modulus: int) -> int | None:
  # Decidable modular arithmetic over the symbolic AST (int, ConstInt, Expression,
  # ExpInt, Iterated_Expression, F_Omega, F_Omega_Iter, F_Omega_Plus_1, SymLinearCombo).
  # Returns an int in [0, modulus - 1] if provably constant mod `modulus`, else None.
  modulus = int(modulus)
  if modulus <= 0:
    raise ValueError(f"Modulus must be positive, got {modulus}")
  if modulus == 1:
    return 0

  expr = _unwrap(expr)
  if isinstance(expr, int):
    return expr % modulus

  if isinstance(expr, F_Omega):
    if prove_ge(expr.k, expr.mod_invariant.min_k) and prove_ge(expr.x, expr.mod_invariant.min_x):
      return expr.mod_invariant.get_residue(modulus)
    return None

  if isinstance(expr, F_Omega_Iter):
    if prove_ge(expr.m, 1) and prove_ge(expr.x, expr.mod_invariant.min_x):
      return expr.mod_invariant.get_residue(modulus)
    if _as_int_or_none(expr.m) == 0:
      return symbolic_mod(expr.x, modulus)
    return None

  if isinstance(expr, F_Omega_Plus_1):
    if prove_ge(expr.m, expr.mod_invariant.min_k) and prove_ge(expr.x, expr.mod_invariant.min_x):
      return expr.mod_invariant.get_residue(modulus)
    if _as_int_or_none(expr.m) == 0:
      return symbolic_mod(expr.x, modulus)
    return None

  if isinstance(expr, SymLinearCombo):
    denoms = [c.denominator for _, c in expr.terms if isinstance(c, Fraction)]
    if isinstance(expr.const, Fraction):
      denoms.append(expr.const.denominator)
    d = math.lcm(*denoms) if denoms else 1
    if d == 1:
      c_mod = symbolic_mod(expr.const, modulus)
      if c_mod is None:
        return None
      total = c_mod
      for sub_e, coef in expr.terms:
        if coef % modulus == 0:
          continue
        sub_mod = symbolic_mod(sub_e, modulus)
        if sub_mod is None:
          return None
        total = (total + coef * sub_mod) % modulus
      return total
    m_num = modulus * d
    if isinstance(expr.const, (int, Fraction)):
      total = int(expr.const * d) % m_num
    else:
      c_mod = symbolic_mod(expr.const * d, m_num)
      if c_mod is None:
        return None
      total = c_mod
    for sub_e, coef in expr.terms:
      c_int = int(coef * d)
      if c_int % m_num == 0:
        continue
      sub_mod = symbolic_mod(sub_e, m_num)
      if sub_mod is None:
        return None
      total = (total + c_int * sub_mod) % m_num
    q, rem = divmod(total, d)
    if rem != 0:
      return None
    return q % modulus

  if isinstance(expr, Expression):
    # If all variable terms vanish mod `modulus`, result is const mod `modulus`.
    for term in expr.terms:
      c_int = _as_int_or_none(term.coef)
      if c_int is None or c_int % modulus != 0:
        return None
    return symbolic_mod(expr.const, modulus)

  try:
    return int(expr % modulus)
  except Exception:
    return None


# ---------------------------------------------------------------------------
# Serialization helpers for Proof Certificates (Phase 3.1)
# ---------------------------------------------------------------------------

def _cert_int(value: int) -> int:
  """Refuse to serialize an int whose decimal form would be enormous."""
  if isinstance(value, int) and abs(value).bit_length() > 4096:
    raise ValueError(f"refusing to serialize a {abs(value).bit_length()}-bit integer in a certificate")
  return value


def expr_to_dict(expr: Any) -> dict[str, Any]:
  expr = _unwrap(expr)
  if isinstance(expr, InfNat):
    return {"type": "Inf"}
  if isinstance(expr, int):
    return {"type": "Const", "val": _cert_int(expr)}
  if isinstance(expr, Fraction):
    return {"type": "Fraction", "num": _cert_int(expr.numerator), "den": _cert_int(expr.denominator)}
  if isinstance(expr, Variable):
    return {"type": "Var", "name": str(expr), "id": expr.id}
  if isinstance(expr, SymbolicFGHExpr):
    return expr.to_dict()
  if isinstance(expr, Expression):
    if expr.is_const:
      return expr_to_dict(expr.const)
    lin = expr.as_strictly_linear()
    if lin is not None:
      var, coef, const = lin
      return {
        "type": "Linear",
        "var": str(var),
        "coef": _cert_int(coef) if isinstance(coef, int) else str(coef),
        "const": _cert_int(const) if isinstance(const, int) else expr_to_dict(const),
      }
    return {"type": "ExprStr", "repr": str(expr)}
  return {"type": type(expr).__name__, "repr": str(expr)}


def expr_from_dict(d: dict[str, Any]) -> Any:
  t = d["type"]
  if t == "Inf":
    return InfNat()
  if t == "Const":
    return int(d["val"])
  if t == "Fraction":
    return Fraction(int(d["num"]), int(d["den"]))
  if t == "Var":
    return Variable(d["id"])
  if t == "F_Omega":
    return F_Omega(
      k=expr_from_dict(d["k"]),
      x=expr_from_dict(d["x"]),
      rule_id=d.get("rule_id", "omega"),
      base_name=d.get("base_name", "f_ω"),
      mod_invariant=ModInvariant.from_dict(d.get("mod_invariant")),
      min_k=d.get("min_k", 1),
      min_x=d.get("min_x", 1),
    )
  if t == "F_Omega_Iter":
    return F_Omega_Iter(
      m=expr_from_dict(d["m"]),
      x=expr_from_dict(d["x"]),
      rule_id=d.get("rule_id", "omega"),
      base_name=d.get("base_name", "f_ω"),
      mod_invariant=ModInvariant.from_dict(d.get("mod_invariant")),
      min_x=d.get("min_x", 1),
      mode=d.get("mode", "diagonal"),
    )
  if t == "F_Omega_Plus_1":
    return F_Omega_Plus_1(
      m=expr_from_dict(d["m"]),
      x=expr_from_dict(d["x"]),
      rule_id=d.get("rule_id", "omega+1"),
      base_name=d.get("base_name", "f_{ω+1}"),
      mod_invariant=ModInvariant.from_dict(d.get("mod_invariant")),
      min_m=d.get("min_m", 1),
      min_x=d.get("min_x", 1),
    )
  if t == "SymLinearCombo":
    terms = tuple(
      (expr_from_dict(item["expr"]), Fraction(item["coef"]) if isinstance(item["coef"], str) else int(item["coef"]))
      for item in d["terms"]
    )
    return SymLinearCombo(terms, expr_from_dict(d["const"]))._simplify()
  return d
