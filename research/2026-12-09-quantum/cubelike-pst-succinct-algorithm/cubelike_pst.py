"""Exact succinct PST test for ordinary cubelike graphs, Python 3.10+.

Input is an iterable of distinct nonzero d-bit binary vectors, packed as
nonnegative integers. No graph, adjacency matrix, or 2**d table is built.

The code implements the proof in Godsil 2021 open-problems #5 and Coutinho
2014 thesis §8.4 Problem 4 resolution. Existing Fourier/codeword criterion
is due to Cheung--Godsil (2011). Module compression is the polynomial
algorithmic step; no floating-point arithmetic or external packages.

Run:
    python cubelike_pst.py --self-test
    python cubelike_pst.py 3 0b001 0b010 0b100

This is an executable source draft, not a Lean verification receipt.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import product
from math import gcd
import argparse
import json
import random
from typing import Iterable, Sequence


def _v2(x: int) -> int:
    if x <= 0:
        raise ValueError("v2 requires a positive integer")
    return (x & -x).bit_length() - 1


def _validate(d: int, C: Iterable[int]) -> tuple[int, ...]:
    if not isinstance(d, int) or d < 0:
        raise ValueError("dimension must be a nonnegative integer")
    items = tuple(C)
    if any(not isinstance(c, int) or c <= 0 or c.bit_length() > d for c in items):
        raise ValueError("connection vectors must be nonzero d-bit integers")
    S = tuple(sorted(items))
    if any(a == b for a, b in zip(S, S[1:])):
        raise ValueError("connection vectors must be distinct")
    return S


def _active_bits(C: Sequence[int]) -> tuple[int, ...]:
    """Only coordinates nonzero in some c affect any character."""
    union = 0
    for c in C:
        union |= c
    out: list[int] = []
    while union:
        b = union & -union
        out.append(b)
        union ^= b
    return tuple(out)


def _candidate(C: Sequence[int]) -> tuple[int, int, tuple[int, ...]]:
    bits = _active_bits(C)
    if not bits:
        raise ValueError("use the empty-connection case separately")
    rw = [sum(bool(c & bit) for c in C) for bit in bits]
    delta = 1 << min(_v2(r) for r in rw)
    b = sum(bit for bit, r in zip(bits, rw) if (r // delta) & 1)
    if not b:
        raise ArithmeticError("candidate parity must be nonzero")
    return delta, b, bits


def _dot(a: int, c: int) -> int:
    return (a & c).bit_count() & 1


def _weight(a: int, C: Sequence[int]) -> int:
    return sum(_dot(a, c) for c in C)


def _signs(a: int, C: Sequence[int], b: int, q: int) -> tuple[int, ...]:
    return (1, *(q - 1 if _dot(a, c) else 1 for c in C),
            q - 1 if _dot(a, b) else 1)


def _F(v: Sequence[int], m: int, delta: int, q: int) -> int:
    return (m*v[0] - sum(v[1:m+1]) - delta*(v[0]-v[m+1])) % q


def _flips(bit: int, C: Sequence[int], b: int) -> tuple[bool, ...]:
    return (False, *(bool(c & bit) for c in C), bool(b & bit))


def _apply_flips(v: Sequence[int], flags: Sequence[bool], q: int) -> tuple[int, ...]:
    return tuple((-x) % q if flip else x for x, flip in zip(v, flags))


@dataclass(frozen=True)
class ModularSpan:
    """Diagonal membership factorization over Z/(2^k).

    Row operations are retained (not column operations, which change only
    unknowns), so many membership tests reuse one exact factorization.
    Each op is encoded (operation, target row, source/value, multiplier).
    """
    q: int
    nrows: int
    pivots: tuple[int, ...]
    row_ops: tuple[tuple[str, int, int, int], ...]

    @classmethod
    def from_columns(cls, columns: Sequence[Sequence[int]], q: int,
                     nrows: int | None = None) -> ModularSpan:
        if q < 2 or q & (q-1):
            raise ValueError("modulus must be a power of two")
        s = len(columns)
        if nrows is None:
            if not columns:
                raise ValueError("specify nrows for zero columns")
            nrows = len(columns[0])
        if nrows < 0 or any(len(col) != nrows for col in columns):
            raise ValueError("column length mismatch")
        n = nrows
        B = [[col[i] % q for col in columns] for i in range(n)]
        ops: list[tuple[str, int, int, int]] = []
        pivots: list[int] = []
        for r in range(min(n, s)):
            best_i, best_j, best_v = -1, -1, q.bit_length()
            # Least valuation is essential: nonzero residues need not be units.
            for i in range(r, n):
                for j in range(r, s):
                    z = B[i][j]
                    if z:
                        k = _v2(z)
                        if k < best_v:
                            best_i, best_j, best_v = i, j, k
                            if k == 0:
                                break
                if best_v == 0:
                    break
            if best_i < 0:
                break
            if best_i != r:
                B[r], B[best_i] = B[best_i], B[r]
                ops.append(("swap", r, best_i, 0))
            if best_j != r:
                for i in range(n):
                    B[i][r], B[i][best_j] = B[i][best_j], B[i][r]
            p = 1 << best_v
            u = B[r][r] // p  # odd, hence invertible modulo q
            ui = pow(u, -1, q)
            if ui != 1:
                for j in range(r, s):
                    B[r][j] = B[r][j] * ui % q
                ops.append(("scale", r, ui, 0))
            if B[r][r] != p:
                raise ArithmeticError("pivot normalization failure")
            pivots.append(p)
            for i in range(r+1, n):
                # Every active entry is divisible by p; this integer
                # quotient is not modular division by a nonunit.
                g, rem = divmod(B[i][r], p)
                if rem:
                    raise ArithmeticError("least-valuation pivot invariant")
                if g:
                    for j in range(r, s):
                        B[i][j] = (B[i][j] - g*B[r][j]) % q
                    ops.append(("add", i, r, -g))
            # The pivot column is now zero outside its pivot. Column
            # operations clear the pivot row, preserving the trailing block
            # and leaving the right-hand side unchanged.
            for j in range(r+1, s):
                if B[r][j] % p:
                    raise ArithmeticError("pivot-row divisibility invariant")
                B[r][j] = 0  # subtract (B[r][j]//p) times pivot column
        return cls(q, n, tuple(pivots), tuple(ops))

    def member(self, y: Sequence[int]) -> bool:
        if len(y) != self.nrows:
            raise ValueError("target length mismatch")
        q = self.q
        Y = [v % q for v in y]
        for op, i, j, a in self.row_ops:
            if op == "swap":
                Y[i], Y[j] = Y[j], Y[i]
            elif op == "scale":
                Y[i] = Y[i] * j % q
            elif op == "add":
                Y[i] = (Y[i] + a*Y[j]) % q
            else:
                raise ArithmeticError("unknown row operation")
        return all(Y[i] % p == 0 for i, p in enumerate(self.pivots)) and all(
            Y[i] == 0 for i in range(len(self.pivots), self.nrows))


@dataclass(frozen=True)
class PSTResult:
    has_pst: bool
    candidate_divisor: int | None
    candidate_displacement: int | None
    certificate_kind: str
    # For YES via module, these masks generate a sign module containing
    # v(0) and invariant under every active coordinate sign involution.
    generators: tuple[int, ...] = ()
    # For NO on a nonempty graph, an actual character violating equation (3).
    violating_character: int | None = None
    examined: int = 0

    @property
    def displacement(self) -> int | None:
        return self.candidate_displacement if self.has_pst else None

    @property
    def minimum_time_over_pi(self) -> Fraction | None:
        if not self.has_pst:
            return None
        if self.candidate_divisor is None:
            raise ArithmeticError("missing transfer divisor")
        return Fraction(1, 2*self.candidate_divisor)


def decide_pst(d: int, C: Iterable[int], *, force_module: bool = False) -> PSTResult:
    """Return exact decision, candidate divisor/displacement and certificate."""
    C = _validate(d, C)
    m = len(C)
    if m == 0:
        return PSTResult(False, None, None, "empty")
    delta, b, bits = _candidate(C)
    if delta == 1 and not force_module:
        # Standard Bernasconi--Godsil--Severini case: w(a) mod2 = a·(sum C).
        return PSTResult(True, delta, b, "parity")
    q = 4*delta
    masks = [0]
    columns = [_signs(0, C, b, q)]
    span = ModularSpan.from_columns(columns, q)
    examined = 1
    # Inductive closure under the coordinate involutions.
    for bit in bits:
        old = tuple(zip(masks, columns))  # frozen list BEFORE processing bit
        flags = _flips(bit, C, b)
        for a, v in old:
            target_a = a ^ bit
            target_v = _apply_flips(v, flags, q)
            examined += 1
            if _F(target_v, m, delta, q):
                return PSTResult(False, delta, b, "character",
                                 violating_character=target_a, examined=examined)
            if not span.member(target_v):
                masks.append(target_a)
                columns.append(target_v)
                span = ModularSpan.from_columns(columns, q)
        # Each strict span enlargement at least doubles its size.
        if len(masks) > 1 + (m+2)*_v2(q):
            raise ArithmeticError("finite-module cardinality invariant")
    return PSTResult(True, delta, b, "module", tuple(masks), examined=examined)


def verify_certificate(d: int, C: Iterable[int], result: PSTResult) -> bool:
    """Independently verify the mathematical certificate without replaying
    the discovery sequence. YES checks invariance of a small sign module;
    NO checks one explicit Fourier character. Entirely exact.
    """
    C = _validate(d, C)
    m = len(C)
    if m == 0:
        return not result.has_pst and result.certificate_kind == "empty"
    delta, b, bits = _candidate(C)
    if (result.candidate_divisor, result.candidate_displacement) != (delta, b):
        return False
    if not result.has_pst:
        a = result.violating_character
        return (
            result.certificate_kind == "character" and
            isinstance(a, int) and a >= 0 and a.bit_length() <= d and
            (_weight(a, C)-delta*_dot(a, b)) % (2*delta) != 0
        )
    if result.certificate_kind == "parity":
        return delta == 1
    if result.certificate_kind != "module":
        return False
    masks = result.generators
    q = 4*delta
    if not masks or len(masks) > 1+(m+2)*_v2(q):
        return False
    if any(not isinstance(a, int) or a < 0 or a.bit_length() > d for a in masks):
        return False
    columns = [_signs(a, C, b, q) for a in masks]
    if any(_F(v, m, delta, q) for v in columns):
        return False
    span = ModularSpan.from_columns(columns, q)
    if not span.member(_signs(0, C, b, q)):
        return False
    # An invariant module containing v(0) contains every v(a).
    return all(span.member(_apply_flips(v, _flips(bit, C, b), q))
               for bit in bits for v in columns)


# ------------------------- small verification tests -------------------------

def _exhaustive_reference(d: int, C: Sequence[int]) -> tuple[bool, int | None, int | None]:
    """Independent exponential oracle ONLY for the bounded regression tests."""
    if not C:
        return False, None, None
    weights = [_weight(a, C) for a in range(1 << d)]
    D = gcd(*weights)
    b = sum(1 << j for j in range(d) if (weights[1 << j]//D) & 1)
    yes = bool(b) and all((w//D) % 2 == _dot(a, b) for a, w in enumerate(weights))
    return (True, D, b) if yes else (False, None, None)


def _bent_double(k: int) -> tuple[int, tuple[int, ...]]:
    """Known infinite examples with divisor 2^(k-1), k>=2."""
    d = 2*k+1
    S = []
    for x in range(1 << (2*k)):
        f = sum(((x >> (2*j)) & 1) * ((x >> (2*j+1)) & 1) for j in range(k)) & 1
        if f:
            S.extend((x, x | (1 << (2*k))))
    return d, tuple(S)


def self_test() -> dict:
    rng = random.Random(20261209)
    membership_cases = 0
    # Brute-force small modular linear systems, including zero divisors and
    # rectangular deficient/empty matrices; independent of PST criterion.
    for q in (2, 4, 8):
        for _ in range(20):
            n, s = rng.randrange(1,4), rng.randrange(0,4)
            cols = [tuple(rng.randrange(q) for _ in range(n)) for _ in range(s)]
            y = tuple(rng.randrange(q) for _ in range(n))
            ref = any(all(sum(z[j]*cols[j][i] for j in range(s)) % q == y[i]
                          for i in range(n))
                      for z in product(range(q), repeat=s))
            actual = ModularSpan.from_columns(cols, q, nrows=n).member(y)
            if actual != ref:
                raise AssertionError(("modular membership", q, cols, y, actual, ref))
            membership_cases += 1

    graph_cases = 0
    yes_cases = 0
    max_generators = 0
    explicit = [(0,()), (4,()), (1,(1,)), (3,(1,2,4)),
                (2,(1,2,3)), (5,tuple(range(1,32))),
                _bent_double(2), _bent_double(3)]
    random_cases = [(d, tuple(c for c in range(1,1 << d) if rng.randrange(2)))
                    for d in range(1,7) for _ in range(10)]
    for d, C in explicit + random_cases:
        actual = decide_pst(d, C, force_module=True)
        ref = _exhaustive_reference(d, C)
        got = (actual.has_pst, actual.candidate_divisor if actual.has_pst else None,
               actual.displacement)
        if got != ref:
            raise AssertionError(("PST", d, C, got, ref))
        if not verify_certificate(d, C, actual):
            raise AssertionError(("certificate", d, C, actual))
        quick = decide_pst(d, C)
        if quick.has_pst != actual.has_pst or not verify_certificate(d, C, quick):
            raise AssertionError(("default-mode test", d, C, quick))
        graph_cases += 1
        yes_cases += actual.has_pst
        max_generators = max(max_generators, len(actual.generators))

    for k in (2, 3):
        d,C = _bent_double(k)
        result = decide_pst(d,C)
        if (not result.has_pst or result.candidate_divisor != 1 << (k-1)
                or result.displacement != 1 << (2*k)):
            raise AssertionError(("bent higher divisor", k, result))

    # Explicit huge nominal graph, very small input. No 2^d expansion.
    d, C = 80, (1,2,1 << 79)
    big = decide_pst(d,C,force_module=True)
    if not big.has_pst or big.displacement != (1|2|(1 << 79)):
        raise AssertionError(("large nominal graph", big))
    if not verify_certificate(d,C,big):
        raise AssertionError("large nominal graph certificate")

    # Reject forgery of either type.
    a = decide_pst(2,(1,2,3),force_module=True)
    if verify_certificate(2,(1,2,3),PSTResult(False,a.candidate_divisor,
                    a.candidate_displacement,"character",violating_character=0)):
        raise AssertionError("forged NO certificate accepted")
    b = decide_pst(3,(1,2,4),force_module=True)
    if verify_certificate(3,(1,2,4),PSTResult(True,b.candidate_divisor,
                    b.candidate_displacement,"module",generators=(0,))):
        raise AssertionError("forged YES certificate accepted")
    return {"modular_membership_cases":membership_cases,
            "small_graph_cases":graph_cases, "small_graph_yes":yes_cases,
            "max_generators_in_test":max_generators,
            "higher_divisor_examples":[2,4],
            "large_nominal_dimension":d, "all_checks":"PASS"}


def _main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--force-module", action="store_true")
    parser.add_argument("dimension", nargs="?", type=int)
    parser.add_argument("connection", nargs="*", type=lambda s:int(s,0))
    args = parser.parse_args()
    if args.self_test:
        print(json.dumps(self_test(), sort_keys=True, indent=2))
        return
    if args.dimension is None:
        parser.error("provide dimension and connection vectors, or --self-test")
    result = decide_pst(args.dimension,args.connection,force_module=args.force_module)
    out = asdict(result)
    out["displacement"] = result.displacement
    out["minimum_time_over_pi"] = (str(result.minimum_time_over_pi)
                                    if result.minimum_time_over_pi else None)
    out["certificate_verified"] = verify_certificate(args.dimension,args.connection,result)
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__ == "__main__":
    _main()
