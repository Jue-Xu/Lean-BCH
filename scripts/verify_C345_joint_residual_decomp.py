#!/usr/bin/env python3
"""CAS audit for the joint C3--C5 septic residual.

The final symmetric-septic estimate must bound, jointly, the shifts of the
homogeneous BCH terms C3, C4, and C5 after every contribution of total degree
at most eight has been removed.  This script works in the free associative
algebra on abstract homogeneous increments V2,...,V6,R7.  It verifies two
facts exactly:

* every surviving word has weighted degree at least nine; and
* the compact structural decompositions intended for Lean are identities.

Here x and y have weight one, Vk has weight k, and R7 has weight seven.  The
calculation is deliberately independent of the large explicit a/b
polynomials; their identification with the degree-7/8 Lean pieces is checked
by verify_d7_C_k_diff_matching.py and verify_d8_C_k_diff_matching.py.

Generated/audited by OpenAI Codex, 2026-07-22.
"""

from collections import defaultdict
from fractions import Fraction
from math import factorial


Poly = dict[tuple[str, ...], Fraction]

WEIGHT = {"x": 1, "y": 1, **{f"V{k}": k for k in range(2, 7)}, "R7": 7}


def clean(p: Poly) -> Poly:
    return {w: c for w, c in p.items() if c}


def atom(name: str) -> Poly:
    return {(name,): Fraction(1)}


def scalar(c: Fraction | int) -> Poly:
    c = Fraction(c)
    return {(): c} if c else {}


def add(*ps: Poly) -> Poly:
    out: defaultdict[tuple[str, ...], Fraction] = defaultdict(Fraction)
    for p in ps:
        for w, c in p.items():
            out[w] += c
    return clean(dict(out))


def neg(p: Poly) -> Poly:
    return {w: -c for w, c in p.items()}


def sub(p: Poly, q: Poly) -> Poly:
    return add(p, neg(q))


def scale(p: Poly, c: Fraction | int) -> Poly:
    c = Fraction(c)
    return clean({w: c * a for w, a in p.items()})


def mul(p: Poly, q: Poly, max_len: int | None = None) -> Poly:
    out: defaultdict[tuple[str, ...], Fraction] = defaultdict(Fraction)
    for u, a in p.items():
        for v, b in q.items():
            if max_len is None or len(u) + len(v) <= max_len:
                out[u + v] += a * b
    return clean(dict(out))


def power(p: Poly, n: int, max_len: int | None = None) -> Poly:
    out = scalar(1)
    for _ in range(n):
        out = mul(out, p, max_len)
    return out


def word_weight(w: tuple[str, ...]) -> int:
    return sum(WEIGHT[a] for a in w)


def degree_part(p: Poly, pred) -> Poly:
    return {w: c for w, c in p.items() if pred(word_weight(w))}


def bch_homogeneous(k: int) -> Poly:
    """The ordinary word-length-k part of log(exp(X) exp(Y))."""
    X, Y = atom("X"), atom("Y")
    ex = add(*(scale(power(X, n, k), Fraction(1, factorial(n))) for n in range(k + 1)))
    ey = add(*(scale(power(Y, n, k), Fraction(1, factorial(n))) for n in range(k + 1)))
    u = sub(mul(ex, ey, k), scalar(1))
    log = {}
    for n in range(1, k + 1):
        log = add(log, scale(power(u, n, k), Fraction((-1) ** (n + 1), n)))
    return {w: c for w, c in log.items() if len(w) == k}


def substitute(template: Poly, X: Poly, Y: Poly) -> Poly:
    out: Poly = {}
    for w, c in template.items():
        term = scalar(c)
        for letter in w:
            term = mul(term, X if letter == "X" else Y)
        out = add(out, term)
    return out


C = {k: bch_homogeneous(k) for k in (3, 4, 5)}


def ck(k: int, X: Poly, Y: Poly) -> Poly:
    return substitute(C[k], X, Y)


def shift(k: int, base: Poly, inc: Poly, y: Poly) -> Poly:
    return sub(ck(k, add(base, inc), y), ck(k, base, y))


def linear_shift(k: int, base: Poly, inc: Poly, y: Poly) -> Poly:
    """Part of Ck(base+inc,y)-Ck(base,y) with one occurrence of inc."""
    marker = atom("M")
    marked = shift(k, base, marker, y)
    one = {w: c for w, c in marked.items() if w.count("M") == 1}
    return substitute_atoms(one, {"M": inc})


def quadratic_shift(k: int, inc: Poly, y: Poly) -> Poly:
    """Quadratic-in-inc part; C3/C4 have at most two first slots."""
    marker = atom("M")
    marked = shift(k, atom("x"), marker, y)
    two = {w: c for w, c in marked.items() if w.count("M") == 2}
    return substitute_atoms(two, {"M": inc})


def substitute_atoms(p: Poly, replacements: dict[str, Poly]) -> Poly:
    out: Poly = {}
    for w, c in p.items():
        term = scalar(c)
        for name in w:
            term = mul(term, replacements.get(name, atom(name)))
        out = add(out, term)
    return out


def qcross(k: int, a: Poly, b: Poly, y: Poly) -> Poly:
    return sub(sub(quadratic_shift(k, add(a, b), y), quadratic_shift(k, a, y)),
               quadratic_shift(k, b, y))


def mixed(k: int, base: Poly, a: Poly, b: Poly, y: Poly) -> Poly:
    return add(shift(k, add(base, a), b, y), neg(shift(k, base, b, y)))


def assert_equal(lhs: Poly, rhs: Poly, label: str) -> None:
    delta = sub(lhs, rhs)
    if delta:
        sample = next(iter(delta.items()))
        raise AssertionError(f"{label}: {len(delta)} mismatches; first={sample}")


def summary(p: Poly, label: str) -> None:
    by_degree: defaultdict[int, int] = defaultdict(int)
    for w in p:
        by_degree[word_weight(w)] += 1
    detail = ", ".join(f"d{d}:{n}" for d, n in sorted(by_degree.items()))
    print(f"  {label}: {len(p)} words ({detail})")


def main() -> None:
    x, y = atom("x"), atom("y")
    v = {k: atom(f"V{k}") for k in range(2, 7)}
    r = atom("R7")
    all_inc = add(*(v.values()), r)

    print("== Direct weighted residuals ==")
    residuals: dict[int, Poly] = {}
    first_degree = {3: 4, 4: 5, 5: 6}
    for k in (3, 4, 5):
        full = shift(k, x, all_inc, y)
        residual = degree_part(full, lambda d: d >= 9)
        removed = degree_part(full, lambda d: first_degree[k] <= d <= 8)
        assert_equal(full, add(removed, residual), f"C{k} degree partition")
        if any(word_weight(w) < 9 for w in residual):
            raise AssertionError(f"C{k} residual contains a word below degree nine")
        residuals[k] = residual
        summary(removed, f"C{k} removed d<9")
        summary(residual, f"C{k} residual")

    # C3: linear R7, plus the three families of surviving quadratic pairs.
    c3_structural = add(
        linear_shift(3, x, r, y),
        qcross(3, v[2], add(v[6], r), y),
        quadratic_shift(3, add(v[4], v[5], v[6], r), y),
        qcross(3, v[3], add(v[5], v[6], r), y),
    )
    assert_equal(residuals[3], c3_structural, "C3 structural remainder")

    # C4: linear V6/R7 and every quadratic pair whose weight now starts at 9.
    c4_structural = add(
        linear_shift(4, x, add(v[6], r), y),
        qcross(4, v[2], add(v[5], v[6], r), y),
        quadratic_shift(4, add(v[4], v[5], v[6], r), y),
        qcross(4, v[3], add(v[4], v[5], v[6], r), y),
    )
    assert_equal(residuals[4], c4_structural, "C4 structural remainder")

    # C5: telescope V2, V3, V4, then the V5+ tail.  Only the d<9 parts of
    # the first four summands are removed; both later mixed/tail shifts are
    # already O(s^9).
    u23 = add(v[2], v[3])
    tail = add(v[5], v[6], r)
    v2_high = degree_part(shift(5, x, v[2], y), lambda d: d >= 9)
    v3_high = degree_part(shift(5, x, v[3], y), lambda d: d >= 9)
    mix23_high = degree_part(mixed(5, x, v[2], v[3], y), lambda d: d >= 9)
    v4_high = degree_part(shift(5, x, v[4], y), lambda d: d >= 9)
    mix_u23_v4 = mixed(5, x, u23, v[4], y)
    tail_shift = shift(5, add(x, u23, v[4]), tail, y)
    c5_structural = add(v2_high, v3_high, mix23_high, v4_high,
                        mix_u23_v4, tail_shift)
    assert_equal(residuals[5], c5_structural, "C5 telescoping remainder")

    print("\n== Structural identities ==")
    summary(c3_structural, "C3 compact form")
    summary(c4_structural, "C4 compact form")
    summary(c5_structural, "C5 telescoping form")
    total = add(*residuals.values())
    summary(total, "joint C3--C5 residual")
    print("\nPASS: all compact decompositions are exact and every survivor is degree >= 9")


if __name__ == "__main__":
    main()
