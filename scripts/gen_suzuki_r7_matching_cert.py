#!/usr/bin/env python3
"""Generate the 126 scalar certificates for `suzuki5_R7_matching`.

For every seven-letter word, the raw Suzuki coefficient differs from the
quadratic coefficient stored in `r7Term` by a multiple of

    4 * p^3 + (1 - 4 * p)^3.

This script computes the exact quotient in `QQ[p]` and emits one
`linear_combination` proof per `match_scalars` goal.  The generated block is
delimited by markers in `BCH/Suzuki5Quintic.lean`.

OpenAI Codex, 2026-07-26.
"""

from __future__ import annotations

import argparse
import functools
import importlib.util
from pathlib import Path
from typing import Iterable


ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "BCH" / "Suzuki5Quintic.lean"
VERIFY = ROOT / "scripts" / "verify_tau7_matching_identity.py"
BEGIN = "  -- BEGIN GENERATED SUZUKI R7 MATCHING CERTIFICATES"
END = "  -- END GENERATED SUZUKI R7 MATCHING CERTIFICATES"
POLY_BEGIN = "-- BEGIN GENERATED SUZUKI R7 EXPLICIT POLYNOMIAL"
POLY_END = "-- END GENERATED SUZUKI R7 EXPLICIT POLYNOMIAL"


def load_verifier():
    spec = importlib.util.spec_from_file_location("verify_tau7", VERIFY)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {VERIFY}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def lean_rational(value) -> str:
    value = value.cancel()
    numerator, denominator = int(value.p), int(value.q)
    if denominator == 1:
        return f"({numerator} : ℝ)"
    return f"({numerator} / {denominator} : ℝ)"


def lean_polynomial(poly, p) -> str:
    terms: list[str] = []
    degree = poly.degree()
    if degree < 0:
        return "(0 : ℝ)"
    for exponent in range(degree, -1, -1):
        coefficient = poly.nth(exponent)
        if coefficient == 0:
            continue
        scalar = lean_rational(coefficient)
        if exponent == 0:
            term = scalar
        elif exponent == 1:
            term = f"{scalar} * p"
        else:
            term = f"{scalar} * p ^ {exponent}"
        terms.append(term)
    return " +\n        ".join(terms) if terms else "(0 : ℝ)"


@functools.cache
def certificate_data():
    verifier = load_verifier()
    sp = verifier.sp
    p = sp.Symbol("p")
    raw = verifier.extract_degree(
        verifier.log_s4_residual(p, max_degree=7), 7
    )
    cubic = sp.Poly(sp.expand(4 * p**3 + (1 - 4 * p) ** 3), p)
    words = sorted(raw)
    if len(words) != 126:
        raise RuntimeError(f"expected 126 words, found {len(words)}")

    result = []
    for index, word in enumerate(words):
        reduced = verifier.simplify_under_suzuki(raw[word], p)
        difference = sp.Poly(sp.expand(raw[word] - reduced), p)
        quotient, remainder = sp.div(difference, cubic)
        if not remainder.is_zero:
            label = "".join("A" if letter == 0 else "B" for letter in word)
            raise RuntimeError(f"nonzero cubic remainder at {index} ({label})")
        result.append((word, sp.Poly(reduced, p), quotient))
    return p, tuple(result)


def certificates() -> Iterable[str]:
    p, data = certificate_data()
    for index, (word, _reduced, quotient) in enumerate(data):
        label = "".join("A" if letter == 0 else "B" for letter in word)
        quotient_lean = lean_polynomial(quotient, p)
        yield (
            f"  · -- {index}: {label}\n"
            f"    linear_combination (\n"
            f"        {quotient_lean}) * hcubic'"
        )


def generated_block() -> str:
    return BEGIN + "\n" + "\n".join(certificates()) + "\n" + END


def lean_reduced_polynomial(poly, p) -> str:
    terms = []
    for exponent in range(3):
        coefficient = poly.nth(exponent)
        scalar = lean_rational(coefficient)
        if exponent == 0:
            terms.append(scalar)
        elif exponent == 1:
            terms.append(f"{scalar} * p")
        else:
            terms.append(f"{scalar} * p ^ 2")
    return " + ".join(terms)


def lean_word(word) -> str:
    return " * ".join("A" if letter == 0 else "B" for letter in word)


def generated_polynomial() -> str:
    p, data = certificate_data()
    terms = []
    for word, reduced, _quotient in data:
        terms.append(
            f"({lean_reduced_polynomial(reduced, p)}) • ({lean_word(word)})"
        )
    body = "\n  + ".join(terms)
    return (
        POLY_BEGIN + "\n"
        "noncomputable def suzuki5_R7 (A B : 𝔸) (p : ℝ) : 𝔸 :=\n"
        f"  {body}\n"
        + POLY_END
    )


def replace_marked_block(
    source: str, begin: str, end: str, block: str
) -> str:
    start = source.find(begin)
    finish = source.find(end)
    if start < 0 or finish < 0 or finish < start:
        raise RuntimeError(f"generated markers not found in {TARGET}")
    finish += len(end)
    return source[:start] + block + source[finish:]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--check", action="store_true",
        help="fail if the checked-in generated block is stale",
    )
    args = parser.parse_args()

    source = TARGET.read_text()
    expected = replace_marked_block(
        source, POLY_BEGIN, POLY_END, generated_polynomial()
    )
    expected = replace_marked_block(
        expected, BEGIN, END, generated_block()
    )
    if args.check:
        if source != expected:
            raise SystemExit("generated Suzuki R7 certificate block is stale")
        print("Suzuki R7 matching certificates are up to date")
    else:
        TARGET.write_text(expected)
        print(f"updated {TARGET}")


if __name__ == "__main__":
    main()
