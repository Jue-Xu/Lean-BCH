#!/usr/bin/env python3
"""Generate the mixed first-derivative infrastructure for ``bch_sextic_term``.

The generated Lean module proves and bounds

    lin_diff(x + V, W, y) - lin_diff(x, W, y),

where ``lin_diff`` is the existing first-order directional difference of the
degree-six BCH term.  Every expanded word has exactly one ``W`` and at least
one ``V``.  Consequently its norm is bounded uniformly by

    K * ||V|| * ||W|| * (||x|| + ||V|| + ||W|| + ||y||)^4.

At ``V = V₂`` and ``W = V₃`` this is the missing O(s^9) mixed contribution
in the joint C6 residual.  Keeping the expansion at the derivative level
uses 184 terms instead of expanding the full 560-term mixed difference.

Usage:

    python3 scripts/gen_bch_sextic_term_lin_diff_shift.py --check
    python3 scripts/gen_bch_sextic_term_lin_diff_shift.py \
        --output BCH/SexticMixed.lean
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path

import sympy as sp

from gen_bch_sextic_term_taylor2 import (
    bch_series,
    extract_degree,
    lcm_of,
    lin_diff_poly,
    ncpoly_a,
    ncpoly_b,
)


LCM = 1440
NCHUNKS = 3
LETTERS = ["x", "V", "W", "y"]


def lin_diff_shift_poly(bch6):
    """Expand ``lin_diff(x+V,W,y)-lin_diff(x,W,y)``.

    ``lin_diff_poly`` uses the alphabet x=0, direction=1, y=2.  Its
    direction atom becomes W=2 here, its y atom becomes y=3, and every
    nonempty subset of its x positions is replaced by V=1.
    """
    lin = lin_diff_poly(bch6)
    result = defaultdict(lambda: sp.Integer(0))
    for word, coeff in lin.items():
        base = tuple(0 if atom == 0 else 2 if atom == 1 else 3 for atom in word)
        xpos = [i for i, atom in enumerate(word) if atom == 0]
        for mask in range(1, 1 << len(xpos)):
            expanded = list(base)
            for bit, pos in enumerate(xpos):
                if (mask >> bit) & 1:
                    expanded[pos] = 1
            result[tuple(expanded)] += coeff
    return defaultdict(
        lambda: sp.Integer(0),
        {word: sp.nsimplify(coeff) for word, coeff in result.items() if coeff != 0},
    )


def word_lean(word):
    return " * ".join(LETTERS[atom] for atom in word)


def cap_name(name):
    return "".join(part[:1].upper() + part[1:] for part in name.split("_"))


class Emitter:
    def __init__(self):
        self.lines: list[str] = []

    def p(self, line=""):
        self.lines.append(line)

    def text(self):
        return "\n".join(self.lines) + "\n"


def emit_def(out, name, items, doc):
    out.p("set_option maxHeartbeats 1600000 in")
    out.p(f"/-- {doc} -/")
    out.p(f"noncomputable def {name} (𝕂 : Type*) [RCLike 𝕂]")
    out.p("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V W y : 𝔸) : 𝔸 :=")
    for i, (word, coeff) in enumerate(items):
        numerator = int(sp.nsimplify(coeff * LCM))
        prefix = "    " if i == 0 else "  + "
        out.p(f"{prefix}({numerator} / {LCM} : 𝕂) • ({word_lean(word)})")
    out.p()


def chosen_bounds(word):
    vpos = next(i for i, atom in enumerate(word) if atom == 1)
    wpos = next(i for i, atom in enumerate(word) if atom == 2)
    return ["Vn" if i == vpos else "Wn" if i == wpos else "M" for i in range(6)]


def emit_chunk_family(out, name, items):
    count = len(items)
    cap = cap_name(name)
    max_abs = max(abs(int(sp.nsimplify(coeff * LCM))) for _, coeff in items)
    coefficient = count * max_abs

    out.p(f"-- Per-Nat-index family for `{name}`.")
    out.p("set_option maxHeartbeats 1600000 in")
    out.p(f"private noncomputable def {cap}TermN (x V W y : 𝔸) : Nat → 𝔸")
    for i, (word, coeff) in enumerate(items):
        numerator = int(sp.nsimplify(coeff * LCM))
        out.p(f"  | {i} => ({numerator} / {LCM} : 𝕂) • ({word_lean(word)})")
    out.p("  | _ => 0")
    out.p()
    out.p(f"private noncomputable def {cap}Term (x V W y : 𝔸) (i : Fin {count}) : 𝔸 :=")
    out.p(f"  {cap}TermN (𝕂 := 𝕂) x V W y i.val")
    out.p()

    out.p("set_option maxHeartbeats 16000000 in")
    out.p("set_option maxRecDepth 2000 in")
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p(f"private theorem {name}_eq_sum (x V W y : 𝔸) :")
    out.p(f"    {name} 𝕂 x V W y = ∑ i : Fin {count}, {cap}Term (𝕂 := 𝕂) x V W y i := by")
    out.p(f"  unfold {name} {cap}Term")
    out.p(f"  rw [Fin.sum_univ_eq_sum_range (fun k => {cap}TermN (𝕂 := 𝕂) x V W y k)]")
    out.p("  simp only [Finset.sum_range_succ, Finset.sum_range_zero,")
    out.p(f"    {cap}TermN, zero_add]")
    out.p()

    out.p("set_option maxHeartbeats 128000000 in")
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p(f"private lemma {cap}Term_norm_le (x V W y : 𝔸) (M Vn Wn : ℝ)")
    out.p("    (hx_M : ‖x‖ ≤ M) (hy_M : ‖y‖ ≤ M) (hV_M : ‖V‖ ≤ M)")
    out.p("    (hV_Vn : ‖V‖ ≤ Vn) (hW_Wn : ‖W‖ ≤ Wn)")
    out.p("    (hM_nn : 0 ≤ M) (hVn_nn : 0 ≤ Vn) (hWn_nn : 0 ≤ Wn) :")
    out.p(f"    ∀ i : Fin {count}, ‖{cap}Term (𝕂 := 𝕂) x V W y i‖ ≤")
    out.p(f"      ({max_abs} / {LCM} : ℝ) * (Vn * Wn * M^4) := fun i =>")
    out.p("  match i with")
    for i, (word, coeff) in enumerate(items):
        numerator = int(sp.nsimplify(coeff * LCM))
        lean_word = word_lean(word)
        letters = [LETTERS[atom] for atom in word]
        norm_product = " * ".join(f"‖{letter}‖" for letter in letters)
        bound_product = " * ".join(chosen_bounds(word))
        out.p(f"  | ⟨{i}, _⟩ =>")
        out.p(f"    show ‖({numerator} / {LCM} : 𝕂) • ({lean_word})‖ ≤")
        out.p(f"      ({max_abs} / {LCM} : ℝ) * (Vn * Wn * M^4) from by")
        out.p(f"      calc ‖({numerator} / {LCM} : 𝕂) • ({lean_word})‖")
        out.p(f"          ≤ ‖({numerator} / {LCM} : 𝕂)‖ * ‖{lean_word}‖ := norm_smul_le _ _")
        out.p(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ‖{lean_word}‖ := by")
        out.p("            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)")
        out.p("            rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num")
        out.p(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ({norm_product}) := by")
        out.p("            apply mul_le_mul_of_nonneg_left (norm_6prod_le _ _ _ _ _ _) (by positivity)")
        out.p(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ({bound_product}) := by gcongr")
        out.p(f"        _ = ({max_abs} / {LCM} : ℝ) * (Vn * Wn * M^4) := by ring")
    out.p(f"  | ⟨_ + {count}, h⟩ => absurd h (by omega)")
    out.p()

    out.p("set_option maxHeartbeats 4000000 in")
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p(f"theorem norm_{name}_le (x V W y : 𝔸) (M Vn Wn : ℝ)")
    out.p("    (hx_M : ‖x‖ ≤ M) (hy_M : ‖y‖ ≤ M) (hV_M : ‖V‖ ≤ M)")
    out.p("    (hV_Vn : ‖V‖ ≤ Vn) (hW_Wn : ‖W‖ ≤ Wn)")
    out.p("    (hM_nn : 0 ≤ M) (hVn_nn : 0 ≤ Vn) (hWn_nn : 0 ≤ Wn) :")
    out.p(f"    ‖{name} 𝕂 x V W y‖ ≤ ({coefficient} / {LCM} : ℝ) * (Vn * Wn * M^4) := by")
    out.p(f"  rw [{name}_eq_sum]")
    out.p(f"  calc ‖∑ i : Fin {count}, {cap}Term (𝕂 := 𝕂) x V W y i‖")
    out.p(f"      ≤ ∑ i : Fin {count}, ‖{cap}Term (𝕂 := 𝕂) x V W y i‖ := norm_sum_le _ _")
    out.p(f"    _ ≤ ∑ _i : Fin {count}, ({max_abs} / {LCM} : ℝ) * (Vn * Wn * M^4) :=")
    out.p(f"        Finset.sum_le_sum (fun i _ => {cap}Term_norm_le (𝕂 := 𝕂) x V W y M Vn Wn")
    out.p("          hx_M hy_M hV_M hV_Vn hW_Wn hM_nn hVn_nn hWn_nn i)")
    out.p(f"    _ = {count} * (({max_abs} / {LCM} : ℝ) * (Vn * Wn * M^4)) := by")
    out.p("        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring")
    out.p(f"    _ = ({coefficient} / {LCM} : ℝ) * (Vn * Wn * M^4) := by ring")
    out.p()
    return coefficient


def generate(poly):
    out = Emitter()
    items = sorted(((word, coeff) for word, coeff in poly.items() if coeff != 0), key=lambda item: item[0])
    size = (len(items) + NCHUNKS - 1) // NCHUNKS
    chunks = [items[i * size:(i + 1) * size] for i in range(NCHUNKS)]
    names = [f"bch_sextic_term_lin_diff_shift_c{i + 1}" for i in range(len(chunks))]

    out.p("import BCH.Basic")
    out.p()
    out.p("/-!")
    out.p("# Mixed first-derivative bound for `bch_sextic_term`")
    out.p()
    out.p("Generated by `scripts/gen_bch_sextic_term_lin_diff_shift.py`.")
    out.p("This is the O(s^9) mixed V₂/V₃ input for the joint C₆ residual.")
    out.p("-/")
    out.p()
    out.p("namespace BCH")
    out.p()
    out.p("open scoped Nat")
    out.p("open NormedSpace Topology Finset")
    out.p()
    out.p("variable {𝕂 : Type*} [RCLike 𝕂]")
    out.p("variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]")
    out.p()

    emit_def(
        out,
        "bch_sextic_term_lin_diff_shift",
        items,
        "Expansion of `bch_sextic_term_lin_diff(x + V, W, y) - "
        "bch_sextic_term_lin_diff(x, W, y)`. Every word contains exactly one W "
        "and at least one V.",
    )
    out.p("set_option maxHeartbeats 1024000000 in")
    out.p("set_option maxRecDepth 4000 in")
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p("theorem bch_sextic_term_lin_diff_shift_decomp (x V W y : 𝔸) :")
    out.p("    bch_sextic_term_lin_diff 𝕂 (x + V) W y -")
    out.p("      bch_sextic_term_lin_diff 𝕂 x W y =")
    out.p("      bch_sextic_term_lin_diff_shift 𝕂 x V W y := by")
    out.p("  unfold bch_sextic_term_lin_diff bch_sextic_term_lin_diff_shift")
    out.p("  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,")
    out.p("    smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,")
    out.p("    mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]")
    out.p("  match_scalars <;> ring")
    out.p()

    for name, chunk in zip(names, chunks):
        emit_def(out, name, chunk, f"Chunk of `bch_sextic_term_lin_diff_shift` ({len(chunk)} terms).")
    out.p("set_option maxHeartbeats 64000000 in")
    out.p("set_option maxRecDepth 4000 in")
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p("theorem bch_sextic_term_lin_diff_shift_split (x V W y : 𝔸) :")
    out.p("    bch_sextic_term_lin_diff_shift 𝕂 x V W y =")
    out.p(f"      {names[0]} 𝕂 x V W y + {names[1]} 𝕂 x V W y +")
    out.p(f"      {names[2]} 𝕂 x V W y := by")
    out.p("  unfold bch_sextic_term_lin_diff_shift " + " ".join(names))
    out.p("  match_scalars <;> ring")
    out.p()

    coefficients = [emit_chunk_family(out, name, chunk) for name, chunk in zip(names, chunks)]
    total = sum(coefficients)
    out.p("set_option maxHeartbeats 8000000 in")
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p("/-- Norm bound for the change of the sextic directional derivative.")
    out.p("Every expanded word contributes one V, one W, and four factors bounded by M. -/")
    out.p("theorem norm_bch_sextic_term_lin_diff_shift_le (x V W y : 𝔸) :")
    out.p("    ‖bch_sextic_term_lin_diff_shift 𝕂 x V W y‖ ≤")
    out.p(f"      ({total} / {LCM} : ℝ) * (‖V‖ * ‖W‖ * (‖x‖ + ‖V‖ + ‖W‖ + ‖y‖)^4) := by")
    out.p("  set M := ‖x‖ + ‖V‖ + ‖W‖ + ‖y‖ with hM_def")
    out.p("  set Vn := ‖V‖ with hVn_def")
    out.p("  set Wn := ‖W‖ with hWn_def")
    out.p("  have hM_nn : 0 ≤ M := by positivity")
    out.p("  have hVn_nn : 0 ≤ Vn := norm_nonneg _")
    out.p("  have hWn_nn : 0 ≤ Wn := norm_nonneg _")
    out.p("  have hx_M : ‖x‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg V, norm_nonneg W, norm_nonneg y]")
    out.p("  have hy_M : ‖y‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg x, norm_nonneg V, norm_nonneg W]")
    out.p("  have hV_M : ‖V‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg x, norm_nonneg W, norm_nonneg y]")
    out.p("  have hV_Vn : ‖V‖ ≤ Vn := le_refl _")
    out.p("  have hW_Wn : ‖W‖ ≤ Wn := le_refl _")
    out.p("  rw [bch_sextic_term_lin_diff_shift_split]")
    for i, name in enumerate(names):
        out.p(f"  have h{i} := norm_{name}_le (𝕂 := 𝕂) x V W y M Vn Wn")
        out.p("    hx_M hy_M hV_M hV_Vn hW_Wn hM_nn hVn_nn hWn_nn")
    out.p(f"  calc ‖{names[0]} 𝕂 x V W y + {names[1]} 𝕂 x V W y + {names[2]} 𝕂 x V W y‖")
    out.p(f"      ≤ ‖{names[0]} 𝕂 x V W y + {names[1]} 𝕂 x V W y‖ +")
    out.p(f"        ‖{names[2]} 𝕂 x V W y‖ := norm_add_le _ _")
    out.p(f"    _ ≤ ‖{names[0]} 𝕂 x V W y‖ + ‖{names[1]} 𝕂 x V W y‖ +")
    out.p(f"        ‖{names[2]} 𝕂 x V W y‖ := by")
    out.p(f"          linarith [norm_add_le ({names[0]} 𝕂 x V W y) ({names[1]} 𝕂 x V W y)]")
    out.p("    _ ≤ _ := by linarith [h0, h1, h2]")
    out.p()
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p("/-- Exact mixed-second-difference decomposition through the existing")
    out.p("second-order Taylor remainder in the W direction. -/")
    out.p("theorem bch_sextic_term_mixed_decomp (x V W y : 𝔸) :")
    out.p("    bch_sextic_term 𝕂 (x + V + W) y - bch_sextic_term 𝕂 (x + V) y -")
    out.p("      bch_sextic_term 𝕂 (x + W) y + bch_sextic_term 𝕂 x y =")
    out.p("      bch_sextic_term_lin_diff_shift 𝕂 x V W y +")
    out.p("      bch_sextic_term_taylor2_remainder 𝕂 (x + V) W y -")
    out.p("      bch_sextic_term_taylor2_remainder 𝕂 x W y := by")
    out.p("  have hV := bch_sextic_term_taylor2_decomp (𝕂 := 𝕂) (x + V) W y")
    out.p("  have h0 := bch_sextic_term_taylor2_decomp (𝕂 := 𝕂) x W y")
    out.p("  have hshift := bch_sextic_term_lin_diff_shift_decomp (𝕂 := 𝕂) x V W y")
    out.p("  calc")
    out.p("    bch_sextic_term 𝕂 (x + V + W) y - bch_sextic_term 𝕂 (x + V) y -")
    out.p("        bch_sextic_term 𝕂 (x + W) y + bch_sextic_term 𝕂 x y =")
    out.p("      (bch_sextic_term 𝕂 ((x + V) + W) y - bch_sextic_term 𝕂 (x + V) y) -")
    out.p("      (bch_sextic_term 𝕂 (x + W) y - bch_sextic_term 𝕂 x y) := by abel")
    out.p("    _ = (bch_sextic_term_lin_diff 𝕂 (x + V) W y +")
    out.p("          bch_sextic_term_taylor2_remainder 𝕂 (x + V) W y) -")
    out.p("        (bch_sextic_term_lin_diff 𝕂 x W y +")
    out.p("          bch_sextic_term_taylor2_remainder 𝕂 x W y) := by rw [hV, h0]")
    out.p("    _ = bch_sextic_term_lin_diff_shift 𝕂 x V W y +")
    out.p("        bch_sextic_term_taylor2_remainder 𝕂 (x + V) W y -")
    out.p("        bch_sextic_term_taylor2_remainder 𝕂 x W y := by rw [← hshift]; abel")
    out.p()
    out.p("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    out.p("/-- Norm interface for the sextic mixed second difference. -/")
    out.p("theorem norm_bch_sextic_term_mixed_diff_le (x V W y : 𝔸) :")
    out.p("    ‖bch_sextic_term 𝕂 (x + V + W) y - bch_sextic_term 𝕂 (x + V) y -")
    out.p("      bch_sextic_term 𝕂 (x + W) y + bch_sextic_term 𝕂 x y‖ ≤")
    out.p("      ‖bch_sextic_term_lin_diff_shift 𝕂 x V W y‖ +")
    out.p("      ‖bch_sextic_term_taylor2_remainder 𝕂 (x + V) W y‖ +")
    out.p("      ‖bch_sextic_term_taylor2_remainder 𝕂 x W y‖ := by")
    out.p("  rw [bch_sextic_term_mixed_decomp]")
    out.p("  calc")
    out.p("    ‖bch_sextic_term_lin_diff_shift 𝕂 x V W y +")
    out.p("        bch_sextic_term_taylor2_remainder 𝕂 (x + V) W y -")
    out.p("        bch_sextic_term_taylor2_remainder 𝕂 x W y‖ ≤")
    out.p("      ‖bch_sextic_term_lin_diff_shift 𝕂 x V W y +")
    out.p("        bch_sextic_term_taylor2_remainder 𝕂 (x + V) W y‖ +")
    out.p("      ‖bch_sextic_term_taylor2_remainder 𝕂 x W y‖ := norm_sub_le _ _")
    out.p("    _ ≤ _ := by")
    out.p("      linarith [norm_add_le (bch_sextic_term_lin_diff_shift 𝕂 x V W y)")
    out.p("        (bch_sextic_term_taylor2_remainder 𝕂 (x + V) W y)]")
    out.p()
    out.p("end BCH")
    return out.text(), [len(chunk) for chunk in chunks], total


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    bch6 = extract_degree(bch_series(ncpoly_a(), ncpoly_b(), 6), 6)
    poly = lin_diff_shift_poly(bch6)
    malformed = [
        word for word in poly
        if word.count(1) < 1 or word.count(2) != 1 or len(word) != 6
    ]
    assert not malformed, f"malformed mixed derivative words: {malformed[:3]}"
    assert lcm_of(poly) == LCM, f"LCM mismatch: {lcm_of(poly)}"
    text, chunks, total = generate(poly)
    print(
        f"# lin_diff_shift: {len(poly)} terms, LCM {LCM}, "
        f"chunks {chunks}, K={total}/{LCM}",
    )
    if args.check:
        return
    if args.output is None:
        print(text, end="")
    else:
        args.output.write_text(text)


if __name__ == "__main__":
    main()
