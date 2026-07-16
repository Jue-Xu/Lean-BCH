#!/usr/bin/env python3
"""
Generate Lean for the norm bound on bch_quintic_term_mixed2_remainder
(Phase 2 of the bilinear Cross V2.V3 framework):

    ‖bch_quintic_term_mixed2_remainder(x, V, W, y)‖
        ≤ (K/720) · Vn · Wn · (Vn + Wn) · M²

where Vn = ‖V‖, Wn = ‖W‖, M = ‖x‖ + ‖V‖ + ‖W‖ + ‖y‖.

Uniform per-term bound: every mixed2_remainder monomial (length 5) has ≥1 V,
≥1 W and ≥3 substituted letters, so we can bound
  * one V-position by Vn,
  * one W-position by Wn,
  * one further V/W-position by (Vn + Wn),
  * the remaining two positions by M,
giving Vn·Wn·(Vn+Wn)·M² for EVERY term — the bilinear analog of the single-V
Vn²·M³. At the Cross specialization (V=V2 deg2, W=V3 deg3, M=O(s)) this is
s²·s³·s²·s² = O(s⁹), the honest order of the residual.

The 250-term remainder is split into 3 chunks (each < the ~124-term simp
recursion limit); each chunk gets a Fin-indexed Term family + per-i uniform
bound + per-chunk sum bound; a final triangle inequality combines them.

Emits Phase 2 only (chunk defs + split identity + families + bounds); prepend
the Phase-1 defs (gen_bch_quintic_term_bilin.py) for a self-contained module.
"""

import sys
from collections import defaultdict
import sympy as sp

from gen_bch_quintic_term_taylor2 import (
    ncpoly_a, ncpoly_b, extract_degree, bch_series,
)
from gen_bch_quintic_term_bilin import mixed2_remainder_poly, word_lean, lcm_of

LCM = 720
NCHUNKS = 3


def word_letter_at(w, i):
    return ['x', 'V', 'W', 'y'][w[i]]


def choose_bounds(w):
    """Return, per word position (0..4), the bound token in {'Vn','Wn','Vn + Wn','M'}
    and the hypothesis-letter for gcongr: exactly 1 V→Vn, 1 W→Wn, 1 further
    special→(Vn+Wn), the rest→M."""
    Vpos = [i for i, a in enumerate(w) if a == 1]
    Wpos = [i for i, a in enumerate(w) if a == 2]
    p1 = Vpos[0]                       # -> Vn
    p2 = Wpos[0]                       # -> Wn
    rest_special = sorted(Vpos[1:] + Wpos[1:])
    p3 = rest_special[0]               # -> Vn + Wn  (exists: a+b>=3)
    bounds = []
    for pos in range(5):
        if pos == p1:
            bounds.append('Vn')
        elif pos == p2:
            bounds.append('Wn')
        elif pos == p3:
            bounds.append('Vn + Wn')
        else:
            bounds.append('M')        # extra special (bound by M) or x/y
    return bounds


def emit_chunk_def(name, items):
    print(f"/-- Chunk of `bch_quintic_term_mixed2_remainder` ({len(items)} terms). -/")
    print(f"noncomputable def {name} (𝕂 : Type*) [RCLike 𝕂]")
    print(f"    {{𝔸 : Type*}} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V W y : 𝔸) : 𝔸 :=")
    first = True
    for w, c in items:
        n = int(sp.nsimplify(c * LCM))
        prefix = "    " if first else "  + "
        print(f"{prefix}({n} / {LCM} : 𝕂) • ({word_lean(w)})")
        first = False
    print()


def emit_split_identity(chunk_names):
    print("set_option maxHeartbeats 64000000 in")
    print("set_option maxRecDepth 4000 in")
    print("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print("/-- **Chunk split identity** for the mixed-second-difference remainder. -/")
    print("theorem bch_quintic_term_mixed2_remainder_split (x V W y : 𝔸) :")
    print("    bch_quintic_term_mixed2_remainder 𝕂 x V W y =")
    for i, nm in enumerate(chunk_names):
        tail = " +" if i < len(chunk_names) - 1 else " := by"
        print(f"      {nm} 𝕂 x V W y{tail}")
    print("  unfold bch_quintic_term_mixed2_remainder " + " ".join(chunk_names))
    print("  match_scalars <;> ring")
    print()


def emit_chunk_family_and_bound(name, items):
    N = len(items)
    cap = ''.join(p[:1].upper() + p[1:] for p in name.split("_"))
    max_abs = max(abs(int(sp.nsimplify(c * LCM))) for _, c in items)
    coef_num = N * max_abs

    # Nat-indexed family
    print(f"-- Per-Nat-index family for `{name}`.")
    print(f"set_option maxHeartbeats 1600000 in")
    print(f"private noncomputable def {cap}TermN (x V W y : 𝔸) : Nat → 𝔸")
    for idx, (w, c) in enumerate(items):
        n = int(sp.nsimplify(c * LCM))
        print(f"  | {idx} => ({n} / {LCM} : 𝕂) • ({word_lean(w)})")
    print(f"  | _ => 0")
    print()
    print(f"/-- `Fin {N}`-indexed wrapper for `{cap}TermN`. -/")
    print(f"private noncomputable def {cap}Term (x V W y : 𝔸) (i : Fin {N}) : 𝔸 :=")
    print(f"  {cap}TermN (𝕂 := 𝕂) x V W y i.val")
    print()

    # _eq_sum
    print(f"set_option maxHeartbeats 16000000 in")
    print(f"set_option maxRecDepth 2000 in")
    print(f"omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"private theorem {name}_eq_sum (x V W y : 𝔸) :")
    print(f"    {name} 𝕂 x V W y = ∑ i : Fin {N}, {cap}Term (𝕂 := 𝕂) x V W y i := by")
    print(f"  unfold {name} {cap}Term")
    print(f"  rw [Fin.sum_univ_eq_sum_range (fun k => {cap}TermN (𝕂 := 𝕂) x V W y k)]")
    print(f"  simp only [Finset.sum_range_succ, Finset.sum_range_zero,")
    print(f"    {cap}TermN, zero_add]")
    print()

    # Per-index uniform bound
    print(f"-- Per-index bound: ‖{cap}Term x V W y i‖ ≤ ({max_abs}/{LCM}) · Vn·Wn·(Vn+Wn)·M².")
    print(f"set_option maxHeartbeats 64000000 in")
    print(f"omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"private lemma {cap}Term_norm_le (x V W y : 𝔸) (M Vn Wn : ℝ)")
    print(f"    (hx_M : ‖x‖ ≤ M) (hy_M : ‖y‖ ≤ M) (hV_M : ‖V‖ ≤ M) (hW_M : ‖W‖ ≤ M)")
    print(f"    (hV_Vn : ‖V‖ ≤ Vn) (hW_Wn : ‖W‖ ≤ Wn)")
    print(f"    (hV_S : ‖V‖ ≤ Vn + Wn) (hW_S : ‖W‖ ≤ Vn + Wn)")
    print(f"    (hM_nn : 0 ≤ M) (hVn_nn : 0 ≤ Vn) (hWn_nn : 0 ≤ Wn) :")
    print(f"    ∀ i : Fin {N}, ‖{cap}Term (𝕂 := 𝕂) x V W y i‖ "
          f"≤ ({max_abs} / {LCM} : ℝ) * (Vn * Wn * (Vn + Wn) * M^2) := fun i =>")
    print(f"  match i with")
    for idx, (w, c) in enumerate(items):
        n = int(sp.nsimplify(c * LCM))
        bounds = choose_bounds(w)
        word_str = word_lean(w)
        word_args = ['x', 'V', 'W', 'y'][0:0]  # placeholder
        letters = [['x', 'V', 'W', 'y'][a] for a in w]
        bounds_str = ' * '.join(f"({b})" if b == 'Vn + Wn' else b for b in bounds)
        norms_str = ' * '.join('‖' + l + '‖' for l in letters)
        print(f"  | ⟨{idx}, _⟩ =>")
        print(f"    show ‖({n} / {LCM} : 𝕂) • ({word_str})‖ ≤ "
              f"({max_abs} / {LCM} : ℝ) * (Vn * Wn * (Vn + Wn) * M^2) from by")
        print(f"      calc ‖({n} / {LCM} : 𝕂) • ({word_str})‖")
        print(f"          ≤ ‖({n} / {LCM} : 𝕂)‖ * ‖{word_str}‖ := norm_smul_le _ _")
        print(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ‖{word_str}‖ := by")
        print(f"            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)")
        print(f"            rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num")
        print(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ({norms_str}) := by")
        print(f"            apply mul_le_mul_of_nonneg_left (norm_5prod_le _ _ _ _ _) (by positivity)")
        print(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ({bounds_str}) := by gcongr")
        print(f"        _ = ({max_abs} / {LCM} : ℝ) * (Vn * Wn * (Vn + Wn) * M^2) := by ring")
    print(f"  | ⟨_ + {N}, h⟩ => absurd h (by omega)")
    print()

    # Per-chunk sum bound
    print(f"set_option maxHeartbeats 1600000 in")
    print(f"omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"/-- **Per-chunk norm bound** for `{name}`. -/")
    print(f"theorem norm_{name}_le (x V W y : 𝔸) (M Vn Wn : ℝ)")
    print(f"    (hx_M : ‖x‖ ≤ M) (hy_M : ‖y‖ ≤ M) (hV_M : ‖V‖ ≤ M) (hW_M : ‖W‖ ≤ M)")
    print(f"    (hV_Vn : ‖V‖ ≤ Vn) (hW_Wn : ‖W‖ ≤ Wn)")
    print(f"    (hV_S : ‖V‖ ≤ Vn + Wn) (hW_S : ‖W‖ ≤ Vn + Wn)")
    print(f"    (hM_nn : 0 ≤ M) (hVn_nn : 0 ≤ Vn) (hWn_nn : 0 ≤ Wn) :")
    print(f"    ‖{name} 𝕂 x V W y‖ ≤ "
          f"({coef_num} / {LCM} : ℝ) * (Vn * Wn * (Vn + Wn) * M^2) := by")
    print(f"  rw [{name}_eq_sum]")
    print(f"  calc ‖∑ i : Fin {N}, {cap}Term (𝕂 := 𝕂) x V W y i‖")
    print(f"      ≤ ∑ i : Fin {N}, ‖{cap}Term (𝕂 := 𝕂) x V W y i‖ := norm_sum_le _ _")
    print(f"    _ ≤ ∑ _i : Fin {N}, ({max_abs} / {LCM} : ℝ) * (Vn * Wn * (Vn + Wn) * M^2) :=")
    print(f"        Finset.sum_le_sum (fun i _ => {cap}Term_norm_le (𝕂 := 𝕂) x V W y M Vn Wn "
          f"hx_M hy_M hV_M hW_M hV_Vn hW_Wn hV_S hW_S hM_nn hVn_nn hWn_nn i)")
    print(f"    _ = {N} * (({max_abs} / {LCM} : ℝ) * (Vn * Wn * (Vn + Wn) * M^2)) := by")
    print(f"        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring")
    print(f"    _ = ({coef_num} / {LCM} : ℝ) * (Vn * Wn * (Vn + Wn) * M^2) := by ring")
    print()
    return coef_num


def emit_combined(chunk_names, chunk_items):
    Ks = []
    for items in chunk_items:
        N = len(items)
        max_abs = max(abs(int(sp.nsimplify(c * LCM))) for _, c in items)
        Ks.append(N * max_abs)
    K = sum(Ks)
    print(f"set_option maxHeartbeats 8000000 in")
    print(f"omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"/-- **Phase-2 norm bound on `bch_quintic_term_mixed2_remainder`**:")
    print(f"`‖mixed2_remainder(x, V, W, y)‖ ≤ ({K}/{LCM}) · ‖V‖·‖W‖·(‖V‖+‖W‖)·M²`")
    print(f"where `M = ‖x‖ + ‖V‖ + ‖W‖ + ‖y‖`. The bilinear analog of the single-V")
    print(f"`‖taylor2_remainder‖ ≤ K·M³·‖V‖²`; every mixed2 term has ≥3 substituted")
    print(f"letters so bounds 1 V + 1 W + 1 further special explicitly. -/")
    print(f"theorem norm_bch_quintic_term_mixed2_remainder_le (x V W y : 𝔸) :")
    print(f"    ‖bch_quintic_term_mixed2_remainder 𝕂 x V W y‖ ≤")
    print(f"      ({K} / {LCM} : ℝ) * (‖V‖ * ‖W‖ * (‖V‖ + ‖W‖) * (‖x‖ + ‖V‖ + ‖W‖ + ‖y‖)^2) := by")
    print(f"  set M := ‖x‖ + ‖V‖ + ‖W‖ + ‖y‖ with hM_def")
    print(f"  set Vn := ‖V‖ with hVn_def")
    print(f"  set Wn := ‖W‖ with hWn_def")
    print(f"  have hM_nn : 0 ≤ M := by positivity")
    print(f"  have hVn_nn : 0 ≤ Vn := norm_nonneg _")
    print(f"  have hWn_nn : 0 ≤ Wn := norm_nonneg _")
    print(f"  have hx_M : ‖x‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg V, norm_nonneg W, norm_nonneg y]")
    print(f"  have hy_M : ‖y‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg x, norm_nonneg V, norm_nonneg W]")
    print(f"  have hV_M : ‖V‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg x, norm_nonneg W, norm_nonneg y]")
    print(f"  have hW_M : ‖W‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg x, norm_nonneg V, norm_nonneg y]")
    print(f"  have hV_Vn : ‖V‖ ≤ Vn := le_refl _")
    print(f"  have hW_Wn : ‖W‖ ≤ Wn := le_refl _")
    print(f"  have hV_S : ‖V‖ ≤ Vn + Wn := by rw [hVn_def, hWn_def]; linarith [norm_nonneg W]")
    print(f"  have hW_S : ‖W‖ ≤ Vn + Wn := by rw [hVn_def, hWn_def]; linarith [norm_nonneg V]")
    print(f"  rw [bch_quintic_term_mixed2_remainder_split]")
    for i, nm in enumerate(chunk_names):
        print(f"  have h{i} := norm_{nm}_le (𝕂 := 𝕂) x V W y M Vn Wn "
              f"hx_M hy_M hV_M hW_M hV_Vn hW_Wn hV_S hW_S hM_nn hVn_nn hWn_nn")
    # triangle inequality over 3 chunks
    c = chunk_names
    print(f"  calc ‖{c[0]} 𝕂 x V W y + {c[1]} 𝕂 x V W y + {c[2]} 𝕂 x V W y‖")
    print(f"      ≤ ‖{c[0]} 𝕂 x V W y + {c[1]} 𝕂 x V W y‖ + ‖{c[2]} 𝕂 x V W y‖ := norm_add_le _ _")
    print(f"    _ ≤ ‖{c[0]} 𝕂 x V W y‖ + ‖{c[1]} 𝕂 x V W y‖ + ‖{c[2]} 𝕂 x V W y‖ := by")
    print(f"        linarith [norm_add_le ({c[0]} 𝕂 x V W y) ({c[1]} 𝕂 x V W y)]")
    print(f"    _ ≤ _ := by linarith [h0, h1, h2]")
    print()
    return K


def main():
    a, b = ncpoly_a(), ncpoly_b()
    bch5 = extract_degree(bch_series(a, b, 5), 5)
    mixed2 = mixed2_remainder_poly(bch5)
    items = sorted(((w, c) for w, c in mixed2.items() if c != 0), key=lambda kv: kv[0])
    N = len(items)
    # split into NCHUNKS contiguous chunks
    sz = (N + NCHUNKS - 1) // NCHUNKS
    chunks = [items[i*sz:(i+1)*sz] for i in range(NCHUNKS)]
    chunks = [c for c in chunks if c]
    names = [f"bch_quintic_term_mixed2_remainder_c{i+1}" for i in range(len(chunks))]

    sys.stderr.write(f"# mixed2_remainder: {N} terms, LCM {lcm_of(mixed2)} "
                     f"(expected {LCM}); chunks {[len(c) for c in chunks]}\n")
    assert lcm_of(mixed2) == LCM, f"LCM mismatch {lcm_of(mixed2)}"

    for nm, it in zip(names, chunks):
        emit_chunk_def(nm, it)
    emit_split_identity(names)
    for nm, it in zip(names, chunks):
        emit_chunk_family_and_bound(nm, it)
    K = emit_combined(names, chunks)
    sys.stderr.write(f"# combined K = {K}/{LCM} ≈ {K/LCM:.4f}\n")


if __name__ == "__main__":
    main()
