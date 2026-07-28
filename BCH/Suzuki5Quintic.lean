/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# BCH/Suzuki5Quintic — Explicit 5-factor palindromic quintic remainder

Provides the Childs-basis expansion of `R₅(A,B,p)`, the τ⁵ coefficient
of `log(suzuki5Product A B p τ) − τ•(A+B)` under `IsSuzukiCubic p`.

## Background

Under `IsSuzukiCubic p`, the degree-2, 3, 4, and 6 (by palindromic
symmetry) coefficients of `log(suzuki5Product A B p τ) − τ•(A+B)`
vanish identically, leaving a leading τ⁵ term. The symbolic non-
commutative BCH computation (CAS pipeline
`Lean-Trotter/scripts/compute_bch_prefactors.py`) projects this τ⁵
element onto the 8 Childs commutators with polynomial coefficients
`βᵢ(p) ∈ ℚ[p]`:

    β₁(p) =  127·p²/144000  + 13·p/36000  −  1/24000
    β₂(p) =       p²/12000  + 13·p/6000   −  1/4000
    β₃(p) =  0
    β₄(p) =  −61·p²/9000    + 13·p/3000   −  1/2000
    β₅(p) =   31·p²/9000    − 13·p/18000  +  1/12000
    β₆(p) =   31·p²/3000    − 13·p/6000   +  1/4000
    β₇(p) =  0
    β₈(p) =       p²/18000  + 13·p/9000   −  1/6000

(These match the symbolic output at lines 567–581 of
`LieTrotter/Suzuki4ViaBCH.lean` in the Lean-Trotter project.)

For `p` the unique real root of `IsSuzukiCubic p` (i.e.
`p = 1/(4−4^(1/3)) ≈ 0.4145`), numerically `|βᵢ(p)| ≤ 0.002 ≪ 1`.

## Main results (this file)

* `IsSuzukiCubic_real_strict_bound`: under `IsSuzukiCubic p` for `p : ℝ`,
  `0 < p ∧ p < 1`.
* `suzuki5_β₁ … suzuki5_β₈`: the eight signed polynomials in ℝ[p].
* `abs_suzuki5_βᵢ_le_one`: under `IsSuzukiCubic p` for `p : ℝ`,
  each `|suzuki5_βᵢ p| ≤ 1`.
* `suzuki5_R5 A B p`: the explicit τ⁵ element in the Childs basis,
  wrapped as an opaque `noncomputable def` to avoid downstream kernel
  whnf blow-up.
* `norm_suzuki5_R5_le_bchFourFoldSum`: `‖suzuki5_R5 A B p‖ ≤
  bchFourFoldSum A B` under `IsSuzukiCubic p` (for `p : ℝ`).

## Headline results

The quintic theorem

    ‖suzuki5_bch ℝ A B p τ − τ•(A+B) − τ⁵ • suzuki5_R5 A B p‖ ≤ K·‖τ‖⁶

is proved below by extracting the τ⁵ leading coefficient in the eight-element
Childs basis. The corresponding τ⁷ theorem and uniform septic bridge are
also proved below using the symmetric-septic expansion and exact 126-word
matching certificate.
-/

import BCH.Palindromic
import BCH.ChildsBasis
import BCH.SuzukiSepticMatchWords
import Mathlib.Analysis.Complex.ExponentialBounds

namespace BCH

/-!
## IsSuzukiCubic real-root bound

The unique real root of `4p³ + (1−4p)³ = 0` lies in `(0, 1)`.
-/

/-- For `p : ℝ` satisfying `IsSuzukiCubic p`, we have `0 < p ∧ p < 1`. -/
lemma IsSuzukiCubic_real_strict_bound (p : ℝ) (hcubic : IsSuzukiCubic p) :
    0 < p ∧ p < 1 := by
  rw [IsSuzukiCubic_iff] at hcubic
  -- Convert to expanded cubic form.
  have h_exp : 4 * p ^ 3 + (1 - 4 * p) ^ 3 = -60 * p ^ 3 + 48 * p ^ 2 - 12 * p + 1 := by
    ring
  rw [h_exp] at hcubic
  -- hcubic: -60 * p^3 + 48 * p^2 - 12 * p + 1 = 0
  refine ⟨?_, ?_⟩
  · by_contra h
    push_neg at h
    -- p ≤ 0: -60·p³ ≥ 0, 48·p² ≥ 0, -12·p ≥ 0, +1 ⟹ LHS ≥ 1 ≠ 0.
    have hp3 : p ^ 3 ≤ 0 := by
      have heq : p ^ 3 = p * p ^ 2 := by ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p)
    have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
    linarith
  · by_contra h
    push_neg at h  -- h : 1 ≤ p
    -- For p ≥ 1: -60·p³ + 48·p² ≤ -12·p² ≤ -12,  -12·p ≤ -12, so LHS ≤ -23 ≠ 0.
    have hp2_ge : 1 ≤ p ^ 2 := by nlinarith [h]
    -- p^2 ≤ p^3 when p ≥ 1
    have hp23 : p ^ 2 ≤ p ^ 3 := by
      have heq : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by ring
      nlinarith [sq_nonneg p, h]
    -- Combine: -60p³ + 48p² ≤ -12p² (since 60p³ ≥ 60p² + 12p², i.e., 60p³ - 60p² ≥ 12p² from p²(p-1) ≥ p²·(p-1)/5 or just p^2*(p-1) ≥ 0 times 60)
    -- Simpler: 60p³ - 48p² = 60p² · (p - 48/60) = 60p² · (p - 0.8) ≥ 60p² · 0.2 = 12p² ≥ 12
    have h_step1 : 60 * p ^ 3 - 48 * p ^ 2 ≥ 12 * p ^ 2 := by
      have heq : 60 * p ^ 3 - 48 * p ^ 2 - 12 * p ^ 2 = 60 * p ^ 2 * (p - 1) := by
        ring
      nlinarith [sq_nonneg p, h, heq]
    linarith

/-!
## The 8 signed prefactor polynomials

Source: `compute_bch_prefactors.py` (Lean-Trotter repo), symbolic CAS
output for the τ⁵ coefficient of `log(suzuki5Product)` projected onto
the Childs 8-commutator basis.
-/

/-- `β₁(p) = 127p²/144000 + 13p/36000 − 1/24000`. -/
noncomputable def suzuki5_β₁ (p : ℝ) : ℝ := 127 * p ^ 2 / 144000 + 13 * p / 36000 - 1 / 24000

/-- `β₂(p) = p²/12000 + 13p/6000 − 1/4000`. -/
noncomputable def suzuki5_β₂ (p : ℝ) : ℝ := p ^ 2 / 12000 + 13 * p / 6000 - 1 / 4000

/-- `β₃(p) = 0` (free-parameter projection choice). -/
noncomputable def suzuki5_β₃ (_p : ℝ) : ℝ := 0

/-- `β₄(p) = −61p²/9000 + 13p/3000 − 1/2000`. -/
noncomputable def suzuki5_β₄ (p : ℝ) : ℝ := -61 * p ^ 2 / 9000 + 13 * p / 3000 - 1 / 2000

/-- `β₅(p) = 31p²/9000 − 13p/18000 + 1/12000`. -/
noncomputable def suzuki5_β₅ (p : ℝ) : ℝ := 31 * p ^ 2 / 9000 - 13 * p / 18000 + 1 / 12000

/-- `β₆(p) = 31p²/3000 − 13p/6000 + 1/4000`. -/
noncomputable def suzuki5_β₆ (p : ℝ) : ℝ := 31 * p ^ 2 / 3000 - 13 * p / 6000 + 1 / 4000

/-- `β₇(p) = 0` (free-parameter projection choice). -/
noncomputable def suzuki5_β₇ (_p : ℝ) : ℝ := 0

/-- `β₈(p) = p²/18000 + 13p/9000 − 1/6000`. -/
noncomputable def suzuki5_β₈ (p : ℝ) : ℝ := p ^ 2 / 18000 + 13 * p / 9000 - 1 / 6000

/-!
## Absolute-value bounds: `|βᵢ(p)| ≤ 1` under IsSuzukiCubic

For `p : ℝ` with `IsSuzukiCubic p`, we have `0 < p < 1`. Each βᵢ is a
quadratic; on `(0, 1)` the absolute value is bounded by a small constant
(≤ 0.003) and in particular ≤ 1.
-/

lemma abs_suzuki5_β₁_le_one (p : ℝ) (hcubic : IsSuzukiCubic p) :
    |suzuki5_β₁ p| ≤ 1 := by
  obtain ⟨hp_pos, hp_lt⟩ := IsSuzukiCubic_real_strict_bound p hcubic
  unfold suzuki5_β₁
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith [hp_pos.le, hp_lt]
  have hp_sq_nn : 0 ≤ p ^ 2 := sq_nonneg p
  rw [abs_le]
  constructor <;> nlinarith [hp_sq, hp_sq_nn, hp_pos.le, hp_lt]

lemma abs_suzuki5_β₂_le_one (p : ℝ) (hcubic : IsSuzukiCubic p) :
    |suzuki5_β₂ p| ≤ 1 := by
  obtain ⟨hp_pos, hp_lt⟩ := IsSuzukiCubic_real_strict_bound p hcubic
  unfold suzuki5_β₂
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith [hp_pos.le, hp_lt]
  have hp_sq_nn : 0 ≤ p ^ 2 := sq_nonneg p
  rw [abs_le]
  constructor <;> nlinarith [hp_sq, hp_sq_nn, hp_pos.le, hp_lt]

lemma abs_suzuki5_β₃_le_one (p : ℝ) (_hcubic : IsSuzukiCubic p) :
    |suzuki5_β₃ p| ≤ 1 := by
  unfold suzuki5_β₃; simp

lemma abs_suzuki5_β₄_le_one (p : ℝ) (hcubic : IsSuzukiCubic p) :
    |suzuki5_β₄ p| ≤ 1 := by
  obtain ⟨hp_pos, hp_lt⟩ := IsSuzukiCubic_real_strict_bound p hcubic
  unfold suzuki5_β₄
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith [hp_pos.le, hp_lt]
  have hp_sq_nn : 0 ≤ p ^ 2 := sq_nonneg p
  rw [abs_le]
  constructor <;> nlinarith [hp_sq, hp_sq_nn, hp_pos.le, hp_lt]

lemma abs_suzuki5_β₅_le_one (p : ℝ) (hcubic : IsSuzukiCubic p) :
    |suzuki5_β₅ p| ≤ 1 := by
  obtain ⟨hp_pos, hp_lt⟩ := IsSuzukiCubic_real_strict_bound p hcubic
  unfold suzuki5_β₅
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith [hp_pos.le, hp_lt]
  have hp_sq_nn : 0 ≤ p ^ 2 := sq_nonneg p
  rw [abs_le]
  constructor <;> nlinarith [hp_sq, hp_sq_nn, hp_pos.le, hp_lt]

lemma abs_suzuki5_β₆_le_one (p : ℝ) (hcubic : IsSuzukiCubic p) :
    |suzuki5_β₆ p| ≤ 1 := by
  obtain ⟨hp_pos, hp_lt⟩ := IsSuzukiCubic_real_strict_bound p hcubic
  unfold suzuki5_β₆
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith [hp_pos.le, hp_lt]
  have hp_sq_nn : 0 ≤ p ^ 2 := sq_nonneg p
  rw [abs_le]
  constructor <;> nlinarith [hp_sq, hp_sq_nn, hp_pos.le, hp_lt]

lemma abs_suzuki5_β₇_le_one (p : ℝ) (_hcubic : IsSuzukiCubic p) :
    |suzuki5_β₇ p| ≤ 1 := by
  unfold suzuki5_β₇; simp

lemma abs_suzuki5_β₈_le_one (p : ℝ) (hcubic : IsSuzukiCubic p) :
    |suzuki5_β₈ p| ≤ 1 := by
  obtain ⟨hp_pos, hp_lt⟩ := IsSuzukiCubic_real_strict_bound p hcubic
  unfold suzuki5_β₈
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith [hp_pos.le, hp_lt]
  have hp_sq_nn : 0 ≤ p ^ 2 := sq_nonneg p
  rw [abs_le]
  constructor <;> nlinarith [hp_sq, hp_sq_nn, hp_pos.le, hp_lt]

/-!
## The τ⁵ element R₅ in the Childs basis

`suzuki5_R5 A B p` is the explicit τ⁵ coefficient of
`log(suzuki5Product A B p τ) − τ•(A+B)` under `IsSuzukiCubic p`,
as produced by the CAS projection onto the 8 Childs commutators.

Wrapped `noncomputable def` to avoid kernel whnf blow-up when
downstream proofs unfold it in a triangle inequality.
-/

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The τ⁵ Childs-basis combination for the 5-factor palindromic
quintic remainder under IsSuzukiCubic. -/
noncomputable def suzuki5_R5 (A B : 𝔸) (p : ℝ) : 𝔸 :=
  suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B +
  suzuki5_β₃ p • childsComm₃ A B + suzuki5_β₄ p • childsComm₄ A B +
  suzuki5_β₅ p • childsComm₅ A B + suzuki5_β₆ p • childsComm₆ A B +
  suzuki5_β₇ p • childsComm₇ A B + suzuki5_β₈ p • childsComm₈ A B

/-- Under `IsSuzukiCubic p`, the τ⁵ Childs-basis element has norm
bounded by `bchFourFoldSum A B` (unit-coefficient Level-2 bound). -/
theorem norm_suzuki5_R5_le_bchFourFoldSum
    (A B : 𝔸) (p : ℝ) (hcubic : IsSuzukiCubic p) :
    ‖suzuki5_R5 A B p‖ ≤ bchFourFoldSum A B := by
  unfold suzuki5_R5 bchFourFoldSum
  have h₁ := abs_suzuki5_β₁_le_one p hcubic
  have h₂ := abs_suzuki5_β₂_le_one p hcubic
  have h₃ := abs_suzuki5_β₃_le_one p hcubic
  have h₄ := abs_suzuki5_β₄_le_one p hcubic
  have h₅ := abs_suzuki5_β₅_le_one p hcubic
  have h₆ := abs_suzuki5_β₆_le_one p hcubic
  have h₇ := abs_suzuki5_β₇_le_one p hcubic
  have h₈ := abs_suzuki5_β₈_le_one p hcubic
  have hC₁ : ‖suzuki5_β₁ p • childsComm₁ A B‖ ≤ ‖childsComm₁ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₁ p| * ‖childsComm₁ A B‖
        ≤ 1 * ‖childsComm₁ A B‖ :=
          mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
      _ = ‖childsComm₁ A B‖ := one_mul _
  have hC₂ : ‖suzuki5_β₂ p • childsComm₂ A B‖ ≤ ‖childsComm₂ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₂ p| * ‖childsComm₂ A B‖
        ≤ 1 * ‖childsComm₂ A B‖ :=
          mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
      _ = ‖childsComm₂ A B‖ := one_mul _
  have hC₃ : ‖suzuki5_β₃ p • childsComm₃ A B‖ ≤ ‖childsComm₃ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₃ p| * ‖childsComm₃ A B‖
        ≤ 1 * ‖childsComm₃ A B‖ :=
          mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)
      _ = ‖childsComm₃ A B‖ := one_mul _
  have hC₄ : ‖suzuki5_β₄ p • childsComm₄ A B‖ ≤ ‖childsComm₄ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₄ p| * ‖childsComm₄ A B‖
        ≤ 1 * ‖childsComm₄ A B‖ :=
          mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)
      _ = ‖childsComm₄ A B‖ := one_mul _
  have hC₅ : ‖suzuki5_β₅ p • childsComm₅ A B‖ ≤ ‖childsComm₅ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₅ p| * ‖childsComm₅ A B‖
        ≤ 1 * ‖childsComm₅ A B‖ :=
          mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)
      _ = ‖childsComm₅ A B‖ := one_mul _
  have hC₆ : ‖suzuki5_β₆ p • childsComm₆ A B‖ ≤ ‖childsComm₆ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₆ p| * ‖childsComm₆ A B‖
        ≤ 1 * ‖childsComm₆ A B‖ :=
          mul_le_mul_of_nonneg_right h₆ (norm_nonneg _)
      _ = ‖childsComm₆ A B‖ := one_mul _
  have hC₇ : ‖suzuki5_β₇ p • childsComm₇ A B‖ ≤ ‖childsComm₇ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₇ p| * ‖childsComm₇ A B‖
        ≤ 1 * ‖childsComm₇ A B‖ :=
          mul_le_mul_of_nonneg_right h₇ (norm_nonneg _)
      _ = ‖childsComm₇ A B‖ := one_mul _
  have hC₈ : ‖suzuki5_β₈ p • childsComm₈ A B‖ ≤ ‖childsComm₈ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |suzuki5_β₈ p| * ‖childsComm₈ A B‖
        ≤ 1 * ‖childsComm₈ A B‖ :=
          mul_le_mul_of_nonneg_right h₈ (norm_nonneg _)
      _ = ‖childsComm₈ A B‖ := one_mul _
  calc ‖suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B +
        suzuki5_β₃ p • childsComm₃ A B + suzuki5_β₄ p • childsComm₄ A B +
        suzuki5_β₅ p • childsComm₅ A B + suzuki5_β₆ p • childsComm₆ A B +
        suzuki5_β₇ p • childsComm₇ A B + suzuki5_β₈ p • childsComm₈ A B‖
      ≤ ‖suzuki5_β₁ p • childsComm₁ A B‖ + ‖suzuki5_β₂ p • childsComm₂ A B‖ +
        ‖suzuki5_β₃ p • childsComm₃ A B‖ + ‖suzuki5_β₄ p • childsComm₄ A B‖ +
        ‖suzuki5_β₅ p • childsComm₅ A B‖ + ‖suzuki5_β₆ p • childsComm₆ A B‖ +
        ‖suzuki5_β₇ p • childsComm₇ A B‖ + ‖suzuki5_β₈ p • childsComm₈ A B‖ := by
        -- Chain of seven norm_add_le applications.
        have h_s1 : ‖suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B‖ ≤
                    ‖suzuki5_β₁ p • childsComm₁ A B‖ + ‖suzuki5_β₂ p • childsComm₂ A B‖ :=
                    norm_add_le _ _
        -- instead of chaining manually, use Finset-style or direct norm_add_le iterated.
        -- Simpler: apply norm_add_le repeatedly via linarith+norm_add_le.
        have := norm_add_le
              (suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B +
               suzuki5_β₃ p • childsComm₃ A B + suzuki5_β₄ p • childsComm₄ A B +
               suzuki5_β₅ p • childsComm₅ A B + suzuki5_β₆ p • childsComm₆ A B +
               suzuki5_β₇ p • childsComm₇ A B)
              (suzuki5_β₈ p • childsComm₈ A B)
        have := norm_add_le
              (suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B +
               suzuki5_β₃ p • childsComm₃ A B + suzuki5_β₄ p • childsComm₄ A B +
               suzuki5_β₅ p • childsComm₅ A B + suzuki5_β₆ p • childsComm₆ A B)
              (suzuki5_β₇ p • childsComm₇ A B)
        have := norm_add_le
              (suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B +
               suzuki5_β₃ p • childsComm₃ A B + suzuki5_β₄ p • childsComm₄ A B +
               suzuki5_β₅ p • childsComm₅ A B)
              (suzuki5_β₆ p • childsComm₆ A B)
        have := norm_add_le
              (suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B +
               suzuki5_β₃ p • childsComm₃ A B + suzuki5_β₄ p • childsComm₄ A B)
              (suzuki5_β₅ p • childsComm₅ A B)
        have := norm_add_le
              (suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B +
               suzuki5_β₃ p • childsComm₃ A B)
              (suzuki5_β₄ p • childsComm₄ A B)
        have := norm_add_le
              (suzuki5_β₁ p • childsComm₁ A B + suzuki5_β₂ p • childsComm₂ A B)
              (suzuki5_β₃ p • childsComm₃ A B)
        have := norm_add_le
              (suzuki5_β₁ p • childsComm₁ A B) (suzuki5_β₂ p • childsComm₂ A B)
        linarith
    _ ≤ ‖childsComm₁ A B‖ + ‖childsComm₂ A B‖ + ‖childsComm₃ A B‖ + ‖childsComm₄ A B‖ +
        ‖childsComm₅ A B‖ + ‖childsComm₆ A B‖ + ‖childsComm₇ A B‖ + ‖childsComm₈ A B‖ := by
        linarith [hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hC₇, hC₈]

/-! ### B2.2.e τ⁵ matching identity: L_leading + γ5·E_5 = R₅(A,B,p)

The cornerstone polynomial-in-p identity that combines:
- the L_leading projection (`comm_V_V_symmetric_bch_cubic_poly_eq_childs_basis`),
- the E_5 projection (`smul_5760_symmetric_bch_quintic_poly_eq_childs_basis`),
- the Jacobi relations C₂=C₃, C₆=C₇,
to identify the τ⁵ content of `suzuki5_bch` as `R₅(A, B, p)` modulo IsSuzukiCubic.

Proof structure:
1. Apply Childs projections to rewrite `[V,[V,E_3]]` and `E_5` on the basis.
2. Apply Jacobi to swap C₃↔C₂ and C₇↔C₆.
3. Unfold R₅(A,B,p) and βᵢ(p).
4. Express each βᵢ(p) as `(LHS polynomial in p) - 0` modulo `4p³+(1-4p)³`
   via 6 `linear_combination` calls (one per non-trivial Cᵢ).
5. Substitute and close via `module` (pure ring identity in p, no hcubic). -/

/-- **B2.2.e τ⁵ matching identity (sans τ⁵ scaling)**: under `IsSuzukiCubic p`,
the L_leading and γ5·E_5 contributions on the Childs basis sum to `R₅(A, B, p)`. -/
theorem L_leading_plus_E5_eq_R5 (A B : 𝔸) (p : ℝ) (hcubic : IsSuzukiCubic p) :
    ((1 / 3 : ℝ) * (p * (1 - 4 * p) * (1 - 2 * p) * (p ^ 2 - (1 - 4 * p) ^ 2))) •
        commBr (A + B) (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B)) +
      (4 * p ^ 5 + (1 - 4 * p) ^ 5) • symmetric_bch_quintic_poly ℝ A B =
    suzuki5_R5 A B p := by
  -- Unfold IsSuzukiCubic to get the cubic identity 4p³+(1-4p)³ = 0.
  have hcubic' : 4 * p ^ 3 + (1 - 4 * p) ^ 3 = 0 := hcubic
  -- Substitute Childs projections.
  have h24 := comm_V_V_symmetric_bch_cubic_poly_eq_childs_basis (𝕂 := ℝ) A B
  have h5760 := smul_5760_symmetric_bch_quintic_poly_eq_childs_basis (𝕂 := ℝ) A B
  have h24_inv : commBr (A + B) (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B)) =
      (1 / 24 : ℝ) • ((24 : ℝ) • commBr (A + B) (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B))) := by
    rw [smul_smul]; norm_num
  have h5760_inv : symmetric_bch_quintic_poly ℝ A B =
      (1 / 5760 : ℝ) • ((5760 : ℝ) • symmetric_bch_quintic_poly ℝ A B) := by
    rw [smul_smul]; norm_num
  rw [h24_inv, h5760_inv, h24, h5760]
  -- Apply Jacobi C₂ = C₃ and C₆ = C₇.
  rw [← childsComm₂_eq_childsComm₃ A B, ← childsComm₆_eq_childsComm₇ A B]
  unfold suzuki5_R5 suzuki5_β₁ suzuki5_β₂ suzuki5_β₃ suzuki5_β₄
    suzuki5_β₅ suzuki5_β₆ suzuki5_β₇ suzuki5_β₈
  -- Set up `p_p` and `g5` shorthands; prove the 6 βᵢ ↔ poly identities under hcubic.
  set p_p : ℝ := p * (1 - 4 * p) * (1 - 2 * p) * (p ^ 2 - (1 - 4 * p) ^ 2) with hp_p
  set g5 : ℝ := 4 * p ^ 5 + (1 - 4 * p) ^ 5 with hg5
  have eq1 : 127 * p ^ 2 / 144000 + 13 * p / 36000 - 1 / 24000 =
             p_p / 72 - 7 * g5 / 5760 := by
    rw [hp_p, hg5]
    linear_combination (-(41 * p ^ 2 / 5760 - 29 * p / 7200 - 169 / 144000)) * hcubic'
  have eq2 : p ^ 2 / 12000 + 13 * p / 6000 - 1 / 4000 =
             p_p / 24 - 12 * g5 / 5760 := by
    rw [hp_p, hg5]
    linear_combination (-(23 * p ^ 2 / 480 - 29 * p / 1200 - 11 / 6000)) * hcubic'
  have eq4 : -61 * p ^ 2 / 9000 + 13 * p / 3000 - 1 / 2000 =
             p_p / 36 + 16 * g5 / 5760 := by
    rw [hp_p, hg5]
    linear_combination (-(37 * p ^ 2 / 360 - 29 * p / 600 + 59 / 18000)) * hcubic'
  have eq5 : 31 * p ^ 2 / 9000 - 13 * p / 18000 + 1 / 12000 =
             p_p / 72 - 16 * g5 / 5760 := by
    rw [hp_p, hg5]
    linear_combination (-(-7 * p ^ 2 / 360 + 29 * p / 3600 - 103 / 36000)) * hcubic'
  have eq6 : 31 * p ^ 2 / 3000 - 13 * p / 6000 + 1 / 4000 =
             p_p / 24 - 48 * g5 / 5760 := by
    rw [hp_p, hg5]
    linear_combination (-(-7 * p ^ 2 / 120 + 29 * p / 1200 - 103 / 12000)) * hcubic'
  have eq8 : p ^ 2 / 18000 + 13 * p / 9000 - 1 / 6000 =
             p_p / 36 - 8 * g5 / 5760 := by
    rw [hp_p, hg5]
    linear_combination (-(23 * p ^ 2 / 720 - 29 * p / 1800 - 11 / 9000)) * hcubic'
  -- Substitute β_i with the L_leading + γ5·E_5 form.
  rw [eq1, eq2, eq4, eq5, eq6, eq8]
  module

/-- **B2.2.e τ⁵-scaled matching identity**: τ⁵·L_leading_coeff + τ⁵·γ5·E_5 = τ⁵·R₅,
applying the L_leading-on-Childs-basis closed form (post substitution of
δa = 4(pτ)³•E_3, δb = ((1-4p)τ)³•E_3 in `sym_cubic_poly_linear_part_smul_V`).

Direct corollary of `L_leading_plus_E5_eq_R5` by τ⁵ smul, plus the closed
form `sym_cubic_poly_linear_part_at_strangBlock_E3`. -/
theorem sym_cubic_linear_part_τ5_plus_E5_τ5_eq_R5_τ5
    (A B : 𝔸) (p τ : ℝ) (hcubic : IsSuzukiCubic p) :
    sym_cubic_poly_linear_part_smul_V (A + B) (4 * p * τ) ((1 - 4 * p) * τ)
        ((4 * (p * τ) ^ 3) • symmetric_bch_cubic_poly ℝ A B)
        (((1 - 4 * p) * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B) +
      (τ ^ 5 * (4 * p ^ 5 + (1 - 4 * p) ^ 5)) • symmetric_bch_quintic_poly ℝ A B =
    τ ^ 5 • suzuki5_R5 A B p := by
  -- Substitute the closed-form of the linear part.
  rw [sym_cubic_poly_linear_part_at_strangBlock_E3 (𝕂 := ℝ) A B p τ]
  -- The matching identity scaled by τ⁵.
  have h_match := L_leading_plus_E5_eq_R5 A B p hcubic
  have h_match_τ5 : (τ ^ 5 : ℝ) • (((1 / 3 : ℝ) *
        (p * (1 - 4 * p) * (1 - 2 * p) * (p ^ 2 - (1 - 4 * p) ^ 2))) •
          commBr (A + B) (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B)) +
        (4 * p ^ 5 + (1 - 4 * p) ^ 5) • symmetric_bch_quintic_poly ℝ A B) =
      (τ ^ 5 : ℝ) • suzuki5_R5 A B p := by
    rw [h_match]
  -- Distribute τ⁵ and combine scalars; the resulting form matches the goal.
  rw [smul_add, smul_smul, smul_smul] at h_match_τ5
  -- Rewrite the goal scalars to match h_match_τ5.
  convert h_match_τ5 using 2
  ring

/-!
## Headline theorem: τ⁵ identification of `log(suzuki5Product)`

Under `IsSuzukiCubic p`, the τ⁵ Taylor coefficient of `suzuki5_bch ℝ A B p τ
− τ•(A+B)` is precisely `suzuki5_R5 A B p` (the Childs-basis projection),
with τ⁶ residual:

    ‖suzuki5_bch ℝ A B p τ − τ•(A+B) − τ⁵•suzuki5_R5 A B p‖ ≤ K·|τ|⁶

for `|τ| < δ`.

### Proof status

This theorem is now a **fully proved theorem** (no Tier-2 axiom).
Discharged session 12 via the chain:

* `suzuki5_bch_sub_R5_decomp_of_IsSuzukiCubic` (B2.5 algebraic backbone):
  decomposes `suzuki5_bch - τ•V - τ⁵•R₅` into three explicit summands.
* `norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime`: triangle-inequality
  assembly bounding the three summands under 6 regime hypotheses.
* Six regime helpers `p_regime_of_tau_small`, `q_regime_of_tau_small`,
  `reg_lt_quarter_of_tau_small`, `R_lt_log_two_of_tau_small`,
  `Z1_lt_log_two_of_tau_small`, `Z2_lt_log_two_of_tau_small`: derive the
  6 hypotheses from `‖τ‖ < 1/(10¹¹·pn·qn·s)`.
* Per-term bounds `RHS_T1_le_aux`, `RHS_T2a/b/c_le_aux`, `RHS_T3_le_aux`,
  `D_bound_aux`: bound each of 7 summands of `suzuki5_bch_sub_R5_RHS` by a
  polynomial in `pn`, `qn`, `s` times `‖τ‖⁶`.

Combined: `‖...‖ ≤ K·‖τ‖⁶` with explicit
`K = 4·10⁹·pn⁷·s⁷ + 10⁹·qn⁷·s⁷ + 10⁹·40002⁷·(4pn+qn)⁷·s⁷ +
       2·10¹⁸·pn¹¹·qn¹¹·s¹¹ + 10²⁶·pn¹⁵·qn¹⁵·s¹⁵ +
       10⁸·pn⁶·qn⁶·s⁷ + 2·10³⁰·pn⁹·qn⁹·s⁹`.

At the time of the session-12 discharge, the remaining BCH-side dependency
was `symmetric_bch_quintic_sub_poly_axiom`; it has since been discharged.
-/

section HeadlineTheorem

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- **B2.5 algebraic decomposition**: under IsSuzukiCubic p, the τ⁵-shifted
suzuki5_bch difference decomposes as a sum of three explicit terms, each of
which is bounded by `O(τ⁷)` from upstream theorems:

  `suzuki5_bch - τ•V - τ⁵•R₅ = R_b1c + (sym_cubic_poly(4X,Y) - L_leading_τ⁵)
                                + sym_quintic_poly(4X,Y)`

where:
- `R_b1c` is the residual from `norm_suzuki5_bch_sub_smul_sub_quintic_le` (B1.c
  + B2.1, after IsSuzukiCubic τ³ vanishing).
- `L_leading_τ⁵ = sym_cubic_poly_linear_part_smul_V V (4pτ) ((1-4p)τ)
  (4(pτ)³•E_3) (((1-4p)τ)³•E_3)` is the τ⁵ leading content of
  `sym_cubic_poly(4X,Y)` from B2.2.e.

This is the algebraic backbone of the τ⁶ assembly for P1 axiom discharge.
Combines the matching identity (which handles `τ⁵·γ5·E_5 + L_leading_τ⁵ = τ⁵·R₅`
under IsSuzukiCubic) with the M4a + B1.c structure. -/
theorem suzuki5_bch_sub_R5_decomp_of_IsSuzukiCubic (A B : 𝔸) (p τ : ℝ)
    (hcubic : IsSuzukiCubic p) :
    suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p =
      (suzuki5_bch ℝ A B p τ - τ • (A + B) -
          (τ ^ 3 * suzuki5_bch_cubic_coeff ℝ p) • symmetric_bch_cubic_poly ℝ A B -
          (τ ^ 5 * suzuki5_bch_quintic_coeff ℝ p) • symmetric_bch_quintic_poly ℝ A B -
          symmetric_bch_cubic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ) -
          symmetric_bch_quintic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ)) +
        (symmetric_bch_cubic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ) -
          sym_cubic_poly_linear_part_smul_V (A + B) (4 * p * τ) ((1 - 4 * p) * τ)
            ((4 * (p * τ) ^ 3) • symmetric_bch_cubic_poly ℝ A B)
            (((1 - 4 * p) * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B)) +
        symmetric_bch_quintic_poly ℝ
          ((4 : ℝ) • strangBlock_log ℝ A B p τ)
          (strangBlock_log ℝ A B (1 - 4 * p) τ) := by
  have hcubic_zero : suzuki5_bch_cubic_coeff ℝ p = 0 := hcubic
  have hmatch := sym_cubic_linear_part_τ5_plus_E5_τ5_eq_R5_τ5 A B p τ hcubic
  -- The matching identity τ⁵·R₅ = L_leading_τ⁵ + (τ⁵·γ5)·E_5.
  -- Substitute (τ⁵·R₅).symm and the τ³·cubic_coeff zero, then `abel`.
  rw [show (τ ^ 3 * suzuki5_bch_cubic_coeff ℝ p) • symmetric_bch_cubic_poly ℝ A B = 0 from by
    rw [hcubic_zero, mul_zero, zero_smul]]
  rw [← hmatch]
  abel

/-- **Headline theorem (τ⁵ identification)**: Under `IsSuzukiCubic p`,
`suzuki5_bch` has leading-order quintic expansion

    suzuki5_bch ℝ A B p τ = τ•(A+B) + τ⁵ • suzuki5_R5 A B p + O(τ⁶)

where `suzuki5_R5 A B p` is the explicit Childs 4-fold commutator
projection with polynomial prefactors `βᵢ(p)` (see
`Suzuki5Quintic.lean` header).

Quantitatively: `∃ δ > 0, ∃ K ≥ 0, ∀ τ, |τ| < δ →
  ‖suzuki5_bch ℝ A B p τ − τ•(A+B) − τ⁵•suzuki5_R5 A B p‖ ≤ K·|τ|⁶`.

**Status**: Fully proved (no axiom). Discharged session 12 via the chain:
6 regime helpers → `norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime`
(triangle inequality assembly) → 7 per-term polynomial bounds
(`RHS_T1_le_aux`, `RHS_T2a/b/c_le_aux`, `RHS_T3_le_aux`, `D_bound_aux`).

The algebraic decomposition `suzuki5_bch_sub_R5_decomp_of_IsSuzukiCubic`
above provides the structural backbone: combined with explicit O(τ⁷)
bounds on each summand (from `norm_suzuki5_bch_sub_smul_sub_quintic_le`,
B2.2.e residual + L_extra, and B2.2.c), the discharge becomes a direct
triangle inequality assembly.

`#print axioms norm_suzuki5_bch_sub_smul_sub_R5_le` returns only
`{propext, Classical.choice, Quot.sound}` — the B1.c quintic axiom
was discharged (May 2026); `norm_symmetric_bch_quintic_sub_poly_le` is
now a proved theorem (see `BCH/SymmetricQuinticCore.lean`) with
constant `2·10¹⁰·s⁷`.

**Session 11 progress**: T₂ bound `norm_sym_cubic_poly_at_strangBlock_sub_L_leading_τ5_le`
in `BCH/Palindromic.lean` is now fully proved. Below
`norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime` closes the assembly
under regime hypotheses (zero new axioms). The remaining work to discharge
the P1 axiom is the regime-hypothesis derivation for small δ. -/
private theorem norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime
    (A B : 𝔸) (p τ : ℝ) (hcubic : IsSuzukiCubic p)
    (hR : suzuki5ArgNormBound A B p τ < Real.log 2)
    (hp : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ < 1 / 4)
    (h1m4p : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ < 1 / 4)
    (hreg : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ < 1 / 4)
    (hZ1 : ‖suzuki5_bch ℝ A B p τ‖ < Real.log 2)
    (hZ2 : ‖bch (𝕂 := ℝ)
      (bch (𝕂 := ℝ)
        ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))
        (strangBlock_log ℝ A B (1 - 4 * p) τ))
      ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))‖ < Real.log 2) :
    ‖suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p‖ ≤
      (4 * (20000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 7) +
        20000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 7 +
        20000000000 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 7) +
      ((3 / 2 : ℝ) *
          ((‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖) *
           (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
              (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2) +
        (1 / 2 : ℝ) *
          (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
           ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
             (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 3 +
        (1 / 6 : ℝ) * ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ * ‖A + B‖ ^ 2 *
          (‖(((1 - 4 * p) * τ) : ℝ)‖ *
              (4 * (10000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 5)) +
           ‖((4 * p * τ) : ℝ)‖ *
              (10000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 5))) +
      2 * (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
            ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 4 *
        (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
         ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
           (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) := by
  -- Apply the algebraic decomposition.
  rw [suzuki5_bch_sub_R5_decomp_of_IsSuzukiCubic A B p τ hcubic]
  -- Triangle inequality on the three-summand sum.
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
  -- Bound T₁ via norm_suzuki5_bch_sub_smul_sub_quintic_le.
  have hT1 := norm_suzuki5_bch_sub_smul_sub_quintic_le (𝕂 := ℝ) A B p τ
                hR hp h1m4p hreg hZ1 hZ2
  -- Bound T₂ via the new norm_sym_cubic_poly_at_strangBlock_sub_L_leading_τ5_le.
  have hT2 := norm_sym_cubic_poly_at_strangBlock_sub_L_leading_τ5_le
                (𝕂 := ℝ) A B p τ hp h1m4p
  -- Bound T₃ via B2.2.c.
  -- Need to express sym_quintic_poly(4X, Y) = sym_quintic_poly(α•V + δa, β•V + δb)
  -- where α = 4*p*τ, β = (1-4*p)*τ, V = A+B, δa = 4•X - α•V, δb = Y - β•V.
  set N : ℝ := ‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
            ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ with hN_def
  have hN_α : ‖((4 * p * τ : ℝ)) • (A + B)‖ ≤ N := by
    rw [hN_def]
    linarith [norm_nonneg ((((1 - 4 * p) * τ : ℝ)) • (A + B)),
              norm_nonneg ((4 : ℝ) • strangBlock_log ℝ A B p τ),
              norm_nonneg (strangBlock_log ℝ A B (1 - 4 * p) τ)]
  have hN_β : ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ ≤ N := by
    rw [hN_def]
    linarith [norm_nonneg ((((4 * p * τ : ℝ)) • (A + B))),
              norm_nonneg ((4 : ℝ) • strangBlock_log ℝ A B p τ),
              norm_nonneg (strangBlock_log ℝ A B (1 - 4 * p) τ)]
  have hN_4X : ‖((4 * p * τ : ℝ)) • (A + B) +
      ((4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B))‖ ≤ N := by
    rw [show ((4 * p * τ : ℝ)) • (A + B) +
        ((4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)) =
        (4 : ℝ) • strangBlock_log ℝ A B p τ from by abel]
    rw [hN_def]
    linarith [norm_nonneg (((4 * p * τ : ℝ)) • (A + B)),
              norm_nonneg ((((1 - 4 * p) * τ : ℝ)) • (A + B)),
              norm_nonneg (strangBlock_log ℝ A B (1 - 4 * p) τ)]
  have hN_Y : ‖(((1 - 4 * p) * τ : ℝ)) • (A + B) +
      (strangBlock_log ℝ A B (1 - 4 * p) τ - (((1 - 4 * p) * τ : ℝ)) • (A + B))‖ ≤ N := by
    rw [show (((1 - 4 * p) * τ : ℝ)) • (A + B) +
        (strangBlock_log ℝ A B (1 - 4 * p) τ - (((1 - 4 * p) * τ : ℝ)) • (A + B)) =
        strangBlock_log ℝ A B (1 - 4 * p) τ from by abel]
    rw [hN_def]
    linarith [norm_nonneg (((4 * p * τ : ℝ)) • (A + B)),
              norm_nonneg ((((1 - 4 * p) * τ : ℝ)) • (A + B)),
              norm_nonneg ((4 : ℝ) • strangBlock_log ℝ A B p τ)]
  have hN_nn : (0 : ℝ) ≤ N := by rw [hN_def]; positivity
  -- Express 4•X = α•V + δa, Y = β•V + δb.
  have h_4X_eq : (4 : ℝ) • strangBlock_log ℝ A B p τ =
      ((4 * p * τ : ℝ)) • (A + B) +
        ((4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)) := by abel
  have h_Y_eq : strangBlock_log ℝ A B (1 - 4 * p) τ =
      (((1 - 4 * p) * τ : ℝ)) • (A + B) +
        (strangBlock_log ℝ A B (1 - 4 * p) τ - (((1 - 4 * p) * τ : ℝ)) • (A + B)) := by abel
  have hT3_eq : symmetric_bch_quintic_poly ℝ
        ((4 : ℝ) • strangBlock_log ℝ A B p τ)
        (strangBlock_log ℝ A B (1 - 4 * p) τ) =
      symmetric_bch_quintic_poly ℝ
        (((4 * p * τ : ℝ)) • (A + B) +
          ((4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)))
        ((((1 - 4 * p) * τ : ℝ)) • (A + B) +
          (strangBlock_log ℝ A B (1 - 4 * p) τ - (((1 - 4 * p) * τ : ℝ)) • (A + B))) := by
    congr 1 <;> abel
  have hT3 := norm_symmetric_bch_quintic_poly_apply_smul_add_smul_add_le
                (𝕂 := ℝ) (A + B) ((4 * p * τ : ℝ)) (((1 - 4 * p) * τ : ℝ))
                ((4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B))
                (strangBlock_log ℝ A B (1 - 4 * p) τ - (((1 - 4 * p) * τ : ℝ)) • (A + B))
                N hN_α hN_β hN_4X hN_Y hN_nn
  -- Convert hT3's LHS from α•V form to 4X form (matching the goal).
  rw [← hT3_eq] at hT3
  -- Goal: (‖T₁‖ + ‖T₂‖) + ‖T₃ in 4X form‖ ≤ poly_T1 + poly_T2 + 2·N⁴·D
  exact add_le_add (add_le_add hT1 hT2) hT3

/-- The bound RHS expression from `norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime`.
Abbreviated for use in the bookkeeping step of the public theorem. -/
private noncomputable def suzuki5_bch_sub_R5_RHS (A B : 𝔸) (p τ : ℝ) : ℝ :=
  (4 * (20000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 7) +
    20000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 7 +
    20000000000 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                  ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 7) +
  ((3 / 2 : ℝ) *
      ((‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖) *
       (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
          (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2) +
    (1 / 2 : ℝ) *
      (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
       ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
         (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 3 +
    (1 / 6 : ℝ) * ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ * ‖A + B‖ ^ 2 *
      (‖(((1 - 4 * p) * τ) : ℝ)‖ *
          (4 * (10000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 5)) +
       ‖((4 * p * τ) : ℝ)‖ *
          (10000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 5))) +
  2 * (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
        ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 4 *
    (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
     ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
       (((1 - 4 * p) * τ : ℝ)) • (A + B)‖)

/-! ### Regime-hypothesis derivation auxiliary lemmas

Six small `private` helpers that derive the under-regime hypotheses
from a single small-`τ` regime `‖τ‖ < 1/(10^11·pn·qn·s)`. They feed
into `norm_suzuki5_bch_sub_smul_sub_R5_le_aux` below, which discharges
the P1 axiom. -/

/-- For `‖τ‖ < 1/(10^11·pn·qn·s)`, the per-block argument norm
`‖(p*τ)•A‖+‖(p*τ)•B‖` is below `1/4` (in fact below `10⁻¹¹/qn`). -/
private lemma p_regime_of_tau_small
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    ‖(p * τ) • A‖ + ‖(p * τ) • B‖ < 1 / 4 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  -- Bound η_p = ‖p·τ‖·(‖A‖+‖B‖) ≤ pn·s·‖τ‖
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hsmul_pτA : ‖(p * τ) • A‖ = ‖(p * τ : ℝ)‖ * ‖A‖ := norm_smul _ _
  have hsmul_pτB : ‖(p * τ) • B‖ = ‖(p * τ : ℝ)‖ * ‖B‖ := norm_smul _ _
  have hsum_eq : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ =
                 ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [hsmul_pτA, hsmul_pτB, hpτ_norm]; ring
  rw [hsum_eq]
  -- Show ‖p‖·‖τ‖·(‖A‖+‖B‖) ≤ pn·s·‖τ‖
  have h_eta_le : ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_pn_τ_nn : 0 ≤ pn * ‖τ‖ := by positivity
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hp_le h_τAB_nn
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_pn_τ_nn
      _ = pn * s * ‖τ‖ := by ring
  -- Show pn·s·‖τ‖ < 1/4 via: pn·s·‖τ‖ < pn·s·(1/(10^11·pn·qn·s)) = 1/(10^11·qn) ≤ 10⁻¹¹ < 1/4
  have hpns_pos : (0 : ℝ) < pn * s := by positivity
  have h_τ_step : pn * s * ‖τ‖ < pn * s * (1 / (10^11 * pn * qn * s)) :=
    mul_lt_mul_of_pos_left hτ_lt hpns_pos
  have h_simplify : pn * s * (1 / (10^11 * pn * qn * s)) = 1 / (10^11 * qn) := by
    field_simp
  have h_inv_le : (1 : ℝ) / (10^11 * qn) ≤ 1 / (10^11 : ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^11)
    nlinarith [hqn_ge]
  have h_eleven_lt : (1 : ℝ) / 10^11 < 1 / 4 := by norm_num
  linarith

/-- For `‖τ‖ < 1/(10^11·pn·qn·s)`, the per-block argument norm for
the inner block `‖((1-4p)*τ)•A‖+‖((1-4p)*τ)•B‖` is below `1/4`. -/
private lemma q_regime_of_tau_small
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn) (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ < 1 / 4 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have hsmul_qτA : ‖((1 - 4 * p) * τ) • A‖ = ‖((1 - 4 * p) * τ : ℝ)‖ * ‖A‖ := norm_smul _ _
  have hsmul_qτB : ‖((1 - 4 * p) * τ) • B‖ = ‖((1 - 4 * p) * τ : ℝ)‖ * ‖B‖ := norm_smul _ _
  have hsum_eq : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ =
                 ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [hsmul_qτA, hsmul_qτB, hqτ_norm]; ring
  rw [hsum_eq]
  have h_eta_le : ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_qn_τ_nn : 0 ≤ qn * ‖τ‖ := by positivity
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hq_le h_τAB_nn
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_qn_τ_nn
      _ = qn * s * ‖τ‖ := by ring
  have hqns_pos : (0 : ℝ) < qn * s := by positivity
  have h_τ_step : qn * s * ‖τ‖ < qn * s * (1 / (10^11 * pn * qn * s)) :=
    mul_lt_mul_of_pos_left hτ_lt hqns_pos
  have h_simplify : qn * s * (1 / (10^11 * pn * qn * s)) = 1 / (10^11 * pn) := by
    field_simp
  have h_inv_le : (1 : ℝ) / (10^11 * pn) ≤ 1 / (10^11 : ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^11)
    nlinarith [hpn_ge]
  have h_eleven_lt : (1 : ℝ) / 10^11 < 1 / 4 := by norm_num
  linarith

/-- Bound `‖4·X‖ + ‖Y‖ < 1/4` from `norm_strangBlock_log_linear` and the small-`τ`
regime. Gives the `hreg` hypothesis for `under_regime`. -/
private lemma reg_lt_quarter_of_tau_small
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
      ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ < 1 / 4 := by
  -- Apply `p_regime_of_tau_small` and `q_regime_of_tau_small` to get the per-block 1/4 bounds.
  have hp_reg := p_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hAB_le hτ_lt
  have hq_reg := q_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hq_le hAB_le hτ_lt
  -- Bound ‖X‖ ≤ 40002·‖p·τ‖·(‖A‖+‖B‖) and similarly for Y.
  have hX_bound := norm_strangBlock_log_linear (𝕂 := ℝ) A B p τ hp_reg
  have hY_bound := norm_strangBlock_log_linear (𝕂 := ℝ) A B (1 - 4 * p) τ hq_reg
  -- ‖4 • X‖ = 4 · ‖X‖
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have h4X_eq : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ =
                4 * ‖strangBlock_log ℝ A B p τ‖ := by
    rw [norm_smul, h4_norm]
  -- Bound ‖p·τ‖·(‖A‖+‖B‖) ≤ pn·s·‖τ‖
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  -- η_p = ‖p·τ‖·(‖A‖+‖B‖) ≤ pn·s·‖τ‖
  have hηp_le : ‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    rw [hpτ_norm]
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_pn_τ_nn : 0 ≤ pn * ‖τ‖ := by positivity
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hp_le h_τAB_nn
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_pn_τ_nn
      _ = pn * s * ‖τ‖ := by ring
  have hηq_le : ‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    rw [hqτ_norm]
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_qn_τ_nn : 0 ≤ qn * ‖τ‖ := by positivity
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hq_le h_τAB_nn
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_qn_τ_nn
      _ = qn * s * ‖τ‖ := by ring
  -- Combine: ‖4X‖+‖Y‖ ≤ 4·40002·pn·s·‖τ‖ + 40002·qn·s·‖τ‖ = 40002·(4·pn+qn)·s·‖τ‖
  have h4X_le : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ ≤ 4 * (40002 * (pn * s * ‖τ‖)) := by
    rw [h4X_eq]
    nlinarith [hX_bound, hηp_le, norm_nonneg (strangBlock_log ℝ A B p τ)]
  have hY_le : ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤ 40002 * (qn * s * ‖τ‖) := by
    nlinarith [hY_bound, hηq_le]
  -- Show 4·40002·pn·s·‖τ‖ + 40002·qn·s·‖τ‖ < 1/4 from ‖τ‖ < δ.
  have h_combined_le :
      4 * (40002 * (pn * s * ‖τ‖)) + 40002 * (qn * s * ‖τ‖) ≤
      40002 * (4 * pn + qn) * s * ‖τ‖ := le_of_eq (by ring)
  have h_4pq_le : 40002 * (4 * pn + qn) ≤ 200010 * pn * qn := by
    have h1 : 4 * pn ≤ 4 * pn * qn := by nlinarith [hqn_ge, hpn_pos]
    have h2 : qn ≤ pn * qn := by nlinarith [hpn_ge, hqn_pos]
    nlinarith
  have h_pq_pos : (0 : ℝ) < pn * qn * s := by positivity
  have h_pq_pos2 : (0 : ℝ) < 200010 * pn * qn := by positivity
  -- 200010·pn·qn·s·‖τ‖ < 200010·pn·qn·s·1/(10^11·pn·qn·s) = 200010/10^11 < 1/4
  have h_τ_step : 200010 * pn * qn * s * ‖τ‖ < 200010 * pn * qn * s * (1/(10^11 * pn * qn * s)) := by
    have h_lhs_pos : (0 : ℝ) < 200010 * pn * qn * s := by positivity
    exact mul_lt_mul_of_pos_left hτ_lt h_lhs_pos
  have h_simp : 200010 * pn * qn * s * (1/(10^11 * pn * qn * s)) = 200010 / 10^11 := by
    field_simp
  have h_num_lt : (200010 : ℝ) / 10^11 < 1/4 := by norm_num
  -- Chain everything together.
  have hs_τ_nn : 0 ≤ s * ‖τ‖ := by positivity
  have h40002_nn : (0 : ℝ) ≤ 40002 := by norm_num
  have h_half : 40002 * (4 * pn + qn) * s * ‖τ‖ ≤ 200010 * pn * qn * s * ‖τ‖ := by
    have : 40002 * (4 * pn + qn) * s * ‖τ‖ ≤ 200010 * pn * qn * s * ‖τ‖ := by
      have h1 : 40002 * (4 * pn + qn) * (s * ‖τ‖) ≤ 200010 * pn * qn * (s * ‖τ‖) :=
        mul_le_mul_of_nonneg_right h_4pq_le hs_τ_nn
      linarith [h1]
    exact this
  linarith [h4X_le, hY_le, h_combined_le, h_half, h_τ_step, h_simp, h_num_lt]

/-- Bound `R = suzuki5ArgNormBound A B p τ ≤ 7·pn·qn·s·‖τ‖` (no `τ` regime needed).
Used in both `R_lt_log_two_of_tau_small` and `Z1_lt_log_two_of_tau_small`. -/
private lemma suzuki5ArgNormBound_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s) :
    suzuki5ArgNormBound A B p τ ≤ 7 * pn * qn * s * ‖τ‖ := by
  unfold suzuki5ArgNormBound
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hA_nn : 0 ≤ ‖A‖ := norm_nonneg _
  have hB_nn : 0 ≤ ‖B‖ := norm_nonneg _
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  -- Bound ‖1-3p‖ ≤ 1 + 3‖p‖.
  have h13p_bnd : ‖((1 : ℝ) - 3 * p)‖ ≤ 1 + 3 * ‖p‖ := by
    have h_norm_step : ‖((1 : ℝ) - 3 * p)‖ ≤ ‖(1 : ℝ)‖ + ‖(3 * p : ℝ)‖ := norm_sub_le _ _
    have h1 : ‖(1 : ℝ)‖ = 1 := norm_one
    have h2 : ‖(3 * p : ℝ)‖ = 3 * ‖p‖ := by rw [norm_mul, RCLike.norm_ofNat]
    linarith
  have h_coef_A_le' : 3 * ‖p‖ + ‖((1 : ℝ) - 3 * p)‖ ≤ 7 * pn * qn := by
    have h7pn : (3 * ‖p‖ + ‖((1 : ℝ) - 3 * p)‖) ≤ 7 * pn := by linarith
    have : 7 * pn ≤ 7 * pn * qn := by nlinarith
    linarith
  have h_coef_B_le' : 4 * ‖p‖ + ‖((1 : ℝ) - 4 * p)‖ ≤ 5 * pn * qn := by
    have h1 : 4 * pn ≤ 4 * pn * qn := by nlinarith
    have h2 : qn ≤ pn * qn := by nlinarith
    linarith
  have h_inner_le : (3 * ‖p‖ + ‖((1 : ℝ) - 3 * p)‖) * ‖A‖ +
                    (4 * ‖p‖ + ‖((1 : ℝ) - 4 * p)‖) * ‖B‖ ≤
                    7 * pn * qn * (‖A‖ + ‖B‖) := by
    have h1 : (3 * ‖p‖ + ‖((1 : ℝ) - 3 * p)‖) * ‖A‖ ≤ 7 * pn * qn * ‖A‖ :=
      mul_le_mul_of_nonneg_right h_coef_A_le' hA_nn
    have h2 : (4 * ‖p‖ + ‖((1 : ℝ) - 4 * p)‖) * ‖B‖ ≤ 7 * pn * qn * ‖B‖ := by
      have h2a : 5 * pn * qn ≤ 7 * pn * qn := by nlinarith
      have h2b : (4 * ‖p‖ + ‖((1 : ℝ) - 4 * p)‖) * ‖B‖ ≤ 5 * pn * qn * ‖B‖ :=
        mul_le_mul_of_nonneg_right h_coef_B_le' hB_nn
      have h2c : 5 * pn * qn * ‖B‖ ≤ 7 * pn * qn * ‖B‖ :=
        mul_le_mul_of_nonneg_right h2a hB_nn
      linarith
    linarith [mul_add (7 * pn * qn) ‖A‖ ‖B‖]
  have h_inner_nn : 0 ≤ (3 * ‖p‖ + ‖((1 : ℝ) - 3 * p)‖) * ‖A‖ +
                    (4 * ‖p‖ + ‖((1 : ℝ) - 4 * p)‖) * ‖B‖ := by positivity
  have h_AB_le_s : ‖A‖ + ‖B‖ ≤ s := hAB_le
  have h_inner_step : (3 * ‖p‖ + ‖((1 : ℝ) - 3 * p)‖) * ‖A‖ +
                     (4 * ‖p‖ + ‖((1 : ℝ) - 4 * p)‖) * ‖B‖ ≤ 7 * pn * qn * s := by
    have h_pq_nn : 0 ≤ 7 * pn * qn := by positivity
    have h2 : 7 * pn * qn * (‖A‖ + ‖B‖) ≤ 7 * pn * qn * s :=
      mul_le_mul_of_nonneg_left h_AB_le_s h_pq_nn
    linarith
  nlinarith [h_inner_step, hτ_nn, h_inner_nn]

/-- Bound `R = suzuki5ArgNormBound A B p τ < log 2` from the small-`τ` regime.
Gives the `hR` hypothesis for `under_regime`. -/
private lemma R_lt_log_two_of_tau_small
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    suzuki5ArgNormBound A B p τ < Real.log 2 := by
  -- R ≤ 7·pn·qn·s·‖τ‖ (helper)
  have hR_bound :=
    suzuki5ArgNormBound_le_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  -- 7·pn·qn·s·‖τ‖ < 7/10^11 < log 2.
  have h_pqs_pos : (0 : ℝ) < 7 * pn * qn * s := by positivity
  have h_τ_step : 7 * pn * qn * s * ‖τ‖ < 7 * pn * qn * s * (1 / (10^11 * pn * qn * s)) :=
    mul_lt_mul_of_pos_left hτ_lt h_pqs_pos
  have h_simp : 7 * pn * qn * s * (1 / (10^11 * pn * qn * s)) = 7 / 10^11 := by field_simp
  have h_num_lt : (7 : ℝ) / 10^11 < Real.log 2 := by
    have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  linarith

/-- Bound `‖suzuki5_bch ℝ A B p τ‖ < log 2` from the small-`τ` regime.
Gives the `hZ1` hypothesis for `under_regime`. Uses
`Real.abs_exp_sub_one_sub_id_le` for `e^R ≤ 1 + R + R²` and
`norm_logOnePlus_le` for the `log(1+x)` bound. -/
private lemma Z1_lt_log_two_of_tau_small
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    ‖suzuki5_bch ℝ A B p τ‖ < Real.log 2 := by
  set R := suzuki5ArgNormBound A B p τ with hR_def
  have hR_nn : 0 ≤ R := by rw [hR_def]; unfold suzuki5ArgNormBound; positivity
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  -- Step 1: R ≤ 7·pn·qn·s·‖τ‖ ≤ 7/10^11 (using helper).
  have hR_bound :=
    suzuki5ArgNormBound_le_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le
  have hR_bound' : R ≤ 7 * pn * qn * s * ‖τ‖ := hR_bound
  have h_pqs_pos : (0 : ℝ) < 7 * pn * qn * s := by positivity
  have h_τ_step : 7 * pn * qn * s * ‖τ‖ ≤ 7 * pn * qn * s * (1 / (10^11 * pn * qn * s)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hτ_lt) (le_of_lt h_pqs_pos)
  have h_simp : 7 * pn * qn * s * (1 / (10^11 * pn * qn * s)) = 7 / 10^11 := by field_simp
  have hR_le_tiny : R ≤ 7 / 10^11 := by linarith
  have hR_le_one : R ≤ 1 := by
    have : (7 : ℝ) / 10^11 ≤ 1 := by norm_num
    linarith
  have h_abs_R : |R| ≤ 1 := by rw [abs_of_nonneg hR_nn]; exact hR_le_one
  -- Step 2: e^R - 1 ≤ R + R² (from |e^R - 1 - R| ≤ R²).
  have h_exp_sub_one_sub : |Real.exp R - 1 - R| ≤ R^2 :=
    Real.abs_exp_sub_one_sub_id_le h_abs_R
  have h_exp_sub_one : Real.exp R - 1 ≤ R + R^2 := by
    have := abs_le.mp h_exp_sub_one_sub
    linarith [this.2]
  have h_R_sq_le_R : R^2 ≤ R := by nlinarith [hR_nn, hR_le_one, sq_nonneg R]
  have h_exp_sub_one_le_2R : Real.exp R - 1 ≤ 2 * R := by linarith
  -- Step 3: ‖suzuki5Product - 1‖ ≤ exp R - 1 (combine M2a + sum_arg bound).
  have h_sum_bnd := sum_arg_norms_le_bound (𝕂 := ℝ) A B p τ
  have h_sub_one_le : ‖suzuki5Product A B p τ - 1‖ ≤ Real.exp R - 1 := by
    have h1 := norm_suzuki5Product_sub_one_le (𝕂 := ℝ) A B p τ
    have h2 : Real.exp _ ≤ Real.exp R := Real.exp_le_exp.mpr h_sum_bnd
    linarith
  -- Step 4: ‖suzuki5Product - 1‖ ≤ 2·R ≤ 14/10^11 ≤ 1/2.
  have h_sub_one_le_2R : ‖suzuki5Product A B p τ - 1‖ ≤ 2 * R := by linarith
  have h_2R_le_tiny : 2 * R ≤ 14 / 10^11 := by linarith
  have h_sub_one_le_half : ‖suzuki5Product A B p τ - 1‖ ≤ 1 / 2 := by
    have : (14 : ℝ) / 10^11 ≤ 1 / 2 := by norm_num
    linarith
  have h_sub_one_lt_one : ‖suzuki5Product A B p τ - 1‖ < 1 := by linarith
  -- Step 5: ‖suzuki5_bch‖ = ‖logOnePlus(suzuki5Product - 1)‖ ≤ 2·‖suzuki5Product - 1‖.
  unfold suzuki5_bch
  have h_logOnePlus_le := norm_logOnePlus_le (𝕂 := ℝ) (suzuki5Product A B p τ - 1) h_sub_one_lt_one
  have h_x_nn : 0 ≤ ‖suzuki5Product A B p τ - 1‖ := norm_nonneg _
  have h_denom_pos : 0 < 1 - ‖suzuki5Product A B p τ - 1‖ := by linarith
  have h_denom_ge : 1 - ‖suzuki5Product A B p τ - 1‖ ≥ 1 / 2 := by linarith
  have h_div_bound :
      ‖suzuki5Product A B p τ - 1‖ / (1 - ‖suzuki5Product A B p τ - 1‖) ≤
      2 * ‖suzuki5Product A B p τ - 1‖ := by
    rw [div_le_iff₀ h_denom_pos]
    nlinarith
  -- Combine: ‖logOnePlus(...)‖ ≤ ‖suzuki5Product-1‖/(1-‖...‖) ≤ 2·‖...‖ ≤ 28/10^11 < log 2.
  have h_logOnePlus_le_2x :
      ‖logOnePlus (𝕂 := ℝ) (suzuki5Product A B p τ - 1)‖ ≤
      2 * ‖suzuki5Product A B p τ - 1‖ := by
    linarith [h_logOnePlus_le]
  have h_2x_le_tiny : 2 * ‖suzuki5Product A B p τ - 1‖ ≤ 28 / 10^11 := by
    linarith
  have h_28_lt_log : (28 : ℝ) / 10^11 < Real.log 2 := by
    have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hbnd : (28 : ℝ) / 10^11 < 0.6931471803 := by norm_num
    linarith
  linarith

set_option maxHeartbeats 8000000 in
/-- Bound `‖outer_bch‖ < log 2` (the `hZ2` hypothesis for `under_regime`).
Outer = bch(inner, (1/2)·(4X)) where inner = bch((1/2)·(4X), Y).
For our small `τ` regime, ‖4X‖+‖Y‖ ≤ 200010·pn·qn·s·‖τ‖ ≤ 2·10⁻⁶, so ‖outer‖ ≤
3·10⁻⁶ << log 2 via two applications of `norm_bch_sub_add_le`. -/
private lemma Z2_lt_log_two_of_tau_small
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    ‖bch (𝕂 := ℝ)
      (bch (𝕂 := ℝ)
        ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))
        (strangBlock_log ℝ A B (1 - 4 * p) τ))
      ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))‖ < Real.log 2 := by
  -- Setup: regime hypotheses for X, Y bounds via norm_strangBlock_log_linear.
  have hp_reg := p_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hAB_le hτ_lt
  have hq_reg := q_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hq_le hAB_le hτ_lt
  have hX_bound := norm_strangBlock_log_linear (𝕂 := ℝ) A B p τ hp_reg
  have hY_bound := norm_strangBlock_log_linear (𝕂 := ℝ) A B (1 - 4 * p) τ hq_reg
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  -- Norm equalities for ‖p·τ‖, etc.
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  -- Bound η_p, η_q ≤ pn·s·‖τ‖, qn·s·‖τ‖.
  have hηp_le : ‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    rw [hpτ_norm]
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_pn_τ_nn : 0 ≤ pn * ‖τ‖ := by positivity
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hp_le h_τAB_nn
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_pn_τ_nn
      _ = pn * s * ‖τ‖ := by ring
  have hηq_le : ‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    rw [hqτ_norm]
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_qn_τ_nn : 0 ≤ qn * ‖τ‖ := by positivity
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hq_le h_τAB_nn
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_qn_τ_nn
      _ = qn * s * ‖τ‖ := by ring
  -- ‖X‖ ≤ 40002·pn·s·‖τ‖, ‖Y‖ ≤ 40002·qn·s·‖τ‖.
  have h_X_le : ‖strangBlock_log ℝ A B p τ‖ ≤ 40002 * (pn * s * ‖τ‖) := by
    nlinarith [hX_bound, hηp_le]
  have h_Y_le : ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤ 40002 * (qn * s * ‖τ‖) := by
    nlinarith [hY_bound, hηq_le]
  -- ‖4·X‖ = 4·‖X‖
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have h_4X_eq : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ =
                 4 * ‖strangBlock_log ℝ A B p τ‖ := by
    rw [norm_smul, h4_norm]
  -- ‖a‖ = ‖(1/2)·(4X)‖ = (1/2)·4·‖X‖ = 2·‖X‖
  have h_inv_2_norm : ‖((2 : ℝ)⁻¹ : ℝ)‖ = 1 / 2 := by
    rw [norm_inv, RCLike.norm_ofNat]; norm_num
  have h_a_eq : ‖((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))‖ =
                2 * ‖strangBlock_log ℝ A B p τ‖ := by
    rw [norm_smul, h_inv_2_norm, h_4X_eq]; ring
  -- ‖a‖ ≤ 2·40002·pn·s·‖τ‖
  have h_a_le : ‖((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))‖ ≤
                2 * (40002 * (pn * s * ‖τ‖)) := by
    rw [h_a_eq]
    nlinarith [h_X_le, norm_nonneg (strangBlock_log ℝ A B p τ)]
  -- s_inner = ‖a‖+‖b‖ ≤ 2·40002·pn·s·‖τ‖ + 40002·qn·s·‖τ‖ = 40002·(2·pn+qn)·s·‖τ‖
  set sa : ℝ := ‖((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))‖ with hsa_def
  set sb : ℝ := ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ with hsb_def
  have hsa_nn : 0 ≤ sa := by rw [hsa_def]; exact norm_nonneg _
  have hsb_nn : 0 ≤ sb := by rw [hsb_def]; exact norm_nonneg _
  have h_inner_arg_le : sa + sb ≤ 40002 * (2 * pn + qn) * s * ‖τ‖ := by
    have h1 : sa ≤ 2 * (40002 * (pn * s * ‖τ‖)) := h_a_le
    have h2 : sb ≤ 40002 * (qn * s * ‖τ‖) := h_Y_le
    have heq : 2 * (40002 * (pn * s * ‖τ‖)) + 40002 * (qn * s * ‖τ‖) =
               40002 * (2 * pn + qn) * s * ‖τ‖ := by ring
    linarith
  -- 40002·(2pn+qn)·s·‖τ‖ ≤ 40002·3·pn·qn·s·‖τ‖ ≤ 120006·pn·qn·s·‖τ‖.
  have h_2pq_le : 40002 * (2 * pn + qn) ≤ 120006 * pn * qn := by
    have h1 : 2 * pn ≤ 2 * pn * qn := by nlinarith
    have h2 : qn ≤ pn * qn := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 40002 by norm_num),
              mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 40002 by norm_num)]
  have hs_τ_nn : 0 ≤ s * ‖τ‖ := by positivity
  have h_inner_arg_le' : sa + sb ≤ 120006 * pn * qn * s * ‖τ‖ := by
    have h1 : 40002 * (2 * pn + qn) * (s * ‖τ‖) ≤ 120006 * pn * qn * (s * ‖τ‖) :=
      mul_le_mul_of_nonneg_right h_2pq_le hs_τ_nn
    linarith
  -- 120006·pn·qn·s·‖τ‖ ≤ 120006/10^11 (very small).
  have h_120006_pqs_pos : (0 : ℝ) < 120006 * pn * qn * s := by positivity
  have h_τ_step1 : 120006 * pn * qn * s * ‖τ‖ ≤
                   120006 * pn * qn * s * (1 / (10^11 * pn * qn * s)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hτ_lt) (le_of_lt h_120006_pqs_pos)
  have h_simp1 : 120006 * pn * qn * s * (1 / (10^11 * pn * qn * s)) =
                 120006 / 10^11 := by field_simp
  have h_inner_arg_tiny : sa + sb ≤ 120006 / 10^11 := by linarith
  have h_inner_arg_lt_quarter : sa + sb < 1 / 4 := by
    have : (120006 : ℝ) / 10^11 < 1 / 4 := by norm_num
    linarith
  have h_inner_arg_lt_log2 : sa + sb < Real.log 2 := by
    have : (120006 : ℝ) / 10^11 < Real.log 2 := by
      have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have : (120006 : ℝ) / 10^11 < 0.6931471803 := by norm_num
      linarith
    linarith
  -- Apply norm_bch_sub_add_le to inner.
  set a := (2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ) with ha_def
  set b := strangBlock_log ℝ A B (1 - 4 * p) τ with hb_def
  have ha_norm : ‖a‖ = sa := by rw [ha_def, hsa_def]
  have hb_norm : ‖b‖ = sb := by rw [hb_def, hsb_def]
  have h_ab_lt_log2 : ‖a‖ + ‖b‖ < Real.log 2 := by rw [ha_norm, hb_norm]; exact h_inner_arg_lt_log2
  have h_inner_resid := norm_bch_sub_add_le (𝕂 := ℝ) a b h_ab_lt_log2
  -- Bound ‖inner‖ ≤ ‖a‖+‖b‖ + 3·(‖a‖+‖b‖)²/(2-eˢ).
  -- For ‖a‖+‖b‖ ≤ 1/4, 2-eˢ ≥ 1/2.
  set s_inner : ℝ := ‖a‖ + ‖b‖ with hs_inner_def
  have hs_inner_nn : 0 ≤ s_inner := by rw [hs_inner_def]; positivity
  have hs_inner_eq : s_inner = sa + sb := by rw [hs_inner_def, ha_norm, hb_norm]
  have hs_inner_lt_quarter : s_inner < 1 / 4 := by rw [hs_inner_eq]; exact h_inner_arg_lt_quarter
  have hs_inner_le_one : s_inner ≤ 1 := by linarith
  have h_abs_s_inner : |s_inner| ≤ 1 := by rw [abs_of_nonneg hs_inner_nn]; exact hs_inner_le_one
  -- e^s_inner ≤ 1 + s_inner + s_inner² (from abs bound)
  have h_exp_si_bnd : Real.exp s_inner ≤ 1 + s_inner + s_inner ^ 2 := by
    have habs := Real.abs_exp_sub_one_sub_id_le h_abs_s_inner
    have := (abs_le.mp habs).2
    linarith
  have hs_inner_sq_le : s_inner ^ 2 ≤ s_inner := by
    nlinarith [hs_inner_nn, hs_inner_le_one, sq_nonneg s_inner]
  have h_exp_si_le : Real.exp s_inner ≤ 1 + 2 * s_inner := by linarith
  have h_2_sub_exp_si : 2 - Real.exp s_inner ≥ 1 - 2 * s_inner := by linarith
  have h_one_minus_2si_pos : 1 - 2 * s_inner ≥ 1 / 2 := by linarith
  have h_2_sub_exp_si_pos : 2 - Real.exp s_inner ≥ 1 / 2 := by linarith
  -- 3·s_inner²/(2-e^s_inner) ≤ 6·s_inner²
  have h_resid_bnd_inner : 3 * s_inner^2 / (2 - Real.exp s_inner) ≤ 6 * s_inner^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 2 - Real.exp s_inner)]
    nlinarith [sq_nonneg s_inner, h_2_sub_exp_si, hs_inner_nn]
  have h_inner_resid_le : ‖bch (𝕂 := ℝ) a b - (a + b)‖ ≤ 6 * s_inner^2 := by
    have h_eq_ab : 3 * (‖a‖ + ‖b‖) ^ 2 / (2 - Real.exp (‖a‖ + ‖b‖)) =
                   3 * s_inner ^ 2 / (2 - Real.exp s_inner) := by
      rw [hs_inner_def]
    rw [h_eq_ab] at h_inner_resid
    linarith
  -- ‖inner‖ ≤ s_inner + 6·s_inner²
  have h_inner_le : ‖bch (𝕂 := ℝ) a b‖ ≤ s_inner + 6 * s_inner^2 := by
    have h_triangle : ‖bch (𝕂 := ℝ) a b‖ ≤ ‖bch (𝕂 := ℝ) a b - (a + b)‖ + ‖a + b‖ := by
      have h_eq : bch (𝕂 := ℝ) a b = (bch (𝕂 := ℝ) a b - (a + b)) + (a + b) := by abel
      calc ‖bch (𝕂 := ℝ) a b‖ = ‖(bch (𝕂 := ℝ) a b - (a + b)) + (a + b)‖ := by rw [← h_eq]
        _ ≤ ‖bch (𝕂 := ℝ) a b - (a + b)‖ + ‖a + b‖ := norm_add_le _ _
    have h_ab_le : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    rw [hs_inner_def]
    linarith
  -- s_outer = ‖inner‖ + ‖a‖
  set s_outer : ℝ := ‖bch (𝕂 := ℝ) a b‖ + ‖a‖ with hs_outer_def
  have hs_outer_nn : 0 ≤ s_outer := by rw [hs_outer_def]; positivity
  -- s_outer ≤ s_inner + 6·s_inner² + ‖a‖ ≤ s_inner + 6·s_inner² + s_inner = 2·s_inner + 6·s_inner²
  have ha_le_si : ‖a‖ ≤ s_inner := by
    rw [hs_inner_def]; linarith [norm_nonneg b]
  have hs_outer_le : s_outer ≤ 2 * s_inner + 6 * s_inner^2 := by
    rw [hs_outer_def]
    linarith
  -- 2·s_inner + 6·s_inner² ≤ 2·s_inner + (3/2)·s_inner = (7/2)·s_inner (since s_inner ≤ 1/4)
  have hs_inner_le_quarter : s_inner ≤ 1 / 4 := le_of_lt hs_inner_lt_quarter
  have h_6si_sq_le : 6 * s_inner^2 ≤ (3/2) * s_inner := by
    nlinarith [sq_nonneg s_inner, hs_inner_nn, hs_inner_le_quarter]
  have hs_outer_le' : s_outer ≤ (7/2) * s_inner := by linarith
  -- For s_inner ≤ 120006/10^11: s_outer ≤ (7/2)·120006/10^11 < log 2
  have hsi_le_tiny : s_inner ≤ 120006 / 10^11 := by
    rw [hs_inner_eq]; exact h_inner_arg_tiny
  have hs_outer_le_tiny : s_outer ≤ (7/2) * (120006 / 10^11) := by
    have h_mul := mul_le_mul_of_nonneg_left hsi_le_tiny
                    (show (0:ℝ) ≤ 7/2 by norm_num)
    linarith [h_mul]
  have hs_outer_lt_log2 : s_outer < Real.log 2 := by
    have h1 : (7/2 : ℝ) * (120006 / 10^11) < Real.log 2 := by
      have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h2 : (7/2 : ℝ) * (120006 / 10^11) < 0.6931471803 := by norm_num
      linarith
    linarith
  -- s_outer < 1 (sub-condition for outer norm_bch_sub_add_le)
  have hs_outer_le_one : s_outer ≤ 1 := by
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith
    linarith
  have h_abs_so : |s_outer| ≤ 1 := by rw [abs_of_nonneg hs_outer_nn]; exact hs_outer_le_one
  -- Apply norm_bch_sub_add_le to outer.
  have h_outer_sum_lt : ‖bch (𝕂 := ℝ) a b‖ + ‖a‖ < Real.log 2 := by
    rw [← hs_outer_def]; exact hs_outer_lt_log2
  have h_outer_resid := norm_bch_sub_add_le (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a h_outer_sum_lt
  -- Bound 2 - e^s_outer ≥ 1/2 (similar argument).
  have h_exp_so_bnd : Real.exp s_outer ≤ 1 + s_outer + s_outer ^ 2 := by
    have habs := Real.abs_exp_sub_one_sub_id_le h_abs_so
    have := (abs_le.mp habs).2
    linarith
  have hs_outer_sq_le : s_outer ^ 2 ≤ s_outer := by
    nlinarith [hs_outer_nn, hs_outer_le_one, sq_nonneg s_outer]
  have h_exp_so_le : Real.exp s_outer ≤ 1 + 2 * s_outer := by linarith
  -- For s_outer ≤ 1/4: 2-e^s_outer ≥ 1/2.
  have hs_outer_le_quarter : s_outer ≤ 1 / 4 := by
    have : (7/2 : ℝ) * (120006 / 10^11) ≤ 1 / 4 := by norm_num
    linarith
  have h_2_sub_exp_so_pos : 2 - Real.exp s_outer ≥ 1 / 2 := by linarith
  -- 3·s_outer²/(2-e^s_outer) ≤ 6·s_outer²
  have h_resid_bnd_outer : 3 * s_outer^2 / (2 - Real.exp s_outer) ≤ 6 * s_outer^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 2 - Real.exp s_outer)]
    nlinarith [sq_nonneg s_outer, h_2_sub_exp_so_pos, hs_outer_nn]
  have h_outer_resid_le : ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a -
                             (bch (𝕂 := ℝ) a b + a)‖ ≤ 6 * s_outer^2 := by
    have h_eq_ab : 3 * (‖bch (𝕂 := ℝ) a b‖ + ‖a‖) ^ 2 /
                   (2 - Real.exp (‖bch (𝕂 := ℝ) a b‖ + ‖a‖)) =
                   3 * s_outer ^ 2 / (2 - Real.exp s_outer) := by rw [hs_outer_def]
    rw [h_eq_ab] at h_outer_resid
    linarith
  -- ‖outer‖ ≤ s_outer + 6·s_outer²
  have h_outer_le : ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a‖ ≤ s_outer + 6 * s_outer^2 := by
    have h_triangle : ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a‖ ≤
        ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a - (bch (𝕂 := ℝ) a b + a)‖ +
        ‖bch (𝕂 := ℝ) a b + a‖ := by
      have h_eq : bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a =
          (bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a - (bch (𝕂 := ℝ) a b + a)) +
          (bch (𝕂 := ℝ) a b + a) := by abel
      calc ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a‖
          = ‖(bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a - (bch (𝕂 := ℝ) a b + a)) +
              (bch (𝕂 := ℝ) a b + a)‖ := by rw [← h_eq]
        _ ≤ ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a - (bch (𝕂 := ℝ) a b + a)‖ +
            ‖bch (𝕂 := ℝ) a b + a‖ := norm_add_le _ _
    have h_sum_le : ‖bch (𝕂 := ℝ) a b + a‖ ≤ s_outer := by
      rw [hs_outer_def]; exact norm_add_le _ _
    linarith
  -- s_outer + 6·s_outer² ≤ s_outer + (3/2)·s_outer = (5/2)·s_outer
  have h_6so_sq_le : 6 * s_outer^2 ≤ (3/2) * s_outer := by
    nlinarith [sq_nonneg s_outer, hs_outer_nn, hs_outer_le_quarter]
  have h_outer_le' : ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a‖ ≤ (5/2) * s_outer := by linarith
  -- (5/2)·s_outer ≤ (5/2)·(7/2)·(120006/10^11) = 35/4 · 120006/10^11 < log 2
  have h_final : (5/2) * s_outer < Real.log 2 := by
    have h1 : (5/2 : ℝ) * s_outer ≤ (5/2 : ℝ) * ((7/2) * (120006 / 10^11)) := by
      nlinarith [hs_outer_le_tiny]
    have h2 : (5/2 : ℝ) * ((7/2) * (120006 / 10^11)) < Real.log 2 := by
      have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hb : (5/2 : ℝ) * ((7/2) * (120006 / 10^11)) < 0.6931471803 := by norm_num
      linarith
    linarith
  -- The goal expression matches `‖bch ℝ (bch ℝ a b) a‖`.
  have h_goal_eq : ‖bch (𝕂 := ℝ)
      (bch (𝕂 := ℝ)
        ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))
        (strangBlock_log ℝ A B (1 - 4 * p) τ))
      ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))‖ =
      ‖bch (𝕂 := ℝ) (bch (𝕂 := ℝ) a b) a‖ := by rw [ha_def, hb_def]
  rw [h_goal_eq]
  linarith

/-! ### Foundational bounds for τ⁶ assembly

A handful of `private` helpers that establish polynomial bounds on the
norm-quantities appearing in `suzuki5_bch_sub_R5_RHS` (the under-regime
bound), in terms of `pn = ‖p‖+1`, `qn = ‖1-4p‖+1`, `s = ‖A‖+‖B‖+1`.

For `‖τ‖ < 1/(10¹¹·pn·qn·s)`:
* `‖(p·τ)·A‖ + ‖(p·τ)·B‖ ≤ pn·s·‖τ‖`
* `‖((1-4p)·τ)·A‖ + ‖((1-4p)·τ)·B‖ ≤ qn·s·‖τ‖`
* `‖(4·p·τ)·(A+B)‖ ≤ 4·pn·s·‖τ‖`
* `‖((1-4p)·τ)·(A+B)‖ ≤ qn·s·‖τ‖`
* per-block residual `D` ≤ `5·10⁸·pn⁵·qn⁵·s⁵·‖τ‖³`

These feed into the per-term bounds for the τ⁶ assembly. -/

set_option maxHeartbeats 2000000 in
/-- Per-block residual norm bound: combining both blocks gives
`D ≤ 5·10⁸·pn⁵·qn⁵·s⁵·‖τ‖³`. -/
private lemma D_bound_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    ‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
      ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
        (((1 - 4 * p) * τ : ℝ)) • (A + B)‖ ≤
      5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  -- Regime hypotheses for slice 4 bound.
  have hp_reg := p_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hAB_le hτ_lt
  have hq_reg := q_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hq_le hAB_le hτ_lt
  -- Apply the slice 4 bound: ‖sb_log - (cτ)·(A+B)‖ ≤ η^3 + 10^7·η^5.
  have hp_resid := norm_strangBlock_log_sub_linear_le (𝕂 := ℝ) A B p τ hp_reg
  have hq_resid := norm_strangBlock_log_sub_linear_le (𝕂 := ℝ) A B (1 - 4 * p) τ hq_reg
  -- η_p = ‖p·τ‖·(‖A‖+‖B‖) ≤ pn·s·‖τ‖
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hηp_le : ‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    rw [hpτ_norm]
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hp_le; positivity
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = pn * s * ‖τ‖ := by ring
  have hηq_le : ‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    rw [hqτ_norm]
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hq_le; positivity
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = qn * s * ‖τ‖ := by ring
  -- Bound η_p^3, η_p^5 by polynomials in pn, s, |τ|.
  have hηp_nn : 0 ≤ ‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖) := by positivity
  have hηq_nn : 0 ≤ ‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖) := by positivity
  have hpnst_nn : 0 ≤ pn * s * ‖τ‖ := by positivity
  have hqnst_nn : 0 ≤ qn * s * ‖τ‖ := by positivity
  -- Derive ‖τ‖ ≤ 1.
  have h_pqs_ge : (1 : ℝ) ≤ pn * qn * s := by
    have : (1 : ℝ) ≤ pn * qn := by nlinarith
    nlinarith
  have h11pqs_ge : (10^11 : ℝ) ≤ 10^11 * pn * qn * s := by nlinarith
  have hδ_le_one : 1 / (10^11 * pn * qn * s) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 10^11 * pn * qn * s := by linarith
    have h2 : (0 : ℝ) < 10^11 * pn * qn * s := by linarith
    calc 1 / (10^11 * pn * qn * s) ≤ 1 / 1 :=
          one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h1
      _ = 1 := by norm_num
  have hτ_le_one : ‖τ‖ ≤ 1 := by linarith
  -- Bounds on η^3, η^5 via pow_le_pow_left₀ + |τ|^5 ≤ |τ|^3.
  have hτ5_le_3 : ‖τ‖ ^ 5 ≤ ‖τ‖ ^ 3 :=
    pow_le_pow_of_le_one hτ_nn hτ_le_one (by norm_num : 3 ≤ 5)
  have hτ3_nn : (0 : ℝ) ≤ ‖τ‖ ^ 3 := by positivity
  -- p-block residual bound: η_p^3 + 10^7·η_p^5 ≤ (1+10^7)·pn^5·s^5·|τ|^3
  have hp_resid_pol :
      (‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 3 +
        10000000 * (‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 5 ≤
      (1 + 10000000) * pn^5 * s^5 * ‖τ‖^3 := by
    have h_pow3 : (‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 3 ≤ (pn * s * ‖τ‖) ^ 3 :=
      pow_le_pow_left₀ hηp_nn hηp_le 3
    have h_pow5 : (‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 5 ≤ (pn * s * ‖τ‖) ^ 5 :=
      pow_le_pow_left₀ hηp_nn hηp_le 5
    have hexp3 : (pn * s * ‖τ‖)^3 = pn^3 * s^3 * ‖τ‖^3 := by ring
    have hexp5 : (pn * s * ‖τ‖)^5 = pn^5 * s^5 * ‖τ‖^5 := by ring
    have hpn3_le_5 : pn^3 ≤ pn^5 := pow_le_pow_right₀ hpn_ge (by norm_num : 3 ≤ 5)
    have hs3_le_5 : s^3 ≤ s^5 := pow_le_pow_right₀ hs_ge (by norm_num : 3 ≤ 5)
    have h_pn5s5_nn : 0 ≤ pn^5 * s^5 := by positivity
    calc (‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 3 +
          10000000 * (‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 5
        ≤ (pn * s * ‖τ‖) ^ 3 + 10000000 * (pn * s * ‖τ‖) ^ 5 := by
          have h10nn : (0:ℝ) ≤ 10000000 := by norm_num
          linarith [mul_le_mul_of_nonneg_left h_pow5 h10nn]
      _ = pn^3 * s^3 * ‖τ‖^3 + 10000000 * (pn^5 * s^5 * ‖τ‖^5) := by rw [hexp3, hexp5]
      _ ≤ pn^5 * s^5 * ‖τ‖^3 + 10000000 * (pn^5 * s^5 * ‖τ‖^3) := by
          have h1 : pn^3 * s^3 * ‖τ‖^3 ≤ pn^5 * s^5 * ‖τ‖^3 := by
            have ha : pn^3 * s^3 ≤ pn^5 * s^5 := by
              have hh1 : pn^3 * s^3 ≤ pn^5 * s^3 :=
                mul_le_mul_of_nonneg_right hpn3_le_5 (by positivity)
              have hh2 : pn^5 * s^3 ≤ pn^5 * s^5 :=
                mul_le_mul_of_nonneg_left hs3_le_5 (by positivity)
              linarith
            exact mul_le_mul_of_nonneg_right ha hτ3_nn
          have h2 : 10000000 * (pn^5 * s^5 * ‖τ‖^5) ≤ 10000000 * (pn^5 * s^5 * ‖τ‖^3) := by
            have hh : pn^5 * s^5 * ‖τ‖^5 ≤ pn^5 * s^5 * ‖τ‖^3 :=
              mul_le_mul_of_nonneg_left hτ5_le_3 h_pn5s5_nn
            linarith
          linarith
      _ = (1 + 10000000) * (pn^5 * s^5 * ‖τ‖^3) := by ring
      _ = (1 + 10000000) * pn^5 * s^5 * ‖τ‖^3 := by ring
  -- q-block residual bound (analogous)
  have hq_resid_pol :
      (‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 3 +
        10000000 * (‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 5 ≤
      (1 + 10000000) * qn^5 * s^5 * ‖τ‖^3 := by
    have h_pow3 : (‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 3 ≤ (qn * s * ‖τ‖) ^ 3 :=
      pow_le_pow_left₀ hηq_nn hηq_le 3
    have h_pow5 : (‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 5 ≤ (qn * s * ‖τ‖) ^ 5 :=
      pow_le_pow_left₀ hηq_nn hηq_le 5
    have hexp3 : (qn * s * ‖τ‖)^3 = qn^3 * s^3 * ‖τ‖^3 := by ring
    have hexp5 : (qn * s * ‖τ‖)^5 = qn^5 * s^5 * ‖τ‖^5 := by ring
    have hqn3_le_5 : qn^3 ≤ qn^5 := pow_le_pow_right₀ hqn_ge (by norm_num : 3 ≤ 5)
    have hs3_le_5 : s^3 ≤ s^5 := pow_le_pow_right₀ hs_ge (by norm_num : 3 ≤ 5)
    have h_qn5s5_nn : 0 ≤ qn^5 * s^5 := by positivity
    calc (‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 3 +
          10000000 * (‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ^ 5
        ≤ (qn * s * ‖τ‖) ^ 3 + 10000000 * (qn * s * ‖τ‖) ^ 5 := by
          have h10nn : (0:ℝ) ≤ 10000000 := by norm_num
          linarith [mul_le_mul_of_nonneg_left h_pow5 h10nn]
      _ = qn^3 * s^3 * ‖τ‖^3 + 10000000 * (qn^5 * s^5 * ‖τ‖^5) := by rw [hexp3, hexp5]
      _ ≤ qn^5 * s^5 * ‖τ‖^3 + 10000000 * (qn^5 * s^5 * ‖τ‖^3) := by
          have h1 : qn^3 * s^3 * ‖τ‖^3 ≤ qn^5 * s^5 * ‖τ‖^3 := by
            have ha : qn^3 * s^3 ≤ qn^5 * s^5 := by
              have hh1 : qn^3 * s^3 ≤ qn^5 * s^3 :=
                mul_le_mul_of_nonneg_right hqn3_le_5 (by positivity)
              have hh2 : qn^5 * s^3 ≤ qn^5 * s^5 :=
                mul_le_mul_of_nonneg_left hs3_le_5 (by positivity)
              linarith
            exact mul_le_mul_of_nonneg_right ha hτ3_nn
          have h2 : 10000000 * (qn^5 * s^5 * ‖τ‖^5) ≤ 10000000 * (qn^5 * s^5 * ‖τ‖^3) := by
            have hh : qn^5 * s^5 * ‖τ‖^5 ≤ qn^5 * s^5 * ‖τ‖^3 :=
              mul_le_mul_of_nonneg_left hτ5_le_3 h_qn5s5_nn
            linarith
          linarith
      _ = (1 + 10000000) * (qn^5 * s^5 * ‖τ‖^3) := by ring
      _ = (1 + 10000000) * qn^5 * s^5 * ‖τ‖^3 := by ring
  -- Now bound ‖4·X - (4pτ)·(A+B)‖ = 4·‖X - (pτ)·(A+B)‖.
  have h4_eq : (4 * p * τ : ℝ) = 4 * (p * τ) := by ring
  have hsmul_decomp :
      (4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B) =
        (4 : ℝ) • (strangBlock_log ℝ A B p τ - (p * τ : ℝ) • (A + B)) := by
    rw [h4_eq]
    rw [show (4 * (p * τ) : ℝ) • (A + B) = (4 : ℝ) • ((p * τ : ℝ) • (A + B)) from by
      rw [smul_smul]]
    rw [smul_sub]
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have h4smul_eq :
      ‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ =
      4 * ‖strangBlock_log ℝ A B p τ - (p * τ : ℝ) • (A + B)‖ := by
    rw [hsmul_decomp, norm_smul, h4_norm]
  -- Apply 4·(η_p^3 + 10^7·η_p^5) ≤ 4·(1+10^7)·pn^5·s^5·|τ|^3
  have h_step_p : ‖strangBlock_log ℝ A B p τ - (p * τ : ℝ) • (A + B)‖ ≤
                  (1 + 10000000) * pn^5 * s^5 * ‖τ‖^3 := by
    linarith [hp_resid, hp_resid_pol]
  have hp_resid_4 :
      ‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ ≤
        4 * ((1 + 10000000) * pn^5 * s^5 * ‖τ‖^3) := by
    rw [h4smul_eq]
    exact mul_le_mul_of_nonneg_left h_step_p (by norm_num : (0:ℝ) ≤ 4)
  -- q-block residual bound (analogous, no factor of 4)
  have hq_resid_bnd :
      ‖strangBlock_log ℝ A B (1 - 4 * p) τ - (((1 - 4 * p) * τ : ℝ)) • (A + B)‖ ≤
        (1 + 10000000) * qn^5 * s^5 * ‖τ‖^3 := by linarith [hq_resid, hq_resid_pol]
  -- Combine: 4·(1+10⁷)·pn⁵·s⁵·|τ|³ + (1+10⁷)·qn⁵·s⁵·|τ|³ ≤ 5·10⁸·pn⁵·qn⁵·s⁵·|τ|³
  have h_qn5_ge : (1 : ℝ) ≤ qn^5 := one_le_pow₀ hqn_ge
  have h_pn5_ge : (1 : ℝ) ≤ pn^5 := one_le_pow₀ hpn_ge
  have h_pn5_nn : (0 : ℝ) ≤ pn^5 := by positivity
  have h_qn5_nn : (0 : ℝ) ≤ qn^5 := by positivity
  have hp5_le : pn^5 ≤ pn^5 * qn^5 := by
    have := mul_le_mul_of_nonneg_left h_qn5_ge h_pn5_nn
    linarith
  have hq5_le : qn^5 ≤ pn^5 * qn^5 := by
    have := mul_le_mul_of_nonneg_right h_pn5_ge h_qn5_nn
    linarith
  have hs5_τ3_nn : 0 ≤ s^5 * ‖τ‖^3 := by positivity
  have h_combine : 4 * ((1 + 10000000) * pn^5 * s^5 * ‖τ‖^3) +
                   (1 + 10000000) * qn^5 * s^5 * ‖τ‖^3 ≤
                   5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3 := by
    -- Use pn^5 ≤ pn^5·qn^5 and qn^5 ≤ pn^5·qn^5 to bound everything by pn^5·qn^5.
    have h_a : pn^5 * s^5 * ‖τ‖^3 ≤ pn^5 * qn^5 * s^5 * ‖τ‖^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp5_le (by positivity : (0:ℝ) ≤ s^5))
        (by positivity : (0:ℝ) ≤ ‖τ‖^3)
    have h_b : qn^5 * s^5 * ‖τ‖^3 ≤ pn^5 * qn^5 * s^5 * ‖τ‖^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq5_le (by positivity : (0:ℝ) ≤ s^5))
        (by positivity : (0:ℝ) ≤ ‖τ‖^3)
    have hpq5s5τ3_nn : 0 ≤ pn^5 * qn^5 * s^5 * ‖τ‖^3 := by positivity
    nlinarith [h_a, h_b, hpq5s5τ3_nn]
  linarith [hp_resid_4, hq_resid_bnd, h_combine]

/-! ### Per-term polynomial bounds for `suzuki5_bch_sub_R5_RHS`

The under-regime bound is a sum of 7 summands (T1a, T1b, T1c, T2a, T2b, T2c, T3)
in `suzuki5_bch_sub_R5_RHS`. Each is bounded by an explicit polynomial in
`pn`, `qn`, `s` times `‖τ‖^6`. The polynomial helpers below isolate these
bounds so the kernel can typecheck them independently. -/

set_option maxHeartbeats 2000000 in
/-- T1 bound: bounds T1a + T1b + T1c in `suzuki5_bch_sub_R5_RHS`. -/
private lemma RHS_T1_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    4 * (20000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 7) +
        20000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 7 +
        20000000000 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 7 ≤
      (4 * 10^9 * pn^7 * s^7 + 10^9 * qn^7 * s^7 +
       10^9 * 40002^7 * (4 * pn + qn)^7 * s^7) * ‖τ‖^6 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  -- Derive ‖τ‖ ≤ 1 from the regime hypothesis.
  have h_pqs_ge : (1 : ℝ) ≤ pn * qn * s := by
    have : (1 : ℝ) ≤ pn * qn := by nlinarith
    nlinarith
  have h11pqs_ge : (1 : ℝ) ≤ 10^11 * pn * qn * s := by nlinarith
  have hδ_le_one : 1 / (10^11 * pn * qn * s) ≤ 1 := by
    have h2 : (0 : ℝ) < 10^11 * pn * qn * s := by linarith
    calc 1 / (10^11 * pn * qn * s) ≤ 1 / 1 :=
          one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h11pqs_ge
      _ = 1 := by norm_num
  have hτ_le_one : ‖τ‖ ≤ 1 := by linarith
  have hτ7_le_6 : ‖τ‖ ^ 7 ≤ ‖τ‖ ^ 6 :=
    pow_le_pow_of_le_one hτ_nn hτ_le_one (by norm_num : 6 ≤ 7)
  -- Tighter τ bound (from regime): ‖τ‖ ≤ 1/20. Used to absorb the 20×
  -- factor between LHS constant 2·10^10 and h_chain RHS constants in {4·10^9, 10^9}.
  have h20pqs_ge : (20 : ℝ) ≤ 10^11 * pn * qn * s := by nlinarith
  have hδ_le_1_20 : 1 / (10^11 * pn * qn * s) ≤ 1 / 20 := by
    have h2 : (0 : ℝ) < 10^11 * pn * qn * s := by linarith
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 20) h20pqs_ge
  have hτ_le_1_20 : ‖τ‖ ≤ 1 / 20 := by linarith
  -- Norm equalities.
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have hsmul_pτA : ‖(p * τ) • A‖ = ‖(p * τ : ℝ)‖ * ‖A‖ := norm_smul _ _
  have hsmul_pτB : ‖(p * τ) • B‖ = ‖(p * τ : ℝ)‖ * ‖B‖ := norm_smul _ _
  have hsmul_qτA : ‖((1 - 4 * p) * τ) • A‖ = ‖((1 - 4 * p) * τ : ℝ)‖ * ‖A‖ := norm_smul _ _
  have hsmul_qτB : ‖((1 - 4 * p) * τ) • B‖ = ‖((1 - 4 * p) * τ : ℝ)‖ * ‖B‖ := norm_smul _ _
  have hηp_eq : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ = ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [hsmul_pτA, hsmul_pτB, hpτ_norm]; ring
  have hηq_eq : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ =
                ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [hsmul_qτA, hsmul_qτB, hqτ_norm]; ring
  -- η_p, η_q bounds.
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hηp_le : ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hp_le; positivity
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = pn * s * ‖τ‖ := by ring
  have hηq_le : ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hq_le; positivity
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = qn * s * ‖τ‖ := by ring
  have hηp_nn : 0 ≤ ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
  have hηq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
  have hpnst_nn : 0 ≤ pn * s * ‖τ‖ := by positivity
  have hqnst_nn : 0 ≤ qn * s * ‖τ‖ := by positivity
  -- Strang block linear bounds (need η_p, η_q < 1/4 hypothesis).
  have hp_reg := p_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hAB_le hτ_lt
  have hq_reg := q_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hq_le hAB_le hτ_lt
  have hsbp := norm_strangBlock_log_linear (𝕂 := ℝ) A B p τ hp_reg
  have hsbq := norm_strangBlock_log_linear (𝕂 := ℝ) A B (1 - 4 * p) τ hq_reg
  have hsbp_bnd : ‖strangBlock_log ℝ A B p τ‖ ≤ 40002 * (pn * s * ‖τ‖) := by
    have h1 : 40002 * (‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ≤ 40002 * (pn * s * ‖τ‖) := by
      have : ‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by rw [hpτ_norm]; exact hηp_le
      linarith
    linarith
  have hsbq_bnd : ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤ 40002 * (qn * s * ‖τ‖) := by
    have h1 : 40002 * (‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖)) ≤ 40002 * (qn * s * ‖τ‖) := by
      have : ‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by rw [hqτ_norm]; exact hηq_le
      linarith
    linarith
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have h4smul : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ = 4 * ‖strangBlock_log ℝ A B p τ‖ := by
    rw [norm_smul, h4_norm]
  have h4sbp_bnd : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ ≤ 4 * (40002 * (pn * s * ‖τ‖)) := by
    rw [h4smul]
    exact mul_le_mul_of_nonneg_left hsbp_bnd (by norm_num : (0:ℝ) ≤ 4)
  have hL_bnd : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤
                40002 * (4 * pn + qn) * s * ‖τ‖ := by
    have heq : 4 * (40002 * (pn * s * ‖τ‖)) + 40002 * (qn * s * ‖τ‖) =
               40002 * (4 * pn + qn) * s * ‖τ‖ := by ring
    linarith [h4sbp_bnd, hsbq_bnd]
  have hL_nn : 0 ≤ ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                   ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ := by positivity
  -- Term 1a bound.
  have hT1a : 4 * (20000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 7) ≤
              (4 * 10^9 * pn^7 * s^7) * ‖τ‖^6 := by
    rw [hηp_eq]
    have h_pow7 : (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^7 ≤ (pn * s * ‖τ‖)^7 :=
      pow_le_pow_left₀ hηp_nn hηp_le 7
    have h_pow7_eq : (pn * s * ‖τ‖)^7 = pn^7 * s^7 * ‖τ‖^7 := by ring
    have h_τ_step : pn^7 * s^7 * ‖τ‖^7 ≤ pn^7 * s^7 * ‖τ‖^6 :=
      mul_le_mul_of_nonneg_left hτ7_le_6 (by positivity)
    have h_pre : 4 * (20000000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^7) ≤
                 4 * (20000000000 * (pn * s * ‖τ‖)^7) := by
      have h_step : (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^7 ≤ (pn * s * ‖τ‖)^7 := h_pow7
      have h_step2 : 20000000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^7 ≤
                     20000000000 * (pn * s * ‖τ‖)^7 :=
        mul_le_mul_of_nonneg_left h_step (by norm_num)
      linarith
    have h_chain : 4 * (20000000000 * (pn * s * ‖τ‖)^7) =
                   (8 * 10^10 * pn^7 * s^7) * ‖τ‖^7 := by rw [h_pow7_eq]; ring
    -- τ^7 = τ^6·τ ≤ τ^6·(1/20), giving 8·10^10·τ^6·(1/20) = 4·10^9·τ^6.
    have h_τ_step : (8 * 10^10 * pn^7 * s^7) * ‖τ‖^7 ≤
                    (4 * 10^9 * pn^7 * s^7) * ‖τ‖^6 := by
      have hτ6_nn : 0 ≤ ‖τ‖ ^ 6 := pow_nonneg hτ_nn 6
      have hτ7_eq : ‖τ‖ ^ 7 = ‖τ‖ ^ 6 * ‖τ‖ := by ring
      rw [hτ7_eq]
      calc (8 * 10^10 * pn^7 * s^7) * (‖τ‖^6 * ‖τ‖)
          = (8 * 10^10 * pn^7 * s^7 * ‖τ‖^6) * ‖τ‖ := by ring
        _ ≤ (8 * 10^10 * pn^7 * s^7 * ‖τ‖^6) * (1/20) := by
            apply mul_le_mul_of_nonneg_left hτ_le_1_20
            positivity
        _ = (4 * 10^9 * pn^7 * s^7) * ‖τ‖^6 := by ring
    linarith [h_pre, h_chain, h_τ_step]
  -- Term 1b bound.
  have hT1b : 20000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 7 ≤
              (10^9 * qn^7 * s^7) * ‖τ‖^6 := by
    rw [hηq_eq]
    have h_pow7 : (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^7 ≤ (qn * s * ‖τ‖)^7 :=
      pow_le_pow_left₀ hηq_nn hηq_le 7
    have h_pow7_eq : (qn * s * ‖τ‖)^7 = qn^7 * s^7 * ‖τ‖^7 := by ring
    have h_pre : 20000000000 * (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^7 ≤
                 20000000000 * (qn * s * ‖τ‖)^7 :=
      mul_le_mul_of_nonneg_left h_pow7 (by norm_num)
    have h_chain : 20000000000 * (qn * s * ‖τ‖)^7 = (2 * 10^10 * qn^7 * s^7) * ‖τ‖^7 := by
      rw [h_pow7_eq]; ring
    -- 2·10^10·τ^7 ≤ 2·10^10·τ^6·(1/20) = 10^9·τ^6.
    have h_τ_step : (2 * 10^10 * qn^7 * s^7) * ‖τ‖^7 ≤
                    (10^9 * qn^7 * s^7) * ‖τ‖^6 := by
      have hτ6_nn : 0 ≤ ‖τ‖ ^ 6 := pow_nonneg hτ_nn 6
      have hτ7_eq : ‖τ‖ ^ 7 = ‖τ‖ ^ 6 * ‖τ‖ := by ring
      rw [hτ7_eq]
      calc (2 * 10^10 * qn^7 * s^7) * (‖τ‖^6 * ‖τ‖)
          = (2 * 10^10 * qn^7 * s^7 * ‖τ‖^6) * ‖τ‖ := by ring
        _ ≤ (2 * 10^10 * qn^7 * s^7 * ‖τ‖^6) * (1/20) := by
            apply mul_le_mul_of_nonneg_left hτ_le_1_20
            positivity
        _ = (10^9 * qn^7 * s^7) * ‖τ‖^6 := by ring
    linarith [h_pre, h_chain, h_τ_step]
  -- Term 1c bound.
  have hT1c : 20000000000 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 7 ≤
              (10^9 * 40002^7 * (4 * pn + qn)^7 * s^7) * ‖τ‖^6 := by
    have h_pow7 : (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                   ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^7 ≤
                  (40002 * (4 * pn + qn) * s * ‖τ‖)^7 :=
      pow_le_pow_left₀ hL_nn hL_bnd 7
    have h_pow7_eq : (40002 * (4 * pn + qn) * s * ‖τ‖)^7 =
                     40002^7 * (4 * pn + qn)^7 * s^7 * ‖τ‖^7 := by ring
    have h_pre : 20000000000 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                               ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^7 ≤
                 20000000000 * (40002 * (4 * pn + qn) * s * ‖τ‖)^7 :=
      mul_le_mul_of_nonneg_left h_pow7 (by norm_num)
    have h_chain : 20000000000 * (40002 * (4 * pn + qn) * s * ‖τ‖)^7 =
                   (2 * 10^10 * 40002^7 * (4 * pn + qn)^7 * s^7) * ‖τ‖^7 := by
      rw [h_pow7_eq]; ring
    -- 2·10^10·τ^7 ≤ 2·10^10·τ^6·(1/20) = 10^9·τ^6.
    have h_τ_step : (2 * 10^10 * 40002^7 * (4 * pn + qn)^7 * s^7) * ‖τ‖^7 ≤
                    (10^9 * 40002^7 * (4 * pn + qn)^7 * s^7) * ‖τ‖^6 := by
      have hτ6_nn : 0 ≤ ‖τ‖ ^ 6 := pow_nonneg hτ_nn 6
      have h4p_nn : 0 ≤ 4 * pn + qn := by linarith
      have h4p_pow_nn : 0 ≤ (4 * pn + qn)^7 := pow_nonneg h4p_nn 7
      have hτ7_eq : ‖τ‖ ^ 7 = ‖τ‖ ^ 6 * ‖τ‖ := by ring
      rw [hτ7_eq]
      calc (2 * 10^10 * 40002^7 * (4 * pn + qn)^7 * s^7) * (‖τ‖^6 * ‖τ‖)
          = (2 * 10^10 * 40002^7 * (4 * pn + qn)^7 * s^7 * ‖τ‖^6) * ‖τ‖ := by ring
        _ ≤ (2 * 10^10 * 40002^7 * (4 * pn + qn)^7 * s^7 * ‖τ‖^6) * (1/20) := by
            apply mul_le_mul_of_nonneg_left hτ_le_1_20
            positivity
        _ = (10^9 * 40002^7 * (4 * pn + qn)^7 * s^7) * ‖τ‖^6 := by ring
    linarith [h_pre, h_chain, h_τ_step]
  linarith [hT1a, hT1b, hT1c]

/-- Helper: derive `‖τ‖ ≤ 1` from the regime hypothesis. -/
private lemma tau_le_one_aux (τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) : ‖τ‖ ≤ 1 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have h_pqs_ge : (1 : ℝ) ≤ pn * qn * s := by
    have : (1 : ℝ) ≤ pn * qn := by nlinarith
    nlinarith
  have h11pqs_ge : (1 : ℝ) ≤ 10^11 * pn * qn * s := by nlinarith
  have hδ_le_one : 1 / (10^11 * pn * qn * s) ≤ 1 := by
    have h2 : (0 : ℝ) < 10^11 * pn * qn * s := by linarith
    calc 1 / (10^11 * pn * qn * s) ≤ 1 / 1 :=
          one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h11pqs_ge
      _ = 1 := by norm_num
  linarith

set_option maxHeartbeats 2000000 in
/-- T2a bound: `(3/2)·N·D² ≤ K_T2a·‖τ‖⁶`. -/
private lemma RHS_T2a_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    (3 / 2 : ℝ) *
        ((‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖) *
         (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
          ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
            (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2) ≤
      (2 * 10^18 * pn^11 * qn^11 * s^11) * ‖τ‖^6 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hτ_le_one : ‖τ‖ ≤ 1 := tau_le_one_aux τ pn qn s hpn_ge hqn_ge hs_ge hτ_lt
  have hτ7_le_6 : ‖τ‖ ^ 7 ≤ ‖τ‖ ^ 6 :=
    pow_le_pow_of_le_one hτ_nn hτ_le_one (by norm_num : 6 ≤ 7)
  -- Bound N ≤ 5·pn·qn·s·|τ|.
  have hAB_norm_le : ‖A + B‖ ≤ s := le_trans (norm_add_le _ _) hAB_le
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have h4pτ_eq : (4 * p * τ : ℝ) = 4 * (p * τ) := by ring
  have h4pτ_norm : ‖(4 * p * τ : ℝ)‖ = 4 * ‖p‖ * ‖τ‖ := by
    rw [h4pτ_eq, norm_mul, h4_norm, norm_mul]; ring
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have h4pτAB_le : ‖((4 * p * τ : ℝ)) • (A + B)‖ ≤ 4 * pn * s * ‖τ‖ := by
    rw [norm_smul, h4pτ_norm]
    calc 4 * ‖p‖ * ‖τ‖ * ‖A + B‖
        = (4 * ‖p‖) * (‖τ‖ * ‖A + B‖) := by ring
      _ ≤ (4 * pn) * (‖τ‖ * ‖A + B‖) := by
          apply mul_le_mul_of_nonneg_right (by linarith); positivity
      _ = 4 * pn * ‖τ‖ * ‖A + B‖ := by ring
      _ ≤ 4 * pn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_norm_le; positivity
      _ = 4 * pn * s * ‖τ‖ := by ring
  have hqτAB_le : ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ ≤ qn * s * ‖τ‖ := by
    rw [norm_smul, hqτ_norm]
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * ‖A + B‖
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * ‖A + B‖) := by ring
      _ ≤ qn * (‖τ‖ * ‖A + B‖) := by
          apply mul_le_mul_of_nonneg_right hq_le; positivity
      _ = qn * ‖τ‖ * ‖A + B‖ := by ring
      _ ≤ qn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_norm_le; positivity
      _ = qn * s * ‖τ‖ := by ring
  have hN_nn : 0 ≤ ‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ := by
    positivity
  have hN_le' : ‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ ≤
                5 * pn * qn * s * ‖τ‖ := by
    have h4pq_le : 4 * pn + qn ≤ 5 * pn * qn := by nlinarith
    have hsτ_nn : 0 ≤ s * ‖τ‖ := by positivity
    have h_step : 4 * pn * s * ‖τ‖ + qn * s * ‖τ‖ = (4 * pn + qn) * s * ‖τ‖ := by ring
    have hh : (4 * pn + qn) * s * ‖τ‖ ≤ 5 * pn * qn * s * ‖τ‖ := by
      have : (4 * pn + qn) * (s * ‖τ‖) ≤ (5 * pn * qn) * (s * ‖τ‖) :=
        mul_le_mul_of_nonneg_right h4pq_le hsτ_nn
      linarith
    linarith [h4pτAB_le, hqτAB_le]
  -- Bound D via D_bound_aux.
  have hD_le := D_bound_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hD_nn : 0 ≤ ‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                   ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                     (((1 - 4 * p) * τ : ℝ)) • (A + B)‖ := by positivity
  -- D² bound.
  have hD2_le :
      (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
          (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2 ≤
      (5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3)^2 :=
    pow_le_pow_left₀ hD_nn hD_le 2
  have hD2_eq : (5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3)^2 =
                25 * 10^16 * pn^10 * qn^10 * s^10 * ‖τ‖^6 := by ring
  -- N · D^2
  have h_step1 :
      (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖) *
      (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
          (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2 ≤
      (5 * pn * qn * s * ‖τ‖) * (25 * 10^16 * pn^10 * qn^10 * s^10 * ‖τ‖^6) := by
    have hD2_nn : 0 ≤ (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                       ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                         (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2 := by positivity
    have h5pqsn_nn : 0 ≤ 5 * pn * qn * s * ‖τ‖ := by positivity
    have hsq_pol_le : (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                         ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                           (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2 ≤
                      25 * 10^16 * pn^10 * qn^10 * s^10 * ‖τ‖^6 := by
      have := hD2_le
      linarith [hD2_eq]
    calc (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖) *
         (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
           ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
             (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2
        ≤ (5 * pn * qn * s * ‖τ‖) *
          (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
              (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hN_le' hD2_nn
      _ ≤ (5 * pn * qn * s * ‖τ‖) * (25 * 10^16 * pn^10 * qn^10 * s^10 * ‖τ‖^6) :=
          mul_le_mul_of_nonneg_left hsq_pol_le h5pqsn_nn
  have h_chain : (5 * pn * qn * s * ‖τ‖) * (25 * 10^16 * pn^10 * qn^10 * s^10 * ‖τ‖^6) =
                 (125 * 10^16 * pn^11 * qn^11 * s^11) * ‖τ‖^7 := by ring
  -- Multiply by (3/2)
  have h_step2 : (3 / 2 : ℝ) *
      ((‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖) *
       (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
          (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 2) ≤
      (3 / 2 : ℝ) * ((5 * pn * qn * s * ‖τ‖) *
        (25 * 10^16 * pn^10 * qn^10 * s^10 * ‖τ‖^6)) :=
    mul_le_mul_of_nonneg_left h_step1 (by norm_num : (0:ℝ) ≤ 3/2)
  -- Compose to K·|τ|^7 ≤ K·|τ|^6
  have h_final_eq : (3 / 2 : ℝ) * ((5 * pn * qn * s * ‖τ‖) *
                    (25 * 10^16 * pn^10 * qn^10 * s^10 * ‖τ‖^6)) =
                    ((3 / 2 : ℝ) * 125 * 10^16 * pn^11 * qn^11 * s^11) * ‖τ‖^7 := by ring
  have h_τ7_to_6 : ((3 / 2 : ℝ) * 125 * 10^16 * pn^11 * qn^11 * s^11) * ‖τ‖^7 ≤
                   ((3 / 2 : ℝ) * 125 * 10^16 * pn^11 * qn^11 * s^11) * ‖τ‖^6 :=
    mul_le_mul_of_nonneg_left hτ7_le_6 (by positivity)
  have h_const_lift : ((3 / 2 : ℝ) * 125 * 10^16 * pn^11 * qn^11 * s^11) * ‖τ‖^6 ≤
                      (2 * 10^18 * pn^11 * qn^11 * s^11) * ‖τ‖^6 := by
    have hpqsτ_nn : 0 ≤ pn^11 * qn^11 * s^11 * ‖τ‖^6 := by positivity
    have h_c_le : ((3 / 2 : ℝ) * 125 * 10^16 : ℝ) ≤ 2 * 10^18 := by norm_num
    nlinarith [h_c_le, hpqsτ_nn]
  linarith [h_step2, h_final_eq, h_τ7_to_6, h_const_lift]

set_option maxHeartbeats 1000000 in
/-- T2b bound: `(1/2)·D³ ≤ K_T2b·‖τ‖⁶`. -/
private lemma RHS_T2b_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    (1 / 2 : ℝ) *
        (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
         ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
           (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 3 ≤
      (10^26 * pn^15 * qn^15 * s^15) * ‖τ‖^6 := by
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hτ_le_one : ‖τ‖ ≤ 1 := tau_le_one_aux τ pn qn s hpn_ge hqn_ge hs_ge hτ_lt
  have hτ9_le_6 : ‖τ‖ ^ 9 ≤ ‖τ‖ ^ 6 :=
    pow_le_pow_of_le_one hτ_nn hτ_le_one (by norm_num : 6 ≤ 9)
  have hD_le := D_bound_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hD_nn : 0 ≤ ‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                   ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                     (((1 - 4 * p) * τ : ℝ)) • (A + B)‖ := by positivity
  have hD3_le :
      (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
          (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 3 ≤
      (5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3)^3 :=
    pow_le_pow_left₀ hD_nn hD_le 3
  have hD3_eq : (5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3)^3 =
                125 * 10^24 * pn^15 * qn^15 * s^15 * ‖τ‖^9 := by ring
  have hD3_pol : (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                  ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                    (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 3 ≤
                 125 * 10^24 * pn^15 * qn^15 * s^15 * ‖τ‖^9 := by linarith
  have h_step : (1 / 2 : ℝ) *
                (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                 ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                   (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ^ 3 ≤
                (1 / 2 : ℝ) * (125 * 10^24 * pn^15 * qn^15 * s^15 * ‖τ‖^9) :=
    mul_le_mul_of_nonneg_left hD3_pol (by norm_num)
  have h_eq : (1 / 2 : ℝ) * (125 * 10^24 * pn^15 * qn^15 * s^15 * ‖τ‖^9) =
              ((1 / 2 : ℝ) * 125 * 10^24 * pn^15 * qn^15 * s^15) * ‖τ‖^9 := by ring
  have h_τ_step : ((1 / 2 : ℝ) * 125 * 10^24 * pn^15 * qn^15 * s^15) * ‖τ‖^9 ≤
                  ((1 / 2 : ℝ) * 125 * 10^24 * pn^15 * qn^15 * s^15) * ‖τ‖^6 :=
    mul_le_mul_of_nonneg_left hτ9_le_6 (by positivity)
  have h_c_step : ((1 / 2 : ℝ) * 125 * 10^24 * pn^15 * qn^15 * s^15) * ‖τ‖^6 ≤
                  (10^26 * pn^15 * qn^15 * s^15) * ‖τ‖^6 := by
    have hnn : 0 ≤ pn^15 * qn^15 * s^15 * ‖τ‖^6 := by positivity
    have h_c_le : ((1 / 2 : ℝ) * 125 * 10^24 : ℝ) ≤ 10^26 := by norm_num
    nlinarith [h_c_le, hnn]
  linarith [h_step, h_eq, h_τ_step, h_c_step]

set_option maxHeartbeats 4000000 in
/-- T2c bound: `(1/6)·‖4pτ+2(1-4p)τ‖·‖A+B‖²·QQ ≤ K_T2c·‖τ‖⁶`. -/
private lemma RHS_T2c_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    (1 / 6 : ℝ) * ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ * ‖A + B‖ ^ 2 *
        (‖(((1 - 4 * p) * τ) : ℝ)‖ *
            (4 * (10000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 5)) +
         ‖((4 * p * τ) : ℝ)‖ *
            (10000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 5)) ≤
      (10^8 * pn^6 * qn^6 * s^7) * ‖τ‖^6 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hτ_le_one : ‖τ‖ ≤ 1 := tau_le_one_aux τ pn qn s hpn_ge hqn_ge hs_ge hτ_lt
  have hτ7_le_6 : ‖τ‖ ^ 7 ≤ ‖τ‖ ^ 6 :=
    pow_le_pow_of_le_one hτ_nn hτ_le_one (by norm_num : 6 ≤ 7)
  -- Norm equalities and η bounds.
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hAB_norm_le : ‖A + B‖ ≤ s := le_trans (norm_add_le _ _) hAB_le
  have h2_norm : ‖(2 : ℝ)‖ = 2 := by simp
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have h4pτ_eq : (4 * p * τ : ℝ) = 4 * (p * τ) := by ring
  have h4pτ_norm : ‖(4 * p * τ : ℝ)‖ = 4 * ‖p‖ * ‖τ‖ := by
    rw [h4pτ_eq, norm_mul, h4_norm, norm_mul]; ring
  have hsmul_pτA : ‖(p * τ) • A‖ = ‖(p * τ : ℝ)‖ * ‖A‖ := norm_smul _ _
  have hsmul_pτB : ‖(p * τ) • B‖ = ‖(p * τ : ℝ)‖ * ‖B‖ := norm_smul _ _
  have hsmul_qτA : ‖((1 - 4 * p) * τ) • A‖ = ‖((1 - 4 * p) * τ : ℝ)‖ * ‖A‖ := norm_smul _ _
  have hsmul_qτB : ‖((1 - 4 * p) * τ) • B‖ = ‖((1 - 4 * p) * τ : ℝ)‖ * ‖B‖ := norm_smul _ _
  have hηp_eq : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ = ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [hsmul_pτA, hsmul_pτB, hpτ_norm]; ring
  have hηq_eq : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ =
                ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [hsmul_qτA, hsmul_qτB, hqτ_norm]; ring
  have hηp_le : ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hp_le; positivity
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = pn * s * ‖τ‖ := by ring
  have hηq_le : ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hq_le; positivity
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = qn * s * ‖τ‖ := by ring
  have hηp_nn : 0 ≤ ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
  have hηq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
  -- ‖2(1-2p)τ‖ ≤ 6·pn·|τ|
  have hsum_eq : (4 * p * τ + 2 * ((1 - 4 * p) * τ) : ℝ) = (2 - 4 * p) * τ := by ring
  have habs_2_4p : ‖((2 - 4 * p) : ℝ)‖ ≤ 6 * pn := by
    have h_step : ‖((2 - 4 * p) : ℝ)‖ ≤ ‖(2 : ℝ)‖ + ‖(4 * p : ℝ)‖ := by
      have h_eq : ((2 - 4 * p) : ℝ) = 2 + -(4 * p) := by ring
      rw [h_eq]
      calc ‖(2 + -(4 * p) : ℝ)‖ ≤ ‖(2 : ℝ)‖ + ‖-(4 * p : ℝ)‖ := norm_add_le _ _
        _ = ‖(2 : ℝ)‖ + ‖(4 * p : ℝ)‖ := by rw [norm_neg]
    have h4p : ‖(4 * p : ℝ)‖ = 4 * ‖p‖ := by rw [norm_mul]; simp
    have hh : ‖((2 - 4 * p) : ℝ)‖ ≤ 2 + 4 * ‖p‖ := by linarith [h_step, h2_norm, h4p]
    linarith
  have hsum_norm_le : ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ ≤ 6 * pn * ‖τ‖ := by
    rw [hsum_eq, norm_mul]
    have : ‖((2 - 4 * p) : ℝ)‖ * ‖τ‖ ≤ (6 * pn) * ‖τ‖ :=
      mul_le_mul_of_nonneg_right habs_2_4p hτ_nn
    linarith
  -- ‖A+B‖² ≤ s²
  have hAB_sq_le : ‖A + B‖ ^ 2 ≤ s^2 := by
    have h_nn : 0 ≤ ‖A + B‖ := norm_nonneg _
    exact pow_le_pow_left₀ h_nn hAB_norm_le 2
  -- ‖(1-4p)τ‖ ≤ qn·|τ|
  have hqτ_le : ‖((1 - 4 * p) * τ : ℝ)‖ ≤ qn * ‖τ‖ := by
    rw [hqτ_norm]
    have : ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ ≤ qn * ‖τ‖ :=
      mul_le_mul_of_nonneg_right hq_le hτ_nn
    linarith
  -- ‖4pτ‖ ≤ 4·pn·|τ|
  have h4pτ_le : ‖((4 * p * τ) : ℝ)‖ ≤ 4 * pn * ‖τ‖ := by
    rw [h4pτ_norm]
    have : 4 * ‖p‖ ≤ 4 * pn := by linarith
    nlinarith [hτ_nn]
  -- Q1 := ‖(1-4p)τ‖·4·10⁷·η_p^5 ≤ 4·10⁷·pn^5·qn·s^5·|τ|^6
  have hηp5_le : (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5 ≤ pn^5 * s^5 * ‖τ‖^5 := by
    have h_pow : (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5 ≤ (pn * s * ‖τ‖)^5 :=
      pow_le_pow_left₀ hηp_nn hηp_le 5
    have heq : (pn * s * ‖τ‖)^5 = pn^5 * s^5 * ‖τ‖^5 := by ring
    linarith
  have hηq5_le : (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5 ≤ qn^5 * s^5 * ‖τ‖^5 := by
    have h_pow : (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5 ≤ (qn * s * ‖τ‖)^5 :=
      pow_le_pow_left₀ hηq_nn hηq_le 5
    have heq : (qn * s * ‖τ‖)^5 = qn^5 * s^5 * ‖τ‖^5 := by ring
    linarith
  have hQ1_le : ‖(((1 - 4 * p) * τ) : ℝ)‖ *
                (4 * (10000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 5)) ≤
                4 * 10^7 * pn^5 * qn * s^5 * ‖τ‖^6 := by
    rw [hηp_eq]
    have h_inner_pol : 10000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5 ≤ 10000000 * (pn^5 * s^5 * ‖τ‖^5) :=
      mul_le_mul_of_nonneg_left hηp5_le (by norm_num)
    have h_4_inner : 4 * (10000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5) ≤
                     4 * (10000000 * (pn^5 * s^5 * ‖τ‖^5)) := by linarith
    have h_4inner_nn : 0 ≤ 4 * (10000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5) := by positivity
    have h_qτ_nn : 0 ≤ qn * ‖τ‖ := by positivity
    have h_first : ‖((1 - 4 * p) * τ : ℝ)‖ * (4 * (10000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5)) ≤
                   (qn * ‖τ‖) * (4 * (10000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5)) :=
      mul_le_mul_of_nonneg_right hqτ_le h_4inner_nn
    have h_second : (qn * ‖τ‖) * (4 * (10000000 * (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5)) ≤
                    (qn * ‖τ‖) * (4 * (10000000 * (pn^5 * s^5 * ‖τ‖^5))) :=
      mul_le_mul_of_nonneg_left h_4_inner h_qτ_nn
    have h_eq : (qn * ‖τ‖) * (4 * (10000000 * (pn^5 * s^5 * ‖τ‖^5))) =
                4 * 10^7 * pn^5 * qn * s^5 * ‖τ‖^6 := by ring
    linarith
  -- Q2 := ‖4pτ‖·10⁷·η_q^5 ≤ 4·10⁷·pn·qn^5·s^5·|τ|^6
  have hQ2_le : ‖((4 * p * τ) : ℝ)‖ *
                (10000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 5) ≤
                4 * 10^7 * pn * qn^5 * s^5 * ‖τ‖^6 := by
    rw [hηq_eq]
    have h_inner_pol : 10000000 * (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5 ≤
                       10000000 * (qn^5 * s^5 * ‖τ‖^5) :=
      mul_le_mul_of_nonneg_left hηq5_le (by norm_num)
    have h_inner_nn : 0 ≤ 10000000 * (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5 := by positivity
    have h_4pτ_nn : 0 ≤ 4 * pn * ‖τ‖ := by positivity
    have h_first : ‖((4 * p * τ) : ℝ)‖ *
                   (10000000 * (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5) ≤
                   (4 * pn * ‖τ‖) * (10000000 * (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5) :=
      mul_le_mul_of_nonneg_right h4pτ_le h_inner_nn
    have h_second : (4 * pn * ‖τ‖) * (10000000 * (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖))^5) ≤
                    (4 * pn * ‖τ‖) * (10000000 * (qn^5 * s^5 * ‖τ‖^5)) :=
      mul_le_mul_of_nonneg_left h_inner_pol h_4pτ_nn
    have h_eq : (4 * pn * ‖τ‖) * (10000000 * (qn^5 * s^5 * ‖τ‖^5)) =
                4 * 10^7 * pn * qn^5 * s^5 * ‖τ‖^6 := by ring
    linarith
  -- QQ_sum ≤ 8·10⁷·pn^5·qn^5·s^5·|τ|^6 (using pn^5·qn ≤ pn^5·qn^5, pn·qn^5 ≤ pn^5·qn^5)
  have h_qn4_ge : (1 : ℝ) ≤ qn^4 := one_le_pow₀ hqn_ge
  have h_pn4_ge : (1 : ℝ) ≤ pn^4 := one_le_pow₀ hpn_ge
  have h_pn5q_le : pn^5 * qn ≤ pn^5 * qn^5 := by
    have := mul_le_mul_of_nonneg_left h_qn4_ge (by positivity : (0:ℝ) ≤ pn^5 * qn)
    nlinarith
  have h_pq5_le : pn * qn^5 ≤ pn^5 * qn^5 := by
    have := mul_le_mul_of_nonneg_left h_pn4_ge (by positivity : (0:ℝ) ≤ pn * qn^5)
    nlinarith
  have hsτ_nn : 0 ≤ s^5 * ‖τ‖^6 := by positivity
  have h_QQ_sum_le :
      4 * 10^7 * pn^5 * qn * s^5 * ‖τ‖^6 + 4 * 10^7 * pn * qn^5 * s^5 * ‖τ‖^6 ≤
      8 * 10^7 * pn^5 * qn^5 * s^5 * ‖τ‖^6 := by
    have h_part1 : 4 * 10^7 * pn^5 * qn * s^5 * ‖τ‖^6 ≤ 4 * 10^7 * pn^5 * qn^5 * s^5 * ‖τ‖^6 := by
      have h_step : 4 * 10^7 * (pn^5 * qn) ≤ 4 * 10^7 * (pn^5 * qn^5) :=
        mul_le_mul_of_nonneg_left h_pn5q_le (by norm_num)
      nlinarith [h_step, hsτ_nn]
    have h_part2 : 4 * 10^7 * pn * qn^5 * s^5 * ‖τ‖^6 ≤ 4 * 10^7 * pn^5 * qn^5 * s^5 * ‖τ‖^6 := by
      have h_step : 4 * 10^7 * (pn * qn^5) ≤ 4 * 10^7 * (pn^5 * qn^5) :=
        mul_le_mul_of_nonneg_left h_pq5_le (by norm_num)
      nlinarith [h_step, hsτ_nn]
    linarith
  -- Combine: T2c ≤ (1/6)·6·pn·|τ|·s²·8·10⁷·pn^5·qn^5·s^5·|τ|^6
  have hQQ_sum_nn : 0 ≤ ‖(((1 - 4 * p) * τ) : ℝ)‖ *
                     (4 * (10000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 5)) +
                     ‖((4 * p * τ) : ℝ)‖ *
                     (10000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 5) := by
    positivity
  have hQQ_le_pol :
      ‖(((1 - 4 * p) * τ) : ℝ)‖ *
        (4 * (10000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 5)) +
      ‖((4 * p * τ) : ℝ)‖ *
        (10000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 5) ≤
      8 * 10^7 * pn^5 * qn^5 * s^5 * ‖τ‖^6 := by linarith [hQ1_le, hQ2_le, h_QQ_sum_le]
  -- Multiply: (1/6) * ‖4pτ+2(1-4p)τ‖ * ‖A+B‖² * QQ
  have h_inner1 : (1 / 6 : ℝ) * ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ ≤
                  (1 / 6 : ℝ) * (6 * pn * ‖τ‖) :=
    mul_le_mul_of_nonneg_left hsum_norm_le (by norm_num)
  have h_inner1_nn : 0 ≤ (1 / 6 : ℝ) * (6 * pn * ‖τ‖) := by positivity
  have h_inner2 : (1 / 6 : ℝ) * (6 * pn * ‖τ‖) * ‖A + B‖^2 ≤
                  (1 / 6 : ℝ) * (6 * pn * ‖τ‖) * s^2 :=
    mul_le_mul_of_nonneg_left hAB_sq_le h_inner1_nn
  have h_inner2_nn : 0 ≤ (1 / 6 : ℝ) * (6 * pn * ‖τ‖) * s^2 := by positivity
  -- Combine the four factors with three multiplication steps.
  have h_AB_sq_nn : 0 ≤ ‖A + B‖^2 := by positivity
  have h_inner_step1 :
      (1 / 6 : ℝ) * ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ * ‖A + B‖^2 ≤
      (1 / 6 : ℝ) * (6 * pn * ‖τ‖) * ‖A + B‖^2 := by
    nlinarith [h_inner1, h_AB_sq_nn]
  have h_step1_nn : 0 ≤ (1 / 6 : ℝ) * (6 * pn * ‖τ‖) * ‖A + B‖^2 := by positivity
  have h_inner_step2 :
      (1 / 6 : ℝ) * ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ * ‖A + B‖^2 ≤
      (1 / 6 : ℝ) * (6 * pn * ‖τ‖) * s^2 := le_trans h_inner_step1 h_inner2
  have h_QQ_step :
      (1 / 6 : ℝ) * ‖((4 * p * τ + 2 * ((1 - 4 * p) * τ)) : ℝ)‖ * ‖A + B‖^2 *
        (‖(((1 - 4 * p) * τ) : ℝ)‖ *
            (4 * (10000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 5)) +
         ‖((4 * p * τ) : ℝ)‖ *
            (10000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 5)) ≤
      ((1 / 6 : ℝ) * (6 * pn * ‖τ‖) * s^2) * (8 * 10^7 * pn^5 * qn^5 * s^5 * ‖τ‖^6) :=
    mul_le_mul h_inner_step2 hQQ_le_pol hQQ_sum_nn h_inner2_nn
  -- Final: simplify constants.
  have h_chain : ((1 / 6 : ℝ) * (6 * pn * ‖τ‖) * s^2) *
                 (8 * 10^7 * pn^5 * qn^5 * s^5 * ‖τ‖^6) =
                 (8 * 10^7 * pn^6 * qn^5 * s^7) * ‖τ‖^7 := by ring
  have hτ7_to_6 : (8 * 10^7 * pn^6 * qn^5 * s^7) * ‖τ‖^7 ≤
                  (8 * 10^7 * pn^6 * qn^5 * s^7) * ‖τ‖^6 :=
    mul_le_mul_of_nonneg_left hτ7_le_6 (by positivity)
  have hqn5_le_6 : qn^5 ≤ qn^6 := pow_le_pow_right₀ hqn_ge (by norm_num : 5 ≤ 6)
  have h_const_lift : (8 * 10^7 * pn^6 * qn^5 * s^7) * ‖τ‖^6 ≤
                      (10^8 * pn^6 * qn^6 * s^7) * ‖τ‖^6 := by
    have hpn6s7τ6_nn : 0 ≤ pn^6 * s^7 * ‖τ‖^6 := by positivity
    have h_qn_step : 8 * 10^7 * pn^6 * qn^5 ≤ 8 * 10^7 * pn^6 * qn^6 := by
      have h_pn6_nn : 0 ≤ 8 * 10^7 * pn^6 := by positivity
      exact mul_le_mul_of_nonneg_left hqn5_le_6 h_pn6_nn
    have h_const_step : (8 * 10^7 : ℝ) ≤ 10^8 := by norm_num
    have hpn6qn6_nn : 0 ≤ pn^6 * qn^6 := by positivity
    have h_const_pn_qn : 8 * 10^7 * pn^6 * qn^6 ≤ 10^8 * pn^6 * qn^6 := by
      nlinarith [h_const_step, hpn6qn6_nn]
    have h_combined : 8 * 10^7 * pn^6 * qn^5 ≤ 10^8 * pn^6 * qn^6 := by linarith
    nlinarith [h_combined, hpn6s7τ6_nn]
  linarith [h_QQ_step, h_chain, hτ7_to_6, h_const_lift]

set_option maxHeartbeats 4000000 in
/-- T3 bound: `2·(N+‖4X‖+‖Y‖)^4·D ≤ K_T3·‖τ‖⁶`. -/
private lemma RHS_T3_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    2 * (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
          ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
          ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 4 *
      (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
       ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
         (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ≤
      (2 * 10^30 * pn^9 * qn^9 * s^9) * ‖τ‖^6 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hτ_le_one : ‖τ‖ ≤ 1 := tau_le_one_aux τ pn qn s hpn_ge hqn_ge hs_ge hτ_lt
  have hτ7_le_6 : ‖τ‖ ^ 7 ≤ ‖τ‖ ^ 6 :=
    pow_le_pow_of_le_one hτ_nn hτ_le_one (by norm_num : 6 ≤ 7)
  -- Bounds on each of the 4 norms.
  have hAB_norm_le : ‖A + B‖ ≤ s := le_trans (norm_add_le _ _) hAB_le
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have h4pτ_eq : (4 * p * τ : ℝ) = 4 * (p * τ) := by ring
  have h4pτ_norm : ‖(4 * p * τ : ℝ)‖ = 4 * ‖p‖ * ‖τ‖ := by
    rw [h4pτ_eq, norm_mul, h4_norm, norm_mul]; ring
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have h4pτAB_le : ‖((4 * p * τ : ℝ)) • (A + B)‖ ≤ 4 * pn * s * ‖τ‖ := by
    rw [norm_smul, h4pτ_norm]
    calc 4 * ‖p‖ * ‖τ‖ * ‖A + B‖
        = (4 * ‖p‖) * (‖τ‖ * ‖A + B‖) := by ring
      _ ≤ (4 * pn) * (‖τ‖ * ‖A + B‖) := by
          apply mul_le_mul_of_nonneg_right (by linarith); positivity
      _ = 4 * pn * ‖τ‖ * ‖A + B‖ := by ring
      _ ≤ 4 * pn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_norm_le; positivity
      _ = 4 * pn * s * ‖τ‖ := by ring
  have hqτAB_le : ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ ≤ qn * s * ‖τ‖ := by
    rw [norm_smul, hqτ_norm]
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * ‖A + B‖
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * ‖A + B‖) := by ring
      _ ≤ qn * (‖τ‖ * ‖A + B‖) := by
          apply mul_le_mul_of_nonneg_right hq_le; positivity
      _ = qn * ‖τ‖ * ‖A + B‖ := by ring
      _ ≤ qn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_norm_le; positivity
      _ = qn * s * ‖τ‖ := by ring
  -- Strang block linear bounds.
  have hp_reg := p_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hAB_le hτ_lt
  have hq_reg := q_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hq_le hAB_le hτ_lt
  have hsbp := norm_strangBlock_log_linear (𝕂 := ℝ) A B p τ hp_reg
  have hsbq := norm_strangBlock_log_linear (𝕂 := ℝ) A B (1 - 4 * p) τ hq_reg
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hηp_le : ‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    rw [hpτ_norm]
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hp_le; positivity
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = pn * s * ‖τ‖ := by ring
  have hηq_le : ‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    rw [hqτ_norm]
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := by
          apply mul_le_mul_of_nonneg_right hq_le; positivity
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := by
          apply mul_le_mul_of_nonneg_left hAB_le; positivity
      _ = qn * s * ‖τ‖ := by ring
  have hsbp_bnd : ‖strangBlock_log ℝ A B p τ‖ ≤ 40002 * (pn * s * ‖τ‖) := by linarith
  have hsbq_bnd : ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤ 40002 * (qn * s * ‖τ‖) := by linarith
  have h4smul : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ = 4 * ‖strangBlock_log ℝ A B p τ‖ := by
    rw [norm_smul, h4_norm]
  have h4sbp_bnd : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ ≤ 4 * (40002 * (pn * s * ‖τ‖)) := by
    rw [h4smul]
    exact mul_le_mul_of_nonneg_left hsbp_bnd (by norm_num : (0:ℝ) ≤ 4)
  -- M ≤ 200015·pn·qn·s·|τ|.
  have hM_nn : 0 ≤ ‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
                   ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                   ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ := by positivity
  have hM_le : ‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
               ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
               ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤ 200015 * pn * qn * s * ‖τ‖ := by
    have h_chain : 4 * pn * s * ‖τ‖ + qn * s * ‖τ‖ +
                   4 * (40002 * (pn * s * ‖τ‖)) +
                   40002 * (qn * s * ‖τ‖) = 40003 * (4 * pn + qn) * s * ‖τ‖ := by ring
    have h4pq_le : 4 * pn + qn ≤ 5 * pn * qn := by nlinarith
    have h_sτ_nn : 0 ≤ s * ‖τ‖ := by positivity
    have h_step1 : 40003 * (4 * pn + qn) * s * ‖τ‖ ≤ 40003 * (5 * pn * qn) * s * ‖τ‖ := by
      have hh : 40003 * (4 * pn + qn) ≤ 40003 * (5 * pn * qn) := by
        apply mul_le_mul_of_nonneg_left h4pq_le; norm_num
      nlinarith [h_sτ_nn]
    have h_step2 : 40003 * (5 * pn * qn) * s * ‖τ‖ = 200015 * pn * qn * s * ‖τ‖ := by ring
    linarith [h4pτAB_le, hqτAB_le, h4sbp_bnd, hsbq_bnd]
  -- M^4 ≤ (200015)^4·pn^4·qn^4·s^4·|τ|^4 ≤ 2·10^21·pn^4·qn^4·s^4·|τ|^4
  have hM4_le : (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
                 ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                 ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^4 ≤
                (200015 * pn * qn * s * ‖τ‖)^4 :=
    pow_le_pow_left₀ hM_nn hM_le 4
  have hM4_eq : (200015 * pn * qn * s * ‖τ‖)^4 = 200015^4 * pn^4 * qn^4 * s^4 * ‖τ‖^4 := by ring
  have h_const_M4 : (200015 : ℝ)^4 ≤ 2 * 10^21 := by norm_num
  have hM4_pol : (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
                  ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                  ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^4 ≤
                 2 * 10^21 * pn^4 * qn^4 * s^4 * ‖τ‖^4 := by
    have hpqstn_nn : 0 ≤ pn^4 * qn^4 * s^4 * ‖τ‖^4 := by positivity
    have h_lift : 200015^4 * pn^4 * qn^4 * s^4 * ‖τ‖^4 ≤
                  2 * 10^21 * pn^4 * qn^4 * s^4 * ‖τ‖^4 := by
      nlinarith [h_const_M4, hpqstn_nn]
    linarith [hM4_le, hM4_eq, h_lift]
  -- D bound.
  have hD_le := D_bound_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hD_nn : 0 ≤ ‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                   ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                     (((1 - 4 * p) * τ : ℝ)) • (A + B)‖ := by positivity
  have hM4pol_nn : 0 ≤ 2 * 10^21 * pn^4 * qn^4 * s^4 * ‖τ‖^4 := by positivity
  -- M^4 · D
  have h_M4D_step : (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
                     ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                     ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^4 *
                    (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                     ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                       (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) ≤
                    (2 * 10^21 * pn^4 * qn^4 * s^4 * ‖τ‖^4) *
                    (5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3) :=
    mul_le_mul hM4_pol hD_le hD_nn hM4pol_nn
  -- 2 * (M^4 * D)
  have h_2M4D_step : 2 * ((‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
                          ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                          ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^4 *
                         (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                          ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                            (((1 - 4 * p) * τ : ℝ)) • (A + B)‖)) ≤
                    2 * ((2 * 10^21 * pn^4 * qn^4 * s^4 * ‖τ‖^4) *
                         (5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3)) :=
    mul_le_mul_of_nonneg_left h_M4D_step (by norm_num : (0:ℝ) ≤ 2)
  -- Associativity: 2 * M^4 * D = 2 * (M^4 * D)
  have h_assoc : 2 * (‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
                      ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^4 *
                     (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                        (((1 - 4 * p) * τ : ℝ)) • (A + B)‖) =
                2 * ((‖((4 * p * τ : ℝ)) • (A + B)‖ + ‖(((1 - 4 * p) * τ : ℝ)) • (A + B)‖ +
                      ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖)^4 *
                     (‖(4 : ℝ) • strangBlock_log ℝ A B p τ - ((4 * p * τ : ℝ)) • (A + B)‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ -
                        (((1 - 4 * p) * τ : ℝ)) • (A + B)‖)) := by ring
  -- 2 * (...) reduces to K · ‖τ‖^7
  have h_chain : 2 * ((2 * 10^21 * pn^4 * qn^4 * s^4 * ‖τ‖^4) *
                      (5 * 10^8 * pn^5 * qn^5 * s^5 * ‖τ‖^3)) =
                 (2 * 10^30 * pn^9 * qn^9 * s^9) * ‖τ‖^7 := by ring
  have hτ7_to_6_K : (2 * 10^30 * pn^9 * qn^9 * s^9) * ‖τ‖^7 ≤
                    (2 * 10^30 * pn^9 * qn^9 * s^9) * ‖τ‖^6 :=
    mul_le_mul_of_nonneg_left hτ7_le_6 (by positivity)
  linarith [h_2M4D_step, h_assoc, h_chain, hτ7_to_6_K]

set_option maxHeartbeats 4000000 in
/-- Combined RHS bound: `suzuki5_bch_sub_R5_RHS A B p τ ≤ K·‖τ‖⁶` for the
explicit polynomial constant K = sum of T1, T2a, T2b, T2c, T3 bounds. -/
private lemma suzuki5_bch_sub_R5_RHS_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hτ_lt : ‖τ‖ < 1 / (10^11 * pn * qn * s)) :
    suzuki5_bch_sub_R5_RHS A B p τ ≤
      (4 * 10^9 * pn^7 * s^7 + 10^9 * qn^7 * s^7 +
       10^9 * 40002^7 * (4 * pn + qn)^7 * s^7 +
       2 * 10^18 * pn^11 * qn^11 * s^11 +
       10^26 * pn^15 * qn^15 * s^15 +
       10^8 * pn^6 * qn^6 * s^7 +
       2 * 10^30 * pn^9 * qn^9 * s^9) * ‖τ‖^6 := by
  unfold suzuki5_bch_sub_R5_RHS
  have hT1 := RHS_T1_le_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hT2a := RHS_T2a_le_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hT2b := RHS_T2b_le_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hT2c := RHS_T2c_le_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hT3 := RHS_T3_le_aux A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  linarith [hT1, hT2a, hT2b, hT2c, hT3]

set_option maxHeartbeats 4000000 in
theorem norm_suzuki5_bch_sub_smul_sub_R5_le
    (A B : 𝔸) (p : ℝ) (hcubic : IsSuzukiCubic p) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ τ : ℝ, ‖τ‖ < δ →
      ‖suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p‖
        ≤ K * ‖τ‖ ^ 6 := by
  set pn : ℝ := ‖p‖ + 1 with hpn_def
  set qn : ℝ := ‖((1 : ℝ) - 4 * p)‖ + 1 with hqn_def
  set s : ℝ := ‖A‖ + ‖B‖ + 1 with hs_def
  have hpn_ge : (1 : ℝ) ≤ pn := by rw [hpn_def]; linarith [norm_nonneg p]
  have hqn_ge : (1 : ℝ) ≤ qn := by rw [hqn_def]; linarith [norm_nonneg ((1 : ℝ) - 4 * p)]
  have hs_ge : (1 : ℝ) ≤ s := by rw [hs_def]; linarith [norm_nonneg A, norm_nonneg B]
  have hp_le : ‖p‖ ≤ pn := by rw [hpn_def]; linarith
  have hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn := by rw [hqn_def]; linarith
  have hAB_le : ‖A‖ + ‖B‖ ≤ s := by rw [hs_def]; linarith
  refine ⟨1 / (10^11 * pn * qn * s), by positivity,
          4 * 10^9 * pn^7 * s^7 + 10^9 * qn^7 * s^7 +
            10^9 * 40002^7 * (4 * pn + qn)^7 * s^7 +
            2 * 10^18 * pn^11 * qn^11 * s^11 +
            10^26 * pn^15 * qn^15 * s^15 +
            10^8 * pn^6 * qn^6 * s^7 +
            2 * 10^30 * pn^9 * qn^9 * s^9,
          by positivity, ?_⟩
  intro τ hτ_lt
  -- Derive 6 regime hypotheses.
  have hp_reg := p_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hp_le hAB_le hτ_lt
  have hq_reg := q_regime_of_tau_small A B p τ pn qn s hpn_ge hqn_ge hs_ge hq_le hAB_le hτ_lt
  have hreg := reg_lt_quarter_of_tau_small A B p τ pn qn s
                 hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hR := R_lt_log_two_of_tau_small A B p τ pn qn s
               hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hZ1 := Z1_lt_log_two_of_tau_small A B p τ pn qn s
                hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hZ2 := Z2_lt_log_two_of_tau_small A B p τ pn qn s
                hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  -- Convert hreg's `< 1/4` to the `< 1/4` form expected by under_regime.
  have hreg_quarter : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ < 1 / 4 := hreg
  -- Apply the under-regime helper.
  have h_under :=
    norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime A B p τ hcubic
      hR hp_reg hq_reg hreg_quarter hZ1 hZ2
  -- Bound the RHS by the polynomial.
  have h_RHS_bnd :=
    suzuki5_bch_sub_R5_RHS_le_aux A B p τ pn qn s
      hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  -- Compose: h_under ≤ EXPLICIT_RHS = suzuki5_bch_sub_R5_RHS ≤ K·|τ|^6.
  exact le_trans h_under h_RHS_bnd

/-!
## Bridge corollary: quintic-magnitude bound via the Childs 4-fold sum

Direct consequence of `norm_suzuki5_bch_sub_smul_sub_R5_le` combined with
`norm_suzuki5_R5_le_bchFourFoldSum` via the triangle inequality:

  ‖suzuki5_bch − τ•(A+B)‖
    ≤ ‖suzuki5_bch − τ•(A+B) − τ⁵•R₅‖ + ‖τ⁵•R₅‖
    ≤ K·τ⁶ + τ⁵ · bchFourFoldSum A B

This is the form consumed by Lean-Trotter's axiom
`bch_w4Deriv_quintic_level2` in `LieTrotter/Suzuki4ViaBCH.lean`.

(Module placement note: the bridge corollary naturally belongs in
`Palindromic.lean` per the phase-1 task spec, but the import direction
`Palindromic → Suzuki5Quintic → ChildsBasis` forces it here since the
proof references `norm_suzuki5_bch_sub_smul_sub_R5_le` and
`norm_suzuki5_R5_le_bchFourFoldSum`, both in this file.)
-/

/-- **Bridge corollary**: under `IsSuzukiCubic p`, the quintic-magnitude BCH
bound `‖suzuki5_bch − τ•(A+B)‖ ≤ τ⁵·bchFourFoldSum A B + K·τ⁶` for small
non-negative `τ`. Combines the explicit `suzuki5_R5` identification with
its unit-coefficient Childs-sum norm bound.

Signature shape matches the form consumed by Lean-Trotter's axiom
`bch_w4Deriv_quintic_level2`. -/
theorem suzuki5_log_product_quintic_of_IsSuzukiCubic
    (A B : 𝔸) (p : ℝ) (hcubic : IsSuzukiCubic p) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ < δ →
      ‖suzuki5_bch ℝ A B p τ - τ • (A + B)‖ ≤
        τ ^ 5 * bchFourFoldSum A B + K * τ ^ 6 := by
  obtain ⟨δ, hδ_pos, K, hK_nn, hbound⟩ :=
    norm_suzuki5_bch_sub_smul_sub_R5_le A B p hcubic
  refine ⟨δ, hδ_pos, K, hK_nn, ?_⟩
  intro τ hτ_nn hτ_lt
  -- Convert `τ < δ` under `0 ≤ τ` to `‖τ‖ < δ`.
  have hτ_norm : ‖τ‖ < δ := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ_nn]; exact hτ_lt
  -- The O(τ⁶) bound on the quintic residual.
  have h_resid :
      ‖suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p‖ ≤
        K * ‖τ‖ ^ 6 := hbound τ hτ_norm
  -- The τ⁵ R₅ term's norm.
  have hR5_bnd : ‖suzuki5_R5 A B p‖ ≤ bchFourFoldSum A B :=
    norm_suzuki5_R5_le_bchFourFoldSum A B p hcubic
  -- Bound ‖τ⁵ • R₅‖.
  have hτ5_nn : 0 ≤ τ ^ 5 := pow_nonneg hτ_nn 5
  have hτ5_norm : ‖(τ ^ 5 : ℝ)‖ = τ ^ 5 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ5_nn]
  have h_smul_bnd :
      ‖τ ^ 5 • suzuki5_R5 A B p‖ ≤ τ ^ 5 * bchFourFoldSum A B := by
    calc ‖τ ^ 5 • suzuki5_R5 A B p‖
        ≤ ‖(τ ^ 5 : ℝ)‖ * ‖suzuki5_R5 A B p‖ := norm_smul_le _ _
      _ = τ ^ 5 * ‖suzuki5_R5 A B p‖ := by rw [hτ5_norm]
      _ ≤ τ ^ 5 * bchFourFoldSum A B := by gcongr
  -- Convert ‖τ‖^6 under `0 ≤ τ` to τ^6.
  have hτ6_eq : ‖τ‖ ^ 6 = τ ^ 6 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ_nn]
  have h_resid' :
      ‖suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p‖ ≤
        K * τ ^ 6 := by rw [← hτ6_eq]; exact h_resid
  -- Algebraic decomposition: X = (X - Y) + Y, triangle ‖X‖ ≤ ‖X - Y‖ + ‖Y‖.
  have h_triangle :
      ‖suzuki5_bch ℝ A B p τ - τ • (A + B)‖ ≤
        ‖suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p‖ +
        ‖τ ^ 5 • suzuki5_R5 A B p‖ := by
    calc ‖suzuki5_bch ℝ A B p τ - τ • (A + B)‖
        = ‖(suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p) +
            (τ ^ 5 • suzuki5_R5 A B p)‖ := by congr 1; abel
      _ ≤ ‖suzuki5_bch ℝ A B p τ - τ • (A + B) - τ ^ 5 • suzuki5_R5 A B p‖ +
            ‖τ ^ 5 • suzuki5_R5 A B p‖ := norm_add_le _ _
  -- Combine.
  linarith [h_triangle, h_resid', h_smul_bnd]

end HeadlineTheorem

/-!
## Tight bridge at Suzuki p

For `p = 1/(4 − 4^(1/3))` (the unique real root of the Suzuki cubic),
the τ⁵ coefficient `suzuki5_R5 A B p` has norm bounded by the
*weighted* Childs sum `bchTightPrefactors.boundSum A B` — strictly
tighter than the unit-coefficient `bchFourFoldSum A B`.

This section adds:

* `suzukiP` — the canonical real root of the Suzuki cubic.
* `rpow_one_third_cube` — auxiliary: `((4 : ℝ) ^ (1/3))^3 = 4`.
* `IsSuzukiCubic_suzukiP` — `IsSuzukiCubic suzukiP`, proved directly
  from the algebraic identity `4p³ + (1−4p)³ = (4 − r³)/(4−r)³`.
* `norm_suzuki5_R5_at_suzukiP_le_bchTightPrefactors_boundSum` — the
  tight norm bound (fully proved; the former embedded
  `suzuki5_R5_at_suzukiP_tight_bound_axiom` has since been discharged).
* `suzuki5_log_product_quintic_tight_at_suzukiP` — the bridge theorem
  matching Lean-Trotter's `bch_w4Deriv_level3_tight` axiom shape.
-/

section TightBridge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- The canonical real Suzuki parameter `p = 1/(4 − 4^(1/3)) ≈ 0.4145`. -/
noncomputable def suzukiP : ℝ := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 3))

/-- Auxiliary: `((4 : ℝ) ^ (1/3))^3 = 4`. -/
lemma rpow_one_third_cube : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
  have h4_nn : (0 : ℝ) ≤ 4 := by norm_num
  rw [← Real.rpow_natCast ((4 : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul h4_nn]
  norm_num

/-- `4^(1/3) > 1` (since `1^3 = 1 < 4`). -/
lemma one_lt_rpow_one_third : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h4_nn : (0 : ℝ) ≤ 4 := by norm_num
  have h : (1 : ℝ) ^ 3 < ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [rpow_one_third_cube]; norm_num
  have hrpow_nn : 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg h4_nn _
  nlinarith [sq_nonneg ((4 : ℝ) ^ ((1 : ℝ) / 3)),
             sq_nonneg ((4 : ℝ) ^ ((1 : ℝ) / 3) - 1)]

/-- `4^(1/3) < 4` (since `4^(1/3))^3 = 4 < 64 = 4^3`). -/
lemma rpow_one_third_lt_four : (4 : ℝ) ^ ((1 : ℝ) / 3) < 4 := by
  have h4_nn : (0 : ℝ) ≤ 4 := by norm_num
  have h : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (4 : ℝ) ^ 3 := by
    rw [rpow_one_third_cube]; norm_num
  have hrpow_nn : 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg h4_nn _
  nlinarith [sq_nonneg ((4 : ℝ) ^ ((1 : ℝ) / 3)),
             sq_nonneg ((4 : ℝ) ^ ((1 : ℝ) / 3) + 4),
             sq_nonneg ((4 : ℝ) ^ ((1 : ℝ) / 3) - 4)]

/-- `4 − 4^(1/3) > 0`. -/
lemma four_sub_rpow_pos : (0 : ℝ) < 4 - (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  linarith [rpow_one_third_lt_four]

/-- `IsSuzukiCubic suzukiP`: the canonical real Suzuki root satisfies
`4p³ + (1−4p)³ = 0`. -/
theorem IsSuzukiCubic_suzukiP : IsSuzukiCubic suzukiP := by
  rw [IsSuzukiCubic_iff]
  unfold suzukiP
  set r : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3) with hr_def
  have hr3 : r ^ 3 = 4 := rpow_one_third_cube
  have h4_sub_r : 4 - r ≠ 0 := ne_of_gt four_sub_rpow_pos
  -- Algebraic identity: 4·(1/(4−r))³ + (1 − 4/(4−r))³ = (4 − r³)/(4−r)³ = 0.
  have key :
      4 * (1 / (4 - r)) ^ 3 + (1 - 4 * (1 / (4 - r))) ^ 3 =
        (4 - r ^ 3) / (4 - r) ^ 3 := by
    field_simp
    ring
  rw [key, hr3, sub_self, zero_div]

/-- **Tight rational interval bound** `41449/100000 < suzukiP <
41450/100000`. Proved from the expanded Suzuki cubic
`−60p³ + 48p² − 12p + 1 = 0` via `nlinarith` with polynomial hints at
the interval endpoints.

Exactly `suzukiP ≈ 0.4144908`; the gap to the endpoints (~8·10⁻⁶ and
~0.9·10⁻⁶) is enough slack for the subsequent per-i `|βᵢ(suzukiP)|
≤ γᵢ` bounds via `nlinarith`. -/
theorem suzukiP_mem_rational_interval :
    41449 / 100000 < suzukiP ∧ suzukiP < 41450 / 100000 := by
  have hcubic : IsSuzukiCubic suzukiP := IsSuzukiCubic_suzukiP
  have hbounds : 0 < suzukiP ∧ suzukiP < 1 :=
    IsSuzukiCubic_real_strict_bound suzukiP hcubic
  obtain ⟨hp_pos, hp_lt⟩ := hbounds
  rw [IsSuzukiCubic_iff] at hcubic
  have hg : -60 * suzukiP ^ 3 + 48 * suzukiP ^ 2 - 12 * suzukiP + 1 = 0 := by
    have heq : 4 * suzukiP ^ 3 + (1 - 4 * suzukiP) ^ 3 =
               -60 * suzukiP ^ 3 + 48 * suzukiP ^ 2 - 12 * suzukiP + 1 := by ring
    linarith [heq]
  refine ⟨?_, ?_⟩
  · -- Lower bound: 41449/100000 < suzukiP.
    by_contra hc
    push_neg at hc
    nlinarith [hg, hp_pos, hc,
               sq_nonneg (suzukiP - 41449/100000), sq_nonneg (suzukiP - 1/5),
               sq_nonneg suzukiP,
               mul_pos hp_pos hp_pos,
               mul_pos hp_pos (mul_pos hp_pos hp_pos)]
  · -- Upper bound: suzukiP < 41450/100000.
    by_contra hc
    push_neg at hc
    nlinarith [hg, hp_pos, hp_lt, hc,
               sq_nonneg (suzukiP - 41450/100000), sq_nonneg (suzukiP - 1/3),
               sq_nonneg (1 - suzukiP),
               mul_pos hp_pos hp_pos,
               mul_pos hp_pos (mul_pos hp_pos hp_pos)]

/-!
### Per-i numerical bounds `|βᵢ(suzukiP)| ≤ γᵢ`

For each `i ∈ {1, 2, 4, 5, 6, 8}` (the six non-zero γᵢ), proved via
`nlinarith` on `suzukiP_mem_rational_interval` + polynomial hints at
the tight interval endpoints.
-/

/-- `|β₁(suzukiP)| ≤ γ₁ = 260/10⁶`. -/
lemma abs_suzuki5_β₁_at_suzukiP_le_γ₁ :
    |suzuki5_β₁ suzukiP| ≤ 260 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := suzukiP_mem_rational_interval
  unfold suzuki5_β₁
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;>
    nlinarith [hlo, hhi, sq_nonneg suzukiP,
               sq_nonneg (suzukiP - 41449/100000),
               sq_nonneg (suzukiP - 41450/100000)]

/-- `|β₂(suzukiP)| ≤ γ₂ = 663/10⁶` (ceiling). -/
lemma abs_suzuki5_β₂_at_suzukiP_le_γ₂ :
    |suzuki5_β₂ suzukiP| ≤ 663 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := suzukiP_mem_rational_interval
  unfold suzuki5_β₂
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;>
    nlinarith [hlo, hhi, sq_nonneg suzukiP,
               sq_nonneg (suzukiP - 41449/100000),
               sq_nonneg (suzukiP - 41450/100000)]

/-- `|β₃(suzukiP)| ≤ γ₃ = 0` (both exactly 0). -/
lemma abs_suzuki5_β₃_at_suzukiP_le_γ₃ :
    |suzuki5_β₃ suzukiP| ≤ 0 := by
  unfold suzuki5_β₃; simp

/-- `|β₄(suzukiP)| ≤ γ₄ = 132/10⁶`. -/
lemma abs_suzuki5_β₄_at_suzukiP_le_γ₄ :
    |suzuki5_β₄ suzukiP| ≤ 132 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := suzukiP_mem_rational_interval
  unfold suzuki5_β₄
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;>
    nlinarith [hlo, hhi, sq_nonneg suzukiP,
               sq_nonneg (suzukiP - 41449/100000),
               sq_nonneg (suzukiP - 41450/100000)]

/-- `|β₅(suzukiP)| ≤ γ₅ = 376/10⁶`. -/
lemma abs_suzuki5_β₅_at_suzukiP_le_γ₅ :
    |suzuki5_β₅ suzukiP| ≤ 376 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := suzukiP_mem_rational_interval
  unfold suzuki5_β₅
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;>
    nlinarith [hlo, hhi, sq_nonneg suzukiP,
               sq_nonneg (suzukiP - 41449/100000),
               sq_nonneg (suzukiP - 41450/100000)]

/-- `|β₆(suzukiP)| ≤ γ₆ = 1128/10⁶` (ceiling). -/
lemma abs_suzuki5_β₆_at_suzukiP_le_γ₆ :
    |suzuki5_β₆ suzukiP| ≤ 1128 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := suzukiP_mem_rational_interval
  unfold suzuki5_β₆
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;>
    nlinarith [hlo, hhi, sq_nonneg suzukiP,
               sq_nonneg (suzukiP - 41449/100000),
               sq_nonneg (suzukiP - 41450/100000)]

/-- `|β₇(suzukiP)| ≤ γ₇ = 0` (both exactly 0). -/
lemma abs_suzuki5_β₇_at_suzukiP_le_γ₇ :
    |suzuki5_β₇ suzukiP| ≤ 0 := by
  unfold suzuki5_β₇; simp

/-- `|β₈(suzukiP)| ≤ γ₈ = 442/10⁶`. -/
lemma abs_suzuki5_β₈_at_suzukiP_le_γ₈ :
    |suzuki5_β₈ suzukiP| ≤ 442 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := suzukiP_mem_rational_interval
  unfold suzuki5_β₈
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;>
    nlinarith [hlo, hhi, sq_nonneg suzukiP,
               sq_nonneg (suzukiP - 41449/100000),
               sq_nonneg (suzukiP - 41450/100000)]

/-- **Tight R₅ norm bound**: at the canonical real Suzuki `p`, the
τ⁵ coefficient's norm is bounded by the weighted Childs sum with
rational ceiling prefactors `γᵢ`.

Proof: triangle inequality on the Childs-basis expansion of
`suzuki5_R5`, combined with the six numerical bounds
`abs_suzuki5_βᵢ_at_suzukiP_le_γᵢ` for `i ∈ {1, 2, 4, 5, 6, 8}` (the
cases `i ∈ {3, 7}` trivialize since both `βᵢ(suzukiP) = γᵢ = 0`). -/
theorem norm_suzuki5_R5_at_suzukiP_le_bchTightPrefactors_boundSum
    (A B : 𝔸) :
    ‖suzuki5_R5 A B suzukiP‖ ≤ bchTightPrefactors.boundSum A B := by
  unfold suzuki5_R5 BCHPrefactors.boundSum bchTightPrefactors
  have h₁ := abs_suzuki5_β₁_at_suzukiP_le_γ₁
  have h₂ := abs_suzuki5_β₂_at_suzukiP_le_γ₂
  have h₃ := abs_suzuki5_β₃_at_suzukiP_le_γ₃
  have h₄ := abs_suzuki5_β₄_at_suzukiP_le_γ₄
  have h₅ := abs_suzuki5_β₅_at_suzukiP_le_γ₅
  have h₆ := abs_suzuki5_β₆_at_suzukiP_le_γ₆
  have h₇ := abs_suzuki5_β₇_at_suzukiP_le_γ₇
  have h₈ := abs_suzuki5_β₈_at_suzukiP_le_γ₈
  -- Per-term norm bounds via norm_smul_le + Real.norm_eq_abs.
  have hC₁ : ‖suzuki5_β₁ suzukiP • childsComm₁ A B‖ ≤
      260 / 1000000 * ‖childsComm₁ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  have hC₂ : ‖suzuki5_β₂ suzukiP • childsComm₂ A B‖ ≤
      663 / 1000000 * ‖childsComm₂ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
  have hC₃ : ‖suzuki5_β₃ suzukiP • childsComm₃ A B‖ ≤
      0 * ‖childsComm₃ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)
  have hC₄ : ‖suzuki5_β₄ suzukiP • childsComm₄ A B‖ ≤
      132 / 1000000 * ‖childsComm₄ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)
  have hC₅ : ‖suzuki5_β₅ suzukiP • childsComm₅ A B‖ ≤
      376 / 1000000 * ‖childsComm₅ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)
  have hC₆ : ‖suzuki5_β₆ suzukiP • childsComm₆ A B‖ ≤
      1128 / 1000000 * ‖childsComm₆ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₆ (norm_nonneg _)
  have hC₇ : ‖suzuki5_β₇ suzukiP • childsComm₇ A B‖ ≤
      0 * ‖childsComm₇ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₇ (norm_nonneg _)
  have hC₈ : ‖suzuki5_β₈ suzukiP • childsComm₈ A B‖ ≤
      442 / 1000000 * ‖childsComm₈ A B‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₈ (norm_nonneg _)
  -- Triangle inequality: chain of seven norm_add_le applications.
  have htri : ‖suzuki5_β₁ suzukiP • childsComm₁ A B + suzuki5_β₂ suzukiP • childsComm₂ A B +
        suzuki5_β₃ suzukiP • childsComm₃ A B + suzuki5_β₄ suzukiP • childsComm₄ A B +
        suzuki5_β₅ suzukiP • childsComm₅ A B + suzuki5_β₆ suzukiP • childsComm₆ A B +
        suzuki5_β₇ suzukiP • childsComm₇ A B + suzuki5_β₈ suzukiP • childsComm₈ A B‖
      ≤ ‖suzuki5_β₁ suzukiP • childsComm₁ A B‖ + ‖suzuki5_β₂ suzukiP • childsComm₂ A B‖ +
        ‖suzuki5_β₃ suzukiP • childsComm₃ A B‖ + ‖suzuki5_β₄ suzukiP • childsComm₄ A B‖ +
        ‖suzuki5_β₅ suzukiP • childsComm₅ A B‖ + ‖suzuki5_β₆ suzukiP • childsComm₆ A B‖ +
        ‖suzuki5_β₇ suzukiP • childsComm₇ A B‖ + ‖suzuki5_β₈ suzukiP • childsComm₈ A B‖ := by
    have := norm_add_le
          (suzuki5_β₁ suzukiP • childsComm₁ A B + suzuki5_β₂ suzukiP • childsComm₂ A B +
           suzuki5_β₃ suzukiP • childsComm₃ A B + suzuki5_β₄ suzukiP • childsComm₄ A B +
           suzuki5_β₅ suzukiP • childsComm₅ A B + suzuki5_β₆ suzukiP • childsComm₆ A B +
           suzuki5_β₇ suzukiP • childsComm₇ A B)
          (suzuki5_β₈ suzukiP • childsComm₈ A B)
    have := norm_add_le
          (suzuki5_β₁ suzukiP • childsComm₁ A B + suzuki5_β₂ suzukiP • childsComm₂ A B +
           suzuki5_β₃ suzukiP • childsComm₃ A B + suzuki5_β₄ suzukiP • childsComm₄ A B +
           suzuki5_β₅ suzukiP • childsComm₅ A B + suzuki5_β₆ suzukiP • childsComm₆ A B)
          (suzuki5_β₇ suzukiP • childsComm₇ A B)
    have := norm_add_le
          (suzuki5_β₁ suzukiP • childsComm₁ A B + suzuki5_β₂ suzukiP • childsComm₂ A B +
           suzuki5_β₃ suzukiP • childsComm₃ A B + suzuki5_β₄ suzukiP • childsComm₄ A B +
           suzuki5_β₅ suzukiP • childsComm₅ A B)
          (suzuki5_β₆ suzukiP • childsComm₆ A B)
    have := norm_add_le
          (suzuki5_β₁ suzukiP • childsComm₁ A B + suzuki5_β₂ suzukiP • childsComm₂ A B +
           suzuki5_β₃ suzukiP • childsComm₃ A B + suzuki5_β₄ suzukiP • childsComm₄ A B)
          (suzuki5_β₅ suzukiP • childsComm₅ A B)
    have := norm_add_le
          (suzuki5_β₁ suzukiP • childsComm₁ A B + suzuki5_β₂ suzukiP • childsComm₂ A B +
           suzuki5_β₃ suzukiP • childsComm₃ A B)
          (suzuki5_β₄ suzukiP • childsComm₄ A B)
    have := norm_add_le
          (suzuki5_β₁ suzukiP • childsComm₁ A B + suzuki5_β₂ suzukiP • childsComm₂ A B)
          (suzuki5_β₃ suzukiP • childsComm₃ A B)
    have := norm_add_le
          (suzuki5_β₁ suzukiP • childsComm₁ A B) (suzuki5_β₂ suzukiP • childsComm₂ A B)
    linarith
  linarith [hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hC₇, hC₈, htri]

/-- **Tight bridge theorem at Suzuki p** — matches Lean-Trotter's
`bch_w4Deriv_level3_tight` axiom shape. Combines the headline τ⁵
identification with the tight R₅ norm bound via triangle inequality:

    ‖suzuki5_bch − τ•(A+B)‖
      ≤ τ⁵ · bchTightPrefactors.boundSum A B + K·τ⁶

for small non-negative τ. -/
theorem suzuki5_log_product_quintic_tight_at_suzukiP (A B : 𝔸) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ < δ →
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)‖ ≤
        τ ^ 5 * bchTightPrefactors.boundSum A B + K * τ ^ 6 := by
  obtain ⟨δ, hδ_pos, K, hK_nn, hbound⟩ :=
    norm_suzuki5_bch_sub_smul_sub_R5_le A B suzukiP IsSuzukiCubic_suzukiP
  refine ⟨δ, hδ_pos, K, hK_nn, ?_⟩
  intro τ hτ_nn hτ_lt
  have hτ_norm : ‖τ‖ < δ := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ_nn]; exact hτ_lt
  have h_resid :
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)
         - τ ^ 5 • suzuki5_R5 A B suzukiP‖ ≤
        K * ‖τ‖ ^ 6 := hbound τ hτ_norm
  have hR5_bnd : ‖suzuki5_R5 A B suzukiP‖ ≤ bchTightPrefactors.boundSum A B :=
    norm_suzuki5_R5_at_suzukiP_le_bchTightPrefactors_boundSum A B
  have hτ5_nn : 0 ≤ τ ^ 5 := pow_nonneg hτ_nn 5
  have hτ5_norm : ‖(τ ^ 5 : ℝ)‖ = τ ^ 5 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ5_nn]
  have h_smul_bnd :
      ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖ ≤
        τ ^ 5 * bchTightPrefactors.boundSum A B := by
    calc ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖
        ≤ ‖(τ ^ 5 : ℝ)‖ * ‖suzuki5_R5 A B suzukiP‖ := norm_smul_le _ _
      _ = τ ^ 5 * ‖suzuki5_R5 A B suzukiP‖ := by rw [hτ5_norm]
      _ ≤ τ ^ 5 * bchTightPrefactors.boundSum A B := by gcongr
  have hτ6_eq : ‖τ‖ ^ 6 = τ ^ 6 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ_nn]
  have h_resid' :
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)
         - τ ^ 5 • suzuki5_R5 A B suzukiP‖ ≤ K * τ ^ 6 := by
    rw [← hτ6_eq]; exact h_resid
  have h_triangle :
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)‖ ≤
        ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
          τ ^ 5 • suzuki5_R5 A B suzukiP‖ +
        ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖ := by
    calc ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)‖
        = ‖(suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
            τ ^ 5 • suzuki5_R5 A B suzukiP) +
            (τ ^ 5 • suzuki5_R5 A B suzukiP)‖ := by congr 1; abel
      _ ≤ ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
            τ ^ 5 • suzuki5_R5 A B suzukiP‖ +
            ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖ := norm_add_le _ _
  linarith [h_triangle, h_resid', h_smul_bnd]

end TightBridge

/-!
## Septic identification at Suzuki p (R₅ + R₇ + tail)

Extends the τ⁵ identification by one more order: identifies the τ⁷
leading term of `suzuki5_bch` with a uniform CAS-derived bound, leaving
an `O(τ⁸)` tail. This is the BCH-side input to Lean-Trotter's
`bch_uniform_integrated`.

### Constants

* `bchR7UniformConstant : ℝ := 0.01951` — a rational ceiling for the
  CAS-computed value `K = Σ_w |coef(w)| ≈ 0.019509`, where the sum runs
  over the 126 non-zero 7-letter `{A, B}`-words appearing in `R₇` at
  Suzuki `p`. Defined in `Lean-Trotter/scripts/compute_bch_r7.py`.

* `bchR7Bound A B := bchR7UniformConstant * max ‖A‖ ‖B‖ ^ 7` — the
  triangle-inequality bound: each 7-letter word `w` satisfies
  `‖w‖ ≤ max(‖A‖, ‖B‖) ^ 7`, so `‖R₇‖ ≤ K · max(‖A‖, ‖B‖) ^ 7`.

### Proved septic bridge

The τ⁷ identification is fully proved. The proof combines the symmetric
BCH septic expansion, an exact 126-word representation of `R₇`, generated
coefficient certificates modulo the Suzuki cubic relation, and a direct
ninth-order bound on the remaining matching residual. The resulting public
existential-δ statement has the form needed by Lean-Trotter, so its
downstream composition reduces to exp-Lipschitz plus triangle inequality.
-/

section SepticBridge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- Rational ceiling for the CAS-computed `K = Σ_w |coef(w)|` over the
non-zero 7-letter `{A, B}`-words in `R₇` at Suzuki `p`. The exact CAS
value is `K ≈ 0.019509`; we use `0.01951` to match
`Lean-Trotter/Suzuki4ViaBCH.lean`'s `bchR7UniformConstant`. -/
noncomputable def bchR7UniformConstant : ℝ := 0.01951

lemma bchR7UniformConstant_eq : bchR7UniformConstant = 0.01951 := rfl

lemma bchR7UniformConstant_nonneg : 0 ≤ bchR7UniformConstant := by
  unfold bchR7UniformConstant; norm_num

lemma bchR7UniformConstant_covers_cas :
    (0.019509 : ℝ) < bchR7UniformConstant := by
  unfold bchR7UniformConstant; norm_num

/-- Uniform bound on `‖R₇(A, B)‖`: `K · max(‖A‖, ‖B‖) ^ 7`, with `K`
the rational ceiling above. -/
noncomputable def bchR7Bound (A B : 𝔸) : ℝ :=
  bchR7UniformConstant * max ‖A‖ ‖B‖ ^ 7

lemma bchR7Bound_nonneg (A B : 𝔸) : 0 ≤ bchR7Bound A B := by
  unfold bchR7Bound
  have := bchR7UniformConstant_nonneg
  have hmax : 0 ≤ max ‖A‖ ‖B‖ := le_max_of_le_left (norm_nonneg A)
  positivity

/-! ### Stage 1: explicit `suzuki5_R7` definition + norm bound

CAS-derived from `Lean-Trotter/scripts/compute_bch_r7.py` (extended in
`Lean-BCH/scripts/gen_lean_R7_data.py` and emitted via
`gen_lean_R7_section.py`). 126 non-zero 7-letter words; each coefficient
is a quadratic polynomial in p (post-Suzuki-cubic reduction); norm bound
sums to `bchR7UniformConstant = 0.01951`.

See Stage 3+ for the algebraic identity tying `suzuki5_R7` to the τ⁷
Taylor coefficient of `log(suzuki5Product)`. -/

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- **R7 smul-word helper**: `‖c • (l₁·…·l₇)‖ ≤ K · m^7` given `|c| ≤ K`
and each `‖lᵢ‖ ≤ m`. Used per-i in `r7Term_norm_le`. -/
private lemma r7_smul_word_le (c K : ℝ) (hc : |c| ≤ K)
    (l1 l2 l3 l4 l5 l6 l7 : 𝔸) (m : ℝ)
    (h1 : ‖l1‖ ≤ m) (h2 : ‖l2‖ ≤ m) (h3 : ‖l3‖ ≤ m)
    (h4 : ‖l4‖ ≤ m) (h5 : ‖l5‖ ≤ m) (h6 : ‖l6‖ ≤ m) (h7 : ‖l7‖ ≤ m)
    (hK : 0 ≤ K) (hm : 0 ≤ m) :
    ‖c • (l1 * l2 * l3 * l4 * l5 * l6 * l7)‖ ≤ K * m^7 := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |c| * ‖l1 * l2 * l3 * l4 * l5 * l6 * l7‖
      ≤ K * ‖l1 * l2 * l3 * l4 * l5 * l6 * l7‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ K * (‖l1‖ * ‖l2‖ * ‖l3‖ * ‖l4‖ * ‖l5‖ * ‖l6‖ * ‖l7‖) :=
        mul_le_mul_of_nonneg_left (norm_7prod_le _ _ _ _ _ _ _) hK
    _ ≤ K * (m * m * m * m * m * m * m) := by gcongr
    _ = K * m^7 := by ring


-- Per-index family: the 126 non-zero terms of `suzuki5_R7 A B p`. Each
-- term is `(c₀ + c₁·p + c₂·p²) • word(A, B)` where the coefficient is the
-- post-Suzuki-cubic-reduction form, and `word(A, B)` is a 7-letter monomial
-- in {A, B}.
--
-- CAS-derived from `Lean-Trotter/scripts/compute_bch_r7.py`. The
-- polynomial-in-p form preserves the Stage 3 algebraic identity (τ⁷ match
-- under `IsSuzukiCubic p`); the per-term bound at `p = suzukiP` is given
-- by `r7Bound i`.
set_option maxHeartbeats 1600000 in
private noncomputable def r7Term (A B : 𝔸) (p : ℝ) : Fin 126 → 𝔸
  | ⟨0, _⟩ => ((-17/14515200 : ℝ) + (73/8294400 : ℝ) * p + (1/28800 : ℝ) * p^2) • (A * A * A * A * A * A * B)
  | ⟨1, _⟩ => ((17/2419200 : ℝ) + (-73/1382400 : ℝ) * p + (-1/4800 : ℝ) * p^2) • (A * A * A * A * A * B * A)
  | ⟨2, _⟩ => ((17/2419200 : ℝ) + (-73/1382400 : ℝ) * p + (-1/4800 : ℝ) * p^2) • (A * A * A * A * A * B * B)
  | ⟨3, _⟩ => ((-17/967680 : ℝ) + (73/552960 : ℝ) * p + (1/1920 : ℝ) * p^2) • (A * A * A * A * B * A * A)
  | ⟨4, _⟩ => ((-9281/604800000 : ℝ) + (343/3200000 : ℝ) * p + (10831/14400000 : ℝ) * p^2) • (A * A * A * A * B * A * B)
  | ⟨5, _⟩ => ((-11969/604800000 : ℝ) + (27103/172800000 : ℝ) * p + (4169/14400000 : ℝ) * p^2) • (A * A * A * A * B * B * A)
  | ⟨6, _⟩ => ((-3691/201600000 : ℝ) + (9091/64800000 : ℝ) * p + (19169/43200000 : ℝ) * p^2) • (A * A * A * A * B * B * B)
  | ⟨7, _⟩ => ((17/725760 : ℝ) + (-73/414720 : ℝ) * p + (-1/1440 : ℝ) * p^2) • (A * A * A * B * A * A * A)
  | ⟨8, _⟩ => ((1999/302400000 : ℝ) + (-647/21600000 : ℝ) * p + (-671/675000 : ℝ) * p^2) • (A * A * A * B * A * A * B)
  | ⟨9, _⟩ => ((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * p + (-11021/10800000 : ℝ) * p^2) • (A * A * A * B * A * B * A)
  | ⟨10, _⟩ => ((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * p + (-11021/10800000 : ℝ) * p^2) • (A * A * A * B * A * B * B)
  | ⟨11, _⟩ => ((4687/302400000 : ℝ) + (-1241/9600000 : ℝ) * p + (-743/10800000 : ℝ) * p^2) • (A * A * A * B * B * A * A)
  | ⟨12, _⟩ => ((-587/16800000 : ℝ) + (6673/21600000 : ℝ) * p + (-10451/10800000 : ℝ) * p^2) • (A * A * A * B * B * A * B)
  | ⟨13, _⟩ => ((4537/75600000 : ℝ) + (-16241/32400000 : ℝ) * p + (2303/10800000 : ℝ) * p^2) • (A * A * A * B * B * B * A)
  | ⟨14, _⟩ => ((11969/453600000 : ℝ) + (-27103/129600000 : ℝ) * p + (-4169/10800000 : ℝ) * p^2) • (A * A * A * B * B * B * B)
  | ⟨15, _⟩ => ((-17/967680 : ℝ) + (73/552960 : ℝ) * p + (1/1920 : ℝ) * p^2) • (A * A * B * A * A * A * A)
  | ⟨16, _⟩ => ((-4091/302400000 : ℝ) + (281/2700000 : ℝ) * p + (13423/21600000 : ℝ) * p^2) • (A * A * B * A * A * A * B)
  | ⟨17, _⟩ => ((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * p + (2683/2400000 : ℝ) * p^2) • (A * A * B * A * A * B * A)
  | ⟨18, _⟩ => ((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * p + (2683/2400000 : ℝ) * p^2) • (A * A * B * A * A * B * B)
  | ⟨19, _⟩ => ((-4687/50400000 : ℝ) + (1241/1600000 : ℝ) * p + (743/1800000 : ℝ) * p^2) • (A * A * B * A * B * A * A)
  | ⟨20, _⟩ => ((-509/10080000 : ℝ) + (151/360000 : ℝ) * p + (167/120000 : ℝ) * p^2) • (A * A * B * A * B * A * B)
  | ⟨21, _⟩ => ((-6829/50400000 : ℝ) + (8149/7200000 : ℝ) * p + (-1019/1800000 : ℝ) * p^2) • (A * A * B * A * B * B * A)
  | ⟨22, _⟩ => ((-5401/50400000 : ℝ) + (9659/10800000 : ℝ) * p + (467/5400000 : ℝ) * p^2) • (A * A * B * A * B * B * B)
  | ⟨23, _⟩ => ((4687/302400000 : ℝ) + (-1241/9600000 : ℝ) * p + (-743/10800000 : ℝ) * p^2) • (A * A * B * B * A * A * A)
  | ⟨24, _⟩ => ((-1093/100800000 : ℝ) + (829/7200000 : ℝ) * p + (-2323/3600000 : ℝ) * p^2) • (A * A * B * B * A * A * B)
  | ⟨25, _⟩ => ((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * p + (10087/3600000 : ℝ) * p^2) • (A * A * B * B * A * B * A)
  | ⟨26, _⟩ => ((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * p + (10087/3600000 : ℝ) * p^2) • (A * A * B * B * A * B * B)
  | ⟨27, _⟩ => ((-1861/16800000 : ℝ) + (5261/5400000 : ℝ) * p + (-647/450000 : ℝ) * p^2) • (A * A * B * B * B * A * A)
  | ⟨28, _⟩ => ((-22573/151200000 : ℝ) + (14519/10800000 : ℝ) * p + (-1019/450000 : ℝ) * p^2) • (A * A * B * B * B * A * B)
  | ⟨29, _⟩ => ((11/37800000 : ℝ) + (-167/4800000 : ℝ) * p + (721/1350000 : ℝ) * p^2) • (A * A * B * B * B * B * A)
  | ⟨30, _⟩ => ((-1511/75600000 : ℝ) + (883/5400000 : ℝ) * p + (31/300000 : ℝ) * p^2) • (A * A * B * B * B * B * B)
  | ⟨31, _⟩ => ((17/2419200 : ℝ) + (-73/1382400 : ℝ) * p + (-1/4800 : ℝ) * p^2) • (A * B * A * A * A * A * A)
  | ⟨32, _⟩ => ((331/24192000 : ℝ) + (-109/864000 : ℝ) * p + (107/1728000 : ℝ) * p^2) • (A * B * A * A * A * A * B)
  | ⟨33, _⟩ => ((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * p + (-2683/1800000 : ℝ) * p^2) • (A * B * A * A * A * B * A)
  | ⟨34, _⟩ => ((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * p + (-2683/1800000 : ℝ) * p^2) • (A * B * A * A * A * B * B)
  | ⟨35, _⟩ => ((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * p + (2683/2400000 : ℝ) * p^2) • (A * B * A * A * B * A * A)
  | ⟨36, _⟩ => ((111/2800000 : ℝ) + (-193/450000 : ℝ) * p + (3403/1800000 : ℝ) * p^2) • (A * B * A * A * B * A * B)
  | ⟨37, _⟩ => ((47/25200000 : ℝ) + (-19/1200000 : ℝ) * p + (1243/3600000 : ℝ) * p^2) • (A * B * A * A * B * B * A)
  | ⟨38, _⟩ => ((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * p + (2323/2700000 : ℝ) * p^2) • (A * B * A * A * B * B * B)
  | ⟨39, _⟩ => ((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * p + (-11021/10800000 : ℝ) * p^2) • (A * B * A * B * A * A * A)
  | ⟨40, _⟩ => ((911/16800000 : ℝ) + (-203/450000 : ℝ) * p + (-631/900000 : ℝ) * p^2) • (A * B * A * B * A * A * B)
  | ⟨41, _⟩ => ((-1093/12600000 : ℝ) + (829/900000 : ℝ) * p + (-2323/450000 : ℝ) * p^2) • (A * B * A * B * A * B * A)
  | ⟨42, _⟩ => ((-1093/12600000 : ℝ) + (829/900000 : ℝ) * p + (-2323/450000 : ℝ) * p^2) • (A * B * A * B * A * B * B)
  | ⟨43, _⟩ => ((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * p + (10087/3600000 : ℝ) * p^2) • (A * B * A * B * B * A * A)
  | ⟨44, _⟩ => ((4919/25200000 : ℝ) + (-547/300000 : ℝ) * p + (47/12500 : ℝ) * p^2) • (A * B * A * B * B * A * B)
  | ⟨45, _⟩ => ((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * p + (-1327/2700000 : ℝ) * p^2) • (A * B * A * B * B * B * A)
  | ⟨46, _⟩ => ((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * p + (53/360000 : ℝ) * p^2) • (A * B * A * B * B * B * B)
  | ⟨47, _⟩ => ((-11969/604800000 : ℝ) + (27103/172800000 : ℝ) * p + (4169/14400000 : ℝ) * p^2) • (A * B * B * A * A * A * A)
  | ⟨48, _⟩ => ((-289/25200000 : ℝ) + (71/900000 : ℝ) * p + (5927/10800000 : ℝ) * p^2) • (A * B * B * A * A * A * B)
  | ⟨49, _⟩ => ((47/25200000 : ℝ) + (-19/1200000 : ℝ) * p + (1243/3600000 : ℝ) * p^2) • (A * B * B * A * A * B * A)
  | ⟨50, _⟩ => ((47/25200000 : ℝ) + (-19/1200000 : ℝ) * p + (1243/3600000 : ℝ) * p^2) • (A * B * B * A * A * B * B)
  | ⟨51, _⟩ => ((-6829/50400000 : ℝ) + (8149/7200000 : ℝ) * p + (-1019/1800000 : ℝ) * p^2) • (A * B * B * A * B * A * A)
  | ⟨52, _⟩ => ((-2921/25200000 : ℝ) + (869/900000 : ℝ) * p + (19/900000 : ℝ) * p^2) • (A * B * B * A * B * A * B)
  | ⟨53, _⟩ => ((-977/6300000 : ℝ) + (4673/3600000 : ℝ) * p + (-173/150000 : ℝ) * p^2) • (A * B * B * A * B * B * A)
  | ⟨54, _⟩ => ((-1193/8400000 : ℝ) + (2137/1800000 : ℝ) * p + (-2057/2700000 : ℝ) * p^2) • (A * B * B * A * B * B * B)
  | ⟨55, _⟩ => ((4537/75600000 : ℝ) + (-16241/32400000 : ℝ) * p + (2303/10800000 : ℝ) * p^2) • (A * B * B * B * A * A * A)
  | ⟨56, _⟩ => ((3587/50400000 : ℝ) + (-3379/5400000 : ℝ) * p + (1673/2700000 : ℝ) * p^2) • (A * B * B * B * A * A * B)
  | ⟨57, _⟩ => ((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * p + (-1327/2700000 : ℝ) * p^2) • (A * B * B * B * A * B * A)
  | ⟨58, _⟩ => ((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * p + (-1327/2700000 : ℝ) * p^2) • (A * B * B * B * A * B * B)
  | ⟨59, _⟩ => ((11/37800000 : ℝ) + (-167/4800000 : ℝ) * p + (721/1350000 : ℝ) * p^2) • (A * B * B * B * B * A * A)
  | ⟨60, _⟩ => ((67/2520000 : ℝ) + (-229/720000 : ℝ) * p + (1619/1080000 : ℝ) * p^2) • (A * B * B * B * B * A * B)
  | ⟨61, _⟩ => ((-67/6300000 : ℝ) + (229/1800000 : ℝ) * p + (-1619/2700000 : ℝ) * p^2) • (A * B * B * B * B * B * A)
  | ⟨62, _⟩ => ((449/75600000 : ℝ) + (-1607/32400000 : ℝ) * p + (53/5400000 : ℝ) * p^2) • (A * B * B * B * B * B * B)
  | ⟨63, _⟩ => ((-17/14515200 : ℝ) + (73/8294400 : ℝ) * p + (1/28800 : ℝ) * p^2) • (B * A * A * A * A * A * A)
  | ⟨64, _⟩ => ((-331/60480000 : ℝ) + (109/2160000 : ℝ) * p + (-107/4320000 : ℝ) * p^2) • (B * A * A * A * A * A * B)
  | ⟨65, _⟩ => ((331/24192000 : ℝ) + (-109/864000 : ℝ) * p + (107/1728000 : ℝ) * p^2) • (B * A * A * A * A * B * A)
  | ⟨66, _⟩ => ((331/24192000 : ℝ) + (-109/864000 : ℝ) * p + (107/1728000 : ℝ) * p^2) • (B * A * A * A * A * B * B)
  | ⟨67, _⟩ => ((-4091/302400000 : ℝ) + (281/2700000 : ℝ) * p + (13423/21600000 : ℝ) * p^2) • (B * A * A * A * B * A * A)
  | ⟨68, _⟩ => ((-2357/151200000 : ℝ) + (349/2700000 : ℝ) * p + (937/1350000 : ℝ) * p^2) • (B * A * A * A * B * A * B)
  | ⟨69, _⟩ => ((-289/25200000 : ℝ) + (71/900000 : ℝ) * p + (5927/10800000 : ℝ) * p^2) • (B * A * A * A * B * B * A)
  | ⟨70, _⟩ => ((-233/18144000 : ℝ) + (31/324000 : ℝ) * p + (43/72000 : ℝ) * p^2) • (B * A * A * A * B * B * B)
  | ⟨71, _⟩ => ((1999/302400000 : ℝ) + (-647/21600000 : ℝ) * p + (-671/675000 : ℝ) * p^2) • (B * A * A * B * A * A * A)
  | ⟨72, _⟩ => ((-1187/50400000 : ℝ) + (443/1800000 : ℝ) * p + (-1963/1200000 : ℝ) * p^2) • (B * A * A * B * A * A * B)
  | ⟨73, _⟩ => ((911/16800000 : ℝ) + (-203/450000 : ℝ) * p + (-631/900000 : ℝ) * p^2) • (B * A * A * B * A * B * A)
  | ⟨74, _⟩ => ((911/16800000 : ℝ) + (-203/450000 : ℝ) * p + (-631/900000 : ℝ) * p^2) • (B * A * A * B * A * B * B)
  | ⟨75, _⟩ => ((-1093/100800000 : ℝ) + (829/7200000 : ℝ) * p + (-2323/3600000 : ℝ) * p^2) • (B * A * A * B * B * A * A)
  | ⟨76, _⟩ => ((-5107/50400000 : ℝ) + (283/300000 : ℝ) * p + (-4627/1800000 : ℝ) * p^2) • (B * A * A * B * B * A * B)
  | ⟨77, _⟩ => ((3587/50400000 : ℝ) + (-3379/5400000 : ℝ) * p + (1673/2700000 : ℝ) * p^2) • (B * A * A * B * B * B * A)
  | ⟨78, _⟩ => ((41/3780000 : ℝ) + (-53/720000 : ℝ) * p + (-239/360000 : ℝ) * p^2) • (B * A * A * B * B * B * B)
  | ⟨79, _⟩ => ((-9281/604800000 : ℝ) + (343/3200000 : ℝ) * p + (10831/14400000 : ℝ) * p^2) • (B * A * B * A * A * A * A)
  | ⟨80, _⟩ => ((-2357/151200000 : ℝ) + (349/2700000 : ℝ) * p + (937/1350000 : ℝ) * p^2) • (B * A * B * A * A * A * B)
  | ⟨81, _⟩ => ((111/2800000 : ℝ) + (-193/450000 : ℝ) * p + (3403/1800000 : ℝ) * p^2) • (B * A * B * A * A * B * A)
  | ⟨82, _⟩ => ((111/2800000 : ℝ) + (-193/450000 : ℝ) * p + (3403/1800000 : ℝ) * p^2) • (B * A * B * A * A * B * B)
  | ⟨83, _⟩ => ((-509/10080000 : ℝ) + (151/360000 : ℝ) * p + (167/120000 : ℝ) * p^2) • (B * A * B * A * B * A * A)
  | ⟨84, _⟩ => ((47/3150000 : ℝ) + (-19/150000 : ℝ) * p + (1243/450000 : ℝ) * p^2) • (B * A * B * A * B * A * B)
  | ⟨85, _⟩ => ((-2921/25200000 : ℝ) + (869/900000 : ℝ) * p + (19/900000 : ℝ) * p^2) • (B * A * B * A * B * B * A)
  | ⟨86, _⟩ => ((-911/12600000 : ℝ) + (203/337500 : ℝ) * p + (631/675000 : ℝ) * p^2) • (B * A * B * A * B * B * B)
  | ⟨87, _⟩ => ((-587/16800000 : ℝ) + (6673/21600000 : ℝ) * p + (-10451/10800000 : ℝ) * p^2) • (B * A * B * B * A * A * A)
  | ⟨88, _⟩ => ((-5107/50400000 : ℝ) + (283/300000 : ℝ) * p + (-4627/1800000 : ℝ) * p^2) • (B * A * B * B * A * A * B)
  | ⟨89, _⟩ => ((4919/25200000 : ℝ) + (-547/300000 : ℝ) * p + (47/12500 : ℝ) * p^2) • (B * A * B * B * A * B * A)
  | ⟨90, _⟩ => ((4919/25200000 : ℝ) + (-547/300000 : ℝ) * p + (47/12500 : ℝ) * p^2) • (B * A * B * B * A * B * B)
  | ⟨91, _⟩ => ((-22573/151200000 : ℝ) + (14519/10800000 : ℝ) * p + (-1019/450000 : ℝ) * p^2) • (B * A * B * B * B * A * A)
  | ⟨92, _⟩ => ((-4919/18900000 : ℝ) + (547/225000 : ℝ) * p + (-47/9375 : ℝ) * p^2) • (B * A * B * B * B * A * B)
  | ⟨93, _⟩ => ((67/2520000 : ℝ) + (-229/720000 : ℝ) * p + (1619/1080000 : ℝ) * p^2) • (B * A * B * B * B * B * A)
  | ⟨94, _⟩ => ((-449/12600000 : ℝ) + (1607/5400000 : ℝ) * p + (-53/900000 : ℝ) * p^2) • (B * A * B * B * B * B * B)
  | ⟨95, _⟩ => ((17/2419200 : ℝ) + (-73/1382400 : ℝ) * p + (-1/4800 : ℝ) * p^2) • (B * B * A * A * A * A * A)
  | ⟨96, _⟩ => ((331/24192000 : ℝ) + (-109/864000 : ℝ) * p + (107/1728000 : ℝ) * p^2) • (B * B * A * A * A * A * B)
  | ⟨97, _⟩ => ((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * p + (-2683/1800000 : ℝ) * p^2) • (B * B * A * A * A * B * A)
  | ⟨98, _⟩ => ((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * p + (-2683/1800000 : ℝ) * p^2) • (B * B * A * A * A * B * B)
  | ⟨99, _⟩ => ((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * p + (2683/2400000 : ℝ) * p^2) • (B * B * A * A * B * A * A)
  | ⟨100, _⟩ => ((111/2800000 : ℝ) + (-193/450000 : ℝ) * p + (3403/1800000 : ℝ) * p^2) • (B * B * A * A * B * A * B)
  | ⟨101, _⟩ => ((47/25200000 : ℝ) + (-19/1200000 : ℝ) * p + (1243/3600000 : ℝ) * p^2) • (B * B * A * A * B * B * A)
  | ⟨102, _⟩ => ((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * p + (2323/2700000 : ℝ) * p^2) • (B * B * A * A * B * B * B)
  | ⟨103, _⟩ => ((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * p + (-11021/10800000 : ℝ) * p^2) • (B * B * A * B * A * A * A)
  | ⟨104, _⟩ => ((911/16800000 : ℝ) + (-203/450000 : ℝ) * p + (-631/900000 : ℝ) * p^2) • (B * B * A * B * A * A * B)
  | ⟨105, _⟩ => ((-1093/12600000 : ℝ) + (829/900000 : ℝ) * p + (-2323/450000 : ℝ) * p^2) • (B * B * A * B * A * B * A)
  | ⟨106, _⟩ => ((-1093/12600000 : ℝ) + (829/900000 : ℝ) * p + (-2323/450000 : ℝ) * p^2) • (B * B * A * B * A * B * B)
  | ⟨107, _⟩ => ((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * p + (10087/3600000 : ℝ) * p^2) • (B * B * A * B * B * A * A)
  | ⟨108, _⟩ => ((4919/25200000 : ℝ) + (-547/300000 : ℝ) * p + (47/12500 : ℝ) * p^2) • (B * B * A * B * B * A * B)
  | ⟨109, _⟩ => ((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * p + (-1327/2700000 : ℝ) * p^2) • (B * B * A * B * B * B * A)
  | ⟨110, _⟩ => ((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * p + (53/360000 : ℝ) * p^2) • (B * B * A * B * B * B * B)
  | ⟨111, _⟩ => ((-3691/201600000 : ℝ) + (9091/64800000 : ℝ) * p + (19169/43200000 : ℝ) * p^2) • (B * B * B * A * A * A * A)
  | ⟨112, _⟩ => ((-233/18144000 : ℝ) + (31/324000 : ℝ) * p + (43/72000 : ℝ) * p^2) • (B * B * B * A * A * A * B)
  | ⟨113, _⟩ => ((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * p + (2323/2700000 : ℝ) * p^2) • (B * B * B * A * A * B * A)
  | ⟨114, _⟩ => ((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * p + (2323/2700000 : ℝ) * p^2) • (B * B * B * A * A * B * B)
  | ⟨115, _⟩ => ((-5401/50400000 : ℝ) + (9659/10800000 : ℝ) * p + (467/5400000 : ℝ) * p^2) • (B * B * B * A * B * A * A)
  | ⟨116, _⟩ => ((-911/12600000 : ℝ) + (203/337500 : ℝ) * p + (631/675000 : ℝ) * p^2) • (B * B * B * A * B * A * B)
  | ⟨117, _⟩ => ((-1193/8400000 : ℝ) + (2137/1800000 : ℝ) * p + (-2057/2700000 : ℝ) * p^2) • (B * B * B * A * B * B * A)
  | ⟨118, _⟩ => ((-449/3780000 : ℝ) + (1607/1620000 : ℝ) * p + (-53/270000 : ℝ) * p^2) • (B * B * B * A * B * B * B)
  | ⟨119, _⟩ => ((11969/453600000 : ℝ) + (-27103/129600000 : ℝ) * p + (-4169/10800000 : ℝ) * p^2) • (B * B * B * B * A * A * A)
  | ⟨120, _⟩ => ((41/3780000 : ℝ) + (-53/720000 : ℝ) * p + (-239/360000 : ℝ) * p^2) • (B * B * B * B * A * A * B)
  | ⟨121, _⟩ => ((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * p + (53/360000 : ℝ) * p^2) • (B * B * B * B * A * B * A)
  | ⟨122, _⟩ => ((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * p + (53/360000 : ℝ) * p^2) • (B * B * B * B * A * B * B)
  | ⟨123, _⟩ => ((-1511/75600000 : ℝ) + (883/5400000 : ℝ) * p + (31/300000 : ℝ) * p^2) • (B * B * B * B * B * A * A)
  | ⟨124, _⟩ => ((-449/12600000 : ℝ) + (1607/5400000 : ℝ) * p + (-53/900000 : ℝ) * p^2) • (B * B * B * B * B * A * B)
  | ⟨125, _⟩ => ((449/75600000 : ℝ) + (-1607/32400000 : ℝ) * p + (53/5400000 : ℝ) * p^2) • (B * B * B * B * B * B * A)
  | ⟨_ + 126, h⟩ => absurd h (by omega)


-- Per-index upper bound `K_i ≥ |c_i(p)|` for `p ∈ [41449/10⁵, 41450/10⁵]`
-- (the interval containing `suzukiP`). Rounded up to 10⁻¹² precision so the
-- nlinarith proof in `r7Term_norm_le` has comfortable slack.
--
-- Defined on `Nat` (rather than `Fin 126`) so `Finset.sum_range_succ` reduction
-- in `sum_r7Bound_le` doesn't get stuck on `Fin.succ` chains.
--
-- `Σ_{k<126} r7BoundN k = 1950990333 / 10¹¹ ≤ bchR7UniformConstant = 0.01951`.
set_option maxHeartbeats 800000 in
private noncomputable def r7BoundN : Nat → ℝ
  | 0 => 527657/62500000000
  | 1 => 50655069/1000000000000
  | 2 => 50655069/1000000000000
  | 3 => 126637671/1000000000000
  | 4 => 158311207/1000000000000
  | 5 => 18992827/200000000000
  | 6 => 58039913/500000000000
  | 7 => 42212557/250000000000
  | 8 => 44149369/250000000000
  | 9 => 70012469/250000000000
  | 10 => 70012469/250000000000
  | 11 => 49903331/1000000000000
  | 12 => 18286269/250000000000
  | 13 => 2222487/20000000000
  | 14 => 63309423/500000000000
  | 15 => 126637671/1000000000000
  | 16 => 85237/625000000
  | 17 => 12065483/100000000000
  | 18 => 12065483/100000000000
  | 19 => 18713749/62500000000
  | 20 => 362466289/1000000000000
  | 21 => 2954671/12500000000
  | 22 => 5568091/20000000000
  | 23 => 49903331/1000000000000
  | 24 => 73983521/1000000000000
  | 25 => 246799/50000000000
  | 26 => 246799/50000000000
  | 27 => 46033871/1000000000000
  | 28 => 18892077/1000000000000
  | 29 => 3881463/50000000000
  | 30 => 3277269/50000000000
  | 31 => 50655069/1000000000000
  | 32 => 27971323/1000000000000
  | 33 => 160873107/1000000000000
  | 34 => 160873107/1000000000000
  | 35 => 12065483/100000000000
  | 36 => 46671309/250000000000
  | 37 => 2184977/40000000000
  | 38 => 19728939/200000000000
  | 39 => 70012469/250000000000
  | 40 => 253217441/1000000000000
  | 41 => 591868167/1000000000000
  | 42 => 591868167/1000000000000
  | 43 => 246799/50000000000
  | 44 => 85433287/1000000000000
  | 45 => 247663607/1000000000000
  | 46 => 12124921/62500000000
  | 47 => 18992827/200000000000
  | 48 => 5776001/50000000000
  | 49 => 2184977/40000000000
  | 50 => 2184977/40000000000
  | 51 => 2954671/12500000000
  | 52 => 57587437/200000000000
  | 53 => 7392407/40000000000
  | 54 => 43837169/200000000000
  | 55 => 2222487/20000000000
  | 56 => 81740181/1000000000000
  | 57 => 247663607/1000000000000
  | 58 => 247663607/1000000000000
  | 59 => 3881463/50000000000
  | 60 => 76154783/500000000000
  | 61 => 60923827/1000000000000
  | 62 => 51733/4000000000
  | 63 => 527657/62500000000
  | 64 => 1118853/100000000000
  | 65 => 27971323/1000000000000
  | 66 => 27971323/1000000000000
  | 67 => 85237/625000000
  | 68 => 157238379/1000000000000
  | 69 => 5776001/50000000000
  | 70 => 6471307/50000000000
  | 71 => 44149369/250000000000
  | 72 => 101295733/500000000000
  | 73 => 253217441/1000000000000
  | 74 => 253217441/1000000000000
  | 75 => 73983521/1000000000000
  | 76 => 37991373/250000000000
  | 77 => 81740181/1000000000000
  | 78 => 133728161/1000000000000
  | 79 => 158311207/1000000000000
  | 80 => 157238379/1000000000000
  | 81 => 46671309/250000000000
  | 82 => 46671309/250000000000
  | 83 => 362466289/1000000000000
  | 84 => 436995393/1000000000000
  | 85 => 57587437/200000000000
  | 86 => 168811627/500000000000
  | 87 => 18286269/250000000000
  | 88 => 37991373/250000000000
  | 89 => 85433287/1000000000000
  | 90 => 85433287/1000000000000
  | 91 => 18892077/1000000000000
  | 92 => 113911049/1000000000000
  | 93 => 76154783/500000000000
  | 94 => 15519899/200000000000
  | 95 => 50655069/1000000000000
  | 96 => 27971323/1000000000000
  | 97 => 160873107/1000000000000
  | 98 => 160873107/1000000000000
  | 99 => 12065483/100000000000
  | 100 => 46671309/250000000000
  | 101 => 2184977/40000000000
  | 102 => 19728939/200000000000
  | 103 => 70012469/250000000000
  | 104 => 253217441/1000000000000
  | 105 => 591868167/1000000000000
  | 106 => 591868167/1000000000000
  | 107 => 246799/50000000000
  | 108 => 85433287/1000000000000
  | 109 => 247663607/1000000000000
  | 110 => 12124921/62500000000
  | 111 => 58039913/500000000000
  | 112 => 6471307/50000000000
  | 113 => 19728939/200000000000
  | 114 => 19728939/200000000000
  | 115 => 5568091/20000000000
  | 116 => 168811627/500000000000
  | 117 => 43837169/200000000000
  | 118 => 258664981/1000000000000
  | 119 => 63309423/500000000000
  | 120 => 133728161/1000000000000
  | 121 => 12124921/62500000000
  | 122 => 12124921/62500000000
  | 123 => 3277269/50000000000
  | 124 => 15519899/200000000000
  | 125 => 51733/4000000000
  | _ => 0

-- Fin-indexed wrapper around `r7BoundN` (for use with `Finset.sum (Fin 126)`).
private noncomputable def r7Bound (i : Fin 126) : ℝ := r7BoundN i.val


set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 10000 in
/-- The explicit τ⁷ element `R₇` of the Suzuki-S4 BCH expansion: the
sum of 126 non-zero 7-letter Childs-words at Suzuki `p`, with coefficients
that are quadratic-in-p polynomials (after Suzuki-cubic reduction).

`suzuki5_R7 A B suzukiP` is the leading τ⁷ term in
`log(suzuki5Product A B suzukiP τ) − τ•(A+B)` modulo `O(τ⁸)`. -/
-- BEGIN GENERATED SUZUKI R7 EXPLICIT POLYNOMIAL
noncomputable def suzuki5_R7 (A B : 𝔸) (p : ℝ) : 𝔸 :=
  ((-17 / 14515200 : ℝ) + (73 / 8294400 : ℝ) * p + (1 / 28800 : ℝ) * p ^ 2) • (A * A * A * A * A * A * B)
  + ((17 / 2419200 : ℝ) + (-73 / 1382400 : ℝ) * p + (-1 / 4800 : ℝ) * p ^ 2) • (A * A * A * A * A * B * A)
  + ((17 / 2419200 : ℝ) + (-73 / 1382400 : ℝ) * p + (-1 / 4800 : ℝ) * p ^ 2) • (A * A * A * A * A * B * B)
  + ((-17 / 967680 : ℝ) + (73 / 552960 : ℝ) * p + (1 / 1920 : ℝ) * p ^ 2) • (A * A * A * A * B * A * A)
  + ((-9281 / 604800000 : ℝ) + (343 / 3200000 : ℝ) * p + (10831 / 14400000 : ℝ) * p ^ 2) • (A * A * A * A * B * A * B)
  + ((-11969 / 604800000 : ℝ) + (27103 / 172800000 : ℝ) * p + (4169 / 14400000 : ℝ) * p ^ 2) • (A * A * A * A * B * B * A)
  + ((-3691 / 201600000 : ℝ) + (9091 / 64800000 : ℝ) * p + (19169 / 43200000 : ℝ) * p ^ 2) • (A * A * A * A * B * B * B)
  + ((17 / 725760 : ℝ) + (-73 / 414720 : ℝ) * p + (-1 / 1440 : ℝ) * p ^ 2) • (A * A * A * B * A * A * A)
  + ((1999 / 302400000 : ℝ) + (-647 / 21600000 : ℝ) * p + (-671 / 675000 : ℝ) * p ^ 2) • (A * A * A * B * A * A * B)
  + ((3641 / 75600000 : ℝ) + (-7967 / 21600000 : ℝ) * p + (-11021 / 10800000 : ℝ) * p ^ 2) • (A * A * A * B * A * B * A)
  + ((3641 / 75600000 : ℝ) + (-7967 / 21600000 : ℝ) * p + (-11021 / 10800000 : ℝ) * p ^ 2) • (A * A * A * B * A * B * B)
  + ((4687 / 302400000 : ℝ) + (-1241 / 9600000 : ℝ) * p + (-743 / 10800000 : ℝ) * p ^ 2) • (A * A * A * B * B * A * A)
  + ((-587 / 16800000 : ℝ) + (6673 / 21600000 : ℝ) * p + (-10451 / 10800000 : ℝ) * p ^ 2) • (A * A * A * B * B * A * B)
  + ((4537 / 75600000 : ℝ) + (-16241 / 32400000 : ℝ) * p + (2303 / 10800000 : ℝ) * p ^ 2) • (A * A * A * B * B * B * A)
  + ((11969 / 453600000 : ℝ) + (-27103 / 129600000 : ℝ) * p + (-4169 / 10800000 : ℝ) * p ^ 2) • (A * A * A * B * B * B * B)
  + ((-17 / 967680 : ℝ) + (73 / 552960 : ℝ) * p + (1 / 1920 : ℝ) * p ^ 2) • (A * A * B * A * A * A * A)
  + ((-4091 / 302400000 : ℝ) + (281 / 2700000 : ℝ) * p + (13423 / 21600000 : ℝ) * p ^ 2) • (A * A * B * A * A * A * B)
  + ((523 / 25200000 : ℝ) + (-1601 / 7200000 : ℝ) * p + (2683 / 2400000 : ℝ) * p ^ 2) • (A * A * B * A * A * B * A)
  + ((523 / 25200000 : ℝ) + (-1601 / 7200000 : ℝ) * p + (2683 / 2400000 : ℝ) * p ^ 2) • (A * A * B * A * A * B * B)
  + ((-4687 / 50400000 : ℝ) + (1241 / 1600000 : ℝ) * p + (743 / 1800000 : ℝ) * p ^ 2) • (A * A * B * A * B * A * A)
  + ((-509 / 10080000 : ℝ) + (151 / 360000 : ℝ) * p + (167 / 120000 : ℝ) * p ^ 2) • (A * A * B * A * B * A * B)
  + ((-6829 / 50400000 : ℝ) + (8149 / 7200000 : ℝ) * p + (-1019 / 1800000 : ℝ) * p ^ 2) • (A * A * B * A * B * B * A)
  + ((-5401 / 50400000 : ℝ) + (9659 / 10800000 : ℝ) * p + (467 / 5400000 : ℝ) * p ^ 2) • (A * A * B * A * B * B * B)
  + ((4687 / 302400000 : ℝ) + (-1241 / 9600000 : ℝ) * p + (-743 / 10800000 : ℝ) * p ^ 2) • (A * A * B * B * A * A * A)
  + ((-1093 / 100800000 : ℝ) + (829 / 7200000 : ℝ) * p + (-2323 / 3600000 : ℝ) * p ^ 2) • (A * A * B * B * A * A * B)
  + ((8921 / 50400000 : ℝ) + (-11351 / 7200000 : ℝ) * p + (10087 / 3600000 : ℝ) * p ^ 2) • (A * A * B * B * A * B * A)
  + ((8921 / 50400000 : ℝ) + (-11351 / 7200000 : ℝ) * p + (10087 / 3600000 : ℝ) * p ^ 2) • (A * A * B * B * A * B * B)
  + ((-1861 / 16800000 : ℝ) + (5261 / 5400000 : ℝ) * p + (-647 / 450000 : ℝ) * p ^ 2) • (A * A * B * B * B * A * A)
  + ((-22573 / 151200000 : ℝ) + (14519 / 10800000 : ℝ) * p + (-1019 / 450000 : ℝ) * p ^ 2) • (A * A * B * B * B * A * B)
  + ((11 / 37800000 : ℝ) + (-167 / 4800000 : ℝ) * p + (721 / 1350000 : ℝ) * p ^ 2) • (A * A * B * B * B * B * A)
  + ((-1511 / 75600000 : ℝ) + (883 / 5400000 : ℝ) * p + (31 / 300000 : ℝ) * p ^ 2) • (A * A * B * B * B * B * B)
  + ((17 / 2419200 : ℝ) + (-73 / 1382400 : ℝ) * p + (-1 / 4800 : ℝ) * p ^ 2) • (A * B * A * A * A * A * A)
  + ((331 / 24192000 : ℝ) + (-109 / 864000 : ℝ) * p + (107 / 1728000 : ℝ) * p ^ 2) • (A * B * A * A * A * A * B)
  + ((-523 / 18900000 : ℝ) + (1601 / 5400000 : ℝ) * p + (-2683 / 1800000 : ℝ) * p ^ 2) • (A * B * A * A * A * B * A)
  + ((-523 / 18900000 : ℝ) + (1601 / 5400000 : ℝ) * p + (-2683 / 1800000 : ℝ) * p ^ 2) • (A * B * A * A * A * B * B)
  + ((523 / 25200000 : ℝ) + (-1601 / 7200000 : ℝ) * p + (2683 / 2400000 : ℝ) * p ^ 2) • (A * B * A * A * B * A * A)
  + ((111 / 2800000 : ℝ) + (-193 / 450000 : ℝ) * p + (3403 / 1800000 : ℝ) * p ^ 2) • (A * B * A * A * B * A * B)
  + ((47 / 25200000 : ℝ) + (-19 / 1200000 : ℝ) * p + (1243 / 3600000 : ℝ) * p ^ 2) • (A * B * A * A * B * B * A)
  + ((1093 / 75600000 : ℝ) + (-829 / 5400000 : ℝ) * p + (2323 / 2700000 : ℝ) * p ^ 2) • (A * B * A * A * B * B * B)
  + ((3641 / 75600000 : ℝ) + (-7967 / 21600000 : ℝ) * p + (-11021 / 10800000 : ℝ) * p ^ 2) • (A * B * A * B * A * A * A)
  + ((911 / 16800000 : ℝ) + (-203 / 450000 : ℝ) * p + (-631 / 900000 : ℝ) * p ^ 2) • (A * B * A * B * A * A * B)
  + ((-1093 / 12600000 : ℝ) + (829 / 900000 : ℝ) * p + (-2323 / 450000 : ℝ) * p ^ 2) • (A * B * A * B * A * B * A)
  + ((-1093 / 12600000 : ℝ) + (829 / 900000 : ℝ) * p + (-2323 / 450000 : ℝ) * p ^ 2) • (A * B * A * B * A * B * B)
  + ((8921 / 50400000 : ℝ) + (-11351 / 7200000 : ℝ) * p + (10087 / 3600000 : ℝ) * p ^ 2) • (A * B * A * B * B * A * A)
  + ((4919 / 25200000 : ℝ) + (-547 / 300000 : ℝ) * p + (47 / 12500 : ℝ) * p ^ 2) • (A * B * A * B * B * A * B)
  + ((2909 / 37800000 : ℝ) + (-1043 / 1800000 : ℝ) * p + (-1327 / 2700000 : ℝ) * p ^ 2) • (A * B * A * B * B * B * A)
  + ((449 / 5040000 : ℝ) + (-1607 / 2160000 : ℝ) * p + (53 / 360000 : ℝ) * p ^ 2) • (A * B * A * B * B * B * B)
  + ((-11969 / 604800000 : ℝ) + (27103 / 172800000 : ℝ) * p + (4169 / 14400000 : ℝ) * p ^ 2) • (A * B * B * A * A * A * A)
  + ((-289 / 25200000 : ℝ) + (71 / 900000 : ℝ) * p + (5927 / 10800000 : ℝ) * p ^ 2) • (A * B * B * A * A * A * B)
  + ((47 / 25200000 : ℝ) + (-19 / 1200000 : ℝ) * p + (1243 / 3600000 : ℝ) * p ^ 2) • (A * B * B * A * A * B * A)
  + ((47 / 25200000 : ℝ) + (-19 / 1200000 : ℝ) * p + (1243 / 3600000 : ℝ) * p ^ 2) • (A * B * B * A * A * B * B)
  + ((-6829 / 50400000 : ℝ) + (8149 / 7200000 : ℝ) * p + (-1019 / 1800000 : ℝ) * p ^ 2) • (A * B * B * A * B * A * A)
  + ((-2921 / 25200000 : ℝ) + (869 / 900000 : ℝ) * p + (19 / 900000 : ℝ) * p ^ 2) • (A * B * B * A * B * A * B)
  + ((-977 / 6300000 : ℝ) + (4673 / 3600000 : ℝ) * p + (-173 / 150000 : ℝ) * p ^ 2) • (A * B * B * A * B * B * A)
  + ((-1193 / 8400000 : ℝ) + (2137 / 1800000 : ℝ) * p + (-2057 / 2700000 : ℝ) * p ^ 2) • (A * B * B * A * B * B * B)
  + ((4537 / 75600000 : ℝ) + (-16241 / 32400000 : ℝ) * p + (2303 / 10800000 : ℝ) * p ^ 2) • (A * B * B * B * A * A * A)
  + ((3587 / 50400000 : ℝ) + (-3379 / 5400000 : ℝ) * p + (1673 / 2700000 : ℝ) * p ^ 2) • (A * B * B * B * A * A * B)
  + ((2909 / 37800000 : ℝ) + (-1043 / 1800000 : ℝ) * p + (-1327 / 2700000 : ℝ) * p ^ 2) • (A * B * B * B * A * B * A)
  + ((2909 / 37800000 : ℝ) + (-1043 / 1800000 : ℝ) * p + (-1327 / 2700000 : ℝ) * p ^ 2) • (A * B * B * B * A * B * B)
  + ((11 / 37800000 : ℝ) + (-167 / 4800000 : ℝ) * p + (721 / 1350000 : ℝ) * p ^ 2) • (A * B * B * B * B * A * A)
  + ((67 / 2520000 : ℝ) + (-229 / 720000 : ℝ) * p + (1619 / 1080000 : ℝ) * p ^ 2) • (A * B * B * B * B * A * B)
  + ((-67 / 6300000 : ℝ) + (229 / 1800000 : ℝ) * p + (-1619 / 2700000 : ℝ) * p ^ 2) • (A * B * B * B * B * B * A)
  + ((449 / 75600000 : ℝ) + (-1607 / 32400000 : ℝ) * p + (53 / 5400000 : ℝ) * p ^ 2) • (A * B * B * B * B * B * B)
  + ((-17 / 14515200 : ℝ) + (73 / 8294400 : ℝ) * p + (1 / 28800 : ℝ) * p ^ 2) • (B * A * A * A * A * A * A)
  + ((-331 / 60480000 : ℝ) + (109 / 2160000 : ℝ) * p + (-107 / 4320000 : ℝ) * p ^ 2) • (B * A * A * A * A * A * B)
  + ((331 / 24192000 : ℝ) + (-109 / 864000 : ℝ) * p + (107 / 1728000 : ℝ) * p ^ 2) • (B * A * A * A * A * B * A)
  + ((331 / 24192000 : ℝ) + (-109 / 864000 : ℝ) * p + (107 / 1728000 : ℝ) * p ^ 2) • (B * A * A * A * A * B * B)
  + ((-4091 / 302400000 : ℝ) + (281 / 2700000 : ℝ) * p + (13423 / 21600000 : ℝ) * p ^ 2) • (B * A * A * A * B * A * A)
  + ((-2357 / 151200000 : ℝ) + (349 / 2700000 : ℝ) * p + (937 / 1350000 : ℝ) * p ^ 2) • (B * A * A * A * B * A * B)
  + ((-289 / 25200000 : ℝ) + (71 / 900000 : ℝ) * p + (5927 / 10800000 : ℝ) * p ^ 2) • (B * A * A * A * B * B * A)
  + ((-233 / 18144000 : ℝ) + (31 / 324000 : ℝ) * p + (43 / 72000 : ℝ) * p ^ 2) • (B * A * A * A * B * B * B)
  + ((1999 / 302400000 : ℝ) + (-647 / 21600000 : ℝ) * p + (-671 / 675000 : ℝ) * p ^ 2) • (B * A * A * B * A * A * A)
  + ((-1187 / 50400000 : ℝ) + (443 / 1800000 : ℝ) * p + (-1963 / 1200000 : ℝ) * p ^ 2) • (B * A * A * B * A * A * B)
  + ((911 / 16800000 : ℝ) + (-203 / 450000 : ℝ) * p + (-631 / 900000 : ℝ) * p ^ 2) • (B * A * A * B * A * B * A)
  + ((911 / 16800000 : ℝ) + (-203 / 450000 : ℝ) * p + (-631 / 900000 : ℝ) * p ^ 2) • (B * A * A * B * A * B * B)
  + ((-1093 / 100800000 : ℝ) + (829 / 7200000 : ℝ) * p + (-2323 / 3600000 : ℝ) * p ^ 2) • (B * A * A * B * B * A * A)
  + ((-5107 / 50400000 : ℝ) + (283 / 300000 : ℝ) * p + (-4627 / 1800000 : ℝ) * p ^ 2) • (B * A * A * B * B * A * B)
  + ((3587 / 50400000 : ℝ) + (-3379 / 5400000 : ℝ) * p + (1673 / 2700000 : ℝ) * p ^ 2) • (B * A * A * B * B * B * A)
  + ((41 / 3780000 : ℝ) + (-53 / 720000 : ℝ) * p + (-239 / 360000 : ℝ) * p ^ 2) • (B * A * A * B * B * B * B)
  + ((-9281 / 604800000 : ℝ) + (343 / 3200000 : ℝ) * p + (10831 / 14400000 : ℝ) * p ^ 2) • (B * A * B * A * A * A * A)
  + ((-2357 / 151200000 : ℝ) + (349 / 2700000 : ℝ) * p + (937 / 1350000 : ℝ) * p ^ 2) • (B * A * B * A * A * A * B)
  + ((111 / 2800000 : ℝ) + (-193 / 450000 : ℝ) * p + (3403 / 1800000 : ℝ) * p ^ 2) • (B * A * B * A * A * B * A)
  + ((111 / 2800000 : ℝ) + (-193 / 450000 : ℝ) * p + (3403 / 1800000 : ℝ) * p ^ 2) • (B * A * B * A * A * B * B)
  + ((-509 / 10080000 : ℝ) + (151 / 360000 : ℝ) * p + (167 / 120000 : ℝ) * p ^ 2) • (B * A * B * A * B * A * A)
  + ((47 / 3150000 : ℝ) + (-19 / 150000 : ℝ) * p + (1243 / 450000 : ℝ) * p ^ 2) • (B * A * B * A * B * A * B)
  + ((-2921 / 25200000 : ℝ) + (869 / 900000 : ℝ) * p + (19 / 900000 : ℝ) * p ^ 2) • (B * A * B * A * B * B * A)
  + ((-911 / 12600000 : ℝ) + (203 / 337500 : ℝ) * p + (631 / 675000 : ℝ) * p ^ 2) • (B * A * B * A * B * B * B)
  + ((-587 / 16800000 : ℝ) + (6673 / 21600000 : ℝ) * p + (-10451 / 10800000 : ℝ) * p ^ 2) • (B * A * B * B * A * A * A)
  + ((-5107 / 50400000 : ℝ) + (283 / 300000 : ℝ) * p + (-4627 / 1800000 : ℝ) * p ^ 2) • (B * A * B * B * A * A * B)
  + ((4919 / 25200000 : ℝ) + (-547 / 300000 : ℝ) * p + (47 / 12500 : ℝ) * p ^ 2) • (B * A * B * B * A * B * A)
  + ((4919 / 25200000 : ℝ) + (-547 / 300000 : ℝ) * p + (47 / 12500 : ℝ) * p ^ 2) • (B * A * B * B * A * B * B)
  + ((-22573 / 151200000 : ℝ) + (14519 / 10800000 : ℝ) * p + (-1019 / 450000 : ℝ) * p ^ 2) • (B * A * B * B * B * A * A)
  + ((-4919 / 18900000 : ℝ) + (547 / 225000 : ℝ) * p + (-47 / 9375 : ℝ) * p ^ 2) • (B * A * B * B * B * A * B)
  + ((67 / 2520000 : ℝ) + (-229 / 720000 : ℝ) * p + (1619 / 1080000 : ℝ) * p ^ 2) • (B * A * B * B * B * B * A)
  + ((-449 / 12600000 : ℝ) + (1607 / 5400000 : ℝ) * p + (-53 / 900000 : ℝ) * p ^ 2) • (B * A * B * B * B * B * B)
  + ((17 / 2419200 : ℝ) + (-73 / 1382400 : ℝ) * p + (-1 / 4800 : ℝ) * p ^ 2) • (B * B * A * A * A * A * A)
  + ((331 / 24192000 : ℝ) + (-109 / 864000 : ℝ) * p + (107 / 1728000 : ℝ) * p ^ 2) • (B * B * A * A * A * A * B)
  + ((-523 / 18900000 : ℝ) + (1601 / 5400000 : ℝ) * p + (-2683 / 1800000 : ℝ) * p ^ 2) • (B * B * A * A * A * B * A)
  + ((-523 / 18900000 : ℝ) + (1601 / 5400000 : ℝ) * p + (-2683 / 1800000 : ℝ) * p ^ 2) • (B * B * A * A * A * B * B)
  + ((523 / 25200000 : ℝ) + (-1601 / 7200000 : ℝ) * p + (2683 / 2400000 : ℝ) * p ^ 2) • (B * B * A * A * B * A * A)
  + ((111 / 2800000 : ℝ) + (-193 / 450000 : ℝ) * p + (3403 / 1800000 : ℝ) * p ^ 2) • (B * B * A * A * B * A * B)
  + ((47 / 25200000 : ℝ) + (-19 / 1200000 : ℝ) * p + (1243 / 3600000 : ℝ) * p ^ 2) • (B * B * A * A * B * B * A)
  + ((1093 / 75600000 : ℝ) + (-829 / 5400000 : ℝ) * p + (2323 / 2700000 : ℝ) * p ^ 2) • (B * B * A * A * B * B * B)
  + ((3641 / 75600000 : ℝ) + (-7967 / 21600000 : ℝ) * p + (-11021 / 10800000 : ℝ) * p ^ 2) • (B * B * A * B * A * A * A)
  + ((911 / 16800000 : ℝ) + (-203 / 450000 : ℝ) * p + (-631 / 900000 : ℝ) * p ^ 2) • (B * B * A * B * A * A * B)
  + ((-1093 / 12600000 : ℝ) + (829 / 900000 : ℝ) * p + (-2323 / 450000 : ℝ) * p ^ 2) • (B * B * A * B * A * B * A)
  + ((-1093 / 12600000 : ℝ) + (829 / 900000 : ℝ) * p + (-2323 / 450000 : ℝ) * p ^ 2) • (B * B * A * B * A * B * B)
  + ((8921 / 50400000 : ℝ) + (-11351 / 7200000 : ℝ) * p + (10087 / 3600000 : ℝ) * p ^ 2) • (B * B * A * B * B * A * A)
  + ((4919 / 25200000 : ℝ) + (-547 / 300000 : ℝ) * p + (47 / 12500 : ℝ) * p ^ 2) • (B * B * A * B * B * A * B)
  + ((2909 / 37800000 : ℝ) + (-1043 / 1800000 : ℝ) * p + (-1327 / 2700000 : ℝ) * p ^ 2) • (B * B * A * B * B * B * A)
  + ((449 / 5040000 : ℝ) + (-1607 / 2160000 : ℝ) * p + (53 / 360000 : ℝ) * p ^ 2) • (B * B * A * B * B * B * B)
  + ((-3691 / 201600000 : ℝ) + (9091 / 64800000 : ℝ) * p + (19169 / 43200000 : ℝ) * p ^ 2) • (B * B * B * A * A * A * A)
  + ((-233 / 18144000 : ℝ) + (31 / 324000 : ℝ) * p + (43 / 72000 : ℝ) * p ^ 2) • (B * B * B * A * A * A * B)
  + ((1093 / 75600000 : ℝ) + (-829 / 5400000 : ℝ) * p + (2323 / 2700000 : ℝ) * p ^ 2) • (B * B * B * A * A * B * A)
  + ((1093 / 75600000 : ℝ) + (-829 / 5400000 : ℝ) * p + (2323 / 2700000 : ℝ) * p ^ 2) • (B * B * B * A * A * B * B)
  + ((-5401 / 50400000 : ℝ) + (9659 / 10800000 : ℝ) * p + (467 / 5400000 : ℝ) * p ^ 2) • (B * B * B * A * B * A * A)
  + ((-911 / 12600000 : ℝ) + (203 / 337500 : ℝ) * p + (631 / 675000 : ℝ) * p ^ 2) • (B * B * B * A * B * A * B)
  + ((-1193 / 8400000 : ℝ) + (2137 / 1800000 : ℝ) * p + (-2057 / 2700000 : ℝ) * p ^ 2) • (B * B * B * A * B * B * A)
  + ((-449 / 3780000 : ℝ) + (1607 / 1620000 : ℝ) * p + (-53 / 270000 : ℝ) * p ^ 2) • (B * B * B * A * B * B * B)
  + ((11969 / 453600000 : ℝ) + (-27103 / 129600000 : ℝ) * p + (-4169 / 10800000 : ℝ) * p ^ 2) • (B * B * B * B * A * A * A)
  + ((41 / 3780000 : ℝ) + (-53 / 720000 : ℝ) * p + (-239 / 360000 : ℝ) * p ^ 2) • (B * B * B * B * A * A * B)
  + ((449 / 5040000 : ℝ) + (-1607 / 2160000 : ℝ) * p + (53 / 360000 : ℝ) * p ^ 2) • (B * B * B * B * A * B * A)
  + ((449 / 5040000 : ℝ) + (-1607 / 2160000 : ℝ) * p + (53 / 360000 : ℝ) * p ^ 2) • (B * B * B * B * A * B * B)
  + ((-1511 / 75600000 : ℝ) + (883 / 5400000 : ℝ) * p + (31 / 300000 : ℝ) * p ^ 2) • (B * B * B * B * B * A * A)
  + ((-449 / 12600000 : ℝ) + (1607 / 5400000 : ℝ) * p + (-53 / 900000 : ℝ) * p ^ 2) • (B * B * B * B * B * A * B)
  + ((449 / 75600000 : ℝ) + (-1607 / 32400000 : ℝ) * p + (53 / 5400000 : ℝ) * p ^ 2) • (B * B * B * B * B * B * A)
-- END GENERATED SUZUKI R7 EXPLICIT POLYNOMIAL

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 10000 in
private theorem suzuki5_R7_eq_sum_r7Term (A B : 𝔸) (p : ℝ) :
    suzuki5_R7 A B p = ∑ i : Fin 126, r7Term A B p i := by
  unfold suzuki5_R7
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, r7Term, add_zero]
  abel


set_option maxHeartbeats 4000000000 in
set_option maxRecDepth 10000 in
set_option linter.unusedSimpArgs false in
/-- **Exact τ⁷ matching identity.**  Under the Suzuki cubic relation, the
four degree-seven contributions from the outer symmetric BCH expansion are
exactly the explicit 126-word polynomial `suzuki5_R7`.

This is the coefficient identity independently checked by
`scripts/verify_tau7_matching_identity.py`. The Lean proof expands the four
Lie-polynomial forms and `suzuki5_R7`, matches the 126 noncommutative words,
and closes every scalar coefficient using a generated polynomial quotient
certificate for `4p³ + (1-4p)³ = 0`. -/
theorem suzuki5_R7_matching (A B : 𝔸) (p : ℝ) (hcubic : IsSuzukiCubic p) :
    suzuki5_bch_septic_coeff ℝ p • symmetric_bch_septic_poly ℝ A B +
      ((1 / 3 : ℝ) * p * (1 - 4 * p) * (1 - 2 * p) *
        (p ^ 2 - (1 - 4 * p) ^ 2) * (p ^ 2 + (1 - 4 * p) ^ 2)) •
        commBr (A + B) (commBr (A + B) (symmetric_bch_quintic_poly ℝ A B)) +
      ((1 / 3 : ℝ) * p * (1 - 4 * p) * (2 * p ^ 3 + (1 - 4 * p) ^ 3) *
        (p ^ 2 - (1 - 4 * p) ^ 2)) •
        commBr (symmetric_bch_cubic_poly ℝ A B)
          (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B)) +
      (-(1 / 180 : ℝ) * p * (1 - 4 * p) * (1 - 2 * p) *
        (1 - 5 * p) * (1 - 3 * p) * (12 * p ^ 2 - 6 * p - 1)) •
        commBr (A + B) (commBr (A + B) (commBr (A + B)
          (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B)))) =
    suzuki5_R7 A B p := by
  have hcubic' : 4 * p ^ 3 + (1 - 4 * p) ^ 3 = 0 := hcubic
  unfold suzuki5_R7 suzuki5_bch_septic_coeff
  simp only [symmetric_bch_cubic_poly_words]
  unfold symmetric_bch_septic_poly symmetric_bch_quintic_poly
    commBr
  simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    neg_neg, sub_neg_eq_add, neg_smul, mul_assoc]
  match_scalars
  -- BEGIN GENERATED SUZUKI R7 MATCHING CERTIFICATES
  · -- 0: AAAAAAB
    linear_combination (
        (-73 / 138240 : ℝ) * p ^ 4 +
        (11 / 17280 : ℝ) * p ^ 3 +
        (1 / 46080 : ℝ) * p ^ 2 +
        (-197 / 1658880 : ℝ) * p +
        (-1 / 32400 : ℝ)) * hcubic'
  · -- 1: AAAAABA
    linear_combination (
        (73 / 23040 : ℝ) * p ^ 4 +
        (-11 / 2880 : ℝ) * p ^ 3 +
        (-1 / 7680 : ℝ) * p ^ 2 +
        (197 / 276480 : ℝ) * p +
        (1 / 5400 : ℝ)) * hcubic'
  · -- 2: AAAAABB
    linear_combination (
        (73 / 23040 : ℝ) * p ^ 4 +
        (-11 / 2880 : ℝ) * p ^ 3 +
        (-1 / 7680 : ℝ) * p ^ 2 +
        (197 / 276480 : ℝ) * p +
        (1 / 5400 : ℝ)) * hcubic'
  · -- 3: AAAABAA
    linear_combination (
        (-73 / 9216 : ℝ) * p ^ 4 +
        (11 / 1152 : ℝ) * p ^ 3 +
        (1 / 3072 : ℝ) * p ^ 2 +
        (-197 / 110592 : ℝ) * p +
        (-1 / 2160 : ℝ)) * hcubic'
  · -- 4: AAAABAB
    linear_combination (
        (-9 / 1280 : ℝ) * p ^ 4 +
        (521 / 57600 : ℝ) * p ^ 3 +
        (103 / 576000 : ℝ) * p ^ 2 +
        (-10271 / 5760000 : ℝ) * p +
        (-53317 / 86400000 : ℝ)) * hcubic'
  · -- 5: AAAABBA
    linear_combination (
        (-203 / 23040 : ℝ) * p ^ 4 +
        (193 / 19200 : ℝ) * p ^ 3 +
        (17 / 36000 : ℝ) * p ^ 2 +
        (-61499 / 34560000 : ℝ) * p +
        (-26683 / 86400000 : ℝ)) * hcubic'
  · -- 6: AAAABBB
    linear_combination (
        (-71 / 8640 : ℝ) * p ^ 4 +
        (1679 / 172800 : ℝ) * p ^ 3 +
        (647 / 1728000 : ℝ) * p ^ 2 +
        (-11539 / 6480000 : ℝ) * p +
        (-35561 / 86400000 : ℝ)) * hcubic'
  · -- 7: AAABAAA
    linear_combination (
        (73 / 6912 : ℝ) * p ^ 4 +
        (-11 / 864 : ℝ) * p ^ 3 +
        (-1 / 2304 : ℝ) * p ^ 2 +
        (197 / 82944 : ℝ) * p +
        (1 / 1620 : ℝ)) * hcubic'
  · -- 8: AAABAAB
    linear_combination (
        (-43 / 2880 : ℝ) * p ^ 4 +
        (47 / 9600 : ℝ) * p ^ 3 +
        (-59 / 216000 : ℝ) * p ^ 2 +
        (3001 / 4320000 : ℝ) * p +
        (36143 / 43200000 : ℝ)) * hcubic'
  · -- 9: AAABABA
    linear_combination (
        (167 / 2880 : ℝ) * p ^ 4 +
        (-331 / 7200 : ℝ) * p ^ 3 +
        (-73 / 432000 : ℝ) * p ^ 2 +
        (24811 / 4320000 : ℝ) * p +
        (8587 / 10800000 : ℝ)) * hcubic'
  · -- 10: AAABABB
    linear_combination (
        (167 / 2880 : ℝ) * p ^ 4 +
        (-331 / 7200 : ℝ) * p ^ 3 +
        (-73 / 432000 : ℝ) * p ^ 2 +
        (24811 / 4320000 : ℝ) * p +
        (8587 / 10800000 : ℝ)) * hcubic'
  · -- 11: AAABBAA
    linear_combination (
        (-131 / 11520 : ℝ) * p ^ 4 +
        (83 / 28800 : ℝ) * p ^ 3 +
        (-743 / 864000 : ℝ) * p ^ 2 +
        (3959 / 5760000 : ℝ) * p +
        (9509 / 43200000 : ℝ)) * hcubic'
  · -- 12: AAABBAB
    linear_combination (
        (-253 / 2880 : ℝ) * p ^ 4 +
        (803 / 14400 : ℝ) * p ^ 3 +
        (-163 / 432000 : ℝ) * p ^ 2 +
        (-18809 / 4320000 : ℝ) * p +
        (6323 / 7200000 : ℝ)) * hcubic'
  · -- 13: AAABBBA
    linear_combination (
        (271 / 4320 : ℝ) * p ^ 4 +
        (-1051 / 21600 : ℝ) * p ^ 3 +
        (-137 / 144000 : ℝ) * p ^ 2 +
        (37153 / 6480000 : ℝ) * p +
        (-97 / 3600000 : ℝ)) * hcubic'
  · -- 14: AAABBBB
    linear_combination (
        (203 / 17280 : ℝ) * p ^ 4 +
        (-193 / 14400 : ℝ) * p ^ 3 +
        (-17 / 27000 : ℝ) * p ^ 2 +
        (61499 / 25920000 : ℝ) * p +
        (26683 / 64800000 : ℝ)) * hcubic'
  · -- 15: AABAAAA
    linear_combination (
        (-73 / 9216 : ℝ) * p ^ 4 +
        (11 / 1152 : ℝ) * p ^ 3 +
        (1 / 3072 : ℝ) * p ^ 2 +
        (-197 / 110592 : ℝ) * p +
        (-1 / 2160 : ℝ)) * hcubic'
  · -- 16: AABAAAB
    linear_combination (
        (1 / 15 : ℝ) * p ^ 4 +
        (-323 / 9600 : ℝ) * p ^ 3 +
        (1649 / 864000 : ℝ) * p ^ 2 +
        (1733 / 2160000 : ℝ) * p +
        (-37987 / 43200000 : ℝ)) * hcubic'
  · -- 17: AABAABA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (69 / 800 : ℝ) * p ^ 3 +
        (-157 / 32000 : ℝ) * p ^ 2 +
        (-6467 / 1440000 : ℝ) * p +
        (461 / 3600000 : ℝ)) * hcubic'
  · -- 18: AABAABB
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (69 / 800 : ℝ) * p ^ 3 +
        (-157 / 32000 : ℝ) * p ^ 2 +
        (-6467 / 1440000 : ℝ) * p +
        (461 / 3600000 : ℝ)) * hcubic'
  · -- 19: AABABAA
    linear_combination (
        (131 / 1920 : ℝ) * p ^ 4 +
        (-83 / 4800 : ℝ) * p ^ 3 +
        (743 / 144000 : ℝ) * p ^ 2 +
        (-3959 / 960000 : ℝ) * p +
        (-9509 / 7200000 : ℝ)) * hcubic'
  · -- 20: AABABAB
    linear_combination (
        (7 / 24 : ℝ) * p ^ 4 +
        (-47 / 320 : ℝ) * p ^ 3 +
        (7 / 1600 : ℝ) * p ^ 2 +
        (221 / 36000 : ℝ) * p +
        (-4213 / 1440000 : ℝ)) * hcubic'
  · -- 21: AABABBA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (539 / 4800 : ℝ) * p ^ 3 +
        (107 / 18000 : ℝ) * p ^ 2 +
        (-20717 / 1440000 : ℝ) * p +
        (2047 / 7200000 : ℝ)) * hcubic'
  · -- 22: AABABBB
    linear_combination (
        (-1 / 160 : ℝ) * p ^ 4 +
        (373 / 14400 : ℝ) * p ^ 3 +
        (1171 / 216000 : ℝ) * p ^ 2 +
        (-16297 / 2160000 : ℝ) * p +
        (-5657 / 7200000 : ℝ)) * hcubic'
  · -- 23: AABBAAA
    linear_combination (
        (-131 / 11520 : ℝ) * p ^ 4 +
        (83 / 28800 : ℝ) * p ^ 3 +
        (-743 / 864000 : ℝ) * p ^ 2 +
        (3959 / 5760000 : ℝ) * p +
        (9509 / 43200000 : ℝ)) * hcubic'
  · -- 24: AABBAAB
    linear_combination (
        (61 / 960 : ℝ) * p ^ 4 +
        (-129 / 3200 : ℝ) * p ^ 3 +
        (901 / 144000 : ℝ) * p ^ 2 +
        (1093 / 1440000 : ℝ) * p +
        (2299 / 14400000 : ℝ)) * hcubic'
  · -- 25: AABBABA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (289 / 4800 : ℝ) * p ^ 3 +
        (-2269 / 144000 : ℝ) * p ^ 2 +
        (7783 / 1440000 : ℝ) * p +
        (-203 / 7200000 : ℝ)) * hcubic'
  · -- 26: AABBABB
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (289 / 4800 : ℝ) * p ^ 3 +
        (-2269 / 144000 : ℝ) * p ^ 2 +
        (7783 / 1440000 : ℝ) * p +
        (-203 / 7200000 : ℝ)) * hcubic'
  · -- 27: AABBBAA
    linear_combination (
        (11 / 180 : ℝ) * p ^ 4 +
        (-191 / 14400 : ℝ) * p ^ 3 +
        (19 / 3000 : ℝ) * p ^ 2 +
        (-2219 / 540000 : ℝ) * p +
        (-631 / 7200000 : ℝ)) * hcubic'
  · -- 28: AABBBAB
    linear_combination (
        (137 / 480 : ℝ) * p ^ 4 +
        (-2057 / 14400 : ℝ) * p ^ 3 +
        (731 / 36000 : ℝ) * p ^ 2 +
        (-1177 / 2160000 : ℝ) * p +
        (-16061 / 21600000 : ℝ)) * hcubic'
  · -- 29: AABBBBA
    linear_combination (
        (-917 / 5760 : ℝ) * p ^ 4 +
        (349 / 3600 : ℝ) * p ^ 3 +
        (-3491 / 432000 : ℝ) * p ^ 2 +
        (-12767 / 2880000 : ℝ) * p +
        (3479 / 10800000 : ℝ)) * hcubic'
  · -- 30: AABBBBB
    linear_combination (
        (-7 / 720 : ℝ) * p ^ 4 +
        (19 / 1800 : ℝ) * p ^ 3 +
        (1 / 4000 : ℝ) * p ^ 2 +
        (-1739 / 1080000 : ℝ) * p +
        (-1927 / 10800000 : ℝ)) * hcubic'
  · -- 31: ABAAAAA
    linear_combination (
        (73 / 23040 : ℝ) * p ^ 4 +
        (-11 / 2880 : ℝ) * p ^ 3 +
        (-1 / 7680 : ℝ) * p ^ 2 +
        (197 / 276480 : ℝ) * p +
        (1 / 5400 : ℝ)) * hcubic'
  · -- 32: ABAAAAB
    linear_combination (
        (-49 / 576 : ℝ) * p ^ 4 +
        (35 / 768 : ℝ) * p ^ 3 +
        (-179 / 69120 : ℝ) * p ^ 2 +
        (-41 / 21600 : ℝ) * p +
        (1667 / 3456000 : ℝ)) * hcubic'
  · -- 33: ABAAABA
    linear_combination (
        (149 / 720 : ℝ) * p ^ 4 +
        (-23 / 200 : ℝ) * p ^ 3 +
        (157 / 24000 : ℝ) * p ^ 2 +
        (6467 / 1080000 : ℝ) * p +
        (-461 / 2700000 : ℝ)) * hcubic'
  · -- 34: ABAAABB
    linear_combination (
        (149 / 720 : ℝ) * p ^ 4 +
        (-23 / 200 : ℝ) * p ^ 3 +
        (157 / 24000 : ℝ) * p ^ 2 +
        (6467 / 1080000 : ℝ) * p +
        (-461 / 2700000 : ℝ)) * hcubic'
  · -- 35: ABAABAA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (69 / 800 : ℝ) * p ^ 3 +
        (-157 / 32000 : ℝ) * p ^ 2 +
        (-6467 / 1440000 : ℝ) * p +
        (461 / 3600000 : ℝ)) * hcubic'
  · -- 36: ABAABAB
    linear_combination (
        (-11 / 30 : ℝ) * p ^ 4 +
        (147 / 800 : ℝ) * p ^ 3 +
        (389 / 72000 : ℝ) * p ^ 2 +
        (-2687 / 180000 : ℝ) * p +
        (1381 / 1200000 : ℝ)) * hcubic'
  · -- 37: ABAABBA
    linear_combination (
        (9 / 160 : ℝ) * p ^ 4 +
        (-9 / 800 : ℝ) * p ^ 3 +
        (-2191 / 144000 : ℝ) * p ^ 2 +
        (1427 / 240000 : ℝ) * p +
        (-3221 / 3600000 : ℝ)) * hcubic'
  · -- 38: ABAABBB
    linear_combination (
        (-61 / 720 : ℝ) * p ^ 4 +
        (43 / 800 : ℝ) * p ^ 3 +
        (-901 / 108000 : ℝ) * p ^ 2 +
        (-1093 / 1080000 : ℝ) * p +
        (-2299 / 10800000 : ℝ)) * hcubic'
  · -- 39: ABABAAA
    linear_combination (
        (167 / 2880 : ℝ) * p ^ 4 +
        (-331 / 7200 : ℝ) * p ^ 3 +
        (-73 / 432000 : ℝ) * p ^ 2 +
        (24811 / 4320000 : ℝ) * p +
        (8587 / 10800000 : ℝ)) * hcubic'
  · -- 40: ABABAAB
    linear_combination (
        (-43 / 240 : ℝ) * p ^ 4 +
        (199 / 1600 : ℝ) * p ^ 3 +
        (-1253 / 36000 : ℝ) * p ^ 2 +
        (2071 / 360000 : ℝ) * p +
        (909 / 800000 : ℝ)) * hcubic'
  · -- 41: ABABABA
    linear_combination (
        (61 / 120 : ℝ) * p ^ 4 +
        (-129 / 400 : ℝ) * p ^ 3 +
        (901 / 18000 : ℝ) * p ^ 2 +
        (1093 / 180000 : ℝ) * p +
        (2299 / 1800000 : ℝ)) * hcubic'
  · -- 42: ABABABB
    linear_combination (
        (61 / 120 : ℝ) * p ^ 4 +
        (-129 / 400 : ℝ) * p ^ 3 +
        (901 / 18000 : ℝ) * p ^ 2 +
        (1093 / 180000 : ℝ) * p +
        (2299 / 1800000 : ℝ)) * hcubic'
  · -- 43: ABABBAA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (289 / 4800 : ℝ) * p ^ 3 +
        (-2269 / 144000 : ℝ) * p ^ 2 +
        (7783 / 1440000 : ℝ) * p +
        (-203 / 7200000 : ℝ)) * hcubic'
  · -- 44: ABABBAB
    linear_combination (
        (-13 / 15 : ℝ) * p ^ 4 +
        (457 / 800 : ℝ) * p ^ 3 +
        (-359 / 3000 : ℝ) * p ^ 2 +
        (163 / 30000 : ℝ) * p +
        (3583 / 3600000 : ℝ)) * hcubic'
  · -- 45: ABABBBA
    linear_combination (
        (389 / 720 : ℝ) * p ^ 4 +
        (-1469 / 3600 : ℝ) * p ^ 3 +
        (8149 / 108000 : ℝ) * p ^ 2 +
        (673 / 120000 : ℝ) * p +
        (-1487 / 5400000 : ℝ)) * hcubic'
  · -- 46: ABABBBB
    linear_combination (
        (19 / 288 : ℝ) * p ^ 4 +
        (-97 / 1440 : ℝ) * p ^ 3 +
        (89 / 14400 : ℝ) * p ^ 2 +
        (2431 / 432000 : ℝ) * p +
        (293 / 720000 : ℝ)) * hcubic'
  · -- 47: ABBAAAA
    linear_combination (
        (-203 / 23040 : ℝ) * p ^ 4 +
        (193 / 19200 : ℝ) * p ^ 3 +
        (17 / 36000 : ℝ) * p ^ 2 +
        (-61499 / 34560000 : ℝ) * p +
        (-26683 / 86400000 : ℝ)) * hcubic'
  · -- 48: ABBAAAB
    linear_combination (
        (-1 / 720 : ℝ) * p ^ 4 +
        (-13 / 1200 : ℝ) * p ^ 3 +
        (5401 / 432000 : ℝ) * p ^ 2 +
        (-793 / 180000 : ℝ) * p +
        (-673 / 3600000 : ℝ)) * hcubic'
  · -- 49: ABBAABA
    linear_combination (
        (9 / 160 : ℝ) * p ^ 4 +
        (-9 / 800 : ℝ) * p ^ 3 +
        (-2191 / 144000 : ℝ) * p ^ 2 +
        (1427 / 240000 : ℝ) * p +
        (-3221 / 3600000 : ℝ)) * hcubic'
  · -- 50: ABBAABB
    linear_combination (
        (9 / 160 : ℝ) * p ^ 4 +
        (-9 / 800 : ℝ) * p ^ 3 +
        (-2191 / 144000 : ℝ) * p ^ 2 +
        (1427 / 240000 : ℝ) * p +
        (-3221 / 3600000 : ℝ)) * hcubic'
  · -- 51: ABBABAA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (539 / 4800 : ℝ) * p ^ 3 +
        (107 / 18000 : ℝ) * p ^ 2 +
        (-20717 / 1440000 : ℝ) * p +
        (2047 / 7200000 : ℝ)) * hcubic'
  · -- 52: ABBABAB
    linear_combination (
        (2 / 15 : ℝ) * p ^ 4 +
        (-163 / 800 : ℝ) * p ^ 3 +
        (4697 / 36000 : ℝ) * p ^ 2 +
        (-397 / 11250 : ℝ) * p +
        (4703 / 3600000 : ℝ)) * hcubic'
  · -- 53: ABBABBA
    linear_combination (
        (-71 / 160 : ℝ) * p ^ 4 +
        (257 / 600 : ℝ) * p ^ 3 +
        (-1423 / 12000 : ℝ) * p ^ 2 +
        (4691 / 720000 : ℝ) * p +
        (-83 / 112500 : ℝ)) * hcubic'
  · -- 54: ABBABBB
    linear_combination (
        (-181 / 720 : ℝ) * p ^ 4 +
        (1567 / 7200 : ℝ) * p ^ 3 +
        (-3841 / 108000 : ℝ) * p ^ 2 +
        (-2671 / 360000 : ℝ) * p +
        (-203 / 3600000 : ℝ)) * hcubic'
  · -- 55: ABBBAAA
    linear_combination (
        (271 / 4320 : ℝ) * p ^ 4 +
        (-1051 / 21600 : ℝ) * p ^ 3 +
        (-137 / 144000 : ℝ) * p ^ 2 +
        (37153 / 6480000 : ℝ) * p +
        (-97 / 3600000 : ℝ)) * hcubic'
  · -- 56: ABBBAAB
    linear_combination (
        (-17 / 90 : ℝ) * p ^ 4 +
        (261 / 1600 : ℝ) * p ^ 3 +
        (-6851 / 108000 : ℝ) * p ^ 2 +
        (6841 / 540000 : ℝ) * p +
        (-647 / 2400000 : ℝ)) * hcubic'
  · -- 57: ABBBABA
    linear_combination (
        (389 / 720 : ℝ) * p ^ 4 +
        (-1469 / 3600 : ℝ) * p ^ 3 +
        (8149 / 108000 : ℝ) * p ^ 2 +
        (673 / 120000 : ℝ) * p +
        (-1487 / 5400000 : ℝ)) * hcubic'
  · -- 58: ABBBABB
    linear_combination (
        (389 / 720 : ℝ) * p ^ 4 +
        (-1469 / 3600 : ℝ) * p ^ 3 +
        (8149 / 108000 : ℝ) * p ^ 2 +
        (673 / 120000 : ℝ) * p +
        (-1487 / 5400000 : ℝ)) * hcubic'
  · -- 59: ABBBBAA
    linear_combination (
        (-917 / 5760 : ℝ) * p ^ 4 +
        (349 / 3600 : ℝ) * p ^ 3 +
        (-3491 / 432000 : ℝ) * p ^ 2 +
        (-12767 / 2880000 : ℝ) * p +
        (3479 / 10800000 : ℝ)) * hcubic'
  · -- 60: ABBBBAB
    linear_combination (
        (-161 / 288 : ℝ) * p ^ 4 +
        (71 / 180 : ℝ) * p ^ 3 +
        (-3353 / 43200 : ℝ) * p ^ 2 +
        (-143 / 144000 : ℝ) * p +
        (169 / 360000 : ℝ)) * hcubic'
  · -- 61: ABBBBBA
    linear_combination (
        (161 / 720 : ℝ) * p ^ 4 +
        (-71 / 450 : ℝ) * p ^ 3 +
        (3353 / 108000 : ℝ) * p ^ 2 +
        (143 / 360000 : ℝ) * p +
        (-169 / 900000 : ℝ)) * hcubic'
  · -- 62: ABBBBBB
    linear_combination (
        (19 / 4320 : ℝ) * p ^ 4 +
        (-97 / 21600 : ℝ) * p ^ 3 +
        (89 / 216000 : ℝ) * p ^ 2 +
        (2431 / 6480000 : ℝ) * p +
        (293 / 10800000 : ℝ)) * hcubic'
  · -- 63: BAAAAAA
    linear_combination (
        (-73 / 138240 : ℝ) * p ^ 4 +
        (11 / 17280 : ℝ) * p ^ 3 +
        (1 / 46080 : ℝ) * p ^ 2 +
        (-197 / 1658880 : ℝ) * p +
        (-1 / 32400 : ℝ)) * hcubic'
  · -- 64: BAAAAAB
    linear_combination (
        (49 / 1440 : ℝ) * p ^ 4 +
        (-7 / 384 : ℝ) * p ^ 3 +
        (179 / 172800 : ℝ) * p ^ 2 +
        (41 / 54000 : ℝ) * p +
        (-1667 / 8640000 : ℝ)) * hcubic'
  · -- 65: BAAAABA
    linear_combination (
        (-49 / 576 : ℝ) * p ^ 4 +
        (35 / 768 : ℝ) * p ^ 3 +
        (-179 / 69120 : ℝ) * p ^ 2 +
        (-41 / 21600 : ℝ) * p +
        (1667 / 3456000 : ℝ)) * hcubic'
  · -- 66: BAAAABB
    linear_combination (
        (-49 / 576 : ℝ) * p ^ 4 +
        (35 / 768 : ℝ) * p ^ 3 +
        (-179 / 69120 : ℝ) * p ^ 2 +
        (-41 / 21600 : ℝ) * p +
        (1667 / 3456000 : ℝ)) * hcubic'
  · -- 67: BAAABAA
    linear_combination (
        (1 / 15 : ℝ) * p ^ 4 +
        (-323 / 9600 : ℝ) * p ^ 3 +
        (1649 / 864000 : ℝ) * p ^ 2 +
        (1733 / 2160000 : ℝ) * p +
        (-37987 / 43200000 : ℝ)) * hcubic'
  · -- 68: BAAABAB
    linear_combination (
        (97 / 720 : ℝ) * p ^ 4 +
        (-271 / 4800 : ℝ) * p ^ 3 +
        (-469 / 54000 : ℝ) * p ^ 2 +
        (6491 / 1080000 : ℝ) * p +
        (-33949 / 21600000 : ℝ)) * hcubic'
  · -- 69: BAAABBA
    linear_combination (
        (-1 / 720 : ℝ) * p ^ 4 +
        (-13 / 1200 : ℝ) * p ^ 3 +
        (5401 / 432000 : ℝ) * p ^ 2 +
        (-793 / 180000 : ℝ) * p +
        (-673 / 3600000 : ℝ)) * hcubic'
  · -- 70: BAAABBB
    linear_combination (
        (19 / 432 : ℝ) * p ^ 4 +
        (-5 / 192 : ℝ) * p ^ 3 +
        (47 / 8640 : ℝ) * p ^ 2 +
        (-121 / 129600 : ℝ) * p +
        (-1681 / 2592000 : ℝ)) * hcubic'
  · -- 71: BAABAAA
    linear_combination (
        (-43 / 2880 : ℝ) * p ^ 4 +
        (47 / 9600 : ℝ) * p ^ 3 +
        (-59 / 216000 : ℝ) * p ^ 2 +
        (3001 / 4320000 : ℝ) * p +
        (36143 / 43200000 : ℝ)) * hcubic'
  · -- 72: BAABAAB
    linear_combination (
        (17 / 240 : ℝ) * p ^ 4 +
        (-111 / 1600 : ℝ) * p ^ 3 +
        (1331 / 48000 : ℝ) * p ^ 2 +
        (-797 / 180000 : ℝ) * p +
        (8741 / 7200000 : ℝ)) * hcubic'
  · -- 73: BAABABA
    linear_combination (
        (-43 / 240 : ℝ) * p ^ 4 +
        (199 / 1600 : ℝ) * p ^ 3 +
        (-1253 / 36000 : ℝ) * p ^ 2 +
        (2071 / 360000 : ℝ) * p +
        (909 / 800000 : ℝ)) * hcubic'
  · -- 74: BAABABB
    linear_combination (
        (-43 / 240 : ℝ) * p ^ 4 +
        (199 / 1600 : ℝ) * p ^ 3 +
        (-1253 / 36000 : ℝ) * p ^ 2 +
        (2071 / 360000 : ℝ) * p +
        (909 / 800000 : ℝ)) * hcubic'
  · -- 75: BAABBAA
    linear_combination (
        (61 / 960 : ℝ) * p ^ 4 +
        (-129 / 3200 : ℝ) * p ^ 3 +
        (901 / 144000 : ℝ) * p ^ 2 +
        (1093 / 1440000 : ℝ) * p +
        (2299 / 14400000 : ℝ)) * hcubic'
  · -- 76: BAABBAB
    linear_combination (
        (77 / 240 : ℝ) * p ^ 4 +
        (-421 / 1600 : ℝ) * p ^ 3 +
        (6499 / 72000 : ℝ) * p ^ 2 +
        (-1753 / 120000 : ℝ) * p +
        (9301 / 7200000 : ℝ)) * hcubic'
  · -- 77: BAABBBA
    linear_combination (
        (-17 / 90 : ℝ) * p ^ 4 +
        (261 / 1600 : ℝ) * p ^ 3 +
        (-6851 / 108000 : ℝ) * p ^ 2 +
        (6841 / 540000 : ℝ) * p +
        (-647 / 2400000 : ℝ)) * hcubic'
  · -- 78: BAABBBB
    linear_combination (
        (-5 / 288 : ℝ) * p ^ 4 +
        (7 / 480 : ℝ) * p ^ 3 +
        (-107 / 14400 : ℝ) * p ^ 2 +
        (349 / 144000 : ℝ) * p +
        (131 / 270000 : ℝ)) * hcubic'
  · -- 79: BABAAAA
    linear_combination (
        (-9 / 1280 : ℝ) * p ^ 4 +
        (521 / 57600 : ℝ) * p ^ 3 +
        (103 / 576000 : ℝ) * p ^ 2 +
        (-10271 / 5760000 : ℝ) * p +
        (-53317 / 86400000 : ℝ)) * hcubic'
  · -- 80: BABAAAB
    linear_combination (
        (97 / 720 : ℝ) * p ^ 4 +
        (-271 / 4800 : ℝ) * p ^ 3 +
        (-469 / 54000 : ℝ) * p ^ 2 +
        (6491 / 1080000 : ℝ) * p +
        (-33949 / 21600000 : ℝ)) * hcubic'
  · -- 81: BABAABA
    linear_combination (
        (-11 / 30 : ℝ) * p ^ 4 +
        (147 / 800 : ℝ) * p ^ 3 +
        (389 / 72000 : ℝ) * p ^ 2 +
        (-2687 / 180000 : ℝ) * p +
        (1381 / 1200000 : ℝ)) * hcubic'
  · -- 82: BABAABB
    linear_combination (
        (-11 / 30 : ℝ) * p ^ 4 +
        (147 / 800 : ℝ) * p ^ 3 +
        (389 / 72000 : ℝ) * p ^ 2 +
        (-2687 / 180000 : ℝ) * p +
        (1381 / 1200000 : ℝ)) * hcubic'
  · -- 83: BABABAA
    linear_combination (
        (7 / 24 : ℝ) * p ^ 4 +
        (-47 / 320 : ℝ) * p ^ 3 +
        (7 / 1600 : ℝ) * p ^ 2 +
        (221 / 36000 : ℝ) * p +
        (-4213 / 1440000 : ℝ)) * hcubic'
  · -- 84: BABABAB
    linear_combination (
        (9 / 20 : ℝ) * p ^ 4 +
        (-9 / 100 : ℝ) * p ^ 3 +
        (-2191 / 18000 : ℝ) * p ^ 2 +
        (1427 / 30000 : ℝ) * p +
        (-3221 / 450000 : ℝ)) * hcubic'
  · -- 85: BABABBA
    linear_combination (
        (2 / 15 : ℝ) * p ^ 4 +
        (-163 / 800 : ℝ) * p ^ 3 +
        (4697 / 36000 : ℝ) * p ^ 2 +
        (-397 / 11250 : ℝ) * p +
        (4703 / 3600000 : ℝ)) * hcubic'
  · -- 86: BABABBB
    linear_combination (
        (43 / 180 : ℝ) * p ^ 4 +
        (-199 / 1200 : ℝ) * p ^ 3 +
        (1253 / 27000 : ℝ) * p ^ 2 +
        (-2071 / 270000 : ℝ) * p +
        (-303 / 200000 : ℝ)) * hcubic'
  · -- 87: BABBAAA
    linear_combination (
        (-253 / 2880 : ℝ) * p ^ 4 +
        (803 / 14400 : ℝ) * p ^ 3 +
        (-163 / 432000 : ℝ) * p ^ 2 +
        (-18809 / 4320000 : ℝ) * p +
        (6323 / 7200000 : ℝ)) * hcubic'
  · -- 88: BABBAAB
    linear_combination (
        (77 / 240 : ℝ) * p ^ 4 +
        (-421 / 1600 : ℝ) * p ^ 3 +
        (6499 / 72000 : ℝ) * p ^ 2 +
        (-1753 / 120000 : ℝ) * p +
        (9301 / 7200000 : ℝ)) * hcubic'
  · -- 89: BABBABA
    linear_combination (
        (-13 / 15 : ℝ) * p ^ 4 +
        (457 / 800 : ℝ) * p ^ 3 +
        (-359 / 3000 : ℝ) * p ^ 2 +
        (163 / 30000 : ℝ) * p +
        (3583 / 3600000 : ℝ)) * hcubic'
  · -- 90: BABBABB
    linear_combination (
        (-13 / 15 : ℝ) * p ^ 4 +
        (457 / 800 : ℝ) * p ^ 3 +
        (-359 / 3000 : ℝ) * p ^ 2 +
        (163 / 30000 : ℝ) * p +
        (3583 / 3600000 : ℝ)) * hcubic'
  · -- 91: BABBBAA
    linear_combination (
        (137 / 480 : ℝ) * p ^ 4 +
        (-2057 / 14400 : ℝ) * p ^ 3 +
        (731 / 36000 : ℝ) * p ^ 2 +
        (-1177 / 2160000 : ℝ) * p +
        (-16061 / 21600000 : ℝ)) * hcubic'
  · -- 92: BABBBAB
    linear_combination (
        (52 / 45 : ℝ) * p ^ 4 +
        (-457 / 600 : ℝ) * p ^ 3 +
        (359 / 2250 : ℝ) * p ^ 2 +
        (-163 / 22500 : ℝ) * p +
        (-3583 / 2700000 : ℝ)) * hcubic'
  · -- 93: BABBBBA
    linear_combination (
        (-161 / 288 : ℝ) * p ^ 4 +
        (71 / 180 : ℝ) * p ^ 3 +
        (-3353 / 43200 : ℝ) * p ^ 2 +
        (-143 / 144000 : ℝ) * p +
        (169 / 360000 : ℝ)) * hcubic'
  · -- 94: BABBBBB
    linear_combination (
        (-19 / 720 : ℝ) * p ^ 4 +
        (97 / 3600 : ℝ) * p ^ 3 +
        (-89 / 36000 : ℝ) * p ^ 2 +
        (-2431 / 1080000 : ℝ) * p +
        (-293 / 1800000 : ℝ)) * hcubic'
  · -- 95: BBAAAAA
    linear_combination (
        (73 / 23040 : ℝ) * p ^ 4 +
        (-11 / 2880 : ℝ) * p ^ 3 +
        (-1 / 7680 : ℝ) * p ^ 2 +
        (197 / 276480 : ℝ) * p +
        (1 / 5400 : ℝ)) * hcubic'
  · -- 96: BBAAAAB
    linear_combination (
        (-49 / 576 : ℝ) * p ^ 4 +
        (35 / 768 : ℝ) * p ^ 3 +
        (-179 / 69120 : ℝ) * p ^ 2 +
        (-41 / 21600 : ℝ) * p +
        (1667 / 3456000 : ℝ)) * hcubic'
  · -- 97: BBAAABA
    linear_combination (
        (149 / 720 : ℝ) * p ^ 4 +
        (-23 / 200 : ℝ) * p ^ 3 +
        (157 / 24000 : ℝ) * p ^ 2 +
        (6467 / 1080000 : ℝ) * p +
        (-461 / 2700000 : ℝ)) * hcubic'
  · -- 98: BBAAABB
    linear_combination (
        (149 / 720 : ℝ) * p ^ 4 +
        (-23 / 200 : ℝ) * p ^ 3 +
        (157 / 24000 : ℝ) * p ^ 2 +
        (6467 / 1080000 : ℝ) * p +
        (-461 / 2700000 : ℝ)) * hcubic'
  · -- 99: BBAABAA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (69 / 800 : ℝ) * p ^ 3 +
        (-157 / 32000 : ℝ) * p ^ 2 +
        (-6467 / 1440000 : ℝ) * p +
        (461 / 3600000 : ℝ)) * hcubic'
  · -- 100: BBAABAB
    linear_combination (
        (-11 / 30 : ℝ) * p ^ 4 +
        (147 / 800 : ℝ) * p ^ 3 +
        (389 / 72000 : ℝ) * p ^ 2 +
        (-2687 / 180000 : ℝ) * p +
        (1381 / 1200000 : ℝ)) * hcubic'
  · -- 101: BBAABBA
    linear_combination (
        (9 / 160 : ℝ) * p ^ 4 +
        (-9 / 800 : ℝ) * p ^ 3 +
        (-2191 / 144000 : ℝ) * p ^ 2 +
        (1427 / 240000 : ℝ) * p +
        (-3221 / 3600000 : ℝ)) * hcubic'
  · -- 102: BBAABBB
    linear_combination (
        (-61 / 720 : ℝ) * p ^ 4 +
        (43 / 800 : ℝ) * p ^ 3 +
        (-901 / 108000 : ℝ) * p ^ 2 +
        (-1093 / 1080000 : ℝ) * p +
        (-2299 / 10800000 : ℝ)) * hcubic'
  · -- 103: BBABAAA
    linear_combination (
        (167 / 2880 : ℝ) * p ^ 4 +
        (-331 / 7200 : ℝ) * p ^ 3 +
        (-73 / 432000 : ℝ) * p ^ 2 +
        (24811 / 4320000 : ℝ) * p +
        (8587 / 10800000 : ℝ)) * hcubic'
  · -- 104: BBABAAB
    linear_combination (
        (-43 / 240 : ℝ) * p ^ 4 +
        (199 / 1600 : ℝ) * p ^ 3 +
        (-1253 / 36000 : ℝ) * p ^ 2 +
        (2071 / 360000 : ℝ) * p +
        (909 / 800000 : ℝ)) * hcubic'
  · -- 105: BBABABA
    linear_combination (
        (61 / 120 : ℝ) * p ^ 4 +
        (-129 / 400 : ℝ) * p ^ 3 +
        (901 / 18000 : ℝ) * p ^ 2 +
        (1093 / 180000 : ℝ) * p +
        (2299 / 1800000 : ℝ)) * hcubic'
  · -- 106: BBABABB
    linear_combination (
        (61 / 120 : ℝ) * p ^ 4 +
        (-129 / 400 : ℝ) * p ^ 3 +
        (901 / 18000 : ℝ) * p ^ 2 +
        (1093 / 180000 : ℝ) * p +
        (2299 / 1800000 : ℝ)) * hcubic'
  · -- 107: BBABBAA
    linear_combination (
        (-149 / 960 : ℝ) * p ^ 4 +
        (289 / 4800 : ℝ) * p ^ 3 +
        (-2269 / 144000 : ℝ) * p ^ 2 +
        (7783 / 1440000 : ℝ) * p +
        (-203 / 7200000 : ℝ)) * hcubic'
  · -- 108: BBABBAB
    linear_combination (
        (-13 / 15 : ℝ) * p ^ 4 +
        (457 / 800 : ℝ) * p ^ 3 +
        (-359 / 3000 : ℝ) * p ^ 2 +
        (163 / 30000 : ℝ) * p +
        (3583 / 3600000 : ℝ)) * hcubic'
  · -- 109: BBABBBA
    linear_combination (
        (389 / 720 : ℝ) * p ^ 4 +
        (-1469 / 3600 : ℝ) * p ^ 3 +
        (8149 / 108000 : ℝ) * p ^ 2 +
        (673 / 120000 : ℝ) * p +
        (-1487 / 5400000 : ℝ)) * hcubic'
  · -- 110: BBABBBB
    linear_combination (
        (19 / 288 : ℝ) * p ^ 4 +
        (-97 / 1440 : ℝ) * p ^ 3 +
        (89 / 14400 : ℝ) * p ^ 2 +
        (2431 / 432000 : ℝ) * p +
        (293 / 720000 : ℝ)) * hcubic'
  · -- 111: BBBAAAA
    linear_combination (
        (-71 / 8640 : ℝ) * p ^ 4 +
        (1679 / 172800 : ℝ) * p ^ 3 +
        (647 / 1728000 : ℝ) * p ^ 2 +
        (-11539 / 6480000 : ℝ) * p +
        (-35561 / 86400000 : ℝ)) * hcubic'
  · -- 112: BBBAAAB
    linear_combination (
        (19 / 432 : ℝ) * p ^ 4 +
        (-5 / 192 : ℝ) * p ^ 3 +
        (47 / 8640 : ℝ) * p ^ 2 +
        (-121 / 129600 : ℝ) * p +
        (-1681 / 2592000 : ℝ)) * hcubic'
  · -- 113: BBBAABA
    linear_combination (
        (-61 / 720 : ℝ) * p ^ 4 +
        (43 / 800 : ℝ) * p ^ 3 +
        (-901 / 108000 : ℝ) * p ^ 2 +
        (-1093 / 1080000 : ℝ) * p +
        (-2299 / 10800000 : ℝ)) * hcubic'
  · -- 114: BBBAABB
    linear_combination (
        (-61 / 720 : ℝ) * p ^ 4 +
        (43 / 800 : ℝ) * p ^ 3 +
        (-901 / 108000 : ℝ) * p ^ 2 +
        (-1093 / 1080000 : ℝ) * p +
        (-2299 / 10800000 : ℝ)) * hcubic'
  · -- 115: BBBABAA
    linear_combination (
        (-1 / 160 : ℝ) * p ^ 4 +
        (373 / 14400 : ℝ) * p ^ 3 +
        (1171 / 216000 : ℝ) * p ^ 2 +
        (-16297 / 2160000 : ℝ) * p +
        (-5657 / 7200000 : ℝ)) * hcubic'
  · -- 116: BBBABAB
    linear_combination (
        (43 / 180 : ℝ) * p ^ 4 +
        (-199 / 1200 : ℝ) * p ^ 3 +
        (1253 / 27000 : ℝ) * p ^ 2 +
        (-2071 / 270000 : ℝ) * p +
        (-303 / 200000 : ℝ)) * hcubic'
  · -- 117: BBBABBA
    linear_combination (
        (-181 / 720 : ℝ) * p ^ 4 +
        (1567 / 7200 : ℝ) * p ^ 3 +
        (-3841 / 108000 : ℝ) * p ^ 2 +
        (-2671 / 360000 : ℝ) * p +
        (-203 / 3600000 : ℝ)) * hcubic'
  · -- 118: BBBABBB
    linear_combination (
        (-19 / 216 : ℝ) * p ^ 4 +
        (97 / 1080 : ℝ) * p ^ 3 +
        (-89 / 10800 : ℝ) * p ^ 2 +
        (-2431 / 324000 : ℝ) * p +
        (-293 / 540000 : ℝ)) * hcubic'
  · -- 119: BBBBAAA
    linear_combination (
        (203 / 17280 : ℝ) * p ^ 4 +
        (-193 / 14400 : ℝ) * p ^ 3 +
        (-17 / 27000 : ℝ) * p ^ 2 +
        (61499 / 25920000 : ℝ) * p +
        (26683 / 64800000 : ℝ)) * hcubic'
  · -- 120: BBBBAAB
    linear_combination (
        (-5 / 288 : ℝ) * p ^ 4 +
        (7 / 480 : ℝ) * p ^ 3 +
        (-107 / 14400 : ℝ) * p ^ 2 +
        (349 / 144000 : ℝ) * p +
        (131 / 270000 : ℝ)) * hcubic'
  · -- 121: BBBBABA
    linear_combination (
        (19 / 288 : ℝ) * p ^ 4 +
        (-97 / 1440 : ℝ) * p ^ 3 +
        (89 / 14400 : ℝ) * p ^ 2 +
        (2431 / 432000 : ℝ) * p +
        (293 / 720000 : ℝ)) * hcubic'
  · -- 122: BBBBABB
    linear_combination (
        (19 / 288 : ℝ) * p ^ 4 +
        (-97 / 1440 : ℝ) * p ^ 3 +
        (89 / 14400 : ℝ) * p ^ 2 +
        (2431 / 432000 : ℝ) * p +
        (293 / 720000 : ℝ)) * hcubic'
  · -- 123: BBBBBAA
    linear_combination (
        (-7 / 720 : ℝ) * p ^ 4 +
        (19 / 1800 : ℝ) * p ^ 3 +
        (1 / 4000 : ℝ) * p ^ 2 +
        (-1739 / 1080000 : ℝ) * p +
        (-1927 / 10800000 : ℝ)) * hcubic'
  · -- 124: BBBBBAB
    linear_combination (
        (-19 / 720 : ℝ) * p ^ 4 +
        (97 / 3600 : ℝ) * p ^ 3 +
        (-89 / 36000 : ℝ) * p ^ 2 +
        (-2431 / 1080000 : ℝ) * p +
        (-293 / 1800000 : ℝ)) * hcubic'
  · -- 125: BBBBBBA
    linear_combination (
        (19 / 4320 : ℝ) * p ^ 4 +
        (-97 / 21600 : ℝ) * p ^ 3 +
        (89 / 216000 : ℝ) * p ^ 2 +
        (2431 / 6480000 : ℝ) * p +
        (293 / 10800000 : ℝ)) * hcubic'
  -- END GENERATED SUZUKI R7 MATCHING CERTIFICATES


-- Per-index norm bound for `r7Term` at `p = suzukiP`:
-- `‖r7Term A B suzukiP i‖ ≤ r7Bound i · m^7` where `m = max(‖A‖, ‖B‖)`.
set_option maxHeartbeats 64000000 in
private lemma r7Term_norm_le (A B : 𝔸) (m : ℝ)
    (hA : ‖A‖ ≤ m) (hB : ‖B‖ ≤ m) (hm : 0 ≤ m) :
    ∀ i : Fin 126, ‖r7Term A B suzukiP i‖ ≤ r7Bound i * m^7 := by
  intro i
  obtain ⟨hlo, hhi⟩ := suzukiP_mem_rational_interval
  match i with
  | ⟨0, _⟩ =>
      show ‖((-17/14515200 : ℝ) + (73/8294400 : ℝ) * suzukiP + (1/28800 : ℝ) * suzukiP^2) • (A * A * A * A * A * A * B)‖ ≤ (527657/62500000000 : ℝ) * m^7
      have hcoef : |((-17/14515200 : ℝ) + (73/8294400 : ℝ) * suzukiP + (1/28800 : ℝ) * suzukiP^2)| ≤ (527657/62500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A A A A B m hA hA hA hA hA hA hB (by norm_num) hm
  | ⟨1, _⟩ =>
      show ‖((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2) • (A * A * A * A * A * B * A)‖ ≤ (50655069/1000000000000 : ℝ) * m^7
      have hcoef : |((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2)| ≤ (50655069/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A A A B A m hA hA hA hA hA hB hA (by norm_num) hm
  | ⟨2, _⟩ =>
      show ‖((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2) • (A * A * A * A * A * B * B)‖ ≤ (50655069/1000000000000 : ℝ) * m^7
      have hcoef : |((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2)| ≤ (50655069/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A A A B B m hA hA hA hA hA hB hB (by norm_num) hm
  | ⟨3, _⟩ =>
      show ‖((-17/967680 : ℝ) + (73/552960 : ℝ) * suzukiP + (1/1920 : ℝ) * suzukiP^2) • (A * A * A * A * B * A * A)‖ ≤ (126637671/1000000000000 : ℝ) * m^7
      have hcoef : |((-17/967680 : ℝ) + (73/552960 : ℝ) * suzukiP + (1/1920 : ℝ) * suzukiP^2)| ≤ (126637671/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A A B A A m hA hA hA hA hB hA hA (by norm_num) hm
  | ⟨4, _⟩ =>
      show ‖((-9281/604800000 : ℝ) + (343/3200000 : ℝ) * suzukiP + (10831/14400000 : ℝ) * suzukiP^2) • (A * A * A * A * B * A * B)‖ ≤ (158311207/1000000000000 : ℝ) * m^7
      have hcoef : |((-9281/604800000 : ℝ) + (343/3200000 : ℝ) * suzukiP + (10831/14400000 : ℝ) * suzukiP^2)| ≤ (158311207/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A A B A B m hA hA hA hA hB hA hB (by norm_num) hm
  | ⟨5, _⟩ =>
      show ‖((-11969/604800000 : ℝ) + (27103/172800000 : ℝ) * suzukiP + (4169/14400000 : ℝ) * suzukiP^2) • (A * A * A * A * B * B * A)‖ ≤ (18992827/200000000000 : ℝ) * m^7
      have hcoef : |((-11969/604800000 : ℝ) + (27103/172800000 : ℝ) * suzukiP + (4169/14400000 : ℝ) * suzukiP^2)| ≤ (18992827/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A A B B A m hA hA hA hA hB hB hA (by norm_num) hm
  | ⟨6, _⟩ =>
      show ‖((-3691/201600000 : ℝ) + (9091/64800000 : ℝ) * suzukiP + (19169/43200000 : ℝ) * suzukiP^2) • (A * A * A * A * B * B * B)‖ ≤ (58039913/500000000000 : ℝ) * m^7
      have hcoef : |((-3691/201600000 : ℝ) + (9091/64800000 : ℝ) * suzukiP + (19169/43200000 : ℝ) * suzukiP^2)| ≤ (58039913/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A A B B B m hA hA hA hA hB hB hB (by norm_num) hm
  | ⟨7, _⟩ =>
      show ‖((17/725760 : ℝ) + (-73/414720 : ℝ) * suzukiP + (-1/1440 : ℝ) * suzukiP^2) • (A * A * A * B * A * A * A)‖ ≤ (42212557/250000000000 : ℝ) * m^7
      have hcoef : |((17/725760 : ℝ) + (-73/414720 : ℝ) * suzukiP + (-1/1440 : ℝ) * suzukiP^2)| ≤ (42212557/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B A A A m hA hA hA hB hA hA hA (by norm_num) hm
  | ⟨8, _⟩ =>
      show ‖((1999/302400000 : ℝ) + (-647/21600000 : ℝ) * suzukiP + (-671/675000 : ℝ) * suzukiP^2) • (A * A * A * B * A * A * B)‖ ≤ (44149369/250000000000 : ℝ) * m^7
      have hcoef : |((1999/302400000 : ℝ) + (-647/21600000 : ℝ) * suzukiP + (-671/675000 : ℝ) * suzukiP^2)| ≤ (44149369/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B A A B m hA hA hA hB hA hA hB (by norm_num) hm
  | ⟨9, _⟩ =>
      show ‖((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2) • (A * A * A * B * A * B * A)‖ ≤ (70012469/250000000000 : ℝ) * m^7
      have hcoef : |((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2)| ≤ (70012469/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B A B A m hA hA hA hB hA hB hA (by norm_num) hm
  | ⟨10, _⟩ =>
      show ‖((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2) • (A * A * A * B * A * B * B)‖ ≤ (70012469/250000000000 : ℝ) * m^7
      have hcoef : |((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2)| ≤ (70012469/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B A B B m hA hA hA hB hA hB hB (by norm_num) hm
  | ⟨11, _⟩ =>
      show ‖((4687/302400000 : ℝ) + (-1241/9600000 : ℝ) * suzukiP + (-743/10800000 : ℝ) * suzukiP^2) • (A * A * A * B * B * A * A)‖ ≤ (49903331/1000000000000 : ℝ) * m^7
      have hcoef : |((4687/302400000 : ℝ) + (-1241/9600000 : ℝ) * suzukiP + (-743/10800000 : ℝ) * suzukiP^2)| ≤ (49903331/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B B A A m hA hA hA hB hB hA hA (by norm_num) hm
  | ⟨12, _⟩ =>
      show ‖((-587/16800000 : ℝ) + (6673/21600000 : ℝ) * suzukiP + (-10451/10800000 : ℝ) * suzukiP^2) • (A * A * A * B * B * A * B)‖ ≤ (18286269/250000000000 : ℝ) * m^7
      have hcoef : |((-587/16800000 : ℝ) + (6673/21600000 : ℝ) * suzukiP + (-10451/10800000 : ℝ) * suzukiP^2)| ≤ (18286269/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B B A B m hA hA hA hB hB hA hB (by norm_num) hm
  | ⟨13, _⟩ =>
      show ‖((4537/75600000 : ℝ) + (-16241/32400000 : ℝ) * suzukiP + (2303/10800000 : ℝ) * suzukiP^2) • (A * A * A * B * B * B * A)‖ ≤ (2222487/20000000000 : ℝ) * m^7
      have hcoef : |((4537/75600000 : ℝ) + (-16241/32400000 : ℝ) * suzukiP + (2303/10800000 : ℝ) * suzukiP^2)| ≤ (2222487/20000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B B B A m hA hA hA hB hB hB hA (by norm_num) hm
  | ⟨14, _⟩ =>
      show ‖((11969/453600000 : ℝ) + (-27103/129600000 : ℝ) * suzukiP + (-4169/10800000 : ℝ) * suzukiP^2) • (A * A * A * B * B * B * B)‖ ≤ (63309423/500000000000 : ℝ) * m^7
      have hcoef : |((11969/453600000 : ℝ) + (-27103/129600000 : ℝ) * suzukiP + (-4169/10800000 : ℝ) * suzukiP^2)| ≤ (63309423/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A A B B B B m hA hA hA hB hB hB hB (by norm_num) hm
  | ⟨15, _⟩ =>
      show ‖((-17/967680 : ℝ) + (73/552960 : ℝ) * suzukiP + (1/1920 : ℝ) * suzukiP^2) • (A * A * B * A * A * A * A)‖ ≤ (126637671/1000000000000 : ℝ) * m^7
      have hcoef : |((-17/967680 : ℝ) + (73/552960 : ℝ) * suzukiP + (1/1920 : ℝ) * suzukiP^2)| ≤ (126637671/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A A A A m hA hA hB hA hA hA hA (by norm_num) hm
  | ⟨16, _⟩ =>
      show ‖((-4091/302400000 : ℝ) + (281/2700000 : ℝ) * suzukiP + (13423/21600000 : ℝ) * suzukiP^2) • (A * A * B * A * A * A * B)‖ ≤ (85237/625000000 : ℝ) * m^7
      have hcoef : |((-4091/302400000 : ℝ) + (281/2700000 : ℝ) * suzukiP + (13423/21600000 : ℝ) * suzukiP^2)| ≤ (85237/625000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A A A B m hA hA hB hA hA hA hB (by norm_num) hm
  | ⟨17, _⟩ =>
      show ‖((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2) • (A * A * B * A * A * B * A)‖ ≤ (12065483/100000000000 : ℝ) * m^7
      have hcoef : |((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2)| ≤ (12065483/100000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A A B A m hA hA hB hA hA hB hA (by norm_num) hm
  | ⟨18, _⟩ =>
      show ‖((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2) • (A * A * B * A * A * B * B)‖ ≤ (12065483/100000000000 : ℝ) * m^7
      have hcoef : |((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2)| ≤ (12065483/100000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A A B B m hA hA hB hA hA hB hB (by norm_num) hm
  | ⟨19, _⟩ =>
      show ‖((-4687/50400000 : ℝ) + (1241/1600000 : ℝ) * suzukiP + (743/1800000 : ℝ) * suzukiP^2) • (A * A * B * A * B * A * A)‖ ≤ (18713749/62500000000 : ℝ) * m^7
      have hcoef : |((-4687/50400000 : ℝ) + (1241/1600000 : ℝ) * suzukiP + (743/1800000 : ℝ) * suzukiP^2)| ≤ (18713749/62500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A B A A m hA hA hB hA hB hA hA (by norm_num) hm
  | ⟨20, _⟩ =>
      show ‖((-509/10080000 : ℝ) + (151/360000 : ℝ) * suzukiP + (167/120000 : ℝ) * suzukiP^2) • (A * A * B * A * B * A * B)‖ ≤ (362466289/1000000000000 : ℝ) * m^7
      have hcoef : |((-509/10080000 : ℝ) + (151/360000 : ℝ) * suzukiP + (167/120000 : ℝ) * suzukiP^2)| ≤ (362466289/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A B A B m hA hA hB hA hB hA hB (by norm_num) hm
  | ⟨21, _⟩ =>
      show ‖((-6829/50400000 : ℝ) + (8149/7200000 : ℝ) * suzukiP + (-1019/1800000 : ℝ) * suzukiP^2) • (A * A * B * A * B * B * A)‖ ≤ (2954671/12500000000 : ℝ) * m^7
      have hcoef : |((-6829/50400000 : ℝ) + (8149/7200000 : ℝ) * suzukiP + (-1019/1800000 : ℝ) * suzukiP^2)| ≤ (2954671/12500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A B B A m hA hA hB hA hB hB hA (by norm_num) hm
  | ⟨22, _⟩ =>
      show ‖((-5401/50400000 : ℝ) + (9659/10800000 : ℝ) * suzukiP + (467/5400000 : ℝ) * suzukiP^2) • (A * A * B * A * B * B * B)‖ ≤ (5568091/20000000000 : ℝ) * m^7
      have hcoef : |((-5401/50400000 : ℝ) + (9659/10800000 : ℝ) * suzukiP + (467/5400000 : ℝ) * suzukiP^2)| ≤ (5568091/20000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B A B B B m hA hA hB hA hB hB hB (by norm_num) hm
  | ⟨23, _⟩ =>
      show ‖((4687/302400000 : ℝ) + (-1241/9600000 : ℝ) * suzukiP + (-743/10800000 : ℝ) * suzukiP^2) • (A * A * B * B * A * A * A)‖ ≤ (49903331/1000000000000 : ℝ) * m^7
      have hcoef : |((4687/302400000 : ℝ) + (-1241/9600000 : ℝ) * suzukiP + (-743/10800000 : ℝ) * suzukiP^2)| ≤ (49903331/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B A A A m hA hA hB hB hA hA hA (by norm_num) hm
  | ⟨24, _⟩ =>
      show ‖((-1093/100800000 : ℝ) + (829/7200000 : ℝ) * suzukiP + (-2323/3600000 : ℝ) * suzukiP^2) • (A * A * B * B * A * A * B)‖ ≤ (73983521/1000000000000 : ℝ) * m^7
      have hcoef : |((-1093/100800000 : ℝ) + (829/7200000 : ℝ) * suzukiP + (-2323/3600000 : ℝ) * suzukiP^2)| ≤ (73983521/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B A A B m hA hA hB hB hA hA hB (by norm_num) hm
  | ⟨25, _⟩ =>
      show ‖((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2) • (A * A * B * B * A * B * A)‖ ≤ (246799/50000000000 : ℝ) * m^7
      have hcoef : |((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2)| ≤ (246799/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B A B A m hA hA hB hB hA hB hA (by norm_num) hm
  | ⟨26, _⟩ =>
      show ‖((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2) • (A * A * B * B * A * B * B)‖ ≤ (246799/50000000000 : ℝ) * m^7
      have hcoef : |((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2)| ≤ (246799/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B A B B m hA hA hB hB hA hB hB (by norm_num) hm
  | ⟨27, _⟩ =>
      show ‖((-1861/16800000 : ℝ) + (5261/5400000 : ℝ) * suzukiP + (-647/450000 : ℝ) * suzukiP^2) • (A * A * B * B * B * A * A)‖ ≤ (46033871/1000000000000 : ℝ) * m^7
      have hcoef : |((-1861/16800000 : ℝ) + (5261/5400000 : ℝ) * suzukiP + (-647/450000 : ℝ) * suzukiP^2)| ≤ (46033871/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B B A A m hA hA hB hB hB hA hA (by norm_num) hm
  | ⟨28, _⟩ =>
      show ‖((-22573/151200000 : ℝ) + (14519/10800000 : ℝ) * suzukiP + (-1019/450000 : ℝ) * suzukiP^2) • (A * A * B * B * B * A * B)‖ ≤ (18892077/1000000000000 : ℝ) * m^7
      have hcoef : |((-22573/151200000 : ℝ) + (14519/10800000 : ℝ) * suzukiP + (-1019/450000 : ℝ) * suzukiP^2)| ≤ (18892077/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B B A B m hA hA hB hB hB hA hB (by norm_num) hm
  | ⟨29, _⟩ =>
      show ‖((11/37800000 : ℝ) + (-167/4800000 : ℝ) * suzukiP + (721/1350000 : ℝ) * suzukiP^2) • (A * A * B * B * B * B * A)‖ ≤ (3881463/50000000000 : ℝ) * m^7
      have hcoef : |((11/37800000 : ℝ) + (-167/4800000 : ℝ) * suzukiP + (721/1350000 : ℝ) * suzukiP^2)| ≤ (3881463/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B B B A m hA hA hB hB hB hB hA (by norm_num) hm
  | ⟨30, _⟩ =>
      show ‖((-1511/75600000 : ℝ) + (883/5400000 : ℝ) * suzukiP + (31/300000 : ℝ) * suzukiP^2) • (A * A * B * B * B * B * B)‖ ≤ (3277269/50000000000 : ℝ) * m^7
      have hcoef : |((-1511/75600000 : ℝ) + (883/5400000 : ℝ) * suzukiP + (31/300000 : ℝ) * suzukiP^2)| ≤ (3277269/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A A B B B B B m hA hA hB hB hB hB hB (by norm_num) hm
  | ⟨31, _⟩ =>
      show ‖((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2) • (A * B * A * A * A * A * A)‖ ≤ (50655069/1000000000000 : ℝ) * m^7
      have hcoef : |((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2)| ≤ (50655069/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A A A A m hA hB hA hA hA hA hA (by norm_num) hm
  | ⟨32, _⟩ =>
      show ‖((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2) • (A * B * A * A * A * A * B)‖ ≤ (27971323/1000000000000 : ℝ) * m^7
      have hcoef : |((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2)| ≤ (27971323/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A A A B m hA hB hA hA hA hA hB (by norm_num) hm
  | ⟨33, _⟩ =>
      show ‖((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2) • (A * B * A * A * A * B * A)‖ ≤ (160873107/1000000000000 : ℝ) * m^7
      have hcoef : |((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2)| ≤ (160873107/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A A B A m hA hB hA hA hA hB hA (by norm_num) hm
  | ⟨34, _⟩ =>
      show ‖((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2) • (A * B * A * A * A * B * B)‖ ≤ (160873107/1000000000000 : ℝ) * m^7
      have hcoef : |((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2)| ≤ (160873107/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A A B B m hA hB hA hA hA hB hB (by norm_num) hm
  | ⟨35, _⟩ =>
      show ‖((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2) • (A * B * A * A * B * A * A)‖ ≤ (12065483/100000000000 : ℝ) * m^7
      have hcoef : |((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2)| ≤ (12065483/100000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A B A A m hA hB hA hA hB hA hA (by norm_num) hm
  | ⟨36, _⟩ =>
      show ‖((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2) • (A * B * A * A * B * A * B)‖ ≤ (46671309/250000000000 : ℝ) * m^7
      have hcoef : |((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2)| ≤ (46671309/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A B A B m hA hB hA hA hB hA hB (by norm_num) hm
  | ⟨37, _⟩ =>
      show ‖((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2) • (A * B * A * A * B * B * A)‖ ≤ (2184977/40000000000 : ℝ) * m^7
      have hcoef : |((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2)| ≤ (2184977/40000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A B B A m hA hB hA hA hB hB hA (by norm_num) hm
  | ⟨38, _⟩ =>
      show ‖((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2) • (A * B * A * A * B * B * B)‖ ≤ (19728939/200000000000 : ℝ) * m^7
      have hcoef : |((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2)| ≤ (19728939/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A A B B B m hA hB hA hA hB hB hB (by norm_num) hm
  | ⟨39, _⟩ =>
      show ‖((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2) • (A * B * A * B * A * A * A)‖ ≤ (70012469/250000000000 : ℝ) * m^7
      have hcoef : |((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2)| ≤ (70012469/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B A A A m hA hB hA hB hA hA hA (by norm_num) hm
  | ⟨40, _⟩ =>
      show ‖((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2) • (A * B * A * B * A * A * B)‖ ≤ (253217441/1000000000000 : ℝ) * m^7
      have hcoef : |((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2)| ≤ (253217441/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B A A B m hA hB hA hB hA hA hB (by norm_num) hm
  | ⟨41, _⟩ =>
      show ‖((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2) • (A * B * A * B * A * B * A)‖ ≤ (591868167/1000000000000 : ℝ) * m^7
      have hcoef : |((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2)| ≤ (591868167/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B A B A m hA hB hA hB hA hB hA (by norm_num) hm
  | ⟨42, _⟩ =>
      show ‖((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2) • (A * B * A * B * A * B * B)‖ ≤ (591868167/1000000000000 : ℝ) * m^7
      have hcoef : |((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2)| ≤ (591868167/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B A B B m hA hB hA hB hA hB hB (by norm_num) hm
  | ⟨43, _⟩ =>
      show ‖((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2) • (A * B * A * B * B * A * A)‖ ≤ (246799/50000000000 : ℝ) * m^7
      have hcoef : |((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2)| ≤ (246799/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B B A A m hA hB hA hB hB hA hA (by norm_num) hm
  | ⟨44, _⟩ =>
      show ‖((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2) • (A * B * A * B * B * A * B)‖ ≤ (85433287/1000000000000 : ℝ) * m^7
      have hcoef : |((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2)| ≤ (85433287/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B B A B m hA hB hA hB hB hA hB (by norm_num) hm
  | ⟨45, _⟩ =>
      show ‖((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2) • (A * B * A * B * B * B * A)‖ ≤ (247663607/1000000000000 : ℝ) * m^7
      have hcoef : |((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2)| ≤ (247663607/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B B B A m hA hB hA hB hB hB hA (by norm_num) hm
  | ⟨46, _⟩ =>
      show ‖((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2) • (A * B * A * B * B * B * B)‖ ≤ (12124921/62500000000 : ℝ) * m^7
      have hcoef : |((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2)| ≤ (12124921/62500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B A B B B B m hA hB hA hB hB hB hB (by norm_num) hm
  | ⟨47, _⟩ =>
      show ‖((-11969/604800000 : ℝ) + (27103/172800000 : ℝ) * suzukiP + (4169/14400000 : ℝ) * suzukiP^2) • (A * B * B * A * A * A * A)‖ ≤ (18992827/200000000000 : ℝ) * m^7
      have hcoef : |((-11969/604800000 : ℝ) + (27103/172800000 : ℝ) * suzukiP + (4169/14400000 : ℝ) * suzukiP^2)| ≤ (18992827/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A A A A m hA hB hB hA hA hA hA (by norm_num) hm
  | ⟨48, _⟩ =>
      show ‖((-289/25200000 : ℝ) + (71/900000 : ℝ) * suzukiP + (5927/10800000 : ℝ) * suzukiP^2) • (A * B * B * A * A * A * B)‖ ≤ (5776001/50000000000 : ℝ) * m^7
      have hcoef : |((-289/25200000 : ℝ) + (71/900000 : ℝ) * suzukiP + (5927/10800000 : ℝ) * suzukiP^2)| ≤ (5776001/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A A A B m hA hB hB hA hA hA hB (by norm_num) hm
  | ⟨49, _⟩ =>
      show ‖((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2) • (A * B * B * A * A * B * A)‖ ≤ (2184977/40000000000 : ℝ) * m^7
      have hcoef : |((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2)| ≤ (2184977/40000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A A B A m hA hB hB hA hA hB hA (by norm_num) hm
  | ⟨50, _⟩ =>
      show ‖((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2) • (A * B * B * A * A * B * B)‖ ≤ (2184977/40000000000 : ℝ) * m^7
      have hcoef : |((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2)| ≤ (2184977/40000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A A B B m hA hB hB hA hA hB hB (by norm_num) hm
  | ⟨51, _⟩ =>
      show ‖((-6829/50400000 : ℝ) + (8149/7200000 : ℝ) * suzukiP + (-1019/1800000 : ℝ) * suzukiP^2) • (A * B * B * A * B * A * A)‖ ≤ (2954671/12500000000 : ℝ) * m^7
      have hcoef : |((-6829/50400000 : ℝ) + (8149/7200000 : ℝ) * suzukiP + (-1019/1800000 : ℝ) * suzukiP^2)| ≤ (2954671/12500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A B A A m hA hB hB hA hB hA hA (by norm_num) hm
  | ⟨52, _⟩ =>
      show ‖((-2921/25200000 : ℝ) + (869/900000 : ℝ) * suzukiP + (19/900000 : ℝ) * suzukiP^2) • (A * B * B * A * B * A * B)‖ ≤ (57587437/200000000000 : ℝ) * m^7
      have hcoef : |((-2921/25200000 : ℝ) + (869/900000 : ℝ) * suzukiP + (19/900000 : ℝ) * suzukiP^2)| ≤ (57587437/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A B A B m hA hB hB hA hB hA hB (by norm_num) hm
  | ⟨53, _⟩ =>
      show ‖((-977/6300000 : ℝ) + (4673/3600000 : ℝ) * suzukiP + (-173/150000 : ℝ) * suzukiP^2) • (A * B * B * A * B * B * A)‖ ≤ (7392407/40000000000 : ℝ) * m^7
      have hcoef : |((-977/6300000 : ℝ) + (4673/3600000 : ℝ) * suzukiP + (-173/150000 : ℝ) * suzukiP^2)| ≤ (7392407/40000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A B B A m hA hB hB hA hB hB hA (by norm_num) hm
  | ⟨54, _⟩ =>
      show ‖((-1193/8400000 : ℝ) + (2137/1800000 : ℝ) * suzukiP + (-2057/2700000 : ℝ) * suzukiP^2) • (A * B * B * A * B * B * B)‖ ≤ (43837169/200000000000 : ℝ) * m^7
      have hcoef : |((-1193/8400000 : ℝ) + (2137/1800000 : ℝ) * suzukiP + (-2057/2700000 : ℝ) * suzukiP^2)| ≤ (43837169/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B A B B B m hA hB hB hA hB hB hB (by norm_num) hm
  | ⟨55, _⟩ =>
      show ‖((4537/75600000 : ℝ) + (-16241/32400000 : ℝ) * suzukiP + (2303/10800000 : ℝ) * suzukiP^2) • (A * B * B * B * A * A * A)‖ ≤ (2222487/20000000000 : ℝ) * m^7
      have hcoef : |((4537/75600000 : ℝ) + (-16241/32400000 : ℝ) * suzukiP + (2303/10800000 : ℝ) * suzukiP^2)| ≤ (2222487/20000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B A A A m hA hB hB hB hA hA hA (by norm_num) hm
  | ⟨56, _⟩ =>
      show ‖((3587/50400000 : ℝ) + (-3379/5400000 : ℝ) * suzukiP + (1673/2700000 : ℝ) * suzukiP^2) • (A * B * B * B * A * A * B)‖ ≤ (81740181/1000000000000 : ℝ) * m^7
      have hcoef : |((3587/50400000 : ℝ) + (-3379/5400000 : ℝ) * suzukiP + (1673/2700000 : ℝ) * suzukiP^2)| ≤ (81740181/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B A A B m hA hB hB hB hA hA hB (by norm_num) hm
  | ⟨57, _⟩ =>
      show ‖((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2) • (A * B * B * B * A * B * A)‖ ≤ (247663607/1000000000000 : ℝ) * m^7
      have hcoef : |((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2)| ≤ (247663607/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B A B A m hA hB hB hB hA hB hA (by norm_num) hm
  | ⟨58, _⟩ =>
      show ‖((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2) • (A * B * B * B * A * B * B)‖ ≤ (247663607/1000000000000 : ℝ) * m^7
      have hcoef : |((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2)| ≤ (247663607/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B A B B m hA hB hB hB hA hB hB (by norm_num) hm
  | ⟨59, _⟩ =>
      show ‖((11/37800000 : ℝ) + (-167/4800000 : ℝ) * suzukiP + (721/1350000 : ℝ) * suzukiP^2) • (A * B * B * B * B * A * A)‖ ≤ (3881463/50000000000 : ℝ) * m^7
      have hcoef : |((11/37800000 : ℝ) + (-167/4800000 : ℝ) * suzukiP + (721/1350000 : ℝ) * suzukiP^2)| ≤ (3881463/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B B A A m hA hB hB hB hB hA hA (by norm_num) hm
  | ⟨60, _⟩ =>
      show ‖((67/2520000 : ℝ) + (-229/720000 : ℝ) * suzukiP + (1619/1080000 : ℝ) * suzukiP^2) • (A * B * B * B * B * A * B)‖ ≤ (76154783/500000000000 : ℝ) * m^7
      have hcoef : |((67/2520000 : ℝ) + (-229/720000 : ℝ) * suzukiP + (1619/1080000 : ℝ) * suzukiP^2)| ≤ (76154783/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B B A B m hA hB hB hB hB hA hB (by norm_num) hm
  | ⟨61, _⟩ =>
      show ‖((-67/6300000 : ℝ) + (229/1800000 : ℝ) * suzukiP + (-1619/2700000 : ℝ) * suzukiP^2) • (A * B * B * B * B * B * A)‖ ≤ (60923827/1000000000000 : ℝ) * m^7
      have hcoef : |((-67/6300000 : ℝ) + (229/1800000 : ℝ) * suzukiP + (-1619/2700000 : ℝ) * suzukiP^2)| ≤ (60923827/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B B B A m hA hB hB hB hB hB hA (by norm_num) hm
  | ⟨62, _⟩ =>
      show ‖((449/75600000 : ℝ) + (-1607/32400000 : ℝ) * suzukiP + (53/5400000 : ℝ) * suzukiP^2) • (A * B * B * B * B * B * B)‖ ≤ (51733/4000000000 : ℝ) * m^7
      have hcoef : |((449/75600000 : ℝ) + (-1607/32400000 : ℝ) * suzukiP + (53/5400000 : ℝ) * suzukiP^2)| ≤ (51733/4000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef A B B B B B B m hA hB hB hB hB hB hB (by norm_num) hm
  | ⟨63, _⟩ =>
      show ‖((-17/14515200 : ℝ) + (73/8294400 : ℝ) * suzukiP + (1/28800 : ℝ) * suzukiP^2) • (B * A * A * A * A * A * A)‖ ≤ (527657/62500000000 : ℝ) * m^7
      have hcoef : |((-17/14515200 : ℝ) + (73/8294400 : ℝ) * suzukiP + (1/28800 : ℝ) * suzukiP^2)| ≤ (527657/62500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A A A A m hB hA hA hA hA hA hA (by norm_num) hm
  | ⟨64, _⟩ =>
      show ‖((-331/60480000 : ℝ) + (109/2160000 : ℝ) * suzukiP + (-107/4320000 : ℝ) * suzukiP^2) • (B * A * A * A * A * A * B)‖ ≤ (1118853/100000000000 : ℝ) * m^7
      have hcoef : |((-331/60480000 : ℝ) + (109/2160000 : ℝ) * suzukiP + (-107/4320000 : ℝ) * suzukiP^2)| ≤ (1118853/100000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A A A B m hB hA hA hA hA hA hB (by norm_num) hm
  | ⟨65, _⟩ =>
      show ‖((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2) • (B * A * A * A * A * B * A)‖ ≤ (27971323/1000000000000 : ℝ) * m^7
      have hcoef : |((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2)| ≤ (27971323/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A A B A m hB hA hA hA hA hB hA (by norm_num) hm
  | ⟨66, _⟩ =>
      show ‖((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2) • (B * A * A * A * A * B * B)‖ ≤ (27971323/1000000000000 : ℝ) * m^7
      have hcoef : |((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2)| ≤ (27971323/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A A B B m hB hA hA hA hA hB hB (by norm_num) hm
  | ⟨67, _⟩ =>
      show ‖((-4091/302400000 : ℝ) + (281/2700000 : ℝ) * suzukiP + (13423/21600000 : ℝ) * suzukiP^2) • (B * A * A * A * B * A * A)‖ ≤ (85237/625000000 : ℝ) * m^7
      have hcoef : |((-4091/302400000 : ℝ) + (281/2700000 : ℝ) * suzukiP + (13423/21600000 : ℝ) * suzukiP^2)| ≤ (85237/625000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A B A A m hB hA hA hA hB hA hA (by norm_num) hm
  | ⟨68, _⟩ =>
      show ‖((-2357/151200000 : ℝ) + (349/2700000 : ℝ) * suzukiP + (937/1350000 : ℝ) * suzukiP^2) • (B * A * A * A * B * A * B)‖ ≤ (157238379/1000000000000 : ℝ) * m^7
      have hcoef : |((-2357/151200000 : ℝ) + (349/2700000 : ℝ) * suzukiP + (937/1350000 : ℝ) * suzukiP^2)| ≤ (157238379/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A B A B m hB hA hA hA hB hA hB (by norm_num) hm
  | ⟨69, _⟩ =>
      show ‖((-289/25200000 : ℝ) + (71/900000 : ℝ) * suzukiP + (5927/10800000 : ℝ) * suzukiP^2) • (B * A * A * A * B * B * A)‖ ≤ (5776001/50000000000 : ℝ) * m^7
      have hcoef : |((-289/25200000 : ℝ) + (71/900000 : ℝ) * suzukiP + (5927/10800000 : ℝ) * suzukiP^2)| ≤ (5776001/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A B B A m hB hA hA hA hB hB hA (by norm_num) hm
  | ⟨70, _⟩ =>
      show ‖((-233/18144000 : ℝ) + (31/324000 : ℝ) * suzukiP + (43/72000 : ℝ) * suzukiP^2) • (B * A * A * A * B * B * B)‖ ≤ (6471307/50000000000 : ℝ) * m^7
      have hcoef : |((-233/18144000 : ℝ) + (31/324000 : ℝ) * suzukiP + (43/72000 : ℝ) * suzukiP^2)| ≤ (6471307/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A A B B B m hB hA hA hA hB hB hB (by norm_num) hm
  | ⟨71, _⟩ =>
      show ‖((1999/302400000 : ℝ) + (-647/21600000 : ℝ) * suzukiP + (-671/675000 : ℝ) * suzukiP^2) • (B * A * A * B * A * A * A)‖ ≤ (44149369/250000000000 : ℝ) * m^7
      have hcoef : |((1999/302400000 : ℝ) + (-647/21600000 : ℝ) * suzukiP + (-671/675000 : ℝ) * suzukiP^2)| ≤ (44149369/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B A A A m hB hA hA hB hA hA hA (by norm_num) hm
  | ⟨72, _⟩ =>
      show ‖((-1187/50400000 : ℝ) + (443/1800000 : ℝ) * suzukiP + (-1963/1200000 : ℝ) * suzukiP^2) • (B * A * A * B * A * A * B)‖ ≤ (101295733/500000000000 : ℝ) * m^7
      have hcoef : |((-1187/50400000 : ℝ) + (443/1800000 : ℝ) * suzukiP + (-1963/1200000 : ℝ) * suzukiP^2)| ≤ (101295733/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B A A B m hB hA hA hB hA hA hB (by norm_num) hm
  | ⟨73, _⟩ =>
      show ‖((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2) • (B * A * A * B * A * B * A)‖ ≤ (253217441/1000000000000 : ℝ) * m^7
      have hcoef : |((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2)| ≤ (253217441/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B A B A m hB hA hA hB hA hB hA (by norm_num) hm
  | ⟨74, _⟩ =>
      show ‖((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2) • (B * A * A * B * A * B * B)‖ ≤ (253217441/1000000000000 : ℝ) * m^7
      have hcoef : |((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2)| ≤ (253217441/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B A B B m hB hA hA hB hA hB hB (by norm_num) hm
  | ⟨75, _⟩ =>
      show ‖((-1093/100800000 : ℝ) + (829/7200000 : ℝ) * suzukiP + (-2323/3600000 : ℝ) * suzukiP^2) • (B * A * A * B * B * A * A)‖ ≤ (73983521/1000000000000 : ℝ) * m^7
      have hcoef : |((-1093/100800000 : ℝ) + (829/7200000 : ℝ) * suzukiP + (-2323/3600000 : ℝ) * suzukiP^2)| ≤ (73983521/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B B A A m hB hA hA hB hB hA hA (by norm_num) hm
  | ⟨76, _⟩ =>
      show ‖((-5107/50400000 : ℝ) + (283/300000 : ℝ) * suzukiP + (-4627/1800000 : ℝ) * suzukiP^2) • (B * A * A * B * B * A * B)‖ ≤ (37991373/250000000000 : ℝ) * m^7
      have hcoef : |((-5107/50400000 : ℝ) + (283/300000 : ℝ) * suzukiP + (-4627/1800000 : ℝ) * suzukiP^2)| ≤ (37991373/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B B A B m hB hA hA hB hB hA hB (by norm_num) hm
  | ⟨77, _⟩ =>
      show ‖((3587/50400000 : ℝ) + (-3379/5400000 : ℝ) * suzukiP + (1673/2700000 : ℝ) * suzukiP^2) • (B * A * A * B * B * B * A)‖ ≤ (81740181/1000000000000 : ℝ) * m^7
      have hcoef : |((3587/50400000 : ℝ) + (-3379/5400000 : ℝ) * suzukiP + (1673/2700000 : ℝ) * suzukiP^2)| ≤ (81740181/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B B B A m hB hA hA hB hB hB hA (by norm_num) hm
  | ⟨78, _⟩ =>
      show ‖((41/3780000 : ℝ) + (-53/720000 : ℝ) * suzukiP + (-239/360000 : ℝ) * suzukiP^2) • (B * A * A * B * B * B * B)‖ ≤ (133728161/1000000000000 : ℝ) * m^7
      have hcoef : |((41/3780000 : ℝ) + (-53/720000 : ℝ) * suzukiP + (-239/360000 : ℝ) * suzukiP^2)| ≤ (133728161/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A A B B B B m hB hA hA hB hB hB hB (by norm_num) hm
  | ⟨79, _⟩ =>
      show ‖((-9281/604800000 : ℝ) + (343/3200000 : ℝ) * suzukiP + (10831/14400000 : ℝ) * suzukiP^2) • (B * A * B * A * A * A * A)‖ ≤ (158311207/1000000000000 : ℝ) * m^7
      have hcoef : |((-9281/604800000 : ℝ) + (343/3200000 : ℝ) * suzukiP + (10831/14400000 : ℝ) * suzukiP^2)| ≤ (158311207/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A A A A m hB hA hB hA hA hA hA (by norm_num) hm
  | ⟨80, _⟩ =>
      show ‖((-2357/151200000 : ℝ) + (349/2700000 : ℝ) * suzukiP + (937/1350000 : ℝ) * suzukiP^2) • (B * A * B * A * A * A * B)‖ ≤ (157238379/1000000000000 : ℝ) * m^7
      have hcoef : |((-2357/151200000 : ℝ) + (349/2700000 : ℝ) * suzukiP + (937/1350000 : ℝ) * suzukiP^2)| ≤ (157238379/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A A A B m hB hA hB hA hA hA hB (by norm_num) hm
  | ⟨81, _⟩ =>
      show ‖((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2) • (B * A * B * A * A * B * A)‖ ≤ (46671309/250000000000 : ℝ) * m^7
      have hcoef : |((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2)| ≤ (46671309/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A A B A m hB hA hB hA hA hB hA (by norm_num) hm
  | ⟨82, _⟩ =>
      show ‖((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2) • (B * A * B * A * A * B * B)‖ ≤ (46671309/250000000000 : ℝ) * m^7
      have hcoef : |((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2)| ≤ (46671309/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A A B B m hB hA hB hA hA hB hB (by norm_num) hm
  | ⟨83, _⟩ =>
      show ‖((-509/10080000 : ℝ) + (151/360000 : ℝ) * suzukiP + (167/120000 : ℝ) * suzukiP^2) • (B * A * B * A * B * A * A)‖ ≤ (362466289/1000000000000 : ℝ) * m^7
      have hcoef : |((-509/10080000 : ℝ) + (151/360000 : ℝ) * suzukiP + (167/120000 : ℝ) * suzukiP^2)| ≤ (362466289/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A B A A m hB hA hB hA hB hA hA (by norm_num) hm
  | ⟨84, _⟩ =>
      show ‖((47/3150000 : ℝ) + (-19/150000 : ℝ) * suzukiP + (1243/450000 : ℝ) * suzukiP^2) • (B * A * B * A * B * A * B)‖ ≤ (436995393/1000000000000 : ℝ) * m^7
      have hcoef : |((47/3150000 : ℝ) + (-19/150000 : ℝ) * suzukiP + (1243/450000 : ℝ) * suzukiP^2)| ≤ (436995393/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A B A B m hB hA hB hA hB hA hB (by norm_num) hm
  | ⟨85, _⟩ =>
      show ‖((-2921/25200000 : ℝ) + (869/900000 : ℝ) * suzukiP + (19/900000 : ℝ) * suzukiP^2) • (B * A * B * A * B * B * A)‖ ≤ (57587437/200000000000 : ℝ) * m^7
      have hcoef : |((-2921/25200000 : ℝ) + (869/900000 : ℝ) * suzukiP + (19/900000 : ℝ) * suzukiP^2)| ≤ (57587437/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A B B A m hB hA hB hA hB hB hA (by norm_num) hm
  | ⟨86, _⟩ =>
      show ‖((-911/12600000 : ℝ) + (203/337500 : ℝ) * suzukiP + (631/675000 : ℝ) * suzukiP^2) • (B * A * B * A * B * B * B)‖ ≤ (168811627/500000000000 : ℝ) * m^7
      have hcoef : |((-911/12600000 : ℝ) + (203/337500 : ℝ) * suzukiP + (631/675000 : ℝ) * suzukiP^2)| ≤ (168811627/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B A B B B m hB hA hB hA hB hB hB (by norm_num) hm
  | ⟨87, _⟩ =>
      show ‖((-587/16800000 : ℝ) + (6673/21600000 : ℝ) * suzukiP + (-10451/10800000 : ℝ) * suzukiP^2) • (B * A * B * B * A * A * A)‖ ≤ (18286269/250000000000 : ℝ) * m^7
      have hcoef : |((-587/16800000 : ℝ) + (6673/21600000 : ℝ) * suzukiP + (-10451/10800000 : ℝ) * suzukiP^2)| ≤ (18286269/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B A A A m hB hA hB hB hA hA hA (by norm_num) hm
  | ⟨88, _⟩ =>
      show ‖((-5107/50400000 : ℝ) + (283/300000 : ℝ) * suzukiP + (-4627/1800000 : ℝ) * suzukiP^2) • (B * A * B * B * A * A * B)‖ ≤ (37991373/250000000000 : ℝ) * m^7
      have hcoef : |((-5107/50400000 : ℝ) + (283/300000 : ℝ) * suzukiP + (-4627/1800000 : ℝ) * suzukiP^2)| ≤ (37991373/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B A A B m hB hA hB hB hA hA hB (by norm_num) hm
  | ⟨89, _⟩ =>
      show ‖((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2) • (B * A * B * B * A * B * A)‖ ≤ (85433287/1000000000000 : ℝ) * m^7
      have hcoef : |((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2)| ≤ (85433287/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B A B A m hB hA hB hB hA hB hA (by norm_num) hm
  | ⟨90, _⟩ =>
      show ‖((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2) • (B * A * B * B * A * B * B)‖ ≤ (85433287/1000000000000 : ℝ) * m^7
      have hcoef : |((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2)| ≤ (85433287/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B A B B m hB hA hB hB hA hB hB (by norm_num) hm
  | ⟨91, _⟩ =>
      show ‖((-22573/151200000 : ℝ) + (14519/10800000 : ℝ) * suzukiP + (-1019/450000 : ℝ) * suzukiP^2) • (B * A * B * B * B * A * A)‖ ≤ (18892077/1000000000000 : ℝ) * m^7
      have hcoef : |((-22573/151200000 : ℝ) + (14519/10800000 : ℝ) * suzukiP + (-1019/450000 : ℝ) * suzukiP^2)| ≤ (18892077/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B B A A m hB hA hB hB hB hA hA (by norm_num) hm
  | ⟨92, _⟩ =>
      show ‖((-4919/18900000 : ℝ) + (547/225000 : ℝ) * suzukiP + (-47/9375 : ℝ) * suzukiP^2) • (B * A * B * B * B * A * B)‖ ≤ (113911049/1000000000000 : ℝ) * m^7
      have hcoef : |((-4919/18900000 : ℝ) + (547/225000 : ℝ) * suzukiP + (-47/9375 : ℝ) * suzukiP^2)| ≤ (113911049/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B B A B m hB hA hB hB hB hA hB (by norm_num) hm
  | ⟨93, _⟩ =>
      show ‖((67/2520000 : ℝ) + (-229/720000 : ℝ) * suzukiP + (1619/1080000 : ℝ) * suzukiP^2) • (B * A * B * B * B * B * A)‖ ≤ (76154783/500000000000 : ℝ) * m^7
      have hcoef : |((67/2520000 : ℝ) + (-229/720000 : ℝ) * suzukiP + (1619/1080000 : ℝ) * suzukiP^2)| ≤ (76154783/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B B B A m hB hA hB hB hB hB hA (by norm_num) hm
  | ⟨94, _⟩ =>
      show ‖((-449/12600000 : ℝ) + (1607/5400000 : ℝ) * suzukiP + (-53/900000 : ℝ) * suzukiP^2) • (B * A * B * B * B * B * B)‖ ≤ (15519899/200000000000 : ℝ) * m^7
      have hcoef : |((-449/12600000 : ℝ) + (1607/5400000 : ℝ) * suzukiP + (-53/900000 : ℝ) * suzukiP^2)| ≤ (15519899/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B A B B B B B m hB hA hB hB hB hB hB (by norm_num) hm
  | ⟨95, _⟩ =>
      show ‖((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2) • (B * B * A * A * A * A * A)‖ ≤ (50655069/1000000000000 : ℝ) * m^7
      have hcoef : |((17/2419200 : ℝ) + (-73/1382400 : ℝ) * suzukiP + (-1/4800 : ℝ) * suzukiP^2)| ≤ (50655069/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A A A A m hB hB hA hA hA hA hA (by norm_num) hm
  | ⟨96, _⟩ =>
      show ‖((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2) • (B * B * A * A * A * A * B)‖ ≤ (27971323/1000000000000 : ℝ) * m^7
      have hcoef : |((331/24192000 : ℝ) + (-109/864000 : ℝ) * suzukiP + (107/1728000 : ℝ) * suzukiP^2)| ≤ (27971323/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A A A B m hB hB hA hA hA hA hB (by norm_num) hm
  | ⟨97, _⟩ =>
      show ‖((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2) • (B * B * A * A * A * B * A)‖ ≤ (160873107/1000000000000 : ℝ) * m^7
      have hcoef : |((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2)| ≤ (160873107/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A A B A m hB hB hA hA hA hB hA (by norm_num) hm
  | ⟨98, _⟩ =>
      show ‖((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2) • (B * B * A * A * A * B * B)‖ ≤ (160873107/1000000000000 : ℝ) * m^7
      have hcoef : |((-523/18900000 : ℝ) + (1601/5400000 : ℝ) * suzukiP + (-2683/1800000 : ℝ) * suzukiP^2)| ≤ (160873107/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A A B B m hB hB hA hA hA hB hB (by norm_num) hm
  | ⟨99, _⟩ =>
      show ‖((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2) • (B * B * A * A * B * A * A)‖ ≤ (12065483/100000000000 : ℝ) * m^7
      have hcoef : |((523/25200000 : ℝ) + (-1601/7200000 : ℝ) * suzukiP + (2683/2400000 : ℝ) * suzukiP^2)| ≤ (12065483/100000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A B A A m hB hB hA hA hB hA hA (by norm_num) hm
  | ⟨100, _⟩ =>
      show ‖((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2) • (B * B * A * A * B * A * B)‖ ≤ (46671309/250000000000 : ℝ) * m^7
      have hcoef : |((111/2800000 : ℝ) + (-193/450000 : ℝ) * suzukiP + (3403/1800000 : ℝ) * suzukiP^2)| ≤ (46671309/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A B A B m hB hB hA hA hB hA hB (by norm_num) hm
  | ⟨101, _⟩ =>
      show ‖((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2) • (B * B * A * A * B * B * A)‖ ≤ (2184977/40000000000 : ℝ) * m^7
      have hcoef : |((47/25200000 : ℝ) + (-19/1200000 : ℝ) * suzukiP + (1243/3600000 : ℝ) * suzukiP^2)| ≤ (2184977/40000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A B B A m hB hB hA hA hB hB hA (by norm_num) hm
  | ⟨102, _⟩ =>
      show ‖((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2) • (B * B * A * A * B * B * B)‖ ≤ (19728939/200000000000 : ℝ) * m^7
      have hcoef : |((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2)| ≤ (19728939/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A A B B B m hB hB hA hA hB hB hB (by norm_num) hm
  | ⟨103, _⟩ =>
      show ‖((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2) • (B * B * A * B * A * A * A)‖ ≤ (70012469/250000000000 : ℝ) * m^7
      have hcoef : |((3641/75600000 : ℝ) + (-7967/21600000 : ℝ) * suzukiP + (-11021/10800000 : ℝ) * suzukiP^2)| ≤ (70012469/250000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B A A A m hB hB hA hB hA hA hA (by norm_num) hm
  | ⟨104, _⟩ =>
      show ‖((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2) • (B * B * A * B * A * A * B)‖ ≤ (253217441/1000000000000 : ℝ) * m^7
      have hcoef : |((911/16800000 : ℝ) + (-203/450000 : ℝ) * suzukiP + (-631/900000 : ℝ) * suzukiP^2)| ≤ (253217441/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B A A B m hB hB hA hB hA hA hB (by norm_num) hm
  | ⟨105, _⟩ =>
      show ‖((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2) • (B * B * A * B * A * B * A)‖ ≤ (591868167/1000000000000 : ℝ) * m^7
      have hcoef : |((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2)| ≤ (591868167/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B A B A m hB hB hA hB hA hB hA (by norm_num) hm
  | ⟨106, _⟩ =>
      show ‖((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2) • (B * B * A * B * A * B * B)‖ ≤ (591868167/1000000000000 : ℝ) * m^7
      have hcoef : |((-1093/12600000 : ℝ) + (829/900000 : ℝ) * suzukiP + (-2323/450000 : ℝ) * suzukiP^2)| ≤ (591868167/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B A B B m hB hB hA hB hA hB hB (by norm_num) hm
  | ⟨107, _⟩ =>
      show ‖((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2) • (B * B * A * B * B * A * A)‖ ≤ (246799/50000000000 : ℝ) * m^7
      have hcoef : |((8921/50400000 : ℝ) + (-11351/7200000 : ℝ) * suzukiP + (10087/3600000 : ℝ) * suzukiP^2)| ≤ (246799/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B B A A m hB hB hA hB hB hA hA (by norm_num) hm
  | ⟨108, _⟩ =>
      show ‖((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2) • (B * B * A * B * B * A * B)‖ ≤ (85433287/1000000000000 : ℝ) * m^7
      have hcoef : |((4919/25200000 : ℝ) + (-547/300000 : ℝ) * suzukiP + (47/12500 : ℝ) * suzukiP^2)| ≤ (85433287/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B B A B m hB hB hA hB hB hA hB (by norm_num) hm
  | ⟨109, _⟩ =>
      show ‖((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2) • (B * B * A * B * B * B * A)‖ ≤ (247663607/1000000000000 : ℝ) * m^7
      have hcoef : |((2909/37800000 : ℝ) + (-1043/1800000 : ℝ) * suzukiP + (-1327/2700000 : ℝ) * suzukiP^2)| ≤ (247663607/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B B B A m hB hB hA hB hB hB hA (by norm_num) hm
  | ⟨110, _⟩ =>
      show ‖((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2) • (B * B * A * B * B * B * B)‖ ≤ (12124921/62500000000 : ℝ) * m^7
      have hcoef : |((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2)| ≤ (12124921/62500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B A B B B B m hB hB hA hB hB hB hB (by norm_num) hm
  | ⟨111, _⟩ =>
      show ‖((-3691/201600000 : ℝ) + (9091/64800000 : ℝ) * suzukiP + (19169/43200000 : ℝ) * suzukiP^2) • (B * B * B * A * A * A * A)‖ ≤ (58039913/500000000000 : ℝ) * m^7
      have hcoef : |((-3691/201600000 : ℝ) + (9091/64800000 : ℝ) * suzukiP + (19169/43200000 : ℝ) * suzukiP^2)| ≤ (58039913/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A A A A m hB hB hB hA hA hA hA (by norm_num) hm
  | ⟨112, _⟩ =>
      show ‖((-233/18144000 : ℝ) + (31/324000 : ℝ) * suzukiP + (43/72000 : ℝ) * suzukiP^2) • (B * B * B * A * A * A * B)‖ ≤ (6471307/50000000000 : ℝ) * m^7
      have hcoef : |((-233/18144000 : ℝ) + (31/324000 : ℝ) * suzukiP + (43/72000 : ℝ) * suzukiP^2)| ≤ (6471307/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A A A B m hB hB hB hA hA hA hB (by norm_num) hm
  | ⟨113, _⟩ =>
      show ‖((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2) • (B * B * B * A * A * B * A)‖ ≤ (19728939/200000000000 : ℝ) * m^7
      have hcoef : |((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2)| ≤ (19728939/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A A B A m hB hB hB hA hA hB hA (by norm_num) hm
  | ⟨114, _⟩ =>
      show ‖((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2) • (B * B * B * A * A * B * B)‖ ≤ (19728939/200000000000 : ℝ) * m^7
      have hcoef : |((1093/75600000 : ℝ) + (-829/5400000 : ℝ) * suzukiP + (2323/2700000 : ℝ) * suzukiP^2)| ≤ (19728939/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A A B B m hB hB hB hA hA hB hB (by norm_num) hm
  | ⟨115, _⟩ =>
      show ‖((-5401/50400000 : ℝ) + (9659/10800000 : ℝ) * suzukiP + (467/5400000 : ℝ) * suzukiP^2) • (B * B * B * A * B * A * A)‖ ≤ (5568091/20000000000 : ℝ) * m^7
      have hcoef : |((-5401/50400000 : ℝ) + (9659/10800000 : ℝ) * suzukiP + (467/5400000 : ℝ) * suzukiP^2)| ≤ (5568091/20000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A B A A m hB hB hB hA hB hA hA (by norm_num) hm
  | ⟨116, _⟩ =>
      show ‖((-911/12600000 : ℝ) + (203/337500 : ℝ) * suzukiP + (631/675000 : ℝ) * suzukiP^2) • (B * B * B * A * B * A * B)‖ ≤ (168811627/500000000000 : ℝ) * m^7
      have hcoef : |((-911/12600000 : ℝ) + (203/337500 : ℝ) * suzukiP + (631/675000 : ℝ) * suzukiP^2)| ≤ (168811627/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A B A B m hB hB hB hA hB hA hB (by norm_num) hm
  | ⟨117, _⟩ =>
      show ‖((-1193/8400000 : ℝ) + (2137/1800000 : ℝ) * suzukiP + (-2057/2700000 : ℝ) * suzukiP^2) • (B * B * B * A * B * B * A)‖ ≤ (43837169/200000000000 : ℝ) * m^7
      have hcoef : |((-1193/8400000 : ℝ) + (2137/1800000 : ℝ) * suzukiP + (-2057/2700000 : ℝ) * suzukiP^2)| ≤ (43837169/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A B B A m hB hB hB hA hB hB hA (by norm_num) hm
  | ⟨118, _⟩ =>
      show ‖((-449/3780000 : ℝ) + (1607/1620000 : ℝ) * suzukiP + (-53/270000 : ℝ) * suzukiP^2) • (B * B * B * A * B * B * B)‖ ≤ (258664981/1000000000000 : ℝ) * m^7
      have hcoef : |((-449/3780000 : ℝ) + (1607/1620000 : ℝ) * suzukiP + (-53/270000 : ℝ) * suzukiP^2)| ≤ (258664981/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B A B B B m hB hB hB hA hB hB hB (by norm_num) hm
  | ⟨119, _⟩ =>
      show ‖((11969/453600000 : ℝ) + (-27103/129600000 : ℝ) * suzukiP + (-4169/10800000 : ℝ) * suzukiP^2) • (B * B * B * B * A * A * A)‖ ≤ (63309423/500000000000 : ℝ) * m^7
      have hcoef : |((11969/453600000 : ℝ) + (-27103/129600000 : ℝ) * suzukiP + (-4169/10800000 : ℝ) * suzukiP^2)| ≤ (63309423/500000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B B A A A m hB hB hB hB hA hA hA (by norm_num) hm
  | ⟨120, _⟩ =>
      show ‖((41/3780000 : ℝ) + (-53/720000 : ℝ) * suzukiP + (-239/360000 : ℝ) * suzukiP^2) • (B * B * B * B * A * A * B)‖ ≤ (133728161/1000000000000 : ℝ) * m^7
      have hcoef : |((41/3780000 : ℝ) + (-53/720000 : ℝ) * suzukiP + (-239/360000 : ℝ) * suzukiP^2)| ≤ (133728161/1000000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B B A A B m hB hB hB hB hA hA hB (by norm_num) hm
  | ⟨121, _⟩ =>
      show ‖((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2) • (B * B * B * B * A * B * A)‖ ≤ (12124921/62500000000 : ℝ) * m^7
      have hcoef : |((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2)| ≤ (12124921/62500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B B A B A m hB hB hB hB hA hB hA (by norm_num) hm
  | ⟨122, _⟩ =>
      show ‖((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2) • (B * B * B * B * A * B * B)‖ ≤ (12124921/62500000000 : ℝ) * m^7
      have hcoef : |((449/5040000 : ℝ) + (-1607/2160000 : ℝ) * suzukiP + (53/360000 : ℝ) * suzukiP^2)| ≤ (12124921/62500000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B B A B B m hB hB hB hB hA hB hB (by norm_num) hm
  | ⟨123, _⟩ =>
      show ‖((-1511/75600000 : ℝ) + (883/5400000 : ℝ) * suzukiP + (31/300000 : ℝ) * suzukiP^2) • (B * B * B * B * B * A * A)‖ ≤ (3277269/50000000000 : ℝ) * m^7
      have hcoef : |((-1511/75600000 : ℝ) + (883/5400000 : ℝ) * suzukiP + (31/300000 : ℝ) * suzukiP^2)| ≤ (3277269/50000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B B B A A m hB hB hB hB hB hA hA (by norm_num) hm
  | ⟨124, _⟩ =>
      show ‖((-449/12600000 : ℝ) + (1607/5400000 : ℝ) * suzukiP + (-53/900000 : ℝ) * suzukiP^2) • (B * B * B * B * B * A * B)‖ ≤ (15519899/200000000000 : ℝ) * m^7
      have hcoef : |((-449/12600000 : ℝ) + (1607/5400000 : ℝ) * suzukiP + (-53/900000 : ℝ) * suzukiP^2)| ≤ (15519899/200000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B B B A B m hB hB hB hB hB hA hB (by norm_num) hm
  | ⟨125, _⟩ =>
      show ‖((449/75600000 : ℝ) + (-1607/32400000 : ℝ) * suzukiP + (53/5400000 : ℝ) * suzukiP^2) • (B * B * B * B * B * B * A)‖ ≤ (51733/4000000000 : ℝ) * m^7
      have hcoef : |((449/75600000 : ℝ) + (-1607/32400000 : ℝ) * suzukiP + (53/5400000 : ℝ) * suzukiP^2)| ≤ (51733/4000000000 : ℝ) := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [hlo, hhi, sq_nonneg suzukiP,
                     sq_nonneg (suzukiP - 41449/100000),
                     sq_nonneg (suzukiP - 41450/100000)]
      exact r7_smul_word_le _ _ hcoef B B B B B B A m hB hB hB hB hB hB hA (by norm_num) hm
  | ⟨_ + 126, h⟩ => exact absurd h (by omega)


-- The sum of `r7Bound i` over all 126 indices is ≤ `bchR7UniformConstant`.
-- Strategy: convert `Finset.sum (Fin 126)` to `Finset.sum (Finset.range 126)` via
-- `Fin.sum_univ_eq_sum_range`, then reduce 126 times via `Finset.sum_range_succ`.
-- `r7BoundN` reduces nicely on concrete `Nat` literals, so the final expression
-- is a sum of 126 concrete rationals that `norm_num` can verify.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
private lemma sum_r7Bound_le : (∑ i : Fin 126, r7Bound i) ≤ bchR7UniformConstant := by
  unfold bchR7UniformConstant r7Bound
  rw [Fin.sum_univ_eq_sum_range (fun k => r7BoundN k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, r7BoundN, zero_add]
  norm_num


/-- **The headline R₇ norm bound at Suzuki p**: under the Childs-word
expansion at Suzuki `p`, `‖suzuki5_R7 A B suzukiP‖ ≤ bchR7Bound A B
= 0.01951 · max(‖A‖, ‖B‖)^7`.

Proof: triangle inequality on the 126-term Finset.sum + per-i bound
`r7Term_norm_le` + final `sum_r7Bound_le`. -/
theorem norm_suzuki5_R7_le_bchR7Bound (A B : 𝔸) :
    ‖suzuki5_R7 A B suzukiP‖ ≤ bchR7Bound A B := by
  rw [suzuki5_R7_eq_sum_r7Term]
  unfold bchR7Bound
  set m := max ‖A‖ ‖B‖ with hm_def
  have hA : ‖A‖ ≤ m := le_max_left _ _
  have hB : ‖B‖ ≤ m := le_max_right _ _
  have hm_nn : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  calc ‖∑ i : Fin 126, r7Term A B suzukiP i‖
      ≤ ∑ i : Fin 126, ‖r7Term A B suzukiP i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 126, r7Bound i * m^7 :=
        Finset.sum_le_sum (fun i _ => r7Term_norm_le A B m hA hB hm_nn i)
    _ = (∑ i : Fin 126, r7Bound i) * m^7 := by
        rw [← Finset.sum_mul]
    _ ≤ bchR7UniformConstant * m^7 := by
        have := sum_r7Bound_le
        have hm7_nn : 0 ≤ m^7 := pow_nonneg hm_nn 7
        nlinarith


/-! ### Stage 3 (algebraic decomposition foundation)

Combines the Stage 2 main combined bound
(`norm_suzuki5_bch_sub_smul_sub_septic_of_IsSuzukiCubic_le`) with the proved
**septic matching residual estimate** to derive

```
‖suzuki5_bch − τ•(A+B) − τ⁵•R₅(A,B,p) − τ⁷•R₇(A,B,p)‖ ≤ K·σ⁹
```

under `IsSuzukiCubic p` and the three small-norm regimes.

**Algebraic structure**: at `IsSuzukiCubic p` (C₃(p) = 0), Stage 2 leaves

```
suzuki5_bch − τ•V − (τ⁵·γ₅)•E₅(A,B) − (τ⁷·γ₇)•E₇(A,B)
            − sym_E₃(4X,Y) − sym_E₅(4X,Y) − sym_E₇(4X,Y)
```

bounded by `K·σ⁹`. The matching identity at τ⁵+τ⁷ identifies

```
(τ⁵·γ₅)•E₅(A,B) + (τ⁷·γ₇)•E₇(A,B)
  + sym_E₃(4X,Y) + sym_E₅(4X,Y) + sym_E₇(4X,Y)
= τ⁵•R₅(A,B,p) + τ⁷•R₇(A,B,p) + (residual at τ⁹+)
```

with the residual bounded by σ⁹. The two combine via triangle inequality.

**Status**: both the exact degree-seven matching identity and the analytic
ninth-order residual estimate are proved below. -/

/-- **Septic matching residual**: the explicit algebraic difference between
the Stage-2-main RHS pieces (under `IsSuzukiCubic`) and the Stage-3 target
`τ⁵•R₅(A,B,p) + τ⁷•R₇(A,B,p)`.

Specifically:
```
septic_match_residual A B p τ :=
  (τ⁵·γ₅) • sym_E₅(A,B) + (τ⁷·γ₇) • sym_E₇(A,B)
  + sym_E₃(4X,Y) + sym_E₅(4X,Y) + sym_E₇(4X,Y)
  − τ⁵•R₅(A,B,p) − τ⁷•R₇(A,B,p)
```
where `4X := 4•strangBlock_log ℝ A B p τ` and `Y := strangBlock_log ℝ A B (1-4p) τ`.

At `IsSuzukiCubic p`, the τ⁵ and τ⁷ Taylor coefficients of the positive
contributions match `τ⁵•R₅` and `τ⁷•R₇` respectively; what remains is σ⁹+. -/
private noncomputable def septic_match_residual (A B : 𝔸) (p τ : ℝ) : 𝔸 :=
  (τ ^ 5 * suzuki5_bch_quintic_coeff ℝ p) • symmetric_bch_quintic_poly ℝ A B +
  (τ ^ 7 * suzuki5_bch_septic_coeff ℝ p) • symmetric_bch_septic_poly ℝ A B +
  symmetric_bch_cubic_poly ℝ
    ((4 : ℝ) • strangBlock_log ℝ A B p τ)
    (strangBlock_log ℝ A B (1 - 4 * p) τ) +
  symmetric_bch_quintic_poly ℝ
    ((4 : ℝ) • strangBlock_log ℝ A B p τ)
    (strangBlock_log ℝ A B (1 - 4 * p) τ) +
  symmetric_bch_septic_poly ℝ
    ((4 : ℝ) • strangBlock_log ℝ A B p τ)
    (strangBlock_log ℝ A B (1 - 4 * p) τ) -
  τ ^ 5 • suzuki5_R5 A B p -
  τ ^ 7 • suzuki5_R7 A B p

set_option maxHeartbeats 1000000000 in
/-- **Axiom-free Stage 3 septic matching estimate.**

The exact degree-seven coefficient is matched by `suzuki5_R7_matching`.
The remaining terms are, respectively, the cubic linear tail, the change in
its quadratic part, the cubic-in-residual tail, the quintic Taylor tail, and
the full septic polynomial.  Each has residual degree at least nine.

The deliberately loose constant reflects the inherited non-optimized
per-block bounds; no attempt is made here to optimize the analytic constant. -/
private theorem norm_septic_match_residual_le (A B : 𝔸) (p τ : ℝ)
    (hcubic : IsSuzukiCubic p)
    (hp : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ < 1 / 4)
    (h1m4p : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ < 1 / 4)
    (_hreg : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ < 1 / 4) :
    ‖septic_match_residual A B p τ‖ ≤
      4 * ((10 : ℝ) ^ 80 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
      (10 : ℝ) ^ 80 *
        (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
      (10 : ℝ) ^ 80 *
        (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
          ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 := by
  let sp := ‖(p * τ) • A‖ + ‖(p * τ) • B‖
  let sq := ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖
  let z := sp + sq
  let V := A + B
  let α : ℝ := 4 * p * τ
  let β : ℝ := (1 - 4 * p) * τ
  let X := (4 : ℝ) • strangBlock_log ℝ A B p τ
  let Y := strangBlock_log ℝ A B (1 - 4 * p) τ
  let δa := X - α • V
  let δb := Y - β • V
  let E3 := symmetric_bch_cubic_poly ℝ A B
  let E5 := symmetric_bch_quintic_poly ℝ A B
  let δa3 := (4 * (p * τ) ^ 3) • E3
  let δb3 := ((1 - 4 * p) * τ) ^ 3 • E3
  let δa5 := (4 * (p * τ) ^ 5) • E5
  let δb5 := ((1 - 4 * p) * τ) ^ 5 • E5
  let e5a := δa - δa3
  let e5b := δb - δb3
  let e7a := δa - δa3 - δa5
  let e7b := δb - δb3 - δb5
  let N := 4 * z
  let D := 100000004 * z ^ 3
  let E := 100000000 * z ^ 5
  let F := 100000000000 * z ^ 7
  let M := 100000008 * z

  have hsp_nn : 0 ≤ sp := by dsimp [sp]; positivity
  have hsq_nn : 0 ≤ sq := by dsimp [sq]; positivity
  have hz_nn : 0 ≤ z := by dsimp [z]; positivity
  have hsp_lt : sp < 1 / 4 := by simpa only [sp] using hp
  have hsq_lt : sq < 1 / 4 := by simpa only [sq] using h1m4p
  have hz_lt_one : z < 1 := by dsimp [z]; linarith
  have hz_le_one : z ≤ 1 := hz_lt_one.le
  have hN_nn : 0 ≤ N := by dsimp [N]; positivity
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hF_nn : 0 ≤ F := by dsimp [F]; positivity
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hz3_le_z : z ^ 3 ≤ z := by
    simpa using
      (pow_le_pow_of_le_one hz_nn hz_le_one (by norm_num : 1 ≤ 3))
  have hz5_le_z3 : z ^ 5 ≤ z ^ 3 :=
    pow_le_pow_of_le_one hz_nn hz_le_one (by norm_num : 3 ≤ 5)
  have hz7_le_z5 : z ^ 7 ≤ z ^ 5 :=
    pow_le_pow_of_le_one hz_nn hz_le_one (by norm_num : 5 ≤ 7)
  have hz11_le_z9 : z ^ 11 ≤ z ^ 9 :=
    pow_le_pow_of_le_one hz_nn hz_le_one (by norm_num : 9 ≤ 11)
  have hz13_le_z9 : z ^ 13 ≤ z ^ 9 :=
    pow_le_pow_of_le_one hz_nn hz_le_one (by norm_num : 9 ≤ 13)

  have hαV : ‖α • V‖ ≤ N := by
    dsimp [α, V, N]
    rw [smul_add]
    have hA :
        ‖(4 * p * τ : ℝ) • A‖ ≤ 4 * ‖(p * τ) • A‖ := by
      have heq : (4 * p * τ : ℝ) • A = (4 : ℝ) • ((p * τ) • A) := by
        rw [smul_smul]
        congr 1
        ring
      rw [heq]
      calc
        _ ≤ ‖(4 : ℝ)‖ * ‖(p * τ) • A‖ := norm_smul_le _ _
        _ = 4 * ‖(p * τ) • A‖ := by norm_num
    have hB :
        ‖(4 * p * τ : ℝ) • B‖ ≤ 4 * ‖(p * τ) • B‖ := by
      have heq : (4 * p * τ : ℝ) • B = (4 : ℝ) • ((p * τ) • B) := by
        rw [smul_smul]
        congr 1
        ring
      rw [heq]
      calc
        _ ≤ ‖(4 : ℝ)‖ * ‖(p * τ) • B‖ := norm_smul_le _ _
        _ = 4 * ‖(p * τ) • B‖ := by norm_num
    calc
      ‖(4 * p * τ : ℝ) • A + (4 * p * τ : ℝ) • B‖
          ≤ ‖(4 * p * τ : ℝ) • A‖ + ‖(4 * p * τ : ℝ) • B‖ :=
        norm_add_le _ _
      _ ≤ 4 * ‖(p * τ) • A‖ + 4 * ‖(p * τ) • B‖ := by gcongr
      _ = 4 * sp := by dsimp [sp]; ring
      _ ≤ 4 * z := by dsimp [z]; gcongr; linarith
  have hβV : ‖β • V‖ ≤ N := by
    dsimp [β, V, N]
    rw [smul_add]
    calc
      ‖((1 - 4 * p) * τ : ℝ) • A +
          ((1 - 4 * p) * τ : ℝ) • B‖
          ≤ ‖((1 - 4 * p) * τ : ℝ) • A‖ +
              ‖((1 - 4 * p) * τ : ℝ) • B‖ := norm_add_le _ _
      _ = sq := by rfl
      _ ≤ 4 * z := by dsimp [z]; nlinarith

  have hδa3 : ‖δa3‖ ≤ 4 * z ^ 3 := by
    have hpoly :=
      norm_symmetric_bch_cubic_poly_le (𝕂 := ℝ)
        ((p * τ) • A) ((p * τ) • B)
    have hhom :=
      symmetric_bch_cubic_poly_smul (𝕂 := ℝ) A B (p * τ)
    dsimp [δa3, E3]
    calc
      ‖(4 * (p * τ) ^ 3 : ℝ) • symmetric_bch_cubic_poly ℝ A B‖ =
          ‖(4 : ℝ) •
            ((p * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B)‖ := by
              rw [smul_smul]
      _ ≤ 4 * ‖(p * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B‖ := by
            calc
              _ ≤ ‖(4 : ℝ)‖ *
                    ‖(p * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B‖ :=
                norm_smul_le _ _
              _ = _ := by norm_num
      _ = 4 * ‖symmetric_bch_cubic_poly ℝ
              ((p * τ) • A) ((p * τ) • B)‖ := by rw [hhom]
      _ ≤ 4 * sp ^ 3 := by
            exact mul_le_mul_of_nonneg_left
              (by simpa only [sp] using hpoly) (by norm_num)
      _ ≤ 4 * z ^ 3 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hsp_nn (by dsimp [z]; linarith) 3)
              (by norm_num)
  have hδb3 : ‖δb3‖ ≤ z ^ 3 := by
    have hpoly :=
      norm_symmetric_bch_cubic_poly_le (𝕂 := ℝ)
        (((1 - 4 * p) * τ) • A) (((1 - 4 * p) * τ) • B)
    have hhom :=
      symmetric_bch_cubic_poly_smul (𝕂 := ℝ) A B ((1 - 4 * p) * τ)
    dsimp [δb3, E3]
    calc
      ‖((1 - 4 * p) * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B‖ =
          ‖symmetric_bch_cubic_poly ℝ
            (((1 - 4 * p) * τ) • A)
            (((1 - 4 * p) * τ) • B)‖ := congrArg norm hhom.symm
      _ ≤ sq ^ 3 := by simpa only [sq] using hpoly
      _ ≤ z ^ 3 :=
        pow_le_pow_left₀ hsq_nn (by dsimp [z]; linarith) 3
  have hδa5 : ‖δa5‖ ≤ 4 * z ^ 5 := by
    have hpoly :=
      norm_symmetric_bch_quintic_poly_le (𝕂 := ℝ)
        ((p * τ) • A) ((p * τ) • B)
    have hhom :=
      symmetric_bch_quintic_poly_smul (𝕂 := ℝ) A B (p * τ)
    dsimp [δa5, E5]
    calc
      ‖(4 * (p * τ) ^ 5 : ℝ) • symmetric_bch_quintic_poly ℝ A B‖ =
          ‖(4 : ℝ) •
            ((p * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B)‖ := by
              rw [smul_smul]
      _ ≤ 4 * ‖(p * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B‖ := by
            calc
              _ ≤ ‖(4 : ℝ)‖ *
                    ‖(p * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B‖ :=
                norm_smul_le _ _
              _ = _ := by norm_num
      _ = 4 * ‖symmetric_bch_quintic_poly ℝ
              ((p * τ) • A) ((p * τ) • B)‖ := by rw [hhom]
      _ ≤ 4 * sp ^ 5 := by
            exact mul_le_mul_of_nonneg_left
              (by simpa only [sp] using hpoly) (by norm_num)
      _ ≤ 4 * z ^ 5 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hsp_nn (by dsimp [z]; linarith) 5)
              (by norm_num)
  have hδb5 : ‖δb5‖ ≤ z ^ 5 := by
    have hpoly :=
      norm_symmetric_bch_quintic_poly_le (𝕂 := ℝ)
        (((1 - 4 * p) * τ) • A) (((1 - 4 * p) * τ) • B)
    have hhom :=
      symmetric_bch_quintic_poly_smul (𝕂 := ℝ) A B ((1 - 4 * p) * τ)
    dsimp [δb5, E5]
    calc
      ‖((1 - 4 * p) * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B‖ =
          ‖symmetric_bch_quintic_poly ℝ
            (((1 - 4 * p) * τ) • A)
            (((1 - 4 * p) * τ) • B)‖ := congrArg norm hhom.symm
      _ ≤ sq ^ 5 := by simpa only [sq] using hpoly
      _ ≤ z ^ 5 :=
        pow_le_pow_left₀ hsq_nn (by dsimp [z]; linarith) 5

  have he5a : ‖e5a‖ ≤ E := by
    have heq :
        e5a = (4 : ℝ) •
          (strangBlock_log ℝ A B p τ -
            strangBlock_log_target ℝ A B p τ) := by
      dsimp [e5a, δa, δa3, X, α, V, E3]
      exact strangBlock_residue_eq_smul_X_sub_target
        (𝕂 := ℝ) A B (strangBlock_log ℝ A B p τ) p τ
    rw [heq]
    have hraw := norm_strangBlock_log_sub_target_le
      (𝕂 := ℝ) A B p τ hp
    calc
      _ ≤ 4 * ‖strangBlock_log ℝ A B p τ -
            strangBlock_log_target ℝ A B p τ‖ := by
          calc
            _ ≤ ‖(4 : ℝ)‖ * ‖strangBlock_log ℝ A B p τ -
                  strangBlock_log_target ℝ A B p τ‖ := norm_smul_le _ _
            _ = _ := by norm_num
      _ ≤ 40000000 * sp ^ 5 := by
          dsimp [sp]
          convert
            (mul_le_mul_of_nonneg_left hraw (by norm_num : (0 : ℝ) ≤ 4))
              using 1 <;> ring
      _ ≤ E := by
          dsimp [E]
          have hpow := pow_le_pow_left₀ hsp_nn
            (by dsimp [z]; linarith : sp ≤ z) 5
          nlinarith [pow_nonneg hz_nn 5]
  have he5b : ‖e5b‖ ≤ E := by
    have heq :
        e5b = strangBlock_log ℝ A B (1 - 4 * p) τ -
          strangBlock_log_target ℝ A B (1 - 4 * p) τ := by
      dsimp [e5b, δb, δb3, Y, β, V, E3]
      unfold strangBlock_log_target
      abel
    rw [heq]
    have hraw := norm_strangBlock_log_sub_target_le
      (𝕂 := ℝ) A B (1 - 4 * p) τ h1m4p
    calc
      _ ≤ 10000000 * sq ^ 5 := by simpa only [sq] using hraw
      _ ≤ E := by
          dsimp [E]
          have hpow := pow_le_pow_left₀ hsq_nn
            (by dsimp [z]; linarith : sq ≤ z) 5
          nlinarith [pow_nonneg hz_nn 5]
  have he7a : ‖e7a‖ ≤ F := by
    have heq :
        e7a = (4 : ℝ) •
          (strangBlock_log ℝ A B p τ - (p * τ) • (A + B) -
            (p * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B -
            (p * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B) := by
      dsimp [e7a, δa, δa3, δa5, X, α, V, E3, E5]
      simp only [smul_sub, smul_smul]
      match_scalars <;> ring
    rw [heq]
    have hraw := norm_strangBlock_log_sub_quintic_target_le
      (𝕂 := ℝ) A B p τ hp
    calc
      _ ≤ 4 * ‖strangBlock_log ℝ A B p τ - (p * τ) • (A + B) -
            (p * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B -
            (p * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B‖ := by
          calc
            _ ≤ ‖(4 : ℝ)‖ * ‖strangBlock_log ℝ A B p τ -
                  (p * τ) • (A + B) -
                  (p * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B -
                  (p * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B‖ :=
              norm_smul_le _ _
            _ = _ := by norm_num
      _ ≤ 80000000000 * sp ^ 7 := by
          dsimp [sp]
          convert
            (mul_le_mul_of_nonneg_left hraw (by norm_num : (0 : ℝ) ≤ 4))
              using 1 <;> ring
      _ ≤ F := by
          dsimp [F]
          have hpow := pow_le_pow_left₀ hsp_nn
            (by dsimp [z]; linarith : sp ≤ z) 7
          nlinarith [pow_nonneg hz_nn 7]
  have he7b : ‖e7b‖ ≤ F := by
    have heq :
        e7b = strangBlock_log ℝ A B (1 - 4 * p) τ -
            ((1 - 4 * p) * τ) • (A + B) -
            ((1 - 4 * p) * τ) ^ 3 • symmetric_bch_cubic_poly ℝ A B -
            ((1 - 4 * p) * τ) ^ 5 • symmetric_bch_quintic_poly ℝ A B := by
      dsimp [e7b, δb, δb3, δb5, Y, β, V, E3, E5]
    rw [heq]
    have hraw := norm_strangBlock_log_sub_quintic_target_le
      (𝕂 := ℝ) A B (1 - 4 * p) τ h1m4p
    calc
      _ ≤ 20000000000 * sq ^ 7 := by simpa only [sq] using hraw
      _ ≤ F := by
          dsimp [F]
          have hpow := pow_le_pow_left₀ hsq_nn
            (by dsimp [z]; linarith : sq ≤ z) 7
          nlinarith [pow_nonneg hz_nn 7]

  have hδa : ‖δa‖ ≤ D := by
    have heq : δa = δa3 + e5a := by dsimp [e5a]; abel
    rw [heq]
    calc
      _ ≤ ‖δa3‖ + ‖e5a‖ := norm_add_le _ _
      _ ≤ 4 * z ^ 3 + E := by gcongr
      _ ≤ D := by
          dsimp [D, E]
          nlinarith [hz5_le_z3, pow_nonneg hz_nn 3]
  have hδb : ‖δb‖ ≤ D := by
    have heq : δb = δb3 + e5b := by dsimp [e5b]; abel
    rw [heq]
    calc
      _ ≤ ‖δb3‖ + ‖e5b‖ := norm_add_le _ _
      _ ≤ z ^ 3 + E := by gcongr
      _ ≤ D := by
          dsimp [D, E]
          nlinarith [hz5_le_z3, pow_nonneg hz_nn 3]
  have hδa3D : ‖δa3‖ ≤ D := by
    exact hδa3.trans (by dsimp [D]; nlinarith [pow_nonneg hz_nn 3])
  have hδb3D : ‖δb3‖ ≤ D := by
    exact hδb3.trans (by dsimp [D]; nlinarith [pow_nonneg hz_nn 3])
  have hbaseMα : ‖α • V‖ ≤ M :=
    hαV.trans (by dsimp [N, M]; nlinarith)
  have hbaseMβ : ‖β • V‖ ≤ M :=
    hβV.trans (by dsimp [N, M]; nlinarith)
  have hfullMα : ‖α • V + δa‖ ≤ M := by
    calc
      _ ≤ ‖α • V‖ + ‖δa‖ := norm_add_le _ _
      _ ≤ N + D := by gcongr
      _ ≤ M := by
          dsimp [N, D, M]
          nlinarith [hz3_le_z]
  have hfullMβ : ‖β • V + δb‖ ≤ M := by
    calc
      _ ≤ ‖β • V‖ + ‖δb‖ := norm_add_le _ _
      _ ≤ N + D := by gcongr
      _ ≤ M := by
          dsimp [N, D, M]
          nlinarith [hz3_le_z]
  have he5fullMα : ‖α • V + e5a‖ ≤ M := by
    calc
      _ ≤ ‖α • V‖ + ‖e5a‖ := norm_add_le _ _
      _ ≤ N + E := by gcongr
      _ ≤ M := by
          dsimp [N, E, M]
          nlinarith [hz5_le_z3, hz3_le_z]
  have he5fullMβ : ‖β • V + e5b‖ ≤ M := by
    calc
      _ ≤ ‖β • V‖ + ‖e5b‖ := norm_add_le _ _
      _ ≤ N + E := by gcongr
      _ ≤ M := by
          dsimp [N, E, M]
          nlinarith [hz5_le_z3, hz3_le_z]

  let L := fun (da db : 𝔸) =>
    sym_cubic_poly_linear_part_smul_V V α β da db
  let Q := fun (da db : 𝔸) =>
    sym_cubic_poly_quadratic_part_smul_V V α β da db
  let C := fun (da db : 𝔸) =>
    sym_cubic_poly_cubic_part_smul_V (𝕂 := ℝ) da db
  let L5 := fun (da db : 𝔸) =>
    sym_quintic_poly_linear_part_smul_V V α β da db

  have hLsplit : L δa δb = L δa3 δb3 + L δa5 δb5 + L e7a e7b := by
    have h1 := sym_cubic_poly_linear_part_smul_V_sub_eq
      (𝕂 := ℝ) V α β δa δb (δa3 + δa5) (δb3 + δb5)
    have h1' :
        L δa δb - L (δa3 + δa5) (δb3 + δb5) = L e7a e7b := by
      dsimp [L]
      convert h1 using 1 <;> dsimp [e7a, e7b] <;> abel
    have h2 := sym_cubic_poly_linear_part_smul_V_sub_eq
      (𝕂 := ℝ) V α β (δa3 + δa5) (δb3 + δb5) δa3 δb3
    have h2' :
        L (δa3 + δa5) (δb3 + δb5) - L δa3 δb3 =
          L δa5 δb5 := by
      dsimp [L]
      convert h2 using 1 <;> abel
    linear_combination (norm := abel) h1' + h2'
  have hCdecomp :
      symmetric_bch_cubic_poly ℝ X Y =
        L δa δb + Q δa δb + C δa δb := by
    have hX : X = α • V + δa := by dsimp [δa]; abel
    have hY : Y = β • V + δb := by dsimp [δb]; abel
    rw [hX, hY]
    exact symmetric_bch_cubic_poly_smul_V_decomp
      (𝕂 := ℝ) V α β δa δb
  have hmatch5 :
      L δa3 δb3 +
          (τ ^ 5 * suzuki5_bch_quintic_coeff ℝ p) •
            symmetric_bch_quintic_poly ℝ A B =
        τ ^ 5 • suzuki5_R5 A B p := by
    dsimp [L, V, α, β, δa3, δb3, E3]
    simpa only [suzuki5_bch_quintic_coeff] using
      sym_cubic_linear_part_τ5_plus_E5_τ5_eq_R5_τ5
        A B p τ hcubic
  have hmatch7 :
      (τ ^ 7 * suzuki5_bch_septic_coeff ℝ p) •
          symmetric_bch_septic_poly ℝ A B +
        L δa5 δb5 + Q δa3 δb3 + L5 δa3 δb3 =
      τ ^ 7 • suzuki5_R7 A B p := by
    rw [show L δa5 δb5 =
        ((1 / 3 : ℝ) * p * (1 - 4 * p) * (1 - 2 * p) *
          (p ^ 2 - (1 - 4 * p) ^ 2) * (p ^ 2 + (1 - 4 * p) ^ 2) *
          τ ^ 7) •
          commBr (A + B)
            (commBr (A + B) (symmetric_bch_quintic_poly ℝ A B)) from by
      dsimp [L, V, α, β, δa5, δb5, E5]
      exact sym_cubic_poly_linear_part_at_strangBlock_E5
        (𝕂 := ℝ) A B p τ]
    rw [show Q δa3 δb3 =
        ((1 / 3 : ℝ) * p * (1 - 4 * p) *
          (2 * p ^ 3 + (1 - 4 * p) ^ 3) *
          (p ^ 2 - (1 - 4 * p) ^ 2) * τ ^ 7) •
          commBr (symmetric_bch_cubic_poly ℝ A B)
            (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B)) from by
      dsimp [Q, V, α, β, δa3, δb3, E3]
      exact sym_cubic_poly_quadratic_part_at_strangBlock_E3
        (𝕂 := ℝ) A B p τ]
    rw [show L5 δa3 δb3 =
        (-(1 / 180 : ℝ) * p * (1 - 4 * p) * (1 - 2 * p) *
          (1 - 5 * p) * (1 - 3 * p) * (12 * p ^ 2 - 6 * p - 1) *
          τ ^ 7) •
          commBr (A + B) (commBr (A + B) (commBr (A + B)
            (commBr (A + B) (symmetric_bch_cubic_poly ℝ A B)))) from by
      dsimp [L5, V, α, β, δa3, δb3, E3]
      exact sym_quintic_poly_linear_part_at_strangBlock_E3
        (𝕂 := ℝ) A B p τ]
    have h := congrArg (fun x : 𝔸 => (τ ^ 7 : ℝ) • x)
      (suzuki5_R7_matching A B p hcubic)
    simp only [smul_add, smul_smul] at h
    convert h using 1 <;> ring
  have hres :
      septic_match_residual A B p τ =
        L e7a e7b + (Q δa δb - Q δa3 δb3) + C δa δb +
          (symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3) +
          symmetric_bch_septic_poly ℝ X Y := by
    unfold septic_match_residual
    change
      (τ ^ 5 * suzuki5_bch_quintic_coeff ℝ p) •
          symmetric_bch_quintic_poly ℝ A B +
        (τ ^ 7 * suzuki5_bch_septic_coeff ℝ p) •
          symmetric_bch_septic_poly ℝ A B +
        symmetric_bch_cubic_poly ℝ X Y +
        symmetric_bch_quintic_poly ℝ X Y +
        symmetric_bch_septic_poly ℝ X Y -
        τ ^ 5 • suzuki5_R5 A B p -
        τ ^ 7 • suzuki5_R7 A B p =
      L e7a e7b + (Q δa δb - Q δa3 δb3) + C δa δb +
        (symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3) +
        symmetric_bch_septic_poly ℝ X Y
    rw [hCdecomp, hLsplit]
    linear_combination (norm := abel) hmatch5 + hmatch7

  have hLe7 :
      ‖L e7a e7b‖ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
    have hαprod : ‖α‖ * ‖V‖ ≤ N := by
      rw [← norm_smul]
      exact hαV
    have hβprod : ‖β‖ * ‖V‖ ≤ N := by
      rw [← norm_smul]
      exact hβV
    have h := norm_sym_cubic_poly_linear_part_match_le
      (𝕂 := ℝ) V α β e7a e7b N N hαprod hβprod hN_nn hN_nn
    calc
      ‖L e7a e7b‖
          ≤ (1 / 6 : ℝ) * (N + 2 * N) *
              (N * ‖e7a‖ + N * ‖e7b‖) := by simpa only [L] using h
      _ ≤ (1 / 6 : ℝ) * (N + 2 * N) * (N * F + N * F) := by
            gcongr
      _ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
            dsimp [N, F]
            nlinarith [pow_nonneg hz_nn 9]
  have hQdiff :
      ‖Q δa δb - Q δa3 δb3‖ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
    have h := norm_sym_cubic_poly_quadratic_part_sub_match_le
      (𝕂 := ℝ) V α β δa δb δa3 δb3 N D E
      hαV hβV hδa hδb hδa3D hδb3D he5a he5b
      hN_nn hD_nn hE_nn
    calc
      _ ≤ 3 * (N * D * E) := by simpa only [Q] using h
      _ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
            dsimp [N, D, E]
            nlinarith [pow_nonneg hz_nn 9]
  have hCzero : C δa3 δb3 = 0 := by
    have hab : commBr δa3 δb3 = 0 := by
      dsimp only [δa3, δb3]
      unfold commBr
      simp only [smul_smul, smul_mul_assoc, mul_smul_comm]
      match_scalars <;> ring
    have hba : commBr δb3 δa3 = 0 := by
      unfold commBr at hab ⊢
      linear_combination (norm := abel) -hab
    dsimp only [C]
    unfold sym_cubic_poly_cubic_part_smul_V
    rw [hab, hba]
    simp [commBr]
  have hCtail :
      ‖C δa δb‖ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
    have h := norm_sym_cubic_poly_cubic_part_sub_match_le
      (𝕂 := ℝ) δa δb δa3 δb3 D E
      hδa hδb hδa3D hδb3D he5a he5b hD_nn hE_nn
    change ‖C δa δb - C δa3 δb3‖ ≤ 3 * (D ^ 2 * E) at h
    rw [hCzero, sub_zero] at h
    calc
      ‖C δa δb‖ ≤ 3 * (D ^ 2 * E) := h
      _ ≤ 3 * (100000004 ^ 2 * 100000000 : ℝ) * z ^ 11 := by
            dsimp [D, E]
            ring_nf
            exact le_rfl
      _ ≤ 3 * (100000004 ^ 2 * 100000000 : ℝ) * z ^ 9 := by
            gcongr
      _ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
            gcongr
            norm_num
  have hL5sub :
      L5 δa δb - L5 δa3 δb3 = L5 e5a e5b := by
    have h := sym_quintic_poly_linear_part_smul_V_sub_eq_match
      (𝕂 := ℝ) V α β δa δb δa3 δb3
    dsimp [L5]
    convert h using 1 <;> dsimp [e5a, e5b] <;> abel
  have hquinticRem :
      ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa δb‖ ≤
        300 * (M ^ 3 * D ^ 2) := by
    have hX : X = α • V + δa := by dsimp [δa]; abel
    have hY : Y = β • V + δb := by dsimp [δb]; abel
    rw [hX, hY]
    simpa only [L5] using
      norm_symmetric_bch_quintic_poly_sub_linear_part_match_le
        (𝕂 := ℝ) V α β δa δb M D hbaseMα hbaseMβ
          hfullMα hfullMβ hδa hδb hM_nn hD_nn
  have hL5e :
      ‖L5 e5a e5b‖ ≤
        4 * (M ^ 4 * E) + 300 * (M ^ 3 * E ^ 2) := by
    simpa only [L5] using
      norm_sym_quintic_poly_linear_part_match_le
        (𝕂 := ℝ) V α β e5a e5b M E hbaseMα hbaseMβ
          he5fullMα he5fullMβ he5a he5b hM_nn hE_nn
  have hquintic :
      ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3‖ ≤
        2 * ((10 : ℝ) ^ 70 * z ^ 9) := by
    have heq :
        symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3 =
          (symmetric_bch_quintic_poly ℝ X Y - L5 δa δb) +
            L5 e5a e5b := by
      rw [← hL5sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa δb‖ +
          ‖L5 e5a e5b‖ := norm_add_le _ _
      _ ≤ 300 * (M ^ 3 * D ^ 2) +
          (4 * (M ^ 4 * E) + 300 * (M ^ 3 * E ^ 2)) := by gcongr
      _ ≤ (10 : ℝ) ^ 70 * z ^ 9 +
          ((10 : ℝ) ^ 70 * z ^ 9) := by
        have h1 :
            300 * (M ^ 3 * D ^ 2) ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
          dsimp [M, D]
          nlinarith [pow_nonneg hz_nn 9]
        have h2 :
            4 * (M ^ 4 * E) + 300 * (M ^ 3 * E ^ 2) ≤
              (10 : ℝ) ^ 70 * z ^ 9 := by
          dsimp [M, E]
          have hz13_nn : 0 ≤ z ^ 13 := pow_nonneg hz_nn 13
          calc
            _ = 4 * (100000008 ^ 4 * 100000000 : ℝ) * z ^ 9 +
                300 * (100000008 ^ 3 * 100000000 ^ 2 : ℝ) *
                  z ^ 13 := by ring
            _ ≤ 4 * (100000008 ^ 4 * 100000000 : ℝ) * z ^ 9 +
                300 * (100000008 ^ 3 * 100000000 ^ 2 : ℝ) *
                  z ^ 9 := by gcongr
            _ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
              nlinarith [pow_nonneg hz_nn 9]
        linarith
      _ = 2 * ((10 : ℝ) ^ 70 * z ^ 9) := by ring
  have hseptic :
      ‖symmetric_bch_septic_poly ℝ X Y‖ ≤
        (10 : ℝ) ^ 70 * z ^ 9 := by
    have hX : X = α • V + δa := by dsimp [δa]; abel
    have hY : Y = β • V + δb := by dsimp [δb]; abel
    rw [hX, hY]
    have h := norm_symmetric_bch_septic_poly_apply_smul_add_smul_add_le
      (𝕂 := ℝ) V α β δa δb M hbaseMα hbaseMβ
        hfullMα hfullMβ hM_nn
    calc
      _ ≤ 7 * M ^ 6 * (‖δa‖ + ‖δb‖) := h
      _ ≤ 7 * M ^ 6 * (D + D) := by gcongr
      _ ≤ (10 : ℝ) ^ 70 * z ^ 9 := by
            dsimp [M, D]
            nlinarith [pow_nonneg hz_nn 9]

  rw [hres]
  have htri :
      ‖L e7a e7b + (Q δa δb - Q δa3 δb3) + C δa δb +
          (symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3) +
          symmetric_bch_septic_poly ℝ X Y‖ ≤
        ‖L e7a e7b‖ + ‖Q δa δb - Q δa3 δb3‖ + ‖C δa δb‖ +
          ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3‖ +
          ‖symmetric_bch_septic_poly ℝ X Y‖ := by
    calc
      _ ≤ ‖L e7a e7b + (Q δa δb - Q δa3 δb3) + C δa δb +
              (symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3)‖ +
            ‖symmetric_bch_septic_poly ℝ X Y‖ := norm_add_le _ _
      _ ≤ (‖L e7a e7b + (Q δa δb - Q δa3 δb3) + C δa δb‖ +
              ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3‖) +
            ‖symmetric_bch_septic_poly ℝ X Y‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ((‖L e7a e7b + (Q δa δb - Q δa3 δb3)‖ +
              ‖C δa δb‖) +
              ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3‖) +
            ‖symmetric_bch_septic_poly ℝ X Y‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ (((‖L e7a e7b‖ + ‖Q δa δb - Q δa3 δb3‖) +
              ‖C δa δb‖) +
              ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3‖) +
            ‖symmetric_bch_septic_poly ℝ X Y‖ := by
          gcongr
          exact norm_add_le _ _
  have hsum :
      ‖L e7a e7b + (Q δa δb - Q δa3 δb3) + C δa δb +
          (symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3) +
          symmetric_bch_septic_poly ℝ X Y‖ ≤
        6 * ((10 : ℝ) ^ 70 * z ^ 9) := by
    calc
      _ ≤ ‖L e7a e7b‖ + ‖Q δa δb - Q δa3 δb3‖ + ‖C δa δb‖ +
          ‖symmetric_bch_quintic_poly ℝ X Y - L5 δa3 δb3‖ +
          ‖symmetric_bch_septic_poly ℝ X Y‖ := htri
      _ ≤ (10 : ℝ) ^ 70 * z ^ 9 + (10 : ℝ) ^ 70 * z ^ 9 +
          (10 : ℝ) ^ 70 * z ^ 9 +
          2 * ((10 : ℝ) ^ 70 * z ^ 9) +
          (10 : ℝ) ^ 70 * z ^ 9 := by gcongr
      _ = 6 * ((10 : ℝ) ^ 70 * z ^ 9) := by ring
  refine hsum.trans ?_
  have hz9 :
      z ^ 9 ≤ 256 * (sp ^ 9 + sq ^ 9) := by
    dsimp [z]
    convert add_pow_le hsp_nn hsq_nn 9 using 1 <;> norm_num
  have hmain :
      6 * ((10 : ℝ) ^ 70 * z ^ 9) ≤
        (10 : ℝ) ^ 80 * (4 * sp ^ 9 + sq ^ 9) := by
    have hpow_nn : 0 ≤ sp ^ 9 + sq ^ 9 := by positivity
    calc
      _ ≤ 6 * ((10 : ℝ) ^ 70 *
          (256 * (sp ^ 9 + sq ^ 9))) := by gcongr
      _ ≤ (10 : ℝ) ^ 80 * (sp ^ 9 + sq ^ 9) := by
          nlinarith
      _ ≤ (10 : ℝ) ^ 80 * (4 * sp ^ 9 + sq ^ 9) := by
          gcongr
          nlinarith [pow_nonneg hsp_nn 9]
  calc
    6 * ((10 : ℝ) ^ 70 * z ^ 9)
        ≤ (10 : ℝ) ^ 80 * (4 * sp ^ 9 + sq ^ 9) := hmain
    _ ≤ 4 * ((10 : ℝ) ^ 80 *
          (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
        (10 : ℝ) ^ 80 *
          (‖((1 - 4 * p) * τ) • A‖ +
            ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
        (10 : ℝ) ^ 80 *
          (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 := by
      dsimp [sp, sq]
      have htail :
          0 ≤ (10 : ℝ) ^ 80 *
            (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
              ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 := by
        exact mul_nonneg
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) 80)
          (pow_nonneg
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) 9)
      calc
        _ = 4 * ((10 : ℝ) ^ 80 *
              (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
            (10 : ℝ) ^ 80 *
              (‖((1 - 4 * p) * τ) • A‖ +
                ‖((1 - 4 * p) * τ) • B‖) ^ 9 := by ring
        _ ≤ _ := le_add_of_nonneg_right htail

/-- **Stage 3 main: combined bound on `‖suzuki5_bch − τ•V − τ⁵•R₅ − τ⁷•R₇‖`**.

Combines the Stage 2 main combined bound
(`norm_suzuki5_bch_sub_smul_sub_septic_of_IsSuzukiCubic_le`) with the Stage 3
septic matching theorem (`norm_septic_match_residual_le`) via
triangle inequality and the algebraic identity

```
suzuki5_bch − τ•V − τ⁵•R₅ − τ⁷•R₇ = (Stage-2-LHS-under-IsSuzukiCubic)
                                  + septic_match_residual
```

Bound: twice the widened Stage-3 σ⁹ constant.

The deg-7 analog of `norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime`.
Foundation for Stage 4 (small-τ regime derivation) and Stages 5-6 (polynomial
RHS bound + final assembly + bridge at Suzuki p). -/
theorem norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le_of_IsSuzukiCubic
    (A B : 𝔸) (p τ : ℝ) (hcubic : IsSuzukiCubic p)
    (hR : suzuki5ArgNormBound A B p τ < Real.log 2)
    (hp : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ < 1 / 4)
    (h1m4p : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ < 1 / 4)
    (hreg : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ < 1 / 4)
    (hZ1 : ‖suzuki5_bch ℝ A B p τ‖ < Real.log 2)
    (hZ2 : ‖bch (𝕂 := ℝ)
      (bch (𝕂 := ℝ)
        ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))
        (strangBlock_log ℝ A B (1 - 4 * p) τ))
      ((2 : ℝ)⁻¹ • ((4 : ℝ) • strangBlock_log ℝ A B p τ))‖ < Real.log 2) :
    ‖suzuki5_bch ℝ A B p τ - τ • (A + B) -
        τ ^ 5 • suzuki5_R5 A B p - τ ^ 7 • suzuki5_R7 A B p‖ ≤
      2 * (4 * ((10 : ℝ) ^ 80 *
              (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
           (10 : ℝ) ^ 80 *
             (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
           (10 : ℝ) ^ 80 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                          ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9) := by
  -- Stage 2 main combined bound (under IsSuzukiCubic).
  have h_stage2 := norm_suzuki5_bch_sub_smul_sub_septic_of_IsSuzukiCubic_le
    (𝕂 := ℝ) A B p τ hcubic hR hp h1m4p hreg hZ1 hZ2
  have h_stage2' :
      ‖suzuki5_bch ℝ A B p τ - τ • (A + B) -
          (τ ^ 5 * suzuki5_bch_quintic_coeff ℝ p) •
            symmetric_bch_quintic_poly ℝ A B -
          (τ ^ 7 * suzuki5_bch_septic_coeff ℝ p) •
            symmetric_bch_septic_poly ℝ A B -
          symmetric_bch_cubic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ) -
          symmetric_bch_quintic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ) -
          symmetric_bch_septic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ)‖ ≤
        4 * ((10 : ℝ) ^ 80 *
          (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
        (10 : ℝ) ^ 80 *
          (‖((1 - 4 * p) * τ) • A‖ +
            ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
        (10 : ℝ) ^ 80 *
          (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 := by
    refine h_stage2.trans ?_
    gcongr <;> norm_num
  -- Stage 3 matching residual bound (now a theorem).
  have h_match := norm_septic_match_residual_le A B p τ hcubic hp h1m4p hreg
  -- Algebraic identity: Stage 3 LHS = Stage 2 LHS + septic_match_residual.
  have h_eq :
      suzuki5_bch ℝ A B p τ - τ • (A + B) -
          τ ^ 5 • suzuki5_R5 A B p - τ ^ 7 • suzuki5_R7 A B p =
      (suzuki5_bch ℝ A B p τ - τ • (A + B) -
          (τ ^ 5 * suzuki5_bch_quintic_coeff ℝ p) •
            symmetric_bch_quintic_poly ℝ A B -
          (τ ^ 7 * suzuki5_bch_septic_coeff ℝ p) •
            symmetric_bch_septic_poly ℝ A B -
          symmetric_bch_cubic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ) -
          symmetric_bch_quintic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ) -
          symmetric_bch_septic_poly ℝ
            ((4 : ℝ) • strangBlock_log ℝ A B p τ)
            (strangBlock_log ℝ A B (1 - 4 * p) τ)) +
      septic_match_residual A B p τ := by
    unfold septic_match_residual
    abel
  rw [h_eq]
  -- Triangle inequality on the two-summand sum.
  refine le_trans (norm_add_le _ _) ?_
  linarith

/-! ### Stage 5: σ⁹ → |τ|⁹·polynomial bound

Converts the Stage 3 σ⁹ form bound to a polynomial-in-|τ| bound, paving the
way for Stage 6 (final |τ|⁸ assembly). Mirrors the quintic
`suzuki5_bch_sub_R5_RHS_le_aux` (which converts the σ⁷ form to |τ|⁶·polynomial)
at one degree higher.

Three per-piece bounds:
* σ_p ≤ pn·s·|τ| (direct from `|p|·|τ|·(‖A‖+‖B‖)`).
* σ_q ≤ qn·s·|τ| (similar).
* σ_reg ≤ 200010·pn·qn·s·|τ| (via `norm_strangBlock_log_linear` under regime).

Raised to 9th power and combined gives `K_total·pn⁹·qn⁹·s⁹·|τ|⁹` for explicit
`K_total ≤ 10⁶²` (dominated by `2·10¹²·200010⁹` from the σ_reg piece). -/

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- **σ_p⁹ polynomial bound**: under `‖p‖ ≤ pn` and `‖A‖+‖B‖ ≤ s`,
`(‖(p*τ)•A‖+‖(p*τ)•B‖)⁹ ≤ pn⁹·s⁹·‖τ‖⁹`. -/
private lemma sigma_p_pow_nine_le (A B : 𝔸) (p τ : ℝ) (pn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hAB_le : ‖A‖ + ‖B‖ ≤ s) :
    (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9 ≤ pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  -- σ_p = ‖p·τ‖·(‖A‖+‖B‖)
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hσp_eq : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ =
                 ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [norm_smul, norm_smul, hpτ_norm]; ring
  rw [hσp_eq]
  -- σ_p ≤ pn·‖τ‖·s
  have hσp_le : ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ pn * ‖τ‖ * s := by
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_pn_τ_nn : 0 ≤ pn * ‖τ‖ := by positivity
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hp_le h_τAB_nn
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_pn_τ_nn
  have hσp_nn : 0 ≤ ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
  calc (‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)) ^ 9
      ≤ (pn * ‖τ‖ * s) ^ 9 := pow_le_pow_left₀ hσp_nn hσp_le 9
    _ = pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by ring

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- **σ_q⁹ polynomial bound**: under `‖1-4p‖ ≤ qn` and `‖A‖+‖B‖ ≤ s`,
`(‖((1-4p)*τ)•A‖+‖((1-4p)*τ)•B‖)⁹ ≤ qn⁹·s⁹·‖τ‖⁹`. -/
private lemma sigma_q_pow_nine_le (A B : 𝔸) (p τ : ℝ) (qn s : ℝ)
    (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn) (hAB_le : ‖A‖ + ‖B‖ ≤ s) :
    (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 ≤
      qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have hσq_eq : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ =
                 ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by
    rw [norm_smul, norm_smul, hqτ_norm]; ring
  rw [hσq_eq]
  have hσq_le : ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) ≤ qn * ‖τ‖ * s := by
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_qn_τ_nn : 0 ≤ qn * ‖τ‖ := by positivity
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hq_le h_τAB_nn
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_qn_τ_nn
  have hσq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
  calc (‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)) ^ 9
      ≤ (qn * ‖τ‖ * s) ^ 9 := pow_le_pow_left₀ hσq_nn hσq_le 9
    _ = qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by ring

/-- **σ_reg⁹ polynomial bound**: under regime hypotheses `σ_p < 1/4` and
`σ_q < 1/4`, `(‖4·strangBlock_log p τ‖ + ‖strangBlock_log (1-4p) τ‖)⁹ ≤
200010⁹ · pn⁹·qn⁹·s⁹ · ‖τ‖⁹`. Uses `norm_strangBlock_log_linear` per block. -/
private lemma sigma_reg_pow_nine_le (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hp_reg : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ < 1 / 4)
    (hq_reg : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ < 1 / 4) :
    (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 ≤
      200010 ^ 9 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hAB_nn : 0 ≤ ‖A‖ + ‖B‖ := by positivity
  -- Per-block linear bounds.
  have hX_bound := norm_strangBlock_log_linear (𝕂 := ℝ) A B p τ hp_reg
  have hY_bound := norm_strangBlock_log_linear (𝕂 := ℝ) A B (1 - 4 * p) τ hq_reg
  have h4_norm : ‖(4 : ℝ)‖ = 4 := by simp
  have h4X_eq : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ =
                4 * ‖strangBlock_log ℝ A B p τ‖ := by
    rw [norm_smul, h4_norm]
  -- η_p, η_q bounds
  have hpτ_norm : ‖(p * τ : ℝ)‖ = ‖p‖ * ‖τ‖ := norm_mul _ _
  have hqτ_norm : ‖((1 - 4 * p) * τ : ℝ)‖ = ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ := norm_mul _ _
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖((1 : ℝ) - 4 * p)‖ := norm_nonneg _
  have hηp_le : ‖(p * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ pn * s * ‖τ‖ := by
    rw [hpτ_norm]
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_pn_τ_nn : 0 ≤ pn * ‖τ‖ := by positivity
    calc ‖p‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖p‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ pn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hp_le h_τAB_nn
      _ = pn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ pn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_pn_τ_nn
      _ = pn * s * ‖τ‖ := by ring
  have hηq_le : ‖((1 - 4 * p) * τ : ℝ)‖ * (‖A‖ + ‖B‖) ≤ qn * s * ‖τ‖ := by
    rw [hqτ_norm]
    have h_τAB_nn : 0 ≤ ‖τ‖ * (‖A‖ + ‖B‖) := by positivity
    have h_qn_τ_nn : 0 ≤ qn * ‖τ‖ := by positivity
    calc ‖((1 : ℝ) - 4 * p)‖ * ‖τ‖ * (‖A‖ + ‖B‖)
        = ‖((1 : ℝ) - 4 * p)‖ * (‖τ‖ * (‖A‖ + ‖B‖)) := by ring
      _ ≤ qn * (‖τ‖ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_right hq_le h_τAB_nn
      _ = qn * ‖τ‖ * (‖A‖ + ‖B‖) := by ring
      _ ≤ qn * ‖τ‖ * s := mul_le_mul_of_nonneg_left hAB_le h_qn_τ_nn
      _ = qn * s * ‖τ‖ := by ring
  -- Combine into σ_reg ≤ 200010·pn·qn·s·|τ|.
  have h4X_le : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ ≤
                4 * (40002 * (pn * s * ‖τ‖)) := by
    rw [h4X_eq]
    nlinarith [hX_bound, hηp_le, norm_nonneg (strangBlock_log ℝ A B p τ)]
  have hY_le : ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤
               40002 * (qn * s * ‖τ‖) := by
    nlinarith [hY_bound, hηq_le]
  have hsum_le : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                 ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤
                 40002 * (4 * pn + qn) * s * ‖τ‖ := by
    have : 4 * (40002 * (pn * s * ‖τ‖)) + 40002 * (qn * s * ‖τ‖) =
           40002 * (4 * pn + qn) * s * ‖τ‖ := by ring
    linarith
  -- 40002·(4·pn+qn) ≤ 200010·pn·qn (since pn, qn ≥ 1).
  have h_4pq_le : 40002 * (4 * pn + qn) ≤ 200010 * pn * qn := by
    have h1 : 4 * pn ≤ 4 * pn * qn := by nlinarith [hqn_ge, hpn_pos]
    have h2 : qn ≤ pn * qn := by nlinarith [hpn_ge, hqn_pos]
    nlinarith
  have h_sumle2 : ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                 ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ ≤
                 200010 * pn * qn * s * ‖τ‖ := by
    have hs_τ_nn : 0 ≤ s * ‖τ‖ := by positivity
    have h_lin : 40002 * (4 * pn + qn) * (s * ‖τ‖) ≤
                 200010 * pn * qn * (s * ‖τ‖) :=
      mul_le_mul_of_nonneg_right h_4pq_le hs_τ_nn
    have h_eq1 : 40002 * (4 * pn + qn) * s * ‖τ‖ = 40002 * (4 * pn + qn) * (s * ‖τ‖) := by ring
    have h_eq2 : 200010 * pn * qn * s * ‖τ‖ = 200010 * pn * qn * (s * ‖τ‖) := by ring
    linarith
  -- Raise to 9th power.
  have h_sum_nn : 0 ≤ ‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                       ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖ := by positivity
  have h_target_nn : 0 ≤ 200010 * pn * qn * s * ‖τ‖ := by positivity
  calc (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9
      ≤ (200010 * pn * qn * s * ‖τ‖) ^ 9 :=
        pow_le_pow_left₀ h_sum_nn h_sumle2 9
    _ = 200010 ^ 9 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by ring

/-- **Stage 5 combined polynomial bound**: the Stage 3 σ⁹-form RHS is bounded
by `K_total·pn⁹·qn⁹·s⁹·‖τ‖⁹` where `K_total ≤ 10⁶⁷` (loose constant covering
`2·10¹²·200010⁹ + small`).

Combines `sigma_p_pow_nine_le`, `sigma_q_pow_nine_le`, and `sigma_reg_pow_nine_le`
via per-piece bound + final `linarith`. -/
private lemma suzuki5_bch_sub_R5_sub_R7_septic_RHS_le_aux_stage2_constant
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hp_reg : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ < 1 / 4)
    (hq_reg : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ < 1 / 4) :
    2 * (4 * (1000000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
         1000000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
         1000000000000 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                          ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9) ≤
      (10 : ℝ) ^ 67 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
  have hp9 := sigma_p_pow_nine_le A B p τ pn s hpn_ge hs_ge hp_le hAB_le
  have hq9 := sigma_q_pow_nine_le A B p τ qn s hqn_ge hs_ge hq_le hAB_le
  have hreg9 := sigma_reg_pow_nine_le A B p τ pn qn s
                  hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hp_reg hq_reg
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hqn9_ge_one : (1 : ℝ) ≤ qn ^ 9 := one_le_pow₀ hqn_ge
  have hpn9_ge_one : (1 : ℝ) ≤ pn ^ 9 := one_le_pow₀ hpn_ge
  have hpn9_nn : 0 ≤ pn ^ 9 := by positivity
  have hqn9_nn : 0 ≤ qn ^ 9 := by positivity
  have hs9_nn : 0 ≤ s ^ 9 := by positivity
  have hτ9_nn : 0 ≤ ‖τ‖ ^ 9 := by positivity
  have hpoly_nn : 0 ≤ pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by positivity
  -- Bound 200010⁹ ≤ 10⁵⁴ (since 200010 < 10⁶).
  have h_200010_pow_le_54 : (200010 : ℝ) ^ 9 ≤ (10 : ℝ) ^ 54 := by
    have h_bound : (200010 : ℝ) ≤ 10 ^ 6 := by norm_num
    have h200010_nn : (0 : ℝ) ≤ 200010 := by norm_num
    calc (200010 : ℝ) ^ 9 ≤ ((10 : ℝ) ^ 6) ^ 9 :=
          pow_le_pow_left₀ h200010_nn h_bound 9
      _ = (10 : ℝ) ^ 54 := by norm_num
  -- σ_p⁹ piece: 8·10¹² · σ_p⁹ ≤ 8·10¹² · pn⁹·s⁹·‖τ‖⁹ ≤ 8·10¹² · pn⁹·qn⁹·s⁹·‖τ‖⁹.
  have hp9_bound : 8 * 1000000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9 ≤
                   8 * 1000000000000 * (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by
    have h_step1 : 8 * 1000000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9 ≤
                   8 * 1000000000000 * (pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by
      have h_8e12_nn : (0 : ℝ) ≤ 8 * 1000000000000 := by norm_num
      exact mul_le_mul_of_nonneg_left hp9 h_8e12_nn
    have h_step2 : pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 ≤ pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
      have hpn9_s9_τ9_nn : 0 ≤ pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by positivity
      have : pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 * 1 ≤ pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 * qn ^ 9 := by
        exact mul_le_mul_of_nonneg_left hqn9_ge_one hpn9_s9_τ9_nn
      nlinarith [this]
    linarith [h_step1, h_step2,
              mul_le_mul_of_nonneg_left h_step2 (by norm_num : (0:ℝ) ≤ 8 * 1000000000000)]
  -- σ_q⁹ piece: 2·10¹² · σ_q⁹ ≤ 2·10¹² · qn⁹·s⁹·‖τ‖⁹ ≤ 2·10¹² · pn⁹·qn⁹·s⁹·‖τ‖⁹.
  have hq9_bound : 2 * 1000000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 ≤
                   2 * 1000000000000 * (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by
    have h_step1 : 2 * 1000000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 ≤
                   2 * 1000000000000 * (qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by
      have h_2e12_nn : (0 : ℝ) ≤ 2 * 1000000000000 := by norm_num
      exact mul_le_mul_of_nonneg_left hq9 h_2e12_nn
    have h_step2 : qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 ≤ pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
      have hqn9_s9_τ9_nn : 0 ≤ qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpn9_ge_one hqn9_s9_τ9_nn]
    linarith [h_step1, h_step2,
              mul_le_mul_of_nonneg_left h_step2 (by norm_num : (0:ℝ) ≤ 2 * 1000000000000)]
  -- σ_reg⁹ piece: 2·10¹² · σ_reg⁹ ≤ 2·10¹²·200010⁹ · pn⁹·qn⁹·s⁹·‖τ‖⁹.
  have hreg9_bound : 2 * 1000000000000 *
                     (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                      ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 ≤
                     2 * 1000000000000 *
                     (200010 ^ 9 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by
    have h_2e12_nn : (0 : ℝ) ≤ 2 * 1000000000000 := by norm_num
    exact mul_le_mul_of_nonneg_left hreg9 h_2e12_nn
  -- Combine: total ≤ (8·10¹² + 2·10¹² + 2·10¹²·200010⁹) · pn⁹·qn⁹·s⁹·‖τ‖⁹.
  -- Then bound the constant by 10⁶⁷:
  -- 2·10¹²·200010⁹ ≤ 2·10¹²·10⁵⁴ = 2·10⁶⁶ ≤ 10⁶⁷.
  -- Plus 8·10¹² + 2·10¹² = 10¹³ << 10⁶⁷.
  have h_const_bound : 2 * 1000000000000 * (200010 : ℝ) ^ 9 + 10 * 1000000000000 ≤
                       (10 : ℝ) ^ 67 := by
    have h_step : 2 * 1000000000000 * (200010 : ℝ) ^ 9 ≤
                  2 * 1000000000000 * (10 : ℝ) ^ 54 := by
      have : (0 : ℝ) ≤ 2 * 1000000000000 := by norm_num
      exact mul_le_mul_of_nonneg_left h_200010_pow_le_54 this
    have h_2e12_54 : 2 * 1000000000000 * (10 : ℝ) ^ 54 + 10 * 1000000000000 ≤
                     (10 : ℝ) ^ 67 := by norm_num
    linarith
  -- Now combine all three pieces.
  have h_sum_le :
      8 * 1000000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9 +
        2 * 1000000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
        2 * 1000000000000 *
          (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
           ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 ≤
      (8 * 1000000000000 + 2 * 1000000000000 +
        2 * 1000000000000 * (200010 : ℝ) ^ 9) *
        (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by
    have h_combine_rw :
        (8 * 1000000000000 + 2 * 1000000000000 +
            2 * 1000000000000 * (200010 : ℝ) ^ 9) *
          (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) =
        8 * 1000000000000 * (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) +
        2 * 1000000000000 * (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) +
        2 * 1000000000000 *
          (200010 ^ 9 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by ring
    rw [h_combine_rw]
    linarith [hp9_bound, hq9_bound, hreg9_bound]
  -- Bound the constant.
  have h_const_le_67 :
      (8 * 1000000000000 + 2 * 1000000000000 +
       2 * 1000000000000 * (200010 : ℝ) ^ 9) ≤ (10 : ℝ) ^ 67 := by
    have : 8 * 1000000000000 + 2 * 1000000000000 = 10 * 1000000000000 := by norm_num
    linarith [h_const_bound]
  have h_final :
      (8 * 1000000000000 + 2 * 1000000000000 +
       2 * 1000000000000 * (200010 : ℝ) ^ 9) *
        (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) ≤
      (10 : ℝ) ^ 67 * (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) :=
    mul_le_mul_of_nonneg_right h_const_le_67 hpoly_nn
  -- Rewrite LHS to match the goal form.
  have h_lhs_rw :
      2 * (4 * (1000000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
           1000000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
           1000000000000 * (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                            ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9) =
      8 * 1000000000000 * (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9 +
        2 * 1000000000000 * (‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
        2 * 1000000000000 *
          (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
           ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 := by ring
  rw [h_lhs_rw]
  have h_rhs_rw : (10 : ℝ) ^ 67 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 =
                  (10 : ℝ) ^ 67 * (pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) := by ring
  rw [h_rhs_rw]
  linarith [h_sum_le, h_final]

/-! The discharged Stage-3 theorem uses a deliberately wider constant than
the historical Stage-2 estimate above.  The same σ-to-polynomial conversion
is short once the three ninth-power bounds have been isolated. -/
private lemma suzuki5_bch_sub_R5_sub_R7_septic_RHS_le_aux
    (A B : 𝔸) (p τ : ℝ) (pn qn s : ℝ)
    (hpn_ge : (1 : ℝ) ≤ pn) (hqn_ge : (1 : ℝ) ≤ qn) (hs_ge : (1 : ℝ) ≤ s)
    (hp_le : ‖p‖ ≤ pn) (hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn)
    (hAB_le : ‖A‖ + ‖B‖ ≤ s)
    (hp_reg : ‖(p * τ) • A‖ + ‖(p * τ) • B‖ < 1 / 4)
    (hq_reg : ‖((1 - 4 * p) * τ) • A‖ + ‖((1 - 4 * p) * τ) • B‖ < 1 / 4) :
    2 * (4 * ((10 : ℝ) ^ 80 *
            (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
         (10 : ℝ) ^ 80 *
            (‖((1 - 4 * p) * τ) • A‖ +
              ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
         (10 : ℝ) ^ 80 *
            (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
              ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9) ≤
      (10 : ℝ) ^ 140 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
  have hp9 := sigma_p_pow_nine_le A B p τ pn s
    hpn_ge hs_ge hp_le hAB_le
  have hq9 := sigma_q_pow_nine_le A B p τ qn s
    hqn_ge hs_ge hq_le hAB_le
  have hreg9 := sigma_reg_pow_nine_le A B p τ pn qn s
    hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hp_reg hq_reg
  let P := pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  have hpn9_nn : 0 ≤ pn ^ 9 := by positivity
  have hqn9_nn : 0 ≤ qn ^ 9 := by positivity
  have hs9_nn : 0 ≤ s ^ 9 := by positivity
  have hτ9_nn : 0 ≤ ‖τ‖ ^ 9 := by positivity
  have hqn9_ge : (1 : ℝ) ≤ qn ^ 9 := one_le_pow₀ hqn_ge
  have hpn9_ge : (1 : ℝ) ≤ pn ^ 9 := one_le_pow₀ hpn_ge
  have hpP :
      (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9 ≤ P := by
    calc
      _ ≤ pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := hp9
      _ = (pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) * 1 := by ring
      _ ≤ (pn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) * qn ^ 9 := by
        exact mul_le_mul_of_nonneg_left hqn9_ge (by positivity)
      _ = P := by dsimp [P]; ring
  have hqP :
      (‖((1 - 4 * p) * τ) • A‖ +
        ‖((1 - 4 * p) * τ) • B‖) ^ 9 ≤ P := by
    calc
      _ ≤ qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := hq9
      _ = (qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) * 1 := by ring
      _ ≤ (qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9) * pn ^ 9 := by
        exact mul_le_mul_of_nonneg_left hpn9_ge (by positivity)
      _ = P := by dsimp [P]; ring
  have hregP :
      (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
        ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 ≤
        200010 ^ 9 * P := by
    calc
      _ ≤ 200010 ^ 9 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := hreg9
      _ = 200010 ^ 9 * P := by dsimp [P]; ring
  calc
    2 * (4 * ((10 : ℝ) ^ 80 *
            (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9) +
         (10 : ℝ) ^ 80 *
            (‖((1 - 4 * p) * τ) • A‖ +
              ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
         (10 : ℝ) ^ 80 *
            (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
              ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9)
        = 8 * (10 : ℝ) ^ 80 *
              (‖(p * τ) • A‖ + ‖(p * τ) • B‖) ^ 9 +
            2 * (10 : ℝ) ^ 80 *
              (‖((1 - 4 * p) * τ) • A‖ +
                ‖((1 - 4 * p) * τ) • B‖) ^ 9 +
            2 * (10 : ℝ) ^ 80 *
              (‖(4 : ℝ) • strangBlock_log ℝ A B p τ‖ +
                ‖strangBlock_log ℝ A B (1 - 4 * p) τ‖) ^ 9 := by ring
    _ ≤ 8 * (10 : ℝ) ^ 80 * P +
          2 * (10 : ℝ) ^ 80 * P +
          2 * (10 : ℝ) ^ 80 * (200010 ^ 9 * P) := by gcongr
    _ = (8 * (10 : ℝ) ^ 80 + 2 * (10 : ℝ) ^ 80 +
          2 * (10 : ℝ) ^ 80 * 200010 ^ 9) * P := by ring
    _ ≤ (10 : ℝ) ^ 140 * P := by
      gcongr
      norm_num
    _ = (10 : ℝ) ^ 140 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 := by
      dsimp [P]
      ring


/-! ### Stage 6: assembly + bridge at Suzuki p

Combines Stage 3 main bound + Stage 5 polynomial RHS conversion with the
6 regime helpers (reused from the quintic case) to derive the final
|τ|⁸ bound:

```
∃ δ > 0, ∃ K ≥ 0, ∀ τ, ‖τ‖ < δ →
  ‖suzuki5_bch ℝ A B p τ − τ•(A+B) − τ⁵•R₅ − τ⁷•R₇‖ ≤ K·‖τ‖⁸
```

The deg-7 analog of `norm_suzuki5_bch_sub_smul_sub_R5_le`. After triangle
inequality with the R₅ and R₇ norm bounds, this yields the headline
septic identification:

```
‖suzuki5_bch − τ•(A+B)‖ ≤ τ⁵·boundSum + τ⁷·bchR7Bound + K·τ⁸
```

which is exactly the form needed by Lean-Trotter's `bch_uniform_integrated`. -/

-- **Stage 6 step 1: σ⁹ → |τ|⁸ assembly under regime hypotheses**.
--
-- Combines Stage 3 main bound (σ⁹ form) + Stage 5 polynomial RHS conversion
-- + 6 regime helpers (reused from quintic infrastructure) to give the |τ|⁸
-- bound. Choose `δ = 1/(10¹¹·pn·qn·s)` (ensures both regime AND `|τ| ≤ 1`,
-- so `|τ|⁹ ≤ |τ|⁸`).
set_option maxHeartbeats 4000000 in
theorem norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le
    (A B : 𝔸) (p : ℝ) (hcubic : IsSuzukiCubic p) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ τ : ℝ, ‖τ‖ < δ →
      ‖suzuki5_bch ℝ A B p τ - τ • (A + B) -
          τ ^ 5 • suzuki5_R5 A B p - τ ^ 7 • suzuki5_R7 A B p‖ ≤
        K * ‖τ‖ ^ 8 := by
  set pn : ℝ := ‖p‖ + 1 with hpn_def
  set qn : ℝ := ‖((1 : ℝ) - 4 * p)‖ + 1 with hqn_def
  set s : ℝ := ‖A‖ + ‖B‖ + 1 with hs_def
  have hpn_ge : (1 : ℝ) ≤ pn := by rw [hpn_def]; linarith [norm_nonneg p]
  have hqn_ge : (1 : ℝ) ≤ qn := by
    rw [hqn_def]; linarith [norm_nonneg ((1 : ℝ) - 4 * p)]
  have hs_ge : (1 : ℝ) ≤ s := by
    rw [hs_def]; linarith [norm_nonneg A, norm_nonneg B]
  have hp_le : ‖p‖ ≤ pn := by rw [hpn_def]; linarith
  have hq_le : ‖((1 : ℝ) - 4 * p)‖ ≤ qn := by rw [hqn_def]; linarith
  have hAB_le : ‖A‖ + ‖B‖ ≤ s := by rw [hs_def]; linarith
  have hpn_pos : (0 : ℝ) < pn := by linarith
  have hqn_pos : (0 : ℝ) < qn := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  refine ⟨1 / (10 ^ 11 * pn * qn * s), by positivity,
          (10 : ℝ) ^ 140 * pn ^ 9 * qn ^ 9 * s ^ 9, by positivity, ?_⟩
  intro τ hτ_lt
  -- Derive 6 regime hypotheses.
  have hp_reg := p_regime_of_tau_small A B p τ pn qn s
                   hpn_ge hqn_ge hs_ge hp_le hAB_le hτ_lt
  have hq_reg := q_regime_of_tau_small A B p τ pn qn s
                   hpn_ge hqn_ge hs_ge hq_le hAB_le hτ_lt
  have hreg := reg_lt_quarter_of_tau_small A B p τ pn qn s
                 hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hR := R_lt_log_two_of_tau_small A B p τ pn qn s
               hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hZ1 := Z1_lt_log_two_of_tau_small A B p τ pn qn s
                hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  have hZ2 := Z2_lt_log_two_of_tau_small A B p τ pn qn s
                hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hτ_lt
  -- Apply Stage 3 main bound (σ⁹ form).
  have h_stage3 :=
    norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le_of_IsSuzukiCubic A B p τ hcubic
      hR hp_reg hq_reg hreg hZ1 hZ2
  -- Apply Stage 5 RHS conversion (σ⁹ → 10⁶⁷·pn⁹·qn⁹·s⁹·|τ|⁹).
  have h_rhs :=
    suzuki5_bch_sub_R5_sub_R7_septic_RHS_le_aux A B p τ pn qn s
      hpn_ge hqn_ge hs_ge hp_le hq_le hAB_le hp_reg hq_reg
  -- |τ|⁹ ≤ |τ|⁸ under |τ| < δ ≤ 1.
  have hτ_nn : 0 ≤ ‖τ‖ := norm_nonneg _
  have hτ8_nn : 0 ≤ ‖τ‖ ^ 8 := by positivity
  -- Direct: 10^11·pn·qn·s ≥ 10^11 ≥ 1, so 1/(10^11·pn·qn·s) ≤ 1.
  have h_pn_qn : (1 : ℝ) ≤ pn * qn := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ pn * 1 := by gcongr
      _ ≤ pn * qn := by gcongr
  have h_pqs : (1 : ℝ) ≤ pn * qn * s := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ pn * qn * 1 := by gcongr
      _ ≤ pn * qn * s := by gcongr
  have h_10_ge : (1 : ℝ) ≤ 10 ^ 11 := by norm_num
  have h_denom_ge : (1 : ℝ) ≤ 10 ^ 11 * pn * qn * s := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 10 ^ 11 * 1 := by gcongr
      _ = 10 ^ 11 := by ring
      _ ≤ 10 ^ 11 * (pn * qn * s) := by
          have h10_nn : (0 : ℝ) ≤ 10 ^ 11 := by norm_num
          calc 10 ^ 11 = 10 ^ 11 * 1 := by ring
            _ ≤ 10 ^ 11 * (pn * qn * s) := by gcongr
      _ = 10 ^ 11 * pn * qn * s := by ring
  have h_δ_le_one : (1 : ℝ) / (10 ^ 11 * pn * qn * s) ≤ 1 := by
    apply div_le_one_of_le₀ h_denom_ge (by positivity)
  have hτ_le_one : ‖τ‖ ≤ 1 := le_trans (le_of_lt hτ_lt) h_δ_le_one
  have hτ_pow9_le : ‖τ‖ ^ 9 ≤ ‖τ‖ ^ 8 := by
    have h_step : ‖τ‖ ^ 9 = ‖τ‖ * ‖τ‖ ^ 8 := by ring
    rw [h_step]
    calc ‖τ‖ * ‖τ‖ ^ 8 ≤ 1 * ‖τ‖ ^ 8 := mul_le_mul_of_nonneg_right hτ_le_one hτ8_nn
      _ = ‖τ‖ ^ 8 := one_mul _
  -- 10^140·pn^9·qn^9·s^9·|τ|^9 ≤ 10^140·pn^9·qn^9·s^9·|τ|^8.
  have h_poly_nn : (0 : ℝ) ≤ (10 : ℝ) ^ 140 * pn ^ 9 * qn ^ 9 * s ^ 9 := by positivity
  have h_rhs_le :
      (10 : ℝ) ^ 140 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 9 ≤
      (10 : ℝ) ^ 140 * pn ^ 9 * qn ^ 9 * s ^ 9 * ‖τ‖ ^ 8 :=
    mul_le_mul_of_nonneg_left hτ_pow9_le h_poly_nn
  -- Chain via le_trans to avoid linarith SIGABRT on huge expressions.
  exact le_trans h_stage3 (le_trans h_rhs h_rhs_le)


/-- **Septic identification bridge** (Stage 6 step 2, FULLY PROVED — no
longer axiom). Matches Lean-Trotter's `bch_uniform_integrated` shape:

```
∃ δ > 0, ∃ M ≥ 0, ∀ τ ∈ [0, δ),
  ‖suzuki5_bch ℝ A B suzukiP τ − τ • (A + B)‖ ≤
    τ⁵ · bchTightPrefactors.boundSum A B +
    τ⁷ · bchR7Bound A B +
    M · τ⁸
```

**Discharge structure**: Combines:
* `norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le` (Stage 6 step 1, the |τ|⁸
  bound on the R₅+R₇-subtracted residual).
* `norm_suzuki5_R5_at_suzukiP_le_bchTightPrefactors_boundSum` (tight R₅
  bound at Suzuki p).
* `norm_suzuki5_R7_le_bchR7Bound` (R₇ bound at Suzuki p).
* Triangle inequality + `0 ≤ τ` to convert `‖τ‖^k` to `τ^k`.

**Axiom status**: the Stage 2 symmetric-septic estimate and the Stage 3
matching residual are both proved; this bridge has no project-specific
axiom dependency. -/
theorem suzuki5_log_product_septic_at_suzukiP (A B : 𝔸) :
    ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ < δ →
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)‖ ≤
        τ ^ 5 * bchTightPrefactors.boundSum A B +
        τ ^ 7 * bchR7Bound A B +
        M * τ ^ 8 := by
  obtain ⟨δ, hδ_pos, K, hK_nn, hbound⟩ :=
    norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le A B suzukiP IsSuzukiCubic_suzukiP
  refine ⟨δ, hδ_pos, K, hK_nn, ?_⟩
  intro τ hτ_nn hτ_lt
  -- Convert τ < δ under 0 ≤ τ to ‖τ‖ < δ.
  have hτ_norm : ‖τ‖ < δ := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ_nn]; exact hτ_lt
  -- The O(τ⁸) bound on the (R₅, R₇)-subtracted residual.
  have h_resid :
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
          τ ^ 5 • suzuki5_R5 A B suzukiP - τ ^ 7 • suzuki5_R7 A B suzukiP‖ ≤
        K * ‖τ‖ ^ 8 := hbound τ hτ_norm
  -- R5 and R7 norm bounds at Suzuki p.
  have hR5_bnd : ‖suzuki5_R5 A B suzukiP‖ ≤ bchTightPrefactors.boundSum A B :=
    norm_suzuki5_R5_at_suzukiP_le_bchTightPrefactors_boundSum A B
  have hR7_bnd : ‖suzuki5_R7 A B suzukiP‖ ≤ bchR7Bound A B :=
    norm_suzuki5_R7_le_bchR7Bound A B
  -- Bound ‖τ⁵•R₅‖ and ‖τ⁷•R₇‖.
  have hτ5_nn : 0 ≤ τ ^ 5 := pow_nonneg hτ_nn 5
  have hτ7_nn : 0 ≤ τ ^ 7 := pow_nonneg hτ_nn 7
  have hτ5_norm : ‖(τ ^ 5 : ℝ)‖ = τ ^ 5 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ5_nn]
  have hτ7_norm : ‖(τ ^ 7 : ℝ)‖ = τ ^ 7 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ7_nn]
  have hboundSum_nn : 0 ≤ bchTightPrefactors.boundSum A B := by
    have := norm_nonneg (suzuki5_R5 A B suzukiP); linarith [hR5_bnd]
  have hR7Bound_nn : 0 ≤ bchR7Bound A B := bchR7Bound_nonneg A B
  have h_R5_smul_bnd :
      ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖ ≤ τ ^ 5 * bchTightPrefactors.boundSum A B := by
    calc ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖
        ≤ ‖(τ ^ 5 : ℝ)‖ * ‖suzuki5_R5 A B suzukiP‖ := norm_smul_le _ _
      _ = τ ^ 5 * ‖suzuki5_R5 A B suzukiP‖ := by rw [hτ5_norm]
      _ ≤ τ ^ 5 * bchTightPrefactors.boundSum A B := by gcongr
  have h_R7_smul_bnd :
      ‖τ ^ 7 • suzuki5_R7 A B suzukiP‖ ≤ τ ^ 7 * bchR7Bound A B := by
    calc ‖τ ^ 7 • suzuki5_R7 A B suzukiP‖
        ≤ ‖(τ ^ 7 : ℝ)‖ * ‖suzuki5_R7 A B suzukiP‖ := norm_smul_le _ _
      _ = τ ^ 7 * ‖suzuki5_R7 A B suzukiP‖ := by rw [hτ7_norm]
      _ ≤ τ ^ 7 * bchR7Bound A B := by gcongr
  -- ‖τ‖^8 = τ^8 under 0 ≤ τ.
  have hτ8_eq : ‖τ‖ ^ 8 = τ ^ 8 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hτ_nn]
  have h_resid' :
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
          τ ^ 5 • suzuki5_R5 A B suzukiP - τ ^ 7 • suzuki5_R7 A B suzukiP‖ ≤
        K * τ ^ 8 := by rw [← hτ8_eq]; exact h_resid
  -- Triangle inequality:
  --   ‖suzuki5_bch - τ•V‖ ≤ ‖(suzuki5_bch - τ•V - τ⁵•R₅ - τ⁷•R₇)‖ + ‖τ⁵•R₅‖ + ‖τ⁷•R₇‖.
  have h_triangle :
      ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)‖ ≤
        ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
            τ ^ 5 • suzuki5_R5 A B suzukiP - τ ^ 7 • suzuki5_R7 A B suzukiP‖ +
        ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖ +
        ‖τ ^ 7 • suzuki5_R7 A B suzukiP‖ := by
    calc ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B)‖
        = ‖(suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
            τ ^ 5 • suzuki5_R5 A B suzukiP - τ ^ 7 • suzuki5_R7 A B suzukiP) +
          (τ ^ 5 • suzuki5_R5 A B suzukiP) +
          (τ ^ 7 • suzuki5_R7 A B suzukiP)‖ := by congr 1; abel
      _ ≤ ‖(suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
              τ ^ 5 • suzuki5_R5 A B suzukiP - τ ^ 7 • suzuki5_R7 A B suzukiP) +
            (τ ^ 5 • suzuki5_R5 A B suzukiP)‖ +
            ‖τ ^ 7 • suzuki5_R7 A B suzukiP‖ := norm_add_le _ _
      _ ≤ ‖suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
              τ ^ 5 • suzuki5_R5 A B suzukiP - τ ^ 7 • suzuki5_R7 A B suzukiP‖ +
            ‖τ ^ 5 • suzuki5_R5 A B suzukiP‖ +
            ‖τ ^ 7 • suzuki5_R7 A B suzukiP‖ := by
          have := norm_add_le
            (suzuki5_bch ℝ A B suzukiP τ - τ • (A + B) -
              τ ^ 5 • suzuki5_R5 A B suzukiP - τ ^ 7 • suzuki5_R7 A B suzukiP)
            (τ ^ 5 • suzuki5_R5 A B suzukiP)
          linarith
  linarith [h_triangle, h_resid', h_R5_smul_bnd, h_R7_smul_bnd]

end SepticBridge

end BCH
