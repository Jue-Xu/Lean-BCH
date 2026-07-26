import BCH.Palindromic

/-!
# Analytic remainder bounds for the Suzuki septic match

This module supplies the second-order quintic estimate used to discharge the
last project-specific axiom in `BCH.Suzuki5Quintic`.

OpenAI Codex, 2026-07-26.
-/

namespace BCH

open scoped Nat
open NormedSpace Topology Finset

variable {𝕂 : Type*} [RCLike 𝕂]
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸]

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The six-word expansion of the cubic Strang BCH polynomial.

Keeping this as a named identity lets the septic matching proof expand nested
commutators without carrying the definition's leading negation through four
levels of noncommutative multiplication. -/
theorem symmetric_bch_cubic_poly_words (A B : 𝔸) :
    symmetric_bch_cubic_poly 𝕂 A B =
      (-1 / 24 : 𝕂) • (A * A * B) +
      (1 / 12 : 𝕂) • (A * B * A) +
      (1 / 12 : 𝕂) • (A * B * B) +
      (-1 / 24 : 𝕂) • (B * A * A) +
      (-1 / 6 : 𝕂) • (B * A * B) +
      (1 / 12 : 𝕂) • (B * B * A) := by
  unfold symmetric_bch_cubic_poly
  simp only [smul_sub, sub_mul, mul_sub, ← mul_assoc]
  match_scalars <;> ring

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
private lemma norm_four_word_le (x₁ x₂ x₃ x₄ : 𝔸) :
    ‖x₁ * x₂ * x₃ * x₄‖ ≤ ‖x₁‖ * ‖x₂‖ * ‖x₃‖ * ‖x₄‖ := by
  calc
    ‖x₁ * x₂ * x₃ * x₄‖ ≤ ‖x₁ * x₂ * x₃‖ * ‖x₄‖ := norm_mul_le _ _
    _ ≤ (‖x₁ * x₂‖ * ‖x₃‖) * ‖x₄‖ := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ (‖x₁‖ * ‖x₂‖ * ‖x₃‖) * ‖x₄‖ := by
      gcongr
      exact norm_mul_le _ _

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
private lemma norm_three_word_match_le (x₁ x₂ x₃ : 𝔸) :
    ‖x₁ * x₂ * x₃‖ ≤ ‖x₁‖ * ‖x₂‖ * ‖x₃‖ := by
  calc
    ‖x₁ * x₂ * x₃‖ ≤ ‖x₁ * x₂‖ * ‖x₃‖ := norm_mul_le _ _
    _ ≤ (‖x₁‖ * ‖x₂‖) * ‖x₃‖ := by
      gcongr
      exact norm_mul_le _ _

/-- The terms of residual degree at least two in a five-factor product. -/
noncomputable def word5Taylor2Rem
    (b₁ b₂ b₃ b₄ b₅ d₁ d₂ d₃ d₄ d₅ : 𝔸) : 𝔸 :=
  (b₁ + d₁) * (b₂ + d₂) * (b₃ + d₃) * (b₄ + d₄) * (b₅ + d₅) -
    b₁ * b₂ * b₃ * b₄ * b₅ -
    (d₁ * b₂ * b₃ * b₄ * b₅ +
     b₁ * d₂ * b₃ * b₄ * b₅ +
     b₁ * b₂ * d₃ * b₄ * b₅ +
     b₁ * b₂ * b₃ * d₄ * b₅ +
     b₁ * b₂ * b₃ * b₄ * d₅)

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem norm_word5Taylor2Rem_le
    (b₁ b₂ b₃ b₄ b₅ d₁ d₂ d₃ d₄ d₅ : 𝔸) (M D : ℝ)
    (hb₁ : ‖b₁‖ ≤ M) (hb₂ : ‖b₂‖ ≤ M) (hb₃ : ‖b₃‖ ≤ M)
    (hb₄ : ‖b₄‖ ≤ M) (hb₅ : ‖b₅‖ ≤ M)
    (hf₁ : ‖b₁ + d₁‖ ≤ M) (hf₂ : ‖b₂ + d₂‖ ≤ M)
    (hf₃ : ‖b₃ + d₃‖ ≤ M) (hf₄ : ‖b₄ + d₄‖ ≤ M)
    (hd₁ : ‖d₁‖ ≤ D) (hd₂ : ‖d₂‖ ≤ D) (hd₃ : ‖d₃‖ ≤ D)
    (hd₄ : ‖d₄‖ ≤ D) (hd₅ : ‖d₅‖ ≤ D)
    (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ‖word5Taylor2Rem b₁ b₂ b₃ b₄ b₅ d₁ d₂ d₃ d₄ d₅‖ ≤
      10 * (M ^ 3 * D ^ 2) := by
  let f₁ := b₁ + d₁
  let f₂ := b₂ + d₂
  let f₃ := b₃ + d₃
  let f₄ := b₄ + d₄
  have hp₂ :
      ‖f₁ * f₂ - b₁ * b₂‖ ≤ 2 * M * D := by
    have heq : f₁ * f₂ - b₁ * b₂ = f₁ * d₂ + d₁ * b₂ := by
      dsimp [f₁, f₂]
      noncomm_ring
    rw [heq]
    calc
      ‖f₁ * d₂ + d₁ * b₂‖ ≤ ‖f₁ * d₂‖ + ‖d₁ * b₂‖ := norm_add_le _ _
      _ ≤ ‖f₁‖ * ‖d₂‖ + ‖d₁‖ * ‖b₂‖ := by
        gcongr <;> exact norm_mul_le _ _
      _ ≤ M * D + D * M := by gcongr
      _ = 2 * M * D := by ring
  have hp₃ :
      ‖f₁ * f₂ * f₃ - b₁ * b₂ * b₃‖ ≤ 3 * M ^ 2 * D := by
    have heq :
        f₁ * f₂ * f₃ - b₁ * b₂ * b₃ =
          (f₁ * f₂) * d₃ + (f₁ * f₂ - b₁ * b₂) * b₃ := by
      dsimp [f₃]
      noncomm_ring
    rw [heq]
    calc
      ‖f₁ * f₂ * d₃ + (f₁ * f₂ - b₁ * b₂) * b₃‖
          ≤ ‖f₁ * f₂ * d₃‖ + ‖(f₁ * f₂ - b₁ * b₂) * b₃‖ :=
            norm_add_le _ _
      _ ≤ (‖f₁‖ * ‖f₂‖) * ‖d₃‖ +
            ‖f₁ * f₂ - b₁ * b₂‖ * ‖b₃‖ := by
        gcongr
        · exact norm_three_word_match_le _ _ _
        · exact norm_mul_le _ _
      _ ≤ (M * M) * D + (2 * M * D) * M := by gcongr
      _ = 3 * M ^ 2 * D := by ring
  have hp₄ :
      ‖f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄‖ ≤
        4 * M ^ 3 * D := by
    have heq :
        f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄ =
          (f₁ * f₂ * f₃) * d₄ +
            (f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * b₄ := by
      dsimp [f₄]
      noncomm_ring
    rw [heq]
    calc
      ‖f₁ * f₂ * f₃ * d₄ +
          (f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * b₄‖
          ≤ ‖f₁ * f₂ * f₃ * d₄‖ +
            ‖(f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * b₄‖ := norm_add_le _ _
      _ ≤ (‖f₁‖ * ‖f₂‖ * ‖f₃‖) * ‖d₄‖ +
            ‖f₁ * f₂ * f₃ - b₁ * b₂ * b₃‖ * ‖b₄‖ := by
        gcongr
        · exact norm_four_word_le _ _ _ _
        · exact norm_mul_le _ _
      _ ≤ (M * M * M) * D + (3 * M ^ 2 * D) * M := by gcongr
      _ = 4 * M ^ 3 * D := by ring
  have hrem :
      word5Taylor2Rem b₁ b₂ b₃ b₄ b₅ d₁ d₂ d₃ d₄ d₅ =
        d₁ * d₂ * b₃ * b₄ * b₅ +
        (f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅ +
        (f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅ +
        (f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅ := by
    unfold word5Taylor2Rem
    dsimp [f₁, f₂, f₃, f₄]
    noncomm_ring
  rw [hrem]
  have ht₁ :
      ‖d₁ * d₂ * b₃ * b₄ * b₅‖ ≤ M ^ 3 * D ^ 2 := by
    calc
      ‖d₁ * d₂ * b₃ * b₄ * b₅‖
          ≤ ‖d₁‖ * ‖d₂‖ * ‖b₃‖ * ‖b₄‖ * ‖b₅‖ :=
            norm_5prod_le _ _ _ _ _
      _ ≤ D * D * M * M * M := by gcongr
      _ = M ^ 3 * D ^ 2 := by ring
  have ht₂ :
      ‖(f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅‖ ≤
        2 * (M ^ 3 * D ^ 2) := by
    calc
      ‖(f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅‖
          ≤ ‖f₁ * f₂ - b₁ * b₂‖ * ‖d₃‖ * ‖b₄‖ * ‖b₅‖ :=
            norm_four_word_le _ _ _ _
      _ ≤ (2 * M * D) * D * M * M := by gcongr
      _ = 2 * (M ^ 3 * D ^ 2) := by ring
  have ht₃ :
      ‖(f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅‖ ≤
        3 * (M ^ 3 * D ^ 2) := by
    calc
      ‖(f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅‖
          ≤ ‖f₁ * f₂ * f₃ - b₁ * b₂ * b₃‖ * ‖d₄‖ * ‖b₅‖ :=
            norm_three_word_match_le _ _ _
      _ ≤ (3 * M ^ 2 * D) * D * M := by gcongr
      _ = 3 * (M ^ 3 * D ^ 2) := by ring
  have ht₄ :
      ‖(f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅‖ ≤
        4 * (M ^ 3 * D ^ 2) := by
    calc
      ‖(f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅‖
          ≤ ‖f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄‖ * ‖d₅‖ :=
            norm_mul_le _ _
      _ ≤ (4 * M ^ 3 * D) * D := by gcongr
      _ = 4 * (M ^ 3 * D ^ 2) := by ring
  calc
    ‖d₁ * d₂ * b₃ * b₄ * b₅ +
        (f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅ +
        (f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅ +
        (f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅‖
        ≤ ‖d₁ * d₂ * b₃ * b₄ * b₅‖ +
          ‖(f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅‖ +
          ‖(f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅‖ +
          ‖(f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅‖ := by
            calc
              _ ≤ ‖d₁ * d₂ * b₃ * b₄ * b₅ +
                    (f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅ +
                    (f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅‖ +
                  ‖(f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅‖ :=
                    norm_add_le _ _
              _ ≤ (‖d₁ * d₂ * b₃ * b₄ * b₅ +
                      (f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅‖ +
                    ‖(f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅‖) +
                  ‖(f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅‖ := by
                    gcongr
                    exact norm_add_le _ _
              _ ≤ ((‖d₁ * d₂ * b₃ * b₄ * b₅‖ +
                      ‖(f₁ * f₂ - b₁ * b₂) * d₃ * b₄ * b₅‖) +
                    ‖(f₁ * f₂ * f₃ - b₁ * b₂ * b₃) * d₄ * b₅‖) +
                  ‖(f₁ * f₂ * f₃ * f₄ - b₁ * b₂ * b₃ * b₄) * d₅‖ := by
                    gcongr
                    exact norm_add_le _ _
    _ ≤ M ^ 3 * D ^ 2 + 2 * (M ^ 3 * D ^ 2) +
          3 * (M ^ 3 * D ^ 2) + 4 * (M ^ 3 * D ^ 2) := by gcongr
    _ = 10 * (M ^ 3 * D ^ 2) := by ring

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- A base-vector form of the cubic linear-part estimate. -/
theorem norm_sym_cubic_poly_linear_part_match_le
    (V : 𝔸) (α β : 𝕂) (δa δb : 𝔸) (Nα Nβ : ℝ)
    (hα : ‖α‖ * ‖V‖ ≤ Nα) (hβ : ‖β‖ * ‖V‖ ≤ Nβ)
    (hNα : 0 ≤ Nα) (hNβ : 0 ≤ Nβ) :
    ‖sym_cubic_poly_linear_part_smul_V V α β δa δb‖ ≤
      (1 / 6 : ℝ) * (Nα + 2 * Nβ) *
        (Nβ * ‖δa‖ + Nα * ‖δb‖) := by
  have hmain :=
    norm_sym_cubic_poly_linear_part_smul_V_le
      (𝕂 := 𝕂) V α β δa δb
  have hsum :
      ‖α + 2 * β‖ * ‖V‖ ≤ Nα + 2 * Nβ := by
    calc
      ‖α + 2 * β‖ * ‖V‖
          ≤ (‖α‖ + 2 * ‖β‖) * ‖V‖ := by
            gcongr
            calc
              ‖α + 2 * β‖ ≤ ‖α‖ + ‖(2 : 𝕂) * β‖ := norm_add_le _ _
              _ = ‖α‖ + 2 * ‖β‖ := by
                rw [norm_mul, RCLike.norm_ofNat]
      _ = ‖α‖ * ‖V‖ + 2 * (‖β‖ * ‖V‖) := by ring
      _ ≤ Nα + 2 * Nβ := by linarith
  have hinner :
      ‖V‖ * (‖β‖ * ‖δa‖ + ‖α‖ * ‖δb‖) ≤
        Nβ * ‖δa‖ + Nα * ‖δb‖ := by
    calc
      ‖V‖ * (‖β‖ * ‖δa‖ + ‖α‖ * ‖δb‖)
          = (‖β‖ * ‖V‖) * ‖δa‖ + (‖α‖ * ‖V‖) * ‖δb‖ := by ring
      _ ≤ Nβ * ‖δa‖ + Nα * ‖δb‖ := by gcongr
  calc
    ‖sym_cubic_poly_linear_part_smul_V V α β δa δb‖
        ≤ (1 / 6 : ℝ) * ‖α + 2 * β‖ * ‖V‖ ^ 2 *
          (‖β‖ * ‖δa‖ + ‖α‖ * ‖δb‖) := hmain
    _ = (1 / 6 : ℝ) * (‖α + 2 * β‖ * ‖V‖) *
          (‖V‖ * (‖β‖ * ‖δa‖ + ‖α‖ * ‖δb‖)) := by ring
    _ ≤ (1 / 6 : ℝ) * (Nα + 2 * Nβ) *
          (Nβ * ‖δa‖ + Nα * ‖δb‖) := by gcongr

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The quintic linear part is additive in the two residual slots. -/
theorem sym_quintic_poly_linear_part_smul_V_sub_eq_match
    (V : 𝔸) (α β : 𝕂) (δa₁ δb₁ δa₂ δb₂ : 𝔸) :
    sym_quintic_poly_linear_part_smul_V V α β δa₁ δb₁ -
        sym_quintic_poly_linear_part_smul_V V α β δa₂ δb₂ =
      sym_quintic_poly_linear_part_smul_V V α β
        (δa₁ - δa₂) (δb₁ - δb₂) := by
  unfold sym_quintic_poly_linear_part_smul_V commBr
  simp only [mul_sub, sub_mul, smul_sub]
  module

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
private lemma norm_commBr_match_le (x y : 𝔸) :
    ‖commBr x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  unfold commBr
  calc
    ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := by
      gcongr <;> exact norm_mul_le _ _
    _ = 2 * ‖x‖ * ‖y‖ := by ring

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
private lemma norm_three_commBr_match_le (x y z : 𝔸) :
    ‖commBr x (commBr y z)‖ ≤ 4 * ‖x‖ * ‖y‖ * ‖z‖ := by
  calc
    ‖commBr x (commBr y z)‖
        ≤ 2 * ‖x‖ * ‖commBr y z‖ := norm_commBr_match_le _ _
    _ ≤ 2 * ‖x‖ * (2 * ‖y‖ * ‖z‖) := by
      gcongr
      exact norm_commBr_match_le _ _
    _ = 4 * ‖x‖ * ‖y‖ * ‖z‖ := by ring

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
private lemma commBr_smul_right_match_eq (c : 𝕂) (x y : 𝔸) :
    commBr x (c • y) = c • commBr x y := by
  unfold commBr
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
private lemma commBr_smul_left_match_eq (c : 𝕂) (x y : 𝔸) :
    commBr (c • x) y = c • commBr x y := by
  unfold commBr
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
private lemma norm_three_commBr_diff_match_le
    (x y z x' y' z' : 𝔸) :
    ‖commBr x (commBr y z) - commBr x' (commBr y' z')‖ ≤
      4 * (‖x - x'‖ * ‖y‖ * ‖z‖ +
        ‖x'‖ * ‖y - y'‖ * ‖z‖ +
        ‖x'‖ * ‖y'‖ * ‖z - z'‖) := by
  have heq :
      commBr x (commBr y z) - commBr x' (commBr y' z') =
        commBr (x - x') (commBr y z) +
        commBr x' (commBr (y - y') z) +
        commBr x' (commBr y' (z - z')) := by
    unfold commBr
    noncomm_ring
  rw [heq]
  calc
    ‖commBr (x - x') (commBr y z) +
        commBr x' (commBr (y - y') z) +
        commBr x' (commBr y' (z - z'))‖
        ≤ ‖commBr (x - x') (commBr y z) +
              commBr x' (commBr (y - y') z)‖ +
            ‖commBr x' (commBr y' (z - z'))‖ :=
          norm_add_le _ _
    _ ≤ (‖commBr (x - x') (commBr y z)‖ +
            ‖commBr x' (commBr (y - y') z)‖) +
          ‖commBr x' (commBr y' (z - z'))‖ := by
            gcongr
            exact norm_add_le _ _
    _ ≤ (4 * ‖x - x'‖ * ‖y‖ * ‖z‖ +
            4 * ‖x'‖ * ‖y - y'‖ * ‖z‖) +
          4 * ‖x'‖ * ‖y'‖ * ‖z - z'‖ := by
            gcongr <;> exact norm_three_commBr_match_le _ _ _
    _ = 4 * (‖x - x'‖ * ‖y‖ * ‖z‖ +
        ‖x'‖ * ‖y - y'‖ * ‖z‖ +
        ‖x'‖ * ‖y'‖ * ‖z - z'‖) := by ring

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- Lipschitz estimate for the quadratic-in-residual cubic contribution. -/
theorem norm_sym_cubic_poly_quadratic_part_sub_match_le
    (V : 𝔸) (α β : 𝕂) (δa₁ δb₁ δa₂ δb₂ : 𝔸) (N D E : ℝ)
    (hα : ‖α • V‖ ≤ N) (hβ : ‖β • V‖ ≤ N)
    (hδa₁ : ‖δa₁‖ ≤ D) (hδb₁ : ‖δb₁‖ ≤ D)
    (hδa₂ : ‖δa₂‖ ≤ D) (hδb₂ : ‖δb₂‖ ≤ D)
    (hda : ‖δa₁ - δa₂‖ ≤ E) (hdb : ‖δb₁ - δb₂‖ ≤ E)
    (hN : 0 ≤ N) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ‖sym_cubic_poly_quadratic_part_smul_V V α β δa₁ δb₁ -
      sym_cubic_poly_quadratic_part_smul_V V α β δa₂ δb₂‖ ≤
      3 * (N * D * E) := by
  let T := fun x y z : 𝔸 => commBr x (commBr y z)
  have hαmiddle (x z : 𝔸) :
      α • T x V z = T x (α • V) z := by
    dsimp [T]
    rw [commBr_smul_left_match_eq, commBr_smul_right_match_eq]
  have hβmiddle (x z : 𝔸) :
      β • T x V z = T x (β • V) z := by
    dsimp [T]
    rw [commBr_smul_left_match_eq, commBr_smul_right_match_eq]
  have hαright (x y : 𝔸) :
      α • T x y V = T x y (α • V) := by
    dsimp [T]
    rw [commBr_smul_right_match_eq, commBr_smul_right_match_eq]
  have hβright (x y : 𝔸) :
      β • T x y V = T x y (β • V) := by
    dsimp [T]
    rw [commBr_smul_right_match_eq, commBr_smul_right_match_eq]
  have hQ (da db : 𝔸) :
      sym_cubic_poly_quadratic_part_smul_V V α β da db =
        -((24 : 𝕂)⁻¹ •
          (T (α • V) da db + T da (α • V) db + T da da (β • V))) +
        (12 : 𝕂)⁻¹ •
          (T (β • V) db da + T db (β • V) da + T db db (α • V)) := by
    unfold sym_cubic_poly_quadratic_part_smul_V
    rw [hαmiddle, hβright, hβmiddle, hαright]
  have b₁ :
      ‖T (α • V) δa₁ δb₁ - T (α • V) δa₂ δb₂‖ ≤
        8 * (N * D * E) := by
    have hmain := norm_three_commBr_diff_match_le
      (α • V) δa₁ δb₁ (α • V) δa₂ δb₂
    calc
      _ ≤ 4 * (‖(α • V) - (α • V)‖ * ‖δa₁‖ * ‖δb₁‖ +
          ‖α • V‖ * ‖δa₁ - δa₂‖ * ‖δb₁‖ +
          ‖α • V‖ * ‖δa₂‖ * ‖δb₁ - δb₂‖) := hmain
      _ ≤ 4 * (0 * D * D + N * E * D + N * D * E) := by
        gcongr
        simp
      _ = 8 * (N * D * E) := by ring
  have b₂ :
      ‖T δa₁ (α • V) δb₁ - T δa₂ (α • V) δb₂‖ ≤
        8 * (N * D * E) := by
    have hmain := norm_three_commBr_diff_match_le
      δa₁ (α • V) δb₁ δa₂ (α • V) δb₂
    calc
      _ ≤ 4 * (‖δa₁ - δa₂‖ * ‖α • V‖ * ‖δb₁‖ +
          ‖δa₂‖ * ‖(α • V) - (α • V)‖ * ‖δb₁‖ +
          ‖δa₂‖ * ‖α • V‖ * ‖δb₁ - δb₂‖) := hmain
      _ ≤ 4 * (E * N * D + D * 0 * D + D * N * E) := by
        gcongr
        simp
      _ = 8 * (N * D * E) := by ring
  have b₃ :
      ‖T δa₁ δa₁ (β • V) - T δa₂ δa₂ (β • V)‖ ≤
        8 * (N * D * E) := by
    have hmain := norm_three_commBr_diff_match_le
      δa₁ δa₁ (β • V) δa₂ δa₂ (β • V)
    calc
      _ ≤ 4 * (‖δa₁ - δa₂‖ * ‖δa₁‖ * ‖β • V‖ +
          ‖δa₂‖ * ‖δa₁ - δa₂‖ * ‖β • V‖ +
          ‖δa₂‖ * ‖δa₂‖ * ‖(β • V) - (β • V)‖) := hmain
      _ ≤ 4 * (E * D * N + D * E * N + D * D * 0) := by
        gcongr
        simp
      _ = 8 * (N * D * E) := by ring
  have b₄ :
      ‖T (β • V) δb₁ δa₁ - T (β • V) δb₂ δa₂‖ ≤
        8 * (N * D * E) := by
    have hmain := norm_three_commBr_diff_match_le
      (β • V) δb₁ δa₁ (β • V) δb₂ δa₂
    calc
      _ ≤ 4 * (‖(β • V) - (β • V)‖ * ‖δb₁‖ * ‖δa₁‖ +
          ‖β • V‖ * ‖δb₁ - δb₂‖ * ‖δa₁‖ +
          ‖β • V‖ * ‖δb₂‖ * ‖δa₁ - δa₂‖) := hmain
      _ ≤ 4 * (0 * D * D + N * E * D + N * D * E) := by
        gcongr
        simp
      _ = 8 * (N * D * E) := by ring
  have b₅ :
      ‖T δb₁ (β • V) δa₁ - T δb₂ (β • V) δa₂‖ ≤
        8 * (N * D * E) := by
    have hmain := norm_three_commBr_diff_match_le
      δb₁ (β • V) δa₁ δb₂ (β • V) δa₂
    calc
      _ ≤ 4 * (‖δb₁ - δb₂‖ * ‖β • V‖ * ‖δa₁‖ +
          ‖δb₂‖ * ‖(β • V) - (β • V)‖ * ‖δa₁‖ +
          ‖δb₂‖ * ‖β • V‖ * ‖δa₁ - δa₂‖) := hmain
      _ ≤ 4 * (E * N * D + D * 0 * D + D * N * E) := by
        gcongr
        simp
      _ = 8 * (N * D * E) := by ring
  have b₆ :
      ‖T δb₁ δb₁ (α • V) - T δb₂ δb₂ (α • V)‖ ≤
        8 * (N * D * E) := by
    have hmain := norm_three_commBr_diff_match_le
      δb₁ δb₁ (α • V) δb₂ δb₂ (α • V)
    calc
      _ ≤ 4 * (‖δb₁ - δb₂‖ * ‖δb₁‖ * ‖α • V‖ +
          ‖δb₂‖ * ‖δb₁ - δb₂‖ * ‖α • V‖ +
          ‖δb₂‖ * ‖δb₂‖ * ‖(α • V) - (α • V)‖) := hmain
      _ ≤ 4 * (E * D * N + D * E * N + D * D * 0) := by
        gcongr
        simp
      _ = 8 * (N * D * E) := by ring
  rw [hQ, hQ]
  have hleft :
      ‖(T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
          T δa₁ δa₁ (β • V)) -
        (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
          T δa₂ δa₂ (β • V))‖ ≤ 24 * (N * D * E) := by
    calc
      _ = ‖(T (α • V) δa₁ δb₁ - T (α • V) δa₂ δb₂) +
          (T δa₁ (α • V) δb₁ - T δa₂ (α • V) δb₂) +
          (T δa₁ δa₁ (β • V) - T δa₂ δa₂ (β • V))‖ := by
            congr 1
            abel
      _ ≤ ‖T (α • V) δa₁ δb₁ - T (α • V) δa₂ δb₂‖ +
          ‖T δa₁ (α • V) δb₁ - T δa₂ (α • V) δb₂‖ +
          ‖T δa₁ δa₁ (β • V) - T δa₂ δa₂ (β • V)‖ := by
            calc
              _ ≤ ‖(T (α • V) δa₁ δb₁ - T (α • V) δa₂ δb₂) +
                    (T δa₁ (α • V) δb₁ - T δa₂ (α • V) δb₂)‖ +
                  ‖T δa₁ δa₁ (β • V) - T δa₂ δa₂ (β • V)‖ :=
                    norm_add_le _ _
              _ ≤ _ := by
                gcongr
                exact norm_add_le _ _
      _ ≤ 24 * (N * D * E) := by linarith
  have hright :
      ‖(T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
          T δb₁ δb₁ (α • V)) -
        (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
          T δb₂ δb₂ (α • V))‖ ≤ 24 * (N * D * E) := by
    calc
      _ = ‖(T (β • V) δb₁ δa₁ - T (β • V) δb₂ δa₂) +
          (T δb₁ (β • V) δa₁ - T δb₂ (β • V) δa₂) +
          (T δb₁ δb₁ (α • V) - T δb₂ δb₂ (α • V))‖ := by
            congr 1
            abel
      _ ≤ ‖T (β • V) δb₁ δa₁ - T (β • V) δb₂ δa₂‖ +
          ‖T δb₁ (β • V) δa₁ - T δb₂ (β • V) δa₂‖ +
          ‖T δb₁ δb₁ (α • V) - T δb₂ δb₂ (α • V)‖ := by
            calc
              _ ≤ ‖(T (β • V) δb₁ δa₁ - T (β • V) δb₂ δa₂) +
                    (T δb₁ (β • V) δa₁ - T δb₂ (β • V) δa₂)‖ +
                  ‖T δb₁ δb₁ (α • V) - T δb₂ δb₂ (α • V)‖ :=
                    norm_add_le _ _
              _ ≤ _ := by
                gcongr
                exact norm_add_le _ _
      _ ≤ 24 * (N * D * E) := by linarith
  have h24 : ‖((24 : 𝕂)⁻¹ : 𝕂)‖ = (1 / 24 : ℝ) := by
    rw [norm_inv, RCLike.norm_ofNat]
    norm_num
  have h12 : ‖((12 : 𝕂)⁻¹ : 𝕂)‖ = (1 / 12 : ℝ) := by
    rw [norm_inv, RCLike.norm_ofNat]
    norm_num
  have heq :
      (-((24 : 𝕂)⁻¹ •
          (T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
            T δa₁ δa₁ (β • V))) +
        (12 : 𝕂)⁻¹ •
          (T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
            T δb₁ δb₁ (α • V))) -
      (-((24 : 𝕂)⁻¹ •
          (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
            T δa₂ δa₂ (β • V))) +
        (12 : 𝕂)⁻¹ •
          (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
            T δb₂ δb₂ (α • V))) =
      -((24 : 𝕂)⁻¹ •
        ((T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
            T δa₁ δa₁ (β • V)) -
          (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
            T δa₂ δa₂ (β • V)))) +
      (12 : 𝕂)⁻¹ •
        ((T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
            T δb₁ δb₁ (α • V)) -
          (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
            T δb₂ δb₂ (α • V))) := by
    module
  rw [heq]
  calc
    ‖-((24 : 𝕂)⁻¹ •
        ((T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
            T δa₁ δa₁ (β • V)) -
          (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
            T δa₂ δa₂ (β • V)))) +
      (12 : 𝕂)⁻¹ •
        ((T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
            T δb₁ δb₁ (α • V)) -
          (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
            T δb₂ δb₂ (α • V)))‖
        ≤ ‖(24 : 𝕂)⁻¹ •
            ((T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
                T δa₁ δa₁ (β • V)) -
              (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
                T δa₂ δa₂ (β • V)))‖ +
          ‖(12 : 𝕂)⁻¹ •
            ((T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
                T δb₁ δb₁ (α • V)) -
              (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
                T δb₂ δb₂ (α • V)))‖ := by
                  calc
                    ‖-((24 : 𝕂)⁻¹ •
                        ((T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
                            T δa₁ δa₁ (β • V)) -
                          (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
                            T δa₂ δa₂ (β • V)))) +
                      (12 : 𝕂)⁻¹ •
                        ((T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
                            T δb₁ δb₁ (α • V)) -
                          (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
                            T δb₂ δb₂ (α • V)))‖
                        ≤ ‖-((24 : 𝕂)⁻¹ •
                            ((T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
                                T δa₁ δa₁ (β • V)) -
                              (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
                                T δa₂ δa₂ (β • V))))‖ +
                          ‖(12 : 𝕂)⁻¹ •
                            ((T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
                                T δb₁ δb₁ (α • V)) -
                              (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
                                T δb₂ δb₂ (α • V)))‖ :=
                          norm_add_le _ _
                    _ = ‖(24 : 𝕂)⁻¹ •
                            ((T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
                                T δa₁ δa₁ (β • V)) -
                              (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
                                T δa₂ δa₂ (β • V)))‖ +
                          ‖(12 : 𝕂)⁻¹ •
                            ((T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
                                T δb₁ δb₁ (α • V)) -
                              (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
                                T δb₂ δb₂ (α • V)))‖ := by
                          rw [norm_neg]
    _ ≤ (1 / 24 : ℝ) * (24 * (N * D * E)) +
          (1 / 12 : ℝ) * (24 * (N * D * E)) := by
            calc
              _ ≤ ‖((24 : 𝕂)⁻¹ : 𝕂)‖ *
                    ‖(T (α • V) δa₁ δb₁ + T δa₁ (α • V) δb₁ +
                        T δa₁ δa₁ (β • V)) -
                      (T (α • V) δa₂ δb₂ + T δa₂ (α • V) δb₂ +
                        T δa₂ δa₂ (β • V))‖ +
                  ‖((12 : 𝕂)⁻¹ : 𝕂)‖ *
                    ‖(T (β • V) δb₁ δa₁ + T δb₁ (β • V) δa₁ +
                        T δb₁ δb₁ (α • V)) -
                      (T (β • V) δb₂ δa₂ + T δb₂ (β • V) δa₂ +
                        T δb₂ δb₂ (α • V))‖ := by
                      gcongr <;> exact norm_smul_le _ _
              _ ≤ (1 / 24 : ℝ) * (24 * (N * D * E)) +
                  (1 / 12 : ℝ) * (24 * (N * D * E)) := by
                    rw [h24, h12]
                    gcongr
    _ = 3 * (N * D * E) := by ring

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- Lipschitz estimate for the cubic-in-residual contribution. -/
theorem norm_sym_cubic_poly_cubic_part_sub_match_le
    (δa₁ δb₁ δa₂ δb₂ : 𝔸) (D E : ℝ)
    (hδa₁ : ‖δa₁‖ ≤ D) (hδb₁ : ‖δb₁‖ ≤ D)
    (hδa₂ : ‖δa₂‖ ≤ D) (hδb₂ : ‖δb₂‖ ≤ D)
    (hda : ‖δa₁ - δa₂‖ ≤ E) (hdb : ‖δb₁ - δb₂‖ ≤ E)
    (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ‖sym_cubic_poly_cubic_part_smul_V (𝕂 := 𝕂) δa₁ δb₁ -
      sym_cubic_poly_cubic_part_smul_V (𝕂 := 𝕂) δa₂ δb₂‖ ≤
      3 * (D ^ 2 * E) := by
  have ha :
      ‖commBr δa₁ (commBr δa₁ δb₁) -
        commBr δa₂ (commBr δa₂ δb₂)‖ ≤ 12 * (D ^ 2 * E) := by
    calc
      _ ≤ 4 * (‖δa₁ - δa₂‖ * ‖δa₁‖ * ‖δb₁‖ +
          ‖δa₂‖ * ‖δa₁ - δa₂‖ * ‖δb₁‖ +
          ‖δa₂‖ * ‖δa₂‖ * ‖δb₁ - δb₂‖) :=
        norm_three_commBr_diff_match_le _ _ _ _ _ _
      _ ≤ 4 * (E * D * D + D * E * D + D * D * E) := by gcongr
      _ = 12 * (D ^ 2 * E) := by ring
  have hb :
      ‖commBr δb₁ (commBr δb₁ δa₁) -
        commBr δb₂ (commBr δb₂ δa₂)‖ ≤ 12 * (D ^ 2 * E) := by
    calc
      _ ≤ 4 * (‖δb₁ - δb₂‖ * ‖δb₁‖ * ‖δa₁‖ +
          ‖δb₂‖ * ‖δb₁ - δb₂‖ * ‖δa₁‖ +
          ‖δb₂‖ * ‖δb₂‖ * ‖δa₁ - δa₂‖) :=
        norm_three_commBr_diff_match_le _ _ _ _ _ _
      _ ≤ 4 * (E * D * D + D * E * D + D * D * E) := by gcongr
      _ = 12 * (D ^ 2 * E) := by ring
  have h24 : ‖((24 : 𝕂)⁻¹ : 𝕂)‖ = (1 / 24 : ℝ) := by
    rw [norm_inv, RCLike.norm_ofNat]
    norm_num
  have h12 : ‖((12 : 𝕂)⁻¹ : 𝕂)‖ = (1 / 12 : ℝ) := by
    rw [norm_inv, RCLike.norm_ofNat]
    norm_num
  have heq :
      sym_cubic_poly_cubic_part_smul_V (𝕂 := 𝕂) δa₁ δb₁ -
          sym_cubic_poly_cubic_part_smul_V (𝕂 := 𝕂) δa₂ δb₂ =
        -((24 : 𝕂)⁻¹ •
          (commBr δa₁ (commBr δa₁ δb₁) -
            commBr δa₂ (commBr δa₂ δb₂))) +
        (12 : 𝕂)⁻¹ •
          (commBr δb₁ (commBr δb₁ δa₁) -
            commBr δb₂ (commBr δb₂ δa₂)) := by
    unfold sym_cubic_poly_cubic_part_smul_V
    module
  rw [heq]
  calc
    _ ≤ ‖(24 : 𝕂)⁻¹ •
          (commBr δa₁ (commBr δa₁ δb₁) -
            commBr δa₂ (commBr δa₂ δb₂))‖ +
        ‖(12 : 𝕂)⁻¹ •
          (commBr δb₁ (commBr δb₁ δa₁) -
            commBr δb₂ (commBr δb₂ δa₂))‖ := by
      calc
        _ ≤ ‖-((24 : 𝕂)⁻¹ •
              (commBr δa₁ (commBr δa₁ δb₁) -
                commBr δa₂ (commBr δa₂ δb₂)))‖ +
            ‖(12 : 𝕂)⁻¹ •
              (commBr δb₁ (commBr δb₁ δa₁) -
                commBr δb₂ (commBr δb₂ δa₂))‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    _ ≤ (1 / 24 : ℝ) * (12 * (D ^ 2 * E)) +
          (1 / 12 : ℝ) * (12 * (D ^ 2 * E)) := by
      calc
        _ ≤ ‖((24 : 𝕂)⁻¹ : 𝕂)‖ *
              ‖commBr δa₁ (commBr δa₁ δb₁) -
                commBr δa₂ (commBr δa₂ δb₂)‖ +
            ‖((12 : 𝕂)⁻¹ : 𝕂)‖ *
              ‖commBr δb₁ (commBr δb₁ δa₁) -
                commBr δb₂ (commBr δb₂ δa₂)‖ := by
          gcongr <;> exact norm_smul_le _ _
        _ ≤ (1 / 24 : ℝ) * (12 * (D ^ 2 * E)) +
              (1 / 12 : ℝ) * (12 * (D ^ 2 * E)) := by
          rw [h24, h12]
          gcongr
    _ ≤ 3 * (D ^ 2 * E) := by
      have : 0 ≤ D ^ 2 * E := mul_nonneg (sq_nonneg D) hE
      linarith

end BCH
