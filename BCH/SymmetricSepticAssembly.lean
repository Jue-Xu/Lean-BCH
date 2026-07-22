import BCH.SymmetricSepticPieces
import BCH.SexticMixed
import BCH.QuinticMixed

namespace BCH

section SymmetricSepticAltForm

set_option maxHeartbeats 64000000
variable {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

set_option Elab.async true

-- Per-Nat-index family for the first half of `septic_d8_cross_V2_V3_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8CrossV2V3FirstTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-7 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b)
  | 1 => (7 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a)
  | 2 => (30 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b)
  | 3 => (-25 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a)
  | 4 => (-5 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a)
  | 5 => (14 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 6 => (-14 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 7 => (-50 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b)
  | 8 => (30 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a)
  | 9 => (20 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 10 => (20 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a)
  | 11 => (-126 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 12 => (86 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 13 => (24 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b)
  | 14 => (60 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 15 => (-50 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 16 => (10 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 17 => (-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 18 => (4 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 19 => (45 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b)
  | 20 => (-30 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a)
  | 21 => (-90 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 22 => (364 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 23 => (-154 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 24 => (-60 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b)
  | 25 => (-20 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a)
  | 26 => (-190 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 27 => (30 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 28 => (36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 29 => (10 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a)
  | 30 => (56 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 31 => (-44 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 32 => (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b)
  | 33 => (5 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a)
  | 34 => (-20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 35 => (70 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 36 => (-72 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 37 => (-10 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a)
  | 38 => (44 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 39 => (64 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 40 => (-10 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 41 => (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b)
  | 42 => (-32 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a)
  | 43 => (8 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b)
  | 44 => (-18 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b)
  | 45 => (106 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 46 => (30 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a)
  | 47 => (-290 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 48 => (46 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 49 => (4 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b)
  | 50 => (-30 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a)
  | 51 => (-84 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b)
  | 52 => (310 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 53 => (-92 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b)
  | 54 => (-70 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 55 => (156 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b)
  | 56 => (44 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a)
  | 57 => (40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b)
  | 58 => (25 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a)
  | 59 => (286 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 60 => (-310 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 61 => (376 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 62 => (-30 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 63 => (-576 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 64 => (-64 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 65 => (-32 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b)
  | 66 => (50 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 67 => (76 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b)
  | 68 => (-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b)
  | 69 => (32 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a)
  | 70 => (16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a)
  | 71 => (-7 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a)
  | 72 => (-50 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 73 => (-46 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 74 => (-152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b)
  | 75 => (154 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 76 => (224 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 77 => (-16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b)
  | 78 => (-86 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 79 => (-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b)
  | 80 => (64 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 81 => (96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b)
  | 82 => (-64 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 83 => (48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b)
  | 84 => (-80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a)
  | 85 => (14 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 86 => (-12 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b)
  | _ => 0

/-- `Fin 87`-indexed wrapper for `SepticD8CrossV2V3FirstTermN`. -/
noncomputable def SepticD8CrossV2V3FirstTerm (a b : 𝔸) (i : Fin 87) : 𝔸 :=
  SepticD8CrossV2V3FirstTermN (𝕂 := 𝕂) a b i.val

-- The explicit first-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8CrossV2V3First_explicit_eq_sum (a b : 𝔸) :
    (-7 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (7 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (30 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (-25 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (-5 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (14 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-14 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-50 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (30 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (20 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (20 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-126 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (86 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (24 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (60 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (-50 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (10 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (4 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (45 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (-30 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (-90 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (364 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (-154 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (-60 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (-20 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (-190 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (30 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (10 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a) +
      (56 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (-44 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (5 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (-20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (70 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (-72 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-10 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a) +
      (44 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (64 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-10 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (-32 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (-18 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (106 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (30 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (-290 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (46 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (4 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-30 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (-84 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (310 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (-92 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (-70 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (156 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (44 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (25 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (286 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (-310 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (376 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (-30 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (-576 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-64 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (-32 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (50 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (76 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (32 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-7 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (-50 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-46 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (-152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b) +
      (154 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (224 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b) +
      (-86 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (64 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b) +
      (-64 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (-80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (14 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-12 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b) =
      ∑ i : Fin 87, SepticD8CrossV2V3FirstTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8CrossV2V3FirstTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8CrossV2V3FirstTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8CrossV2V3FirstTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8CrossV2V3FirstTerm a b i‖ ≤ (576/1105920) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8CrossV2V3FirstTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 87, ‖SepticD8CrossV2V3FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (576 / 1105920 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-7 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-7 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a b s ha ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(7 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (7 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b a s ha ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(30 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a b s ha ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-25 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-25 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b a s ha ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-5 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-5 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a a s ha ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(14 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (14 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-14 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-14 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-50 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-50 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a b s ha ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(30 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b a s ha ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(20 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(20 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a a s ha ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-126 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-126 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(86 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (86 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b b s ha ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(60 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (60 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-50 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-50 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(10 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (10 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-28 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(4 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(45 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (45 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a b s ha ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-30 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b a s ha ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-90 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-90 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(364 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (364 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-154 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-154 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-60 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-60 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b b s ha ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-20 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a a s ha ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-190 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-190 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(30 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(10 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (10 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a a s ha ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(56 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (56 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-44 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-44 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b b s ha ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(5 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (5 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a a s ha ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(70 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (70 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-72 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-72 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-10 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-10 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a a s ha ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(44 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (44 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-10 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-10 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a b s ha ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b a s ha ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a b s ha ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-18 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-18 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a b s ha hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(106 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (106 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(30 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a a s ha hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-290 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-290 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(46 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (46 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(4 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b b s ha hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-30 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a a s ha hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-84 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-84 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a b s ha hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(310 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (310 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-92 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-92 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b b s ha hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-70 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-70 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(156 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (156 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a b s ha hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(44 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (44 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b a s ha hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b b s ha hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(25 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (25 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a a s ha hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(286 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (286 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-310 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-310 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(376 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (376 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-30 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-576 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-576 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b b s ha hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(50 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (50 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(76 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (76 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a b s ha hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b b s ha hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a a s ha hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b a s ha hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-7 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-7 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a a s ha hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-50 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-50 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-46 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-46 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-152 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b b s ha hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(154 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (154 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(224 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b b s ha hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(-86 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-86 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a b s ha hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b b s ha hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a b s ha hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(-80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b a s ha hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(14 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (14 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(-12 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a b s ha hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨_ + 87, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the first half.
theorem norm_SepticD8CrossV2V3FirstSum_le (a b : 𝔸) :
    ‖∑ i : Fin 87, SepticD8CrossV2V3FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (87 * 576 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 87, SepticD8CrossV2V3FirstTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 87, ‖SepticD8CrossV2V3FirstTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 87, (576 / 1105920 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8CrossV2V3FirstTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 87 * ((576 / 1105920 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (87 * 576 / 1105920 : ℝ) * s^8 := by ring

-- Per-Nat-index family for the second half of `septic_d8_cross_V2_V3_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8CrossV2V3SecondTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-44 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a)
  | 1 => (-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b)
  | 2 => (44 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 3 => (-96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b)
  | 4 => (80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a)
  | 5 => (-4 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 6 => (24 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b)
  | 7 => (-16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a)
  | 8 => (18 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a)
  | 9 => (-36 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b)
  | 10 => (-45 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a)
  | 11 => (24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b)
  | 12 => (50 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 13 => (32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b)
  | 14 => (50 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a)
  | 15 => (240 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b)
  | 16 => (-286 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 17 => (-16 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b)
  | 18 => (20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 19 => (-128 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b)
  | 20 => (12 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a)
  | 21 => (-32 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b)
  | 22 => (-30 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a)
  | 23 => (-240 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b)
  | 24 => (84 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a)
  | 25 => (-88 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b)
  | 26 => (190 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 27 => (304 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b)
  | 28 => (12 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a)
  | 29 => (64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b)
  | 30 => (-60 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 31 => (-76 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a)
  | 32 => (48 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b)
  | 33 => (-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a)
  | 34 => (-32 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b)
  | 35 => (-24 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a)
  | 36 => (7 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a)
  | 37 => (-24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b)
  | 38 => (290 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 39 => (8 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * b)
  | 40 => (-364 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 41 => (-224 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 42 => (-96 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * b)
  | 43 => (126 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 44 => (-304 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b)
  | 45 => (576 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 46 => (-44 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 47 => (96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a)
  | 48 => (-14 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 49 => (128 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b)
  | 50 => (-156 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a)
  | 51 => (-56 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 52 => (-48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a)
  | 53 => (28 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 54 => (32 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b)
  | 55 => (-8 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a)
  | 56 => (36 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b)
  | 57 => (-106 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 58 => (90 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 59 => (-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * b)
  | 60 => (152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a)
  | 61 => (80 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * b)
  | 62 => (-20 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a)
  | 63 => (88 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b)
  | 64 => (-376 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 65 => (-144 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * b)
  | 66 => (72 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 67 => (16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a)
  | 68 => (16 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b)
  | 69 => (92 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a)
  | 70 => (144 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * b)
  | 71 => (-36 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 72 => (-96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a)
  | 73 => (-48 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b)
  | 74 => (48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a)
  | 75 => (-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b)
  | 76 => (-4 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a)
  | 77 => (-80 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * b)
  | 78 => (60 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a)
  | 79 => (96 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * b)
  | 80 => (16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a)
  | 81 => (-24 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a)
  | 82 => (-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b)
  | 83 => (32 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a)
  | 84 => (32 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b)
  | 85 => (-40 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a)
  | 86 => (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)
  | _ => 0

/-- `Fin 87`-indexed wrapper for `SepticD8CrossV2V3SecondTermN`. -/
noncomputable def SepticD8CrossV2V3SecondTerm (a b : 𝔸) (i : Fin 87) : 𝔸 :=
  SepticD8CrossV2V3SecondTermN (𝕂 := 𝕂) a b i.val

-- The explicit second-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8CrossV2V3Second_explicit_eq_sum (a b : 𝔸) :
    (-44 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b) +
      (44 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (-96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (-4 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (24 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (18 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (-36 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b) +
      (-45 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (50 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b) +
      (50 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (240 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (-286 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-16 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-128 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b) +
      (12 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (-32 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b) +
      (-30 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (-240 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (84 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (-88 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (190 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (304 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (12 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b) +
      (-60 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (-76 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b) +
      (-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (-32 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b) +
      (-24 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (7 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (-24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (290 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * b) +
      (-364 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (-224 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (-96 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * b) +
      (126 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-304 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (576 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (-44 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-14 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (128 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b) +
      (-156 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (-56 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (-48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (28 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (32 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b) +
      (-8 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (36 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b) +
      (-106 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (90 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * b) +
      (152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a) +
      (80 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * b) +
      (-20 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (88 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (-376 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (-144 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * b) +
      (72 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a) +
      (16 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (92 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (144 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * b) +
      (-36 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (-96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a) +
      (-48 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b) +
      (-4 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (-80 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * b) +
      (60 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a) +
      (-24 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b) +
      (32 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (32 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b) +
      (-40 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a) =
      ∑ i : Fin 87, SepticD8CrossV2V3SecondTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8CrossV2V3SecondTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8CrossV2V3SecondTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8CrossV2V3SecondTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8CrossV2V3SecondTerm a b i‖ ≤ (576/1105920) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8CrossV2V3SecondTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 87, ‖SepticD8CrossV2V3SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (576 / 1105920 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-44 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-44 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b a s ha hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b b s ha hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(44 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (44 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a b s ha hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b a s ha hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-4 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a b s ha hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b a s ha hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(18 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (18 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b a s hb ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-36 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b b s hb ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-45 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-45 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a a s hb ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a b s hb ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(50 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (50 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b b s hb ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(50 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (50 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a a s hb ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(240 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (240 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a b s hb ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-286 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-286 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b b s hb ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-128 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-128 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a b s hb ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(12 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b a s hb ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b b s hb ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-30 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-30 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a a s hb ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-240 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-240 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a b s hb ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(84 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (84 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b a s hb ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-88 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-88 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b b s hb ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(190 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (190 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(304 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (304 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a b s hb ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(12 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b a s hb ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b b s hb ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-60 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-60 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-76 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-76 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b a s hb ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b b s hb ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a a s hb ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a b s hb ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b a s hb ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(7 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (7 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a a s hb ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a b s hb ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(290 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (290 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b b s hb ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-364 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-364 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-224 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b b s hb ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(126 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (126 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-304 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-304 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a b s hb ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(576 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (576 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-44 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-44 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b a s hb ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-14 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-14 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(128 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (128 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a b s hb ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-156 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-156 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b a s hb ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-56 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-56 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b a s hb ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(28 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (28 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a b s hb ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a a s hb ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(36 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a b s hb hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-106 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-106 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(90 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (90 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a b s hb hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (152 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b a s hb hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(80 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b b s hb hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-20 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(88 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (88 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a b s hb hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-376 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-376 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-144 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-144 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b b s hb hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(72 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (72 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b a s hb hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a b s hb hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(92 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (92 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b a s hb hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(144 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (144 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b b s hb hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-36 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b a s hb hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a b s hb hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b a s hb hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a b s hb hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-4 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b a s hb hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(-80 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b b s hb hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(60 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (60 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a a s hb hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a b s hb hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b a s hb hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a a s hb hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a b s hb hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b a s hb hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a b s hb hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b a s hb hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)‖ ≤ (576 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (576 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a a s hb hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨_ + 87, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the second half.
theorem norm_SepticD8CrossV2V3SecondSum_le (a b : 𝔸) :
    ‖∑ i : Fin 87, SepticD8CrossV2V3SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (87 * 576 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 87, SepticD8CrossV2V3SecondTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 87, ‖SepticD8CrossV2V3SecondTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 87, (576 / 1105920 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8CrossV2V3SecondTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 87 * ((576 / 1105920 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (87 * 576 / 1105920 : ℝ) * s^8 := by ring

-- Split `septic_d8_cross_V2_V3_poly` into two explicit halves.
set_option maxHeartbeats 16000000 in
theorem septic_d8_cross_V2_V3_poly_split (a b : 𝔸) :
    septic_d8_cross_V2_V3_poly 𝕂 a b =
    ((-7 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (7 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (30 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (-25 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (-5 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (14 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-14 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-50 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (30 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (20 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (20 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-126 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (86 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (24 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (60 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (-50 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (10 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (4 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (45 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (-30 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (-90 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (364 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (-154 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (-60 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (-20 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (-190 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (30 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (10 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a) +
      (56 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (-44 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (5 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (-20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (70 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (-72 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-10 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a) +
      (44 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (64 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-10 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (-32 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (-18 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (106 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (30 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (-290 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (46 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (4 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-30 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (-84 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (310 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (-92 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (-70 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (156 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (44 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (25 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (286 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (-310 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (376 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (-30 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (-576 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-64 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (-32 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (50 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (76 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (32 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-7 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (-50 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-46 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (-152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b) +
      (154 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (224 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b) +
      (-86 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (64 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b) +
      (-64 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (-80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (14 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-12 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b)) +
    ((-44 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b) +
      (44 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (-96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (-4 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (24 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (18 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (-36 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b) +
      (-45 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (50 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b) +
      (50 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (240 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (-286 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-16 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-128 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b) +
      (12 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (-32 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b) +
      (-30 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (-240 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (84 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (-88 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (190 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (304 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (12 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b) +
      (-60 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (-76 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b) +
      (-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (-32 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b) +
      (-24 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (7 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (-24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (290 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * b) +
      (-364 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (-224 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (-96 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * b) +
      (126 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-304 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (576 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (-44 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-14 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (128 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b) +
      (-156 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (-56 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (-48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (28 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (32 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b) +
      (-8 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (36 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b) +
      (-106 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (90 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * b) +
      (152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a) +
      (80 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * b) +
      (-20 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (88 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (-376 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (-144 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * b) +
      (72 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a) +
      (16 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (92 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (144 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * b) +
      (-36 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (-96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a) +
      (-48 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b) +
      (-4 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (-80 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * b) +
      (60 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a) +
      (-24 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b) +
      (32 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (32 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b) +
      (-40 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)) := by
  unfold septic_d8_cross_V2_V3_poly
  abel

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_cross_V2_V3_poly`**:
`‖septic_d8_cross_V2_V3_poly(a,b)‖ ≤ (100224/1105920) · (‖a‖+‖b‖)⁸`.

174 explicit deg-8 terms (split 87/87), max |numerator| = 576, LCM = 1105920.
Uses the **split-half** Finset.sum approach: `≤ ‖first‖ + ‖second‖`. -/
theorem norm_septic_d8_cross_V2_V3_poly_le (a b : 𝔸) :
    ‖septic_d8_cross_V2_V3_poly 𝕂 a b‖ ≤ (100224 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hs8_nn : 0 ≤ s ^ 8 := pow_nonneg hs_nn 8
  rw [septic_d8_cross_V2_V3_poly_split,
      SepticD8CrossV2V3First_explicit_eq_sum,
      SepticD8CrossV2V3Second_explicit_eq_sum]
  calc ‖(∑ i : Fin 87, SepticD8CrossV2V3FirstTerm (𝕂 := 𝕂) a b i) + (∑ i : Fin 87, SepticD8CrossV2V3SecondTerm (𝕂 := 𝕂) a b i)‖
      ≤ ‖∑ i : Fin 87, SepticD8CrossV2V3FirstTerm (𝕂 := 𝕂) a b i‖ +
          ‖∑ i : Fin 87, SepticD8CrossV2V3SecondTerm (𝕂 := 𝕂) a b i‖ := norm_add_le _ _
    _ ≤ (87 * 576 / 1105920 : ℝ) * s^8 +
          (87 * 576 / 1105920 : ℝ) * s^8 :=
        add_le_add (norm_SepticD8CrossV2V3FirstSum_le a b) (norm_SepticD8CrossV2V3SecondSum_le a b)
    _ = (100224 / 1105920 : ℝ) * s^8 := by ring

/-! ### Phase 3: d=8 Cross V₂·V₃ C_5 specialization (bilinear framework) -/

set_option maxHeartbeats 4000000000 in
/-- **Cross specialization identity**: `bch_quintic_term_bilin_diff` at
`(x = ½a+b, V = ¼(ab−ba), W = bch_cubic_term(½a,b), y = ½a)` equals
`septic_d8_cross_V2_V3_poly(a, b)`. CAS-verified deg-8 {a,b}-identity (174 terms). -/
theorem septic_d8_cross_V2_V3_poly_eq_bilin_diff (a b : 𝔸) :
    septic_d8_cross_V2_V3_poly 𝕂 a b =
      bch_quintic_term_bilin_diff 𝕂 ((2 : 𝕂)⁻¹ • a + b)
        ((4 : 𝕂)⁻¹ • (a * b - b * a))
        (bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) := by
  unfold septic_d8_cross_V2_V3_poly bch_quintic_term_bilin_diff bch_cubic_term
  simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc,
    neg_mul, mul_neg, neg_neg, sub_neg_eq_add, neg_smul]
  match_scalars <;> ring

set_option maxHeartbeats 64000000 in
/-- **Cross residual identity**: the mixed second difference of `bch_quintic_term`
at the Cross specialization, minus `septic_d8_cross_V2_V3_poly`, equals the
specialized `bch_quintic_term_mixed2_remainder`. -/
theorem septic_d8_cross_V2_V3_residual_eq_mixed2 (a b : 𝔸) :
    bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + (4 : 𝕂)⁻¹ • (a * b - b * a)
        + bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
    bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + (4 : 𝕂)⁻¹ • (a * b - b * a)) ((2 : 𝕂)⁻¹ • a) -
    bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) +
    bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) -
    septic_d8_cross_V2_V3_poly 𝕂 a b =
      bch_quintic_term_mixed2_remainder 𝕂 ((2 : 𝕂)⁻¹ • a + b)
        ((4 : 𝕂)⁻¹ • (a * b - b * a))
        (bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) := by
  have h_decomp := bch_quintic_term_bilin_decomp (𝕂 := 𝕂)
    ((2 : 𝕂)⁻¹ • a + b) ((4 : 𝕂)⁻¹ • (a * b - b * a))
    (bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a)
  rw [septic_d8_cross_V2_V3_poly_eq_bilin_diff]
  linear_combination (norm := abel) h_decomp

set_option maxHeartbeats 64000000 in
/-- **d=8 Cross V₂·V₃ C_5 residual norm bound** via the bilinear (mixed
second-difference) framework. `‖residual‖ ≤ 2000·s⁹` for `s = ‖a‖+‖b‖ ≤ 1`.

Bound chain: Phase 2 gives `‖mixed2_remainder(x,V,W,y)‖ ≤ (4488/720)·‖V‖·‖W‖·
(‖V‖+‖W‖)·M²`, M = ‖x‖+‖V‖+‖W‖+‖y‖. At (V=V₂ deg2, W=V₃ deg3):
‖V₂‖ ≤ s²/2, ‖V₃‖ ≤ 27s³/8, ‖x‖ ≤ 3s/2, ‖y‖ ≤ s/2 → M ≤ 6s,
(‖V₂‖+‖V₃‖) ≤ 31s²/8. Product ≈ 1467·s⁹ ≤ 2000·s⁹. -/
theorem norm_septic_d8_cross_V2_V3_residual_le (a b : 𝔸)
    (hab : ‖a‖ + ‖b‖ ≤ 1) :
    ‖bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + (4 : 𝕂)⁻¹ • (a * b - b * a)
        + bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
     bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + (4 : 𝕂)⁻¹ • (a * b - b * a)) ((2 : 𝕂)⁻¹ • a) -
     bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) +
     bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) -
     septic_d8_cross_V2_V3_poly 𝕂 a b‖ ≤ 2000 * (‖a‖ + ‖b‖) ^ 9 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  have hs1 : s ≤ 1 := hab
  rw [septic_d8_cross_V2_V3_residual_eq_mixed2]
  set x : 𝔸 := (2 : 𝕂)⁻¹ • a + b with hx_def
  set V2 : 𝔸 := (4 : 𝕂)⁻¹ • (a * b - b * a) with hV2_def
  set V3 : 𝔸 := bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b with hV3_def
  set y : 𝔸 := (2 : 𝕂)⁻¹ • a with hy_def
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by rw [norm_inv, RCLike.norm_ofNat]
  have h_quarter_norm : ‖(4 : 𝕂)⁻¹‖ = (4 : ℝ)⁻¹ := by rw [norm_inv, RCLike.norm_ofNat]
  have hhalf_a : ‖((2 : 𝕂)⁻¹ • a)‖ ≤ s / 2 := by
    calc ‖((2 : 𝕂)⁻¹ • a)‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := norm_smul_le _ _
      _ = (2 : ℝ)⁻¹ * ‖a‖ := by rw [h_half_norm]
      _ ≤ (2 : ℝ)⁻¹ * s := by gcongr
      _ = s / 2 := by ring
  have hy : ‖y‖ ≤ s / 2 := hhalf_a
  have hx : ‖x‖ ≤ 3 * s / 2 := by
    calc ‖x‖ = ‖(2 : 𝕂)⁻¹ • a + b‖ := by rw [hx_def]
      _ ≤ ‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖ := norm_add_le _ _
      _ ≤ s / 2 + s := by linarith
      _ = 3 * s / 2 := by ring
  have hV2 : ‖V2‖ ≤ s ^ 2 / 2 := by
    have h1 : ‖a * b‖ ≤ s * s := le_trans (norm_mul_le _ _) (by gcongr)
    have h2 : ‖b * a‖ ≤ s * s := le_trans (norm_mul_le _ _) (by gcongr)
    have hcomm : ‖a * b - b * a‖ ≤ 2 * s ^ 2 := by
      calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
        _ ≤ s * s + s * s := by linarith
        _ = 2 * s ^ 2 := by ring
    calc ‖V2‖ = ‖(4 : 𝕂)⁻¹ • (a * b - b * a)‖ := by rw [hV2_def]
      _ ≤ ‖(4 : 𝕂)⁻¹‖ * ‖a * b - b * a‖ := norm_smul_le _ _
      _ = (4 : ℝ)⁻¹ * ‖a * b - b * a‖ := by rw [h_quarter_norm]
      _ ≤ (4 : ℝ)⁻¹ * (2 * s ^ 2) := by gcongr
      _ = s ^ 2 / 2 := by ring
  have hV3 : ‖V3‖ ≤ (27 / 8) * s ^ 3 := by
    have h1 : ‖V3‖ ≤ (‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖) ^ 3 := by
      rw [hV3_def]; exact norm_bch_cubic_term_le _ _
    have h2 : ‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖ ≤ 3 * s / 2 := by linarith
    have h2_nn : 0 ≤ ‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖ := by positivity
    calc ‖V3‖ ≤ (‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖) ^ 3 := h1
      _ ≤ (3 * s / 2) ^ 3 := by gcongr
      _ = (27 / 8) * s ^ 3 := by ring
  have h_phase2 := norm_bch_quintic_term_mixed2_remainder_le (𝕂 := 𝕂) x V2 V3 y
  set M := ‖x‖ + ‖V2‖ + ‖V3‖ + ‖y‖ with hM_def
  have hM_nn : 0 ≤ M := by rw [hM_def]; positivity
  have hs2_le : s ^ 2 ≤ s := by nlinarith [hs_nn, hs1]
  have hs3_le : s ^ 3 ≤ s := by nlinarith [hs_nn, hs1]
  have hs3_le2 : s ^ 3 ≤ s ^ 2 := by nlinarith [hs_nn, hs1]
  have hV2' : ‖V2‖ ≤ s / 2 := by nlinarith [hV2, hs2_le]
  have hV3' : ‖V3‖ ≤ (27 / 8) * s := by nlinarith [hV3, hs3_le]
  have hV3_s2 : ‖V3‖ ≤ (27 / 8) * s ^ 2 := by nlinarith [hV3, hs3_le2]
  have hM_le : M ≤ 6 * s := by rw [hM_def]; linarith [hx, hV2', hV3', hy]
  have hM2 : M ^ 2 ≤ 36 * s ^ 2 := by
    calc M ^ 2 ≤ (6 * s) ^ 2 := by apply pow_le_pow_left₀ hM_nn hM_le
      _ = 36 * s ^ 2 := by ring
  have hsum : ‖V2‖ + ‖V3‖ ≤ (31 / 8) * s ^ 2 := by linarith [hV2, hV3_s2]
  have hV2_nn : 0 ≤ ‖V2‖ := norm_nonneg _
  have hV3_nn : 0 ≤ ‖V3‖ := norm_nonneg _
  have hM2_nn : 0 ≤ M ^ 2 := by positivity
  have hs9_nn : 0 ≤ s ^ 9 := by positivity
  calc ‖bch_quintic_term_mixed2_remainder 𝕂 x V2 V3 y‖
      ≤ (4488 / 720 : ℝ) * (‖V2‖ * ‖V3‖ * (‖V2‖ + ‖V3‖) *
          (‖x‖ + ‖V2‖ + ‖V3‖ + ‖y‖) ^ 2) := h_phase2
    _ = (4488 / 720 : ℝ) * (‖V2‖ * ‖V3‖ * (‖V2‖ + ‖V3‖) * M ^ 2) := by rw [hM_def]
    _ ≤ (4488 / 720 : ℝ) * ((s ^ 2 / 2) * ((27 / 8) * s ^ 3) *
          ((31 / 8) * s ^ 2) * (36 * s ^ 2)) := by gcongr
    _ = (469557 / 320 : ℝ) * s ^ 9 := by ring
    _ ≤ 2000 * s ^ 9 := by nlinarith [hs9_nn]

/-! ### Joint C₃–C₇ bookkeeping for the septic cancellation

The two perturbation polynomials are now regrouped by the BCH homogeneous
term from which each substitution piece originates.  This is the algebraic
interface needed by the final joint C+D+E+F estimate: rather than bounding
the degree-7 and degree-8 perturbation polynomials separately, each `Ck`
group will be cancelled against the corresponding full `bch_*_term` shift.

The grouping is CAS-verified by
`scripts/verify_d7_C_k_diff_matching.py` and
`scripts/verify_d8_C_k_diff_matching.py`. -/

noncomputable def septic_d7_C3_poly (a b : 𝔸) : 𝔸 :=
  septic_d7_P5_poly 𝕂 a b + septic_d7_cross_V2_V4_poly 𝕂 a b +
    septic_d7_P3_C3_quad_poly 𝕂 a b

noncomputable def septic_d7_C4_poly (a b : 𝔸) : 𝔸 :=
  septic_d7_P4_poly 𝕂 a b + septic_d7_cross_V2_V3_poly 𝕂 a b

noncomputable def septic_d7_C5_poly (a b : 𝔸) : 𝔸 :=
  septic_d7_P3_C5_lin_poly 𝕂 a b + septic_d7_P2_C5_quad_poly 𝕂 a b

noncomputable def septic_d7_C6_poly (a b : 𝔸) : 𝔸 :=
  septic_d7_P2_C6_lin_poly 𝕂 a b

/-- The degree-7 perturbation polynomial, grouped by its `C₃`, `C₄`, `C₅`,
and `C₆` origins. -/
theorem septic_d7_perturbation_poly_by_C_decomp (a b : 𝔸) :
    septic_d7_perturbation_poly 𝕂 a b =
      septic_d7_C3_poly (𝕂 := 𝕂) a b + septic_d7_C4_poly (𝕂 := 𝕂) a b +
      septic_d7_C5_poly (𝕂 := 𝕂) a b + septic_d7_C6_poly (𝕂 := 𝕂) a b := by
  rw [septic_d7_perturbation_poly_full_pieces_decomp]
  unfold septic_d7_C3_poly septic_d7_C4_poly septic_d7_C5_poly septic_d7_C6_poly
  abel

noncomputable def septic_d8_C3_poly (a b : 𝔸) : 𝔸 :=
  septic_d8_P6_poly 𝕂 a b + septic_d8_cross_V2_V5_poly 𝕂 a b +
    septic_d8_cross_V3_V4_poly 𝕂 a b

noncomputable def septic_d8_C4_poly (a b : 𝔸) : 𝔸 :=
  septic_d8_P5_poly 𝕂 a b + septic_d8_cross_V2_V4_poly 𝕂 a b +
    septic_d8_P3_C4_quad_poly 𝕂 a b

noncomputable def septic_d8_C5_poly (a b : 𝔸) : 𝔸 :=
  septic_d8_P4_poly 𝕂 a b + septic_d8_cross_V2_V3_poly 𝕂 a b +
    septic_d8_P2_C5_cubic_poly 𝕂 a b

noncomputable def septic_d8_C6_poly (a b : 𝔸) : 𝔸 :=
  septic_d8_P3_C6_lin_poly 𝕂 a b + septic_d8_P2_C6_quad_poly 𝕂 a b

noncomputable def septic_d8_C7_poly (a b : 𝔸) : 𝔸 :=
  septic_d8_P2_C7_lin_poly 𝕂 a b

/-- The degree-8 perturbation polynomial, grouped by its `C₃` through `C₇`
origins. -/
theorem septic_d8_perturbation_poly_by_C_decomp (a b : 𝔸) :
    septic_d8_perturbation_poly 𝕂 a b =
      septic_d8_C3_poly (𝕂 := 𝕂) a b + septic_d8_C4_poly (𝕂 := 𝕂) a b +
      septic_d8_C5_poly (𝕂 := 𝕂) a b + septic_d8_C6_poly (𝕂 := 𝕂) a b +
      septic_d8_C7_poly (𝕂 := 𝕂) a b := by
  rw [septic_d8_perturbation_poly_pieces_decomp,
      septic_d8_P3_pieces_decomp, septic_d8_P2_pieces_decomp]
  unfold septic_d8_C3_poly septic_d8_C4_poly septic_d8_C5_poly
    septic_d8_C6_poly septic_d8_C7_poly
  abel

/-! The exact joint expression used by the final analytic estimate.  Keeping
this as a named definition avoids repeating the 15 Group C/D/E/F summands in
the norm proof. -/

noncomputable def septic_group_CD_expr (a b : 𝔸) : 𝔸 :=
  let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
  let z := bch (𝕂 := 𝕂) a' b
  let DC_a : 𝔸 := a * (a * b - b * a) - (a * b - b * a) * a
  (bch_cubic_term 𝕂 z a' - bch_cubic_term 𝕂 (a' + b) a' -
      -((96 : 𝕂)⁻¹ • (b * DC_a - DC_a * b))) +
    (bch_quartic_term 𝕂 z a' - bch_quartic_term 𝕂 (a' + b) a') +
    (2 : 𝕂)⁻¹ • (bch_quartic_term 𝕂 a' b * a' - a' * bch_quartic_term 𝕂 a' b) +
    -symmetric_bch_quintic_correction_poly 𝕂 a b +
    (2 : 𝕂)⁻¹ • (bch_quintic_term 𝕂 a' b * a' - a' * bch_quintic_term 𝕂 a' b) +
    bch_sextic_term 𝕂 a' b + bch_sextic_term 𝕂 (a' + b) a' +
    (bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 (a' + b) a')

noncomputable def septic_group_AB_expr (a b : 𝔸) : 𝔸 :=
  let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
  let z := bch (𝕂 := 𝕂) a' b
  let R₁ := z - (a' + b) - (2 : 𝕂)⁻¹ • (a' * b - b * a') -
    bch_cubic_term 𝕂 a' b - bch_quartic_term 𝕂 a' b -
    bch_quintic_term 𝕂 a' b - bch_sextic_term 𝕂 a' b -
    bch_septic_term 𝕂 a' b - bch_octic_term 𝕂 a' b
  let R₂ := bch (𝕂 := 𝕂) z a' - (z + a') -
    (2 : 𝕂)⁻¹ • (z * a' - a' * z) - bch_cubic_term 𝕂 z a' -
    bch_quartic_term 𝕂 z a' - bch_quintic_term 𝕂 z a' -
    bch_sextic_term 𝕂 z a' - bch_septic_term 𝕂 z a' - bch_octic_term 𝕂 z a'
  R₁ + R₂ + (2 : 𝕂)⁻¹ • (R₁ * a' - a' * R₁) +
    (2 : 𝕂)⁻¹ • (bch_octic_term 𝕂 a' b * a' - a' * bch_octic_term 𝕂 a' b) +
    (bch_octic_term 𝕂 z a' - bch_octic_term 𝕂 (a' + b) a')

noncomputable def septic_group_CDEF_expr (a b : 𝔸) : 𝔸 :=
  let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
  let z := bch (𝕂 := 𝕂) a' b
  septic_group_CD_expr (𝕂 := 𝕂) a b +
    (bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a') +
    (2 : 𝕂)⁻¹ • (bch_sextic_term 𝕂 a' b * a' - a' * bch_sextic_term 𝕂 a' b) +
    -symmetric_bch_septic_correction_poly 𝕂 a b +
    (2 : 𝕂)⁻¹ • (bch_septic_term 𝕂 a' b * a' - a' * bch_septic_term 𝕂 a' b) +
    bch_octic_term 𝕂 a' b + bch_octic_term 𝕂 (a' + b) a' +
    (bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a')

/-- **Joint C+D+E+F cancellation identity.**  The 15 non-nonic summands are
regrouped into three residuals: the old C₃–C₅ quintic block with all its
degree-7/8 pieces removed, the C₆ shift with its degree-7/8 pieces removed,
and the C₇ shift with its degree-8 piece removed.  Every residual on the
right starts in degree 9. -/
theorem septic_group_CDEF_eq_joint_residuals (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let z := bch (𝕂 := 𝕂) a' b
    septic_group_CDEF_expr (𝕂 := 𝕂) a b =
      (septic_group_CD_expr (𝕂 := 𝕂) a b -
        septic_d7_C3_poly (𝕂 := 𝕂) a b - septic_d7_C4_poly (𝕂 := 𝕂) a b -
        septic_d7_C5_poly (𝕂 := 𝕂) a b - septic_d8_C3_poly (𝕂 := 𝕂) a b -
        septic_d8_C4_poly (𝕂 := 𝕂) a b - septic_d8_C5_poly (𝕂 := 𝕂) a b) +
      ((bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a') -
        septic_d7_C6_poly (𝕂 := 𝕂) a b - septic_d8_C6_poly (𝕂 := 𝕂) a b) +
      ((bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a') -
        septic_d8_C7_poly (𝕂 := 𝕂) a b) := by
  intro a' z
  have hd7 := septic_d7_cancellation_poly_form (𝕂 := 𝕂) a b
  have hd8 := septic_d8_cancellation_poly_form (𝕂 := 𝕂) a b
  have h7 := septic_d7_perturbation_poly_by_C_decomp (𝕂 := 𝕂) a b
  have h8 := septic_d8_perturbation_poly_by_C_decomp (𝕂 := 𝕂) a b
  rw [h7] at hd7
  rw [h8] at hd8
  unfold septic_group_CDEF_expr
  simp only [show ((2 : 𝕂)⁻¹ • a : 𝔸) = a' from rfl,
    show bch (𝕂 := 𝕂) a' b = z from rfl] at hd7 hd8 ⊢
  linear_combination (norm := abel) hd7 + hd8

set_option maxHeartbeats 32000000 in
/-- **The joint `C₆` residual is `O(s⁹)`.**  The full shift is split into:

* the quartic BCH tail after `V₂ + V₃`;
* the mixed `V₂`/`V₃` second difference, controlled by `BCH.SexticMixed`;
* the already-proved cubic and quartic residuals of the `V₂` shift; and
* the already-proved single-`V₃` Taylor residual.

Thus the degree-7 `V₂` term and both degree-8 terms (`V₃` linear and
`V₂` quadratic) are removed jointly, without losing two powers by separate
triangle inequalities. -/
theorem norm_septic_C6_joint_residual_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let z := bch (𝕂 := 𝕂) a' b
    ‖(bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a') -
      septic_d7_C6_poly (𝕂 := 𝕂) a b -
      septic_d8_C6_poly (𝕂 := 𝕂) a b‖ ≤
      12000000 * (‖a‖ + ‖b‖) ^ 9 := by
  dsimp only
  set s := ‖a‖ + ‖b‖ with hs_def
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set x : 𝔸 := a' + b with hx_def
  set V2 : 𝔸 := (4 : 𝕂)⁻¹ • (a * b - b * a) with hV2_def
  set V3 : 𝔸 := bch_cubic_term 𝕂 a' b with hV3_def
  set q : 𝔸 := x + V2 + V3 with hq_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  have hs_nn : 0 ≤ s := by positivity
  have hs_lt : s < 1 / 4 := hab
  have hs_le_one : s ≤ 1 := by linarith
  have hs9_nn : (0 : ℝ) ≤ s ^ 9 := pow_nonneg hs_nn 9
  have hs2_quarter : s ^ 2 ≤ s / 4 := by
    have hgap : 0 ≤ (1 / 4 : ℝ) - s := by linarith
    nlinarith [mul_nonneg hs_nn hgap]
  have hs2_sixteenth : s ^ 2 ≤ (1 : ℝ) / 16 := by
    calc s ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 :=
          pow_le_pow_left₀ hs_nn (le_of_lt hs_lt) 2
      _ = (1 : ℝ) / 16 := by norm_num
  have hs3_sixteenth : s ^ 3 ≤ s / 16 := by
    calc s ^ 3 = s * s ^ 2 := by ring
      _ ≤ s * ((1 : ℝ) / 16) := mul_le_mul_of_nonneg_left hs2_sixteenth hs_nn
      _ = s / 16 := by ring
  have hs4_sixtyfourth : s ^ 4 ≤ s / 64 := by
    calc s ^ 4 = s ^ 3 * s := by ring
      _ ≤ (s / 16) * s := mul_le_mul_of_nonneg_right hs3_sixteenth hs_nn
      _ = s ^ 2 / 16 := by ring
      _ ≤ (s / 4) / 16 := by linarith [hs2_quarter]
      _ = s / 64 := by ring
  have hs10_le : s ^ 10 ≤ s ^ 9 :=
    pow_le_pow_of_le_one hs_nn hs_le_one (by norm_num : 9 ≤ 10)
  have ha_s : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_s : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have h_quarter_norm : ‖(4 : 𝕂)⁻¹‖ = (4 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have ha'_a : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := by
          rw [ha'_def]; exact norm_smul_le _ _
      _ = (2 : ℝ)⁻¹ * ‖a‖ := by rw [h_half_norm]
      _ = ‖a‖ / 2 := by ring
  have ha'_s : ‖a'‖ ≤ s / 2 := by nlinarith [ha'_a, ha_s]
  set s1 := ‖a'‖ + ‖b‖ with hs1_def
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs1_le : s1 ≤ s := by
    rw [hs1_def, hs_def]
    linarith [ha'_a, norm_nonneg a]
  have hx_s : ‖x‖ ≤ s := by
    calc ‖x‖ = ‖a' + b‖ := by rw [hx_def]
      _ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ = s1 := hs1_def.symm
      _ ≤ s := hs1_le
  have hV2_s2 : ‖V2‖ ≤ s ^ 2 / 2 := by
    have h1 : ‖a * b‖ ≤ s * s := le_trans (norm_mul_le a b) (by gcongr)
    have h2 : ‖b * a‖ ≤ s * s := le_trans (norm_mul_le b a) (by gcongr)
    have hcomm : ‖a * b - b * a‖ ≤ 2 * s ^ 2 := by
      calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
        _ ≤ s * s + s * s := by linarith
        _ = 2 * s ^ 2 := by ring
    rw [hV2_def]
    calc ‖(4 : 𝕂)⁻¹ • (a * b - b * a)‖
        ≤ ‖(4 : 𝕂)⁻¹‖ * ‖a * b - b * a‖ := norm_smul_le _ _
      _ = (4 : ℝ)⁻¹ * ‖a * b - b * a‖ := by rw [h_quarter_norm]
      _ ≤ (4 : ℝ)⁻¹ * (2 * s ^ 2) := by gcongr
      _ = s ^ 2 / 2 := by ring
  have hV2_s : ‖V2‖ ≤ s / 8 := by nlinarith [hV2_s2, hs2_quarter]
  have hV2_half : V2 = (2 : 𝕂)⁻¹ • (a' * b - b * a') := by
    rw [hV2_def, ha'_def]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    match_scalars <;> ring
  have hV3_s3 : ‖V3‖ ≤ s ^ 3 := by
    calc ‖V3‖ ≤ (‖a'‖ + ‖b‖) ^ 3 := by
          rw [hV3_def]; exact norm_bch_cubic_term_le _ _
      _ = s1 ^ 3 := by rw [hs1_def]
      _ ≤ s ^ 3 := pow_le_pow_left₀ hs1_nn hs1_le 3
  have hV3_s : ‖V3‖ ≤ s / 16 := le_trans hV3_s3 hs3_sixteenth
  have hq_s : ‖q‖ ≤ 19 / 16 * s := by
    calc ‖q‖ = ‖x + V2 + V3‖ := by rw [hq_def]
      _ ≤ ‖x + V2‖ + ‖V3‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖V2‖ + ‖V3‖ := by
          linarith [norm_add_le x V2]
      _ ≤ s + s / 8 + s / 16 := by linarith
      _ = 19 / 16 * s := by ring
  have hln2 : (1 : ℝ) / 4 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    linarith [real_exp_third_order_le_cube (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 : ℝ) / 4 < 5 / 6)]
  have hs1_lt_log2 : s1 < Real.log 2 := by linarith
  have hs1_le_quarter : s1 ≤ 1 / 4 := by linarith
  have hs1_sq_le : s1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hs1_nn hs1_le_quarter 2
  have hexp_le : Real.exp s1 ≤ 1 + s1 + s1 ^ 2 := by
    nlinarith [real_exp_third_order_le_cube hs1_nn (by linarith : s1 < 5 / 6)]
  have hdenom_lb : (11 : ℝ) / 16 ≤ 2 - Real.exp s1 := by
    nlinarith [hs1_sq_le]
  have hR4 : ‖z - q‖ ≤ 3200 / 11 * s ^ 4 := by
    have h := norm_bch_quartic_remainder_le (𝕂 := 𝕂) a' b hs1_lt_log2
    have hs1_fourth : s1 ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hs1_nn hs1_le 4
    rw [hz_def, hq_def, hx_def, hV3_def, hV2_half]
    calc
      ‖bch (𝕂 := 𝕂) a' b -
          (a' + b + (2 : 𝕂)⁻¹ • (a' * b - b * a') +
            bch_cubic_term 𝕂 a' b)‖ =
        ‖bch (𝕂 := 𝕂) a' b - (a' + b) -
          (2 : 𝕂)⁻¹ • (a' * b - b * a') - bch_cubic_term 𝕂 a' b‖ := by
            congr 1
            abel
      _ ≤ 200 * s1 ^ 4 / (2 - Real.exp s1) := h
      _ ≤ 200 * s ^ 4 / (11 / 16) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
          exact mul_le_mul_of_nonneg_left hs1_fourth (by norm_num)
      _ = 3200 / 11 * s ^ 4 := by ring
  have hz_s : ‖z‖ ≤ 6 * s := by
    calc ‖z‖ = ‖(z - q) + q‖ := by congr 1; abel
      _ ≤ ‖z - q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ 3200 / 11 * s ^ 4 + 19 / 16 * s := by linarith
      _ ≤ 6 * s := by nlinarith [hs4_sixtyfourth]
  have htail : ‖bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 q a'‖ ≤
      10000000 * s ^ 9 := by
    have h := norm_bch_sextic_term_diff_le (𝕂 := 𝕂) z q a'
    have hM : ‖z‖ + ‖q‖ + ‖a'‖ ≤ 8 * s := by
      linarith [hz_s, hq_s, ha'_s]
    have hM_nn : 0 ≤ ‖z‖ + ‖q‖ + ‖a'‖ := by positivity
    have hM5 : (‖z‖ + ‖q‖ + ‖a'‖) ^ 5 ≤ (8 * s) ^ 5 :=
      pow_le_pow_left₀ hM_nn hM 5
    calc ‖bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 q a'‖
        ≤ (‖z‖ + ‖q‖ + ‖a'‖) ^ 5 * ‖z - q‖ := h
      _ ≤ (8 * s) ^ 5 * (3200 / 11 * s ^ 4) := by gcongr
      _ = 104857600 / 11 * s ^ 9 := by ring
      _ ≤ 10000000 * s ^ 9 := by nlinarith [hs9_nn]
  have hMbase : ‖x‖ + ‖V2‖ + ‖V3‖ + ‖a'‖ ≤ 2 * s := by
    linarith [hx_s, hV2_s, hV3_s, ha'_s]
  have hMbase_nn : 0 ≤ ‖x‖ + ‖V2‖ + ‖V3‖ + ‖a'‖ := by positivity
  have hMbase4 : (‖x‖ + ‖V2‖ + ‖V3‖ + ‖a'‖) ^ 4 ≤ (2 * s) ^ 4 :=
    pow_le_pow_left₀ hMbase_nn hMbase 4
  have hshift : ‖bch_sextic_term_lin_diff_shift 𝕂 x V2 V3 a'‖ ≤
      50 * s ^ 9 := by
    have h := norm_bch_sextic_term_lin_diff_shift_le (𝕂 := 𝕂) x V2 V3 a'
    calc ‖bch_sextic_term_lin_diff_shift 𝕂 x V2 V3 a'‖
        ≤ (8352 / 1440 : ℝ) *
          (‖V2‖ * ‖V3‖ * (‖x‖ + ‖V2‖ + ‖V3‖ + ‖a'‖) ^ 4) := h
      _ ≤ (8352 / 1440 : ℝ) *
          ((s ^ 2 / 2) * s ^ 3 * (2 * s) ^ 4) := by gcongr
      _ = 232 / 5 * s ^ 9 := by ring
      _ ≤ 50 * s ^ 9 := by nlinarith [hs9_nn]
  have hrem1 : ‖bch_sextic_term_taylor2_remainder 𝕂 (x + V2) V3 a'‖ ≤
      40 * s ^ 9 := by
    have h := norm_bch_sextic_term_taylor2_remainder_le (𝕂 := 𝕂) (x + V2) V3 a'
    have hM : ‖x + V2‖ + ‖V3‖ + ‖a'‖ ≤ 2 * s := by
      linarith [norm_add_le x V2, hx_s, hV2_s, hV3_s, ha'_s]
    have hM_nn : 0 ≤ ‖x + V2‖ + ‖V3‖ + ‖a'‖ := by positivity
    calc ‖bch_sextic_term_taylor2_remainder 𝕂 (x + V2) V3 a'‖
        ≤ (3312 / 1440 : ℝ) * (‖x + V2‖ + ‖V3‖ + ‖a'‖) ^ 4 * ‖V3‖ ^ 2 := h
      _ ≤ (3312 / 1440 : ℝ) * (2 * s) ^ 4 * (s ^ 3) ^ 2 := by
          gcongr
      _ = 184 / 5 * s ^ 10 := by ring
      _ ≤ 40 * s ^ 9 := by nlinarith [hs10_le, hs9_nn]
  have hrem0 : ‖bch_sextic_term_taylor2_remainder 𝕂 x V3 a'‖ ≤
      40 * s ^ 9 := by
    have h := norm_bch_sextic_term_taylor2_remainder_le (𝕂 := 𝕂) x V3 a'
    have hM : ‖x‖ + ‖V3‖ + ‖a'‖ ≤ 2 * s := by
      linarith [hx_s, hV3_s, ha'_s]
    have hM_nn : 0 ≤ ‖x‖ + ‖V3‖ + ‖a'‖ := by positivity
    calc ‖bch_sextic_term_taylor2_remainder 𝕂 x V3 a'‖
        ≤ (3312 / 1440 : ℝ) * (‖x‖ + ‖V3‖ + ‖a'‖) ^ 4 * ‖V3‖ ^ 2 := h
      _ ≤ (3312 / 1440 : ℝ) * (2 * s) ^ 4 * (s ^ 3) ^ 2 := by
          gcongr
      _ = 184 / 5 * s ^ 10 := by ring
      _ ≤ 40 * s ^ 9 := by nlinarith [hs10_le, hs9_nn]
  have hmixed :
      ‖bch_sextic_term 𝕂 (x + V2 + V3) a' - bch_sextic_term 𝕂 (x + V2) a' -
        bch_sextic_term 𝕂 (x + V3) a' + bch_sextic_term 𝕂 x a'‖ ≤
        200 * s ^ 9 := by
    have h := norm_bch_sextic_term_mixed_diff_le (𝕂 := 𝕂) x V2 V3 a'
    calc
      ‖bch_sextic_term 𝕂 (x + V2 + V3) a' - bch_sextic_term 𝕂 (x + V2) a' -
          bch_sextic_term 𝕂 (x + V3) a' + bch_sextic_term 𝕂 x a'‖
          ≤ ‖bch_sextic_term_lin_diff_shift 𝕂 x V2 V3 a'‖ +
            ‖bch_sextic_term_taylor2_remainder 𝕂 (x + V2) V3 a'‖ +
            ‖bch_sextic_term_taylor2_remainder 𝕂 x V3 a'‖ := h
      _ ≤ 50 * s ^ 9 + 40 * s ^ 9 + 40 * s ^ 9 := by linarith
      _ ≤ 200 * s ^ 9 := by nlinarith [hs9_nn]
  have hcubic : ‖septic_d8_P2_C6_cubic_residual_poly 𝕂 a b‖ ≤ s ^ 9 := by
    have h := norm_septic_d8_P2_C6_cubic_residual_poly_le (𝕂 := 𝕂) a b
    rw [← hs_def] at h
    nlinarith [h, hs9_nn]
  have hquartic : ‖septic_d8_P2_C6_quartic_residual_poly 𝕂 a b‖ ≤ s ^ 9 := by
    have h := norm_septic_d8_P2_C6_quartic_residual_poly_le (𝕂 := 𝕂) a b
    rw [← hs_def] at h
    have hs10_nn : (0 : ℝ) ≤ s ^ 10 := pow_nonneg hs_nn 10
    nlinarith [h, hs10_le, hs10_nn, hs9_nn]
  have hV3res :
      ‖bch_sextic_term 𝕂 (x + V3) a' - bch_sextic_term 𝕂 x a' -
        septic_d8_P3_C6_lin_poly 𝕂 a b‖ ≤ 40000 * s ^ 9 := by
    simpa [hx_def, hV3_def, ha'_def, hs_def] using
      (norm_septic_d8_P3_C6_residual_le (𝕂 := 𝕂) a b hs_le_one)
  have hV2decomp :
      bch_sextic_term 𝕂 (x + V2) a' - bch_sextic_term 𝕂 x a' =
        septic_d7_P2_C6_lin_poly 𝕂 a b + septic_d8_P2_C6_quad_poly 𝕂 a b +
        septic_d8_P2_C6_cubic_residual_poly 𝕂 a b +
        septic_d8_P2_C6_quartic_residual_poly 𝕂 a b := by
    simpa [hx_def, hV2_def, ha'_def] using
      (bch_sextic_term_V2_shift_decomp (𝕂 := 𝕂) a b)
  have hinner_eq :
      (bch_sextic_term 𝕂 q a' - bch_sextic_term 𝕂 x a') -
          septic_d7_C6_poly (𝕂 := 𝕂) a b - septic_d8_C6_poly (𝕂 := 𝕂) a b =
        (bch_sextic_term 𝕂 (x + V2 + V3) a' - bch_sextic_term 𝕂 (x + V2) a' -
          bch_sextic_term 𝕂 (x + V3) a' + bch_sextic_term 𝕂 x a') +
        septic_d8_P2_C6_cubic_residual_poly 𝕂 a b +
        septic_d8_P2_C6_quartic_residual_poly 𝕂 a b +
        (bch_sextic_term 𝕂 (x + V3) a' - bch_sextic_term 𝕂 x a' -
          septic_d8_P3_C6_lin_poly 𝕂 a b) := by
    rw [hq_def]
    unfold septic_d7_C6_poly septic_d8_C6_poly
    linear_combination (norm := abel) hV2decomp
  have hinner :
      ‖(bch_sextic_term 𝕂 q a' - bch_sextic_term 𝕂 x a') -
        septic_d7_C6_poly (𝕂 := 𝕂) a b - septic_d8_C6_poly (𝕂 := 𝕂) a b‖ ≤
        50000 * s ^ 9 := by
    rw [hinner_eq]
    let Mx := bch_sextic_term 𝕂 (x + V2 + V3) a' -
      bch_sextic_term 𝕂 (x + V2) a' - bch_sextic_term 𝕂 (x + V3) a' +
      bch_sextic_term 𝕂 x a'
    let C := septic_d8_P2_C6_cubic_residual_poly 𝕂 a b
    let Q := septic_d8_P2_C6_quartic_residual_poly 𝕂 a b
    let R := bch_sextic_term 𝕂 (x + V3) a' - bch_sextic_term 𝕂 x a' -
      septic_d8_P3_C6_lin_poly 𝕂 a b
    have htri : ‖Mx + C + Q + R‖ ≤ ‖Mx‖ + ‖C‖ + ‖Q‖ + ‖R‖ := by
      calc ‖Mx + C + Q + R‖ ≤ ‖Mx + C + Q‖ + ‖R‖ := norm_add_le _ _
        _ ≤ ‖Mx + C‖ + ‖Q‖ + ‖R‖ := by
            linarith [norm_add_le (Mx + C) Q]
        _ ≤ ‖Mx‖ + ‖C‖ + ‖Q‖ + ‖R‖ := by
            linarith [norm_add_le Mx C]
    change ‖Mx + C + Q + R‖ ≤ _
    calc ‖Mx + C + Q + R‖ ≤ ‖Mx‖ + ‖C‖ + ‖Q‖ + ‖R‖ := htri
      _ ≤ 200 * s ^ 9 + s ^ 9 + s ^ 9 + 40000 * s ^ 9 := by
          dsimp only [Mx, C, Q, R]
          linarith [hmixed, hcubic, hquartic, hV3res]
      _ ≤ 50000 * s ^ 9 := by nlinarith [hs9_nn]
  calc
    ‖(bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 x a') -
        septic_d7_C6_poly (𝕂 := 𝕂) a b - septic_d8_C6_poly (𝕂 := 𝕂) a b‖ =
      ‖(bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 q a') +
        ((bch_sextic_term 𝕂 q a' - bch_sextic_term 𝕂 x a') -
          septic_d7_C6_poly (𝕂 := 𝕂) a b -
          septic_d8_C6_poly (𝕂 := 𝕂) a b)‖ := by congr 1; abel
    _ ≤ ‖bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 q a'‖ +
        ‖(bch_sextic_term 𝕂 q a' - bch_sextic_term 𝕂 x a') -
          septic_d7_C6_poly (𝕂 := 𝕂) a b -
          septic_d8_C6_poly (𝕂 := 𝕂) a b‖ := norm_add_le _ _
    _ ≤ 10000000 * s ^ 9 + 50000 * s ^ 9 := by linarith
    _ ≤ 12000000 * s ^ 9 := by nlinarith [hs9_nn]

set_option maxHeartbeats 16000000 in
/-- **The joint `C₇` residual is genuinely `O(s⁹)`.**  Split the full
`C₇` shift at the quadratic BCH correction `V₂ = ½[a',b]`.  The inner
piece is the already-proved single-`V₂` Taylor residual, while the outer
piece is controlled by the septic Lipschitz estimate and the cubic BCH
remainder `bch(a',b) - (a'+b) - ½[a',b]`. -/
theorem norm_septic_C7_joint_residual_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸)
    (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let z := bch (𝕂 := 𝕂) a' b
    ‖(bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a') -
      septic_d8_C7_poly (𝕂 := 𝕂) a b‖ ≤
      2000000 * (‖a‖ + ‖b‖) ^ 9 := by
  dsimp only
  set s := ‖a‖ + ‖b‖ with hs_def
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set x : 𝔸 := a' + b with hx_def
  set V2 : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a') with hV2_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  have hs_nn : 0 ≤ s := by positivity
  have hs_lt : s < 1 / 4 := hab
  have hs_le_one : s ≤ 1 := by linarith
  have hs2_quarter : s ^ 2 ≤ s / 4 := by
    have hgap : 0 ≤ (1 / 4 : ℝ) - s := by linarith
    nlinarith [mul_nonneg hs_nn hgap]
  have hs2_le : s ^ 2 ≤ s := by nlinarith [hs2_quarter]
  have hs9_nn : (0 : ℝ) ≤ s ^ 9 := pow_nonneg hs_nn 9
  have ha_s : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_s : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have h_quarter_norm : ‖(4 : 𝕂)⁻¹‖ = (4 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have ha'_a : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := by
          rw [ha'_def]; exact norm_smul_le _ _
      _ = (2 : ℝ)⁻¹ * ‖a‖ := by rw [h_half_norm]
      _ = ‖a‖ / 2 := by ring
  have ha'_s : ‖a'‖ ≤ s / 2 := by
    calc ‖a'‖ ≤ ‖a‖ / 2 := ha'_a
      _ ≤ (2 : ℝ)⁻¹ * s := by nlinarith [ha_s]
      _ = s / 2 := by ring
  have hx_s : ‖x‖ ≤ 3 / 2 * s := by
    calc ‖x‖ = ‖a' + b‖ := by rw [hx_def]
      _ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ ≤ s / 2 + s := by linarith
      _ = 3 / 2 * s := by ring
  have hV2_eq : V2 = (4 : 𝕂)⁻¹ • (a * b - b * a) := by
    rw [hV2_def, ha'_def]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    match_scalars <;> ring
  have hV2_s2 : ‖V2‖ ≤ s ^ 2 / 2 := by
    have h1 : ‖a * b‖ ≤ s * s := le_trans (norm_mul_le a b) (by gcongr)
    have h2 : ‖b * a‖ ≤ s * s := le_trans (norm_mul_le b a) (by gcongr)
    have hcomm : ‖a * b - b * a‖ ≤ 2 * s ^ 2 := by
      calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
        _ ≤ s * s + s * s := by linarith
        _ = 2 * s ^ 2 := by ring
    rw [hV2_eq]
    calc ‖(4 : 𝕂)⁻¹ • (a * b - b * a)‖
        ≤ ‖(4 : 𝕂)⁻¹‖ * ‖a * b - b * a‖ := norm_smul_le _ _
      _ = (4 : ℝ)⁻¹ * ‖a * b - b * a‖ := by rw [h_quarter_norm]
      _ ≤ (4 : ℝ)⁻¹ * (2 * s ^ 2) := by gcongr
      _ = s ^ 2 / 2 := by ring
  have hxV2_s : ‖x + V2‖ ≤ 2 * s := by
    calc ‖x + V2‖ ≤ ‖x‖ + ‖V2‖ := norm_add_le _ _
      _ ≤ 3 / 2 * s + s ^ 2 / 2 := by linarith
      _ ≤ 2 * s := by linarith
  set s1 := ‖a'‖ + ‖b‖ with hs1_def
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs1_le : s1 ≤ s := by
    rw [hs1_def, hs_def]
    linarith [ha'_a, norm_nonneg a]
  have hln2 : (1 : ℝ) / 4 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    linarith [real_exp_third_order_le_cube (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 : ℝ) / 4 < 5 / 6)]
  have hs1_lt_log2 : s1 < Real.log 2 := by linarith
  have hs1_le_quarter : s1 ≤ 1 / 4 := by linarith
  have hs1_sq_le : s1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hs1_nn hs1_le_quarter 2
  have hexp_le : Real.exp s1 ≤ 1 + s1 + s1 ^ 2 := by
    nlinarith [real_exp_third_order_le_cube hs1_nn (by linarith : s1 < 5 / 6)]
  have hdenom_lb : (11 : ℝ) / 16 ≤ 2 - Real.exp s1 := by
    nlinarith [hs1_sq_le]
  have hdenom_pos : 0 < 2 - Real.exp s1 := by linarith
  have hR3 : ‖z - (x + V2)‖ ≤ 160 / 11 * s ^ 3 := by
    have h := norm_bch_sub_add_sub_bracket_le (𝕂 := 𝕂) a' b hs1_lt_log2
    have hs1_cube : s1 ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hs1_nn hs1_le 3
    rw [hz_def, hx_def, hV2_def]
    calc
      ‖bch (𝕂 := 𝕂) a' b - (a' + b + (2 : 𝕂)⁻¹ • (a' * b - b * a'))‖ =
          ‖bch (𝕂 := 𝕂) a' b - (a' + b) -
            (2 : 𝕂)⁻¹ • (a' * b - b * a')‖ := by congr 1; abel
      _ ≤ 10 * s1 ^ 3 / (2 - Real.exp s1) := h
      _ ≤ 10 * s ^ 3 / (11 / 16) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
          exact mul_le_mul_of_nonneg_left hs1_cube (by norm_num)
      _ = 160 / 11 * s ^ 3 := by ring
  have hz_s : ‖z‖ ≤ 23 / 11 * s := by
    have hW := norm_bch_sub_add_le (𝕂 := 𝕂) a' b hs1_lt_log2
    have hx_s_sharp : ‖x‖ ≤ s := by
      calc ‖x‖ = ‖a' + b‖ := by rw [hx_def]
        _ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
        _ = s1 := hs1_def.symm
        _ ≤ s := hs1_le
    have hW_s2 : ‖z - x‖ ≤ 48 / 11 * s ^ 2 := by
      rw [hz_def, hx_def]
      calc ‖bch (𝕂 := 𝕂) a' b - (a' + b)‖
          ≤ 3 * s1 ^ 2 / (2 - Real.exp s1) := hW
        _ ≤ 3 * s ^ 2 / (11 / 16) := by
            apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hs1_nn hs1_le 2) (by norm_num)
        _ = 48 / 11 * s ^ 2 := by ring
    calc ‖z‖ = ‖(z - x) + x‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 48 / 11 * s ^ 2 + s := by linarith
      _ ≤ 23 / 11 * s := by nlinarith [hs2_quarter]
  have hM : ‖z‖ + ‖x + V2‖ + ‖a'‖ ≤ 5 * s := by
    linarith [hz_s, hxV2_s, ha'_s]
  have hM_nn : 0 ≤ ‖z‖ + ‖x + V2‖ + ‖a'‖ := by positivity
  have htail :
      ‖bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (x + V2) a'‖ ≤
        1700000 * s ^ 9 := by
    have h := norm_bch_septic_term_diff_le (𝕂 := 𝕂) z (x + V2) a'
    have hM6 : (‖z‖ + ‖x + V2‖ + ‖a'‖) ^ 6 ≤ (5 * s) ^ 6 :=
      pow_le_pow_left₀ hM_nn hM 6
    calc
      ‖bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (x + V2) a'‖
          ≤ 7 * (‖z‖ + ‖x + V2‖ + ‖a'‖) ^ 6 * ‖z - (x + V2)‖ := h
      _ ≤ 7 * (5 * s) ^ 6 * (160 / 11 * s ^ 3) := by gcongr
      _ ≤ 1700000 * s ^ 9 := by nlinarith [hs9_nn]
  have hinner := norm_septic_d8_P2_C7_residual_le (𝕂 := 𝕂) a b hs_le_one
  have hinner' :
      ‖bch_septic_term 𝕂 (x + V2) a' - bch_septic_term 𝕂 x a' -
        septic_d8_C7_poly (𝕂 := 𝕂) a b‖ ≤ 300 * s ^ 9 := by
    rw [septic_d8_C7_poly, hV2_eq]
    simpa [hx_def, ha'_def, hs_def] using hinner
  calc
    ‖(bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 x a') -
        septic_d8_C7_poly (𝕂 := 𝕂) a b‖ =
      ‖(bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (x + V2) a') +
        (bch_septic_term 𝕂 (x + V2) a' - bch_septic_term 𝕂 x a' -
          septic_d8_C7_poly (𝕂 := 𝕂) a b)‖ := by congr 1; abel
    _ ≤ ‖bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (x + V2) a'‖ +
        ‖bch_septic_term 𝕂 (x + V2) a' - bch_septic_term 𝕂 x a' -
          septic_d8_C7_poly (𝕂 := 𝕂) a b‖ := norm_add_le _ _
    _ ≤ 1700000 * s ^ 9 + 300 * s ^ 9 := by linarith
    _ ≤ 2000000 * s ^ 9 := by nlinarith [hs9_nn]

set_option maxHeartbeats 64000000 in
/-- **The joint `C₅` residual is `O(s⁹)`.**  The shift is telescoped through
`V₂`, `V₃`, and `V₄`.  The pure `V₂`, `V₃`, `V₄` residuals and the
`V₂`/`V₃` mixed residual are existing proved pieces.  The only new term is
the mixed second difference between `V₂ + V₃` and `V₄`; its bilinear part
is bounded by `BCH.QuinticMixed` and its higher part by the existing mixed
Taylor estimate.  The remaining BCH tail starts in degree five. -/
theorem norm_septic_C5_joint_residual_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let z := bch (𝕂 := 𝕂) a' b
    ‖(bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 (a' + b) a') -
      septic_d8_P2_C5_lin_poly 𝕂 a b -
      septic_d7_C5_poly (𝕂 := 𝕂) a b - septic_d8_C5_poly (𝕂 := 𝕂) a b‖ ≤
      5000000 * (‖a‖ + ‖b‖) ^ 9 := by
  dsimp only
  set s := ‖a‖ + ‖b‖ with hs_def
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set x : 𝔸 := a' + b with hx_def
  set V2 : 𝔸 := (4 : 𝕂)⁻¹ • (a * b - b * a) with hV2_def
  set V3 : 𝔸 := bch_cubic_term 𝕂 a' b with hV3_def
  set V4 : 𝔸 := bch_quartic_term 𝕂 a' b with hV4_def
  set U : 𝔸 := V2 + V3 with hU_def
  set q : 𝔸 := x + U + V4 with hq_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  have hs_nn : 0 ≤ s := by positivity
  have hs_lt : s < 1 / 4 := hab
  have hs_le_one : s ≤ 1 := by linarith
  have hs9_nn : (0 : ℝ) ≤ s ^ 9 := pow_nonneg hs_nn 9
  have hs10_le : s ^ 10 ≤ s ^ 9 :=
    pow_le_pow_of_le_one hs_nn hs_le_one (by norm_num : 9 ≤ 10)
  have hs2_quarter : s ^ 2 ≤ s / 4 := by
    have hgap : 0 ≤ (1 / 4 : ℝ) - s := by linarith
    nlinarith [mul_nonneg hs_nn hgap]
  have hs2_sixteenth : s ^ 2 ≤ (1 : ℝ) / 16 := by
    calc s ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 :=
          pow_le_pow_left₀ hs_nn (le_of_lt hs_lt) 2
      _ = (1 : ℝ) / 16 := by norm_num
  have hs3_quarter : s ^ 3 ≤ s ^ 2 / 4 := by
    calc s ^ 3 = s ^ 2 * s := by ring
      _ ≤ s ^ 2 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hs_lt) (sq_nonneg s)
      _ = s ^ 2 / 4 := by ring
  have hs4_sixteenth : s ^ 4 ≤ s ^ 2 / 16 := by
    calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
      _ ≤ s ^ 2 * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hs2_sixteenth (sq_nonneg s)
      _ = s ^ 2 / 16 := by ring
  have ha_s : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_s : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have h_quarter_norm : ‖(4 : 𝕂)⁻¹‖ = (4 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have ha'_a : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := by
          rw [ha'_def]; exact norm_smul_le _ _
      _ = ‖a‖ / 2 := by rw [h_half_norm]; ring
  have ha'_s : ‖a'‖ ≤ s / 2 := by nlinarith [ha'_a, ha_s]
  set s1 := ‖a'‖ + ‖b‖ with hs1_def
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs1_le : s1 ≤ s := by
    rw [hs1_def, hs_def]
    linarith [ha'_a, norm_nonneg a]
  have hx_s : ‖x‖ ≤ s := by
    calc ‖x‖ = ‖a' + b‖ := by rw [hx_def]
      _ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ = s1 := hs1_def.symm
      _ ≤ s := hs1_le
  have hV2_s2 : ‖V2‖ ≤ s ^ 2 / 2 := by
    have h1 : ‖a * b‖ ≤ s * s := le_trans (norm_mul_le a b) (by gcongr)
    have h2 : ‖b * a‖ ≤ s * s := le_trans (norm_mul_le b a) (by gcongr)
    have hcomm : ‖a * b - b * a‖ ≤ 2 * s ^ 2 := by
      calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
        _ ≤ s * s + s * s := by linarith
        _ = 2 * s ^ 2 := by ring
    rw [hV2_def]
    calc ‖(4 : 𝕂)⁻¹ • (a * b - b * a)‖
        ≤ ‖(4 : 𝕂)⁻¹‖ * ‖a * b - b * a‖ := norm_smul_le _ _
      _ = (4 : ℝ)⁻¹ * ‖a * b - b * a‖ := by rw [h_quarter_norm]
      _ ≤ (4 : ℝ)⁻¹ * (2 * s ^ 2) := by gcongr
      _ = s ^ 2 / 2 := by ring
  have hV2_half : V2 = (2 : 𝕂)⁻¹ • (a' * b - b * a') := by
    rw [hV2_def, ha'_def]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    match_scalars <;> ring
  have hV3_s3 : ‖V3‖ ≤ s ^ 3 := by
    calc ‖V3‖ ≤ (‖a'‖ + ‖b‖) ^ 3 := by
          rw [hV3_def]; exact norm_bch_cubic_term_le _ _
      _ = s1 ^ 3 := by rw [hs1_def]
      _ ≤ s ^ 3 := pow_le_pow_left₀ hs1_nn hs1_le 3
  have hV4_s4 : ‖V4‖ ≤ s ^ 4 := by
    calc ‖V4‖ ≤ (‖a'‖ + ‖b‖) ^ 4 := by
          rw [hV4_def]; exact norm_bch_quartic_term_le _ _
      _ = s1 ^ 4 := by rw [hs1_def]
      _ ≤ s ^ 4 := pow_le_pow_left₀ hs1_nn hs1_le 4
  have hU_s2 : ‖U‖ ≤ 3 / 4 * s ^ 2 := by
    calc ‖U‖ = ‖V2 + V3‖ := by rw [hU_def]
      _ ≤ ‖V2‖ + ‖V3‖ := norm_add_le _ _
      _ ≤ s ^ 2 / 2 + s ^ 3 := by linarith
      _ ≤ 3 / 4 * s ^ 2 := by nlinarith [hs3_quarter]
  have hU4_s2 : ‖U‖ + ‖V4‖ ≤ s ^ 2 := by
    nlinarith [hU_s2, hV4_s4, hs4_sixteenth, sq_nonneg s]
  have hq_s : ‖q‖ ≤ 2 * s := by
    calc ‖q‖ = ‖x + U + V4‖ := by rw [hq_def]
      _ ≤ ‖x + U‖ + ‖V4‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖U‖ + ‖V4‖ := by linarith [norm_add_le x U]
      _ ≤ s + s ^ 2 := by linarith [hx_s, hU4_s2]
      _ ≤ 2 * s := by nlinarith [hs2_quarter]
  have hln2 : (1 : ℝ) / 4 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    linarith [real_exp_third_order_le_cube (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 : ℝ) / 4 < 5 / 6)]
  have hs1_lt_log2 : s1 < Real.log 2 := by linarith
  have hs1_le_quarter : s1 ≤ 1 / 4 := by linarith
  have hs1_sq_le : s1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hs1_nn hs1_le_quarter 2
  have hexp_le : Real.exp s1 ≤ 1 + s1 + s1 ^ 2 := by
    nlinarith [real_exp_third_order_le_cube hs1_nn (by linarith : s1 < 5 / 6)]
  have hdenom_lb : (11 : ℝ) / 16 ≤ 2 - Real.exp s1 := by
    nlinarith [hs1_sq_le]
  have hR5 : ‖z - q‖ ≤ 48000 / 11 * s ^ 5 := by
    have h := norm_bch_quintic_remainder_le (𝕂 := 𝕂) a' b hs1_lt_log2
    have hs1_fifth : s1 ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ hs1_nn hs1_le 5
    rw [hz_def, hq_def, hx_def, hU_def, hV3_def, hV4_def, hV2_half]
    calc
      ‖bch (𝕂 := 𝕂) a' b -
          (a' + b + ((2 : 𝕂)⁻¹ • (a' * b - b * a') +
            bch_cubic_term 𝕂 a' b) + bch_quartic_term 𝕂 a' b)‖ =
        ‖bch (𝕂 := 𝕂) a' b - (a' + b) -
          (2 : 𝕂)⁻¹ • (a' * b - b * a') - bch_cubic_term 𝕂 a' b -
          bch_quartic_term 𝕂 a' b‖ := by congr 1; abel
      _ ≤ 3000 * s1 ^ 5 / (2 - Real.exp s1) := h
      _ ≤ 3000 * s ^ 5 / (11 / 16) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
          exact mul_le_mul_of_nonneg_left hs1_fifth (by norm_num)
      _ = 48000 / 11 * s ^ 5 := by ring
  have hz_s : ‖z‖ ≤ 23 / 11 * s := by
    have hW := norm_bch_sub_add_le (𝕂 := 𝕂) a' b hs1_lt_log2
    have hdenom_pos : 0 < 2 - Real.exp s1 := by linarith
    have hW_s2 : ‖z - x‖ ≤ 48 / 11 * s ^ 2 := by
      rw [hz_def, hx_def]
      calc ‖bch (𝕂 := 𝕂) a' b - (a' + b)‖
          ≤ 3 * s1 ^ 2 / (2 - Real.exp s1) := hW
        _ ≤ 3 * s ^ 2 / (11 / 16) := by
            apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hs1_nn hs1_le 2) (by norm_num)
        _ = 48 / 11 * s ^ 2 := by ring
    calc ‖z‖ = ‖(z - x) + x‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 48 / 11 * s ^ 2 + s := by linarith
      _ ≤ 23 / 11 * s := by nlinarith [hs2_quarter]
  have htail : ‖bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 q a'‖ ≤
      3000000 * s ^ 9 := by
    have h := norm_bch_quintic_term_diff_le (𝕂 := 𝕂) z q a'
    have hM : ‖z‖ + ‖q‖ + ‖a'‖ ≤ 5 * s := by
      linarith [hz_s, hq_s, ha'_s]
    have hM_nn : 0 ≤ ‖z‖ + ‖q‖ + ‖a'‖ := by positivity
    have hM4 : (‖z‖ + ‖q‖ + ‖a'‖) ^ 4 ≤ (5 * s) ^ 4 :=
      pow_le_pow_left₀ hM_nn hM 4
    calc ‖bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 q a'‖
        ≤ (‖z‖ + ‖q‖ + ‖a'‖) ^ 4 * ‖z - q‖ := h
      _ ≤ (5 * s) ^ 4 * (48000 / 11 * s ^ 5) := by gcongr
      _ ≤ 3000000 * s ^ 9 := by nlinarith [hs9_nn]
  have hMmix : ‖x‖ + ‖U‖ + ‖V4‖ + ‖a'‖ ≤ 2 * s := by
    linarith [hx_s, hU4_s2, ha'_s, hs2_quarter]
  have hMmix_nn : 0 ≤ ‖x‖ + ‖U‖ + ‖V4‖ + ‖a'‖ := by positivity
  have hbilin : ‖bch_quintic_term_bilin_diff 𝕂 x U V4 a'‖ ≤
      100 * s ^ 9 := by
    have h := norm_bch_quintic_term_bilin_diff_le (𝕂 := 𝕂) x U V4 a'
    have hM3 : (‖x‖ + ‖U‖ + ‖V4‖ + ‖a'‖) ^ 3 ≤ (2 * s) ^ 3 :=
      pow_le_pow_left₀ hMmix_nn hMmix 3
    calc ‖bch_quintic_term_bilin_diff 𝕂 x U V4 a'‖
        ≤ (3360 / 720 : ℝ) *
          (‖U‖ * ‖V4‖ * (‖x‖ + ‖U‖ + ‖V4‖ + ‖a'‖) ^ 3) := h
      _ ≤ (3360 / 720 : ℝ) *
          ((3 / 4 * s ^ 2) * s ^ 4 * (2 * s) ^ 3) := by gcongr
      _ = 28 * s ^ 9 := by ring
      _ ≤ 100 * s ^ 9 := by nlinarith [hs9_nn]
  have hmixed2 : ‖bch_quintic_term_mixed2_remainder 𝕂 x U V4 a'‖ ≤
      100 * s ^ 9 := by
    have h := norm_bch_quintic_term_mixed2_remainder_le (𝕂 := 𝕂) x U V4 a'
    have hM2 : (‖x‖ + ‖U‖ + ‖V4‖ + ‖a'‖) ^ 2 ≤ (2 * s) ^ 2 :=
      pow_le_pow_left₀ hMmix_nn hMmix 2
    calc ‖bch_quintic_term_mixed2_remainder 𝕂 x U V4 a'‖
        ≤ (4488 / 720 : ℝ) *
          (‖U‖ * ‖V4‖ * (‖U‖ + ‖V4‖) *
            (‖x‖ + ‖U‖ + ‖V4‖ + ‖a'‖) ^ 2) := h
      _ ≤ (4488 / 720 : ℝ) *
          ((3 / 4 * s ^ 2) * s ^ 4 * s ^ 2 * (2 * s) ^ 2) := by gcongr
      _ = 187 / 10 * s ^ 10 := by ring
      _ ≤ 100 * s ^ 9 := by nlinarith [hs10_le, hs9_nn]
  have hmixedU4 :
      ‖bch_quintic_term 𝕂 (x + U + V4) a' - bch_quintic_term 𝕂 (x + U) a' -
        bch_quintic_term 𝕂 (x + V4) a' + bch_quintic_term 𝕂 x a'‖ ≤
        500 * s ^ 9 := by
    rw [bch_quintic_term_bilin_decomp]
    calc
      ‖bch_quintic_term_bilin_diff 𝕂 x U V4 a' +
          bch_quintic_term_mixed2_remainder 𝕂 x U V4 a'‖
          ≤ ‖bch_quintic_term_bilin_diff 𝕂 x U V4 a'‖ +
            ‖bch_quintic_term_mixed2_remainder 𝕂 x U V4 a'‖ := norm_add_le _ _
      _ ≤ 100 * s ^ 9 + 100 * s ^ 9 := by linarith
      _ ≤ 500 * s ^ 9 := by nlinarith [hs9_nn]
  have hV2decomp :
      bch_quintic_term 𝕂 (x + V2) a' - bch_quintic_term 𝕂 x a' =
        septic_d8_P2_C5_lin_poly 𝕂 a b +
        septic_d7_P2_C5_quad_poly 𝕂 a b +
        septic_d8_P2_C5_cubic_poly 𝕂 a b +
        septic_d8_P2_C5_quartic_residual_poly 𝕂 a b := by
    simpa [hx_def, hV2_def, ha'_def] using
      (bch_quintic_term_V2_shift_decomp (𝕂 := 𝕂) a b)
  have hV2res : ‖septic_d8_P2_C5_quartic_residual_poly 𝕂 a b‖ ≤ s ^ 9 := by
    have h := norm_septic_d8_P2_C5_quartic_residual_poly_le (𝕂 := 𝕂) a b
    rw [← hs_def] at h
    nlinarith [h, hs9_nn]
  have hV3res :
      ‖bch_quintic_term 𝕂 (x + V3) a' - bch_quintic_term 𝕂 x a' -
        septic_d7_P3_C5_lin_poly 𝕂 a b‖ ≤ 10000 * s ^ 9 := by
    simpa [hx_def, hV3_def, ha'_def, hs_def] using
      (norm_septic_d7_P3_C5_residual_le (𝕂 := 𝕂) a b hs_le_one)
  have hcrossres :
      ‖bch_quintic_term 𝕂 (x + V2 + V3) a' -
        bch_quintic_term 𝕂 (x + V2) a' -
        bch_quintic_term 𝕂 (x + V3) a' + bch_quintic_term 𝕂 x a' -
        septic_d8_cross_V2_V3_poly 𝕂 a b‖ ≤ 2000 * s ^ 9 := by
    simpa [hx_def, hV2_def, hV3_def, ha'_def, hs_def] using
      (norm_septic_d8_cross_V2_V3_residual_le (𝕂 := 𝕂) a b hs_le_one)
  have hV4res :
      ‖bch_quintic_term 𝕂 (x + V4) a' - bch_quintic_term 𝕂 x a' -
        septic_d8_P4_poly 𝕂 a b‖ ≤ 50000 * s ^ 9 := by
    simpa [hx_def, hV4_def, ha'_def, hs_def] using
      (norm_septic_d8_P4_residual_le (𝕂 := 𝕂) a b hs_le_one)
  have hinner_eq :
      (bch_quintic_term 𝕂 q a' - bch_quintic_term 𝕂 x a') -
          septic_d8_P2_C5_lin_poly 𝕂 a b -
          septic_d7_C5_poly (𝕂 := 𝕂) a b - septic_d8_C5_poly (𝕂 := 𝕂) a b =
        septic_d8_P2_C5_quartic_residual_poly 𝕂 a b +
        (bch_quintic_term 𝕂 (x + V3) a' - bch_quintic_term 𝕂 x a' -
          septic_d7_P3_C5_lin_poly 𝕂 a b) +
        (bch_quintic_term 𝕂 (x + V2 + V3) a' -
          bch_quintic_term 𝕂 (x + V2) a' -
          bch_quintic_term 𝕂 (x + V3) a' + bch_quintic_term 𝕂 x a' -
          septic_d8_cross_V2_V3_poly 𝕂 a b) +
        (bch_quintic_term 𝕂 (x + V4) a' - bch_quintic_term 𝕂 x a' -
          septic_d8_P4_poly 𝕂 a b) +
        (bch_quintic_term 𝕂 (x + U + V4) a' - bch_quintic_term 𝕂 (x + U) a' -
          bch_quintic_term 𝕂 (x + V4) a' + bch_quintic_term 𝕂 x a') := by
    rw [hq_def, hU_def]
    unfold septic_d7_C5_poly septic_d8_C5_poly
    linear_combination (norm := abel) hV2decomp
  have hinner :
      ‖(bch_quintic_term 𝕂 q a' - bch_quintic_term 𝕂 x a') -
        septic_d8_P2_C5_lin_poly 𝕂 a b - septic_d7_C5_poly (𝕂 := 𝕂) a b -
        septic_d8_C5_poly (𝕂 := 𝕂) a b‖ ≤ 100000 * s ^ 9 := by
    rw [hinner_eq]
    let R2 := septic_d8_P2_C5_quartic_residual_poly 𝕂 a b
    let R3 := bch_quintic_term 𝕂 (x + V3) a' - bch_quintic_term 𝕂 x a' -
      septic_d7_P3_C5_lin_poly 𝕂 a b
    let R23 := bch_quintic_term 𝕂 (x + V2 + V3) a' -
      bch_quintic_term 𝕂 (x + V2) a' - bch_quintic_term 𝕂 (x + V3) a' +
      bch_quintic_term 𝕂 x a' - septic_d8_cross_V2_V3_poly 𝕂 a b
    let R4 := bch_quintic_term 𝕂 (x + V4) a' - bch_quintic_term 𝕂 x a' -
      septic_d8_P4_poly 𝕂 a b
    let RM := bch_quintic_term 𝕂 (x + U + V4) a' -
      bch_quintic_term 𝕂 (x + U) a' - bch_quintic_term 𝕂 (x + V4) a' +
      bch_quintic_term 𝕂 x a'
    have htri : ‖R2 + R3 + R23 + R4 + RM‖ ≤
        ‖R2‖ + ‖R3‖ + ‖R23‖ + ‖R4‖ + ‖RM‖ := by
      calc ‖R2 + R3 + R23 + R4 + RM‖ ≤ ‖R2 + R3 + R23 + R4‖ + ‖RM‖ := norm_add_le _ _
        _ ≤ ‖R2 + R3 + R23‖ + ‖R4‖ + ‖RM‖ := by
            linarith [norm_add_le (R2 + R3 + R23) R4]
        _ ≤ ‖R2 + R3‖ + ‖R23‖ + ‖R4‖ + ‖RM‖ := by
            linarith [norm_add_le (R2 + R3) R23]
        _ ≤ ‖R2‖ + ‖R3‖ + ‖R23‖ + ‖R4‖ + ‖RM‖ := by
            linarith [norm_add_le R2 R3]
    change ‖R2 + R3 + R23 + R4 + RM‖ ≤ _
    calc ‖R2 + R3 + R23 + R4 + RM‖
        ≤ ‖R2‖ + ‖R3‖ + ‖R23‖ + ‖R4‖ + ‖RM‖ := htri
      _ ≤ s ^ 9 + 10000 * s ^ 9 + 2000 * s ^ 9 + 50000 * s ^ 9 +
          500 * s ^ 9 := by
            dsimp only [R2, R3, R23, R4, RM]
            linarith [hV2res, hV3res, hcrossres, hV4res, hmixedU4]
      _ ≤ 100000 * s ^ 9 := by nlinarith [hs9_nn]
  calc
    ‖(bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 x a') -
        septic_d8_P2_C5_lin_poly 𝕂 a b - septic_d7_C5_poly (𝕂 := 𝕂) a b -
        septic_d8_C5_poly (𝕂 := 𝕂) a b‖ =
      ‖(bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 q a') +
        ((bch_quintic_term 𝕂 q a' - bch_quintic_term 𝕂 x a') -
          septic_d8_P2_C5_lin_poly 𝕂 a b - septic_d7_C5_poly (𝕂 := 𝕂) a b -
          septic_d8_C5_poly (𝕂 := 𝕂) a b)‖ := by congr 1; abel
    _ ≤ ‖bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 q a'‖ +
        ‖(bch_quintic_term 𝕂 q a' - bch_quintic_term 𝕂 x a') -
          septic_d8_P2_C5_lin_poly 𝕂 a b - septic_d7_C5_poly (𝕂 := 𝕂) a b -
          septic_d8_C5_poly (𝕂 := 𝕂) a b‖ := norm_add_le _ _
    _ ≤ 3000000 * s ^ 9 + 100000 * s ^ 9 := by linarith
    _ ≤ 5000000 * s ^ 9 := by nlinarith [hs9_nn]

/-! ### Compact C₃/C₄ operator residuals

The CAS audit `scripts/verify_C345_joint_residual_decomp.py` shows that after
the degree-7 and degree-8 pieces are removed, the cubic and quartic shifts
contain only a few linear/quadratic operator templates. -/

noncomputable def septic_cubic_Q (W y : 𝔸) : 𝔸 :=
  (12 : 𝕂)⁻¹ •
    (W * W * y - W * y * W - W * y * W + y * W * W)

noncomputable def septic_cubic_L (x W y : 𝔸) : 𝔸 :=
  (12 : 𝕂)⁻¹ •
    (x * W * y + W * x * y - x * y * W - x * y * W -
     W * y * x - W * y * x + y * x * W + y * W * x +
     y * y * W - y * W * y - y * W * y + W * y * y)

noncomputable def septic_cubic_cross (V W y : 𝔸) : 𝔸 :=
  (12 : 𝕂)⁻¹ •
    (V * W * y - V * y * W - W * y * V + y * V * W +
     W * V * y - W * y * V - V * y * W + y * W * V)

noncomputable def septic_quartic_L (x W y : 𝔸) : 𝔸 :=
  (24 : 𝕂)⁻¹ •
    (x * W * y * y + W * x * y * y -
     x * y * W * y - x * y * W * y -
     W * y * x * y - W * y * x * y +
     y * W * y * x + y * W * y * x +
     y * x * y * W + y * x * y * W -
     y * y * x * W - y * y * W * x)

noncomputable def septic_quartic_Q (W y : 𝔸) : 𝔸 :=
  (24 : 𝕂)⁻¹ •
    (W * W * y * y - W * y * W * y - W * y * W * y +
     y * W * y * W + y * W * y * W - y * y * W * W)

noncomputable def septic_quartic_cross (V W y : 𝔸) : 𝔸 :=
  (24 : 𝕂)⁻¹ •
    (V * W * y * y + W * V * y * y -
     V * y * W * y - V * y * W * y -
     W * y * V * y - W * y * V * y +
     y * W * y * V + y * W * y * V +
     y * V * y * W + y * V * y * W -
     y * y * V * W - y * y * W * V)

theorem norm_septic_cubic_Q_le (W y : 𝔸) :
    ‖septic_cubic_Q (𝕂 := 𝕂) W y‖ ≤ (1 / 3 : ℝ) * ‖W‖ ^ 2 * ‖y‖ := by
  have h12 : ‖(12 : 𝕂)⁻¹‖ = (12 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have hq := norm_Q_form_le_aux W W y
  unfold septic_cubic_Q
  calc
    ‖(12 : 𝕂)⁻¹ • (W * W * y - W * y * W - W * y * W + y * W * W)‖
        ≤ ‖(12 : 𝕂)⁻¹‖ *
          ‖W * W * y - W * y * W - W * y * W + y * W * W‖ := norm_smul_le _ _
    _ ≤ (12 : ℝ)⁻¹ * (4 * ‖W‖ * ‖W‖ * ‖y‖) := by rw [h12]; gcongr
    _ = (1 / 3 : ℝ) * ‖W‖ ^ 2 * ‖y‖ := by ring

lemma norm_LC3_template_le (X W Y : 𝔸) :
    ‖X * W * Y + W * X * Y - X * Y * W - X * Y * W -
      W * Y * X - W * Y * X + Y * X * W + Y * W * X +
      Y * Y * W - Y * W * Y - Y * W * Y + W * Y * Y‖ ≤
      12 * ((‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖) := by
  set K := (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ with hK_def
  have hX : ‖X‖ ≤ ‖X‖ + ‖Y‖ := by linarith [norm_nonneg Y]
  have hY : ‖Y‖ ≤ ‖X‖ + ‖Y‖ := by linarith [norm_nonneg X]
  have b1 : ‖X * W * Y‖ ≤ K := by
    calc _ ≤ ‖X‖ * ‖W‖ * ‖Y‖ := norm_triple_le_aux _ _ _
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b2 : ‖W * X * Y‖ ≤ K := by
    calc _ ≤ ‖W‖ * ‖X‖ * ‖Y‖ := norm_triple_le_aux _ _ _
      _ = ‖X‖ * ‖W‖ * ‖Y‖ := by ring
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b3 : ‖X * Y * W‖ ≤ K := by
    calc _ ≤ ‖X‖ * ‖Y‖ * ‖W‖ := norm_triple_le_aux _ _ _
      _ = ‖X‖ * ‖W‖ * ‖Y‖ := by ring
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b4 : ‖W * Y * X‖ ≤ K := by
    calc _ ≤ ‖W‖ * ‖Y‖ * ‖X‖ := norm_triple_le_aux _ _ _
      _ = ‖X‖ * ‖W‖ * ‖Y‖ := by ring
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b5 : ‖Y * X * W‖ ≤ K := by
    calc _ ≤ ‖Y‖ * ‖X‖ * ‖W‖ := norm_triple_le_aux _ _ _
      _ = ‖X‖ * ‖W‖ * ‖Y‖ := by ring
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b6 : ‖Y * W * X‖ ≤ K := by
    calc _ ≤ ‖Y‖ * ‖W‖ * ‖X‖ := norm_triple_le_aux _ _ _
      _ = ‖X‖ * ‖W‖ * ‖Y‖ := by ring
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b7 : ‖Y * Y * W‖ ≤ K := by
    calc _ ≤ ‖Y‖ * ‖Y‖ * ‖W‖ := norm_triple_le_aux _ _ _
      _ = ‖Y‖ * ‖W‖ * ‖Y‖ := by ring
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b8 : ‖Y * W * Y‖ ≤ K := by
    calc _ ≤ ‖Y‖ * ‖W‖ * ‖Y‖ := norm_triple_le_aux _ _ _
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have b9 : ‖W * Y * Y‖ ≤ K := by
    calc _ ≤ ‖W‖ * ‖Y‖ * ‖Y‖ := norm_triple_le_aux _ _ _
      _ = ‖Y‖ * ‖W‖ * ‖Y‖ := by ring
      _ ≤ (‖X‖ + ‖Y‖) * ‖W‖ * ‖Y‖ := by gcongr
      _ = K := hK_def.symm
  have hreorg :
      X * W * Y + W * X * Y - X * Y * W - X * Y * W -
      W * Y * X - W * Y * X + Y * X * W + Y * W * X +
      Y * Y * W - Y * W * Y - Y * W * Y + W * Y * Y =
      X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X)) + (-(W * Y * X)) + Y * X * W + Y * W * X +
      Y * Y * W + (-(Y * W * Y)) + (-(Y * W * Y)) + W * Y * Y := by abel
  rw [hreorg]
  have h11 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X)) + (-(W * Y * X)) + Y * X * W + Y * W * X +
      Y * Y * W + (-(Y * W * Y)) + (-(Y * W * Y))) (W * Y * Y)
  have h10 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X)) + (-(W * Y * X)) + Y * X * W + Y * W * X +
      Y * Y * W + (-(Y * W * Y))) (-(Y * W * Y))
  have h9 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X)) + (-(W * Y * X)) + Y * X * W + Y * W * X +
      Y * Y * W) (-(Y * W * Y))
  have h8 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X)) + (-(W * Y * X)) + Y * X * W + Y * W * X) (Y * Y * W)
  have h7 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X)) + (-(W * Y * X)) + Y * X * W) (Y * W * X)
  have h6 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X)) + (-(W * Y * X))) (Y * X * W)
  have h5 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)) +
      (-(W * Y * X))) (-(W * Y * X))
  have h4 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W)) + (-(X * Y * W)))
    (-(W * Y * X))
  have h3 := norm_add_le
    (X * W * Y + W * X * Y + (-(X * Y * W))) (-(X * Y * W))
  have h2 := norm_add_le (X * W * Y + W * X * Y) (-(X * Y * W))
  have h1 := norm_add_le (X * W * Y) (W * X * Y)
  simp only [norm_neg] at h2 h3 h4 h5 h9 h10
  linarith

theorem norm_septic_cubic_L_le (x W y : 𝔸) :
    ‖septic_cubic_L (𝕂 := 𝕂) x W y‖ ≤
      (‖x‖ + ‖y‖) * ‖W‖ * ‖y‖ := by
  have h12 : ‖(12 : 𝕂)⁻¹‖ = (12 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have h := norm_LC3_template_le x W y
  unfold septic_cubic_L
  calc _ ≤ ‖(12 : 𝕂)⁻¹‖ * _ := norm_smul_le _ _
    _ ≤ (12 : ℝ)⁻¹ * (12 * ((‖x‖ + ‖y‖) * ‖W‖ * ‖y‖)) := by rw [h12]; gcongr
    _ = (‖x‖ + ‖y‖) * ‖W‖ * ‖y‖ := by ring

theorem norm_septic_cubic_cross_le (V W y : 𝔸) :
    ‖septic_cubic_cross (𝕂 := 𝕂) V W y‖ ≤
      (2 / 3 : ℝ) * ‖V‖ * ‖W‖ * ‖y‖ := by
  have h12 : ‖(12 : 𝕂)⁻¹‖ = (12 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  let Q1 := V * W * y - V * y * W - W * y * V + y * V * W
  let Q2 := W * V * y - W * y * V - V * y * W + y * W * V
  have h1 := norm_Q_form_le_aux V W y
  have h2 := norm_Q_form_le_aux W V y
  have hsum : ‖Q1 + Q2‖ ≤ 8 * ‖V‖ * ‖W‖ * ‖y‖ := by
    calc ‖Q1 + Q2‖ ≤ ‖Q1‖ + ‖Q2‖ := norm_add_le _ _
      _ ≤ 4 * ‖V‖ * ‖W‖ * ‖y‖ + 4 * ‖W‖ * ‖V‖ * ‖y‖ := by
          dsimp only [Q1, Q2]
          linarith
      _ = 8 * ‖V‖ * ‖W‖ * ‖y‖ := by ring
  unfold septic_cubic_cross
  have hreassoc :
      V * W * y - V * y * W - W * y * V + y * V * W +
        W * V * y - W * y * V - V * y * W + y * W * V = Q1 + Q2 := by
    dsimp only [Q1, Q2]
    abel
  rw [hreassoc]
  calc ‖(12 : 𝕂)⁻¹ • (Q1 + Q2)‖ ≤ ‖(12 : 𝕂)⁻¹‖ * ‖Q1 + Q2‖ := norm_smul_le _ _
    _ ≤ (12 : ℝ)⁻¹ * (8 * ‖V‖ * ‖W‖ * ‖y‖) := by rw [h12]; gcongr
    _ = (2 / 3 : ℝ) * ‖V‖ * ‖W‖ * ‖y‖ := by ring

theorem norm_septic_quartic_L_le (x W y : 𝔸) :
    ‖septic_quartic_L (𝕂 := 𝕂) x W y‖ ≤
      (1 / 2 : ℝ) * (‖x‖ * ‖W‖ * ‖y‖ ^ 2) := by
  have h24 : ‖(24 : 𝕂)⁻¹‖ = (24 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have h := norm_LC4_template_le x W y
  unfold septic_quartic_L
  calc _ ≤ ‖(24 : 𝕂)⁻¹‖ * _ := norm_smul_le _ _
    _ ≤ (24 : ℝ)⁻¹ * (12 * (‖x‖ * ‖W‖ * ‖y‖ ^ 2)) := by rw [h24]; gcongr
    _ = (1 / 2 : ℝ) * (‖x‖ * ‖W‖ * ‖y‖ ^ 2) := by ring

theorem norm_septic_quartic_Q_le (W y : 𝔸) :
    ‖septic_quartic_Q (𝕂 := 𝕂) W y‖ ≤
      (1 / 4 : ℝ) * (‖W‖ ^ 2 * ‖y‖ ^ 2) := by
  have h24 : ‖(24 : 𝕂)⁻¹‖ = (24 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have h := norm_QC4_template_le W y
  unfold septic_quartic_Q
  calc _ ≤ ‖(24 : 𝕂)⁻¹‖ * _ := norm_smul_le _ _
    _ ≤ (24 : ℝ)⁻¹ * (6 * (‖W‖ ^ 2 * ‖y‖ ^ 2)) := by rw [h24]; gcongr
    _ = (1 / 4 : ℝ) * (‖W‖ ^ 2 * ‖y‖ ^ 2) := by ring

theorem norm_septic_quartic_cross_le (V W y : 𝔸) :
    ‖septic_quartic_cross (𝕂 := 𝕂) V W y‖ ≤
      (1 / 2 : ℝ) * (‖V‖ * ‖W‖ * ‖y‖ ^ 2) := by
  have h24 : ‖(24 : 𝕂)⁻¹‖ = (24 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have h := norm_LC4_template_le V W y
  unfold septic_quartic_cross
  calc _ ≤ ‖(24 : 𝕂)⁻¹‖ * _ := norm_smul_le _ _
    _ ≤ (24 : ℝ)⁻¹ * (12 * (‖V‖ * ‖W‖ * ‖y‖ ^ 2)) := by rw [h24]; gcongr
    _ = (1 / 2 : ℝ) * (‖V‖ * ‖W‖ * ‖y‖ ^ 2) := by ring

noncomputable def septic_C3_joint_residual (a b : 𝔸) : 𝔸 :=
  let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
  let z := bch (𝕂 := 𝕂) a' b
  let V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a')
  let V₃ : 𝔸 := bch_cubic_term 𝕂 a' b
  let V₄ : 𝔸 := bch_quartic_term 𝕂 a' b
  let x : 𝔸 := a' + b
  let DC_a : 𝔸 := a * (a * b - b * a) - (a * b - b * a) * a
  (((bch_cubic_term 𝕂 z a' - bch_cubic_term 𝕂 x a' -
      -((96 : 𝕂)⁻¹ • (b * DC_a - DC_a * b))) -
    ((12 : 𝕂)⁻¹ • (V₃ * (x * a' - a' * x) - (x * a' - a' * x) * V₃) +
     (12 : 𝕂)⁻¹ • (x * (V₃ * a' - a' * V₃) - (V₃ * a' - a' * V₃) * x) +
     (12 : 𝕂)⁻¹ • (a' * (a' * V₃ - V₃ * a') - (a' * V₃ - V₃ * a') * a')) -
    (12 : 𝕂)⁻¹ • (V₂ * (V₂ * a' - a' * V₂) - (V₂ * a' - a' * V₂) * V₂) -
    ((12 : 𝕂)⁻¹ • (V₄ * (x * a' - a' * x) - (x * a' - a' * x) * V₄ +
       x * (V₄ * a' - a' * V₄) - (V₄ * a' - a' * V₄) * x +
       a' * (a' * V₄ - V₄ * a') - (a' * V₄ - V₄ * a') * a') +
     (12 : 𝕂)⁻¹ • (V₂ * (V₃ * a' - a' * V₃) - (V₃ * a' - a' * V₃) * V₂ +
       V₃ * (V₂ * a' - a' * V₂) - (V₂ * a' - a' * V₂) * V₃))) -
    septic_d7_C3_poly (𝕂 := 𝕂) a b - septic_d8_C3_poly (𝕂 := 𝕂) a b)

noncomputable def septic_C4_joint_residual (a b : 𝔸) : 𝔸 :=
  let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
  let z := bch (𝕂 := 𝕂) a' b
  let V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a')
  let V₃ : 𝔸 := bch_cubic_term 𝕂 a' b
  let x : 𝔸 := a' + b
  (((bch_quartic_term 𝕂 z a' - bch_quartic_term 𝕂 x a') -
    ((0 : 𝔸) - (24 : 𝕂)⁻¹ • (a' * (x * (V₂ * a' - a' * V₂) -
       (V₂ * a' - a' * V₂) * x) -
       (x * (V₂ * a' - a' * V₂) - (V₂ * a' - a' * V₂) * x) * a') -
     (24 : 𝕂)⁻¹ • (a' * (V₂ * (x * a' - a' * x) -
       (x * a' - a' * x) * V₂) -
       (V₂ * (x * a' - a' * x) - (x * a' - a' * x) * V₂) * a')) -
    ((0 : 𝔸) - (24 : 𝕂)⁻¹ • (a' * (x * (V₃ * a' - a' * V₃) -
       (V₃ * a' - a' * V₃) * x) -
       (x * (V₃ * a' - a' * V₃) - (V₃ * a' - a' * V₃) * x) * a') -
     (24 : 𝕂)⁻¹ • (a' * (V₃ * (x * a' - a' * x) -
       (x * a' - a' * x) * V₃) -
       (V₃ * (x * a' - a' * x) - (x * a' - a' * x) * V₃) * a') -
     (24 : 𝕂)⁻¹ • (a' * (V₂ * (V₂ * a' - a' * V₂) -
       (V₂ * a' - a' * V₂) * V₂) -
       (V₂ * (V₂ * a' - a' * V₂) - (V₂ * a' - a' * V₂) * V₂) * a'))) -
    septic_d7_C4_poly (𝕂 := 𝕂) a b - septic_d8_C4_poly (𝕂 := 𝕂) a b)

noncomputable def septic_C5_joint_residual (a b : 𝔸) : 𝔸 :=
  let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
  let z := bch (𝕂 := 𝕂) a' b
  (bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 (a' + b) a') -
    septic_d8_P2_C5_lin_poly 𝕂 a b - septic_d7_C5_poly (𝕂 := 𝕂) a b -
    septic_d8_C5_poly (𝕂 := 𝕂) a b

set_option maxHeartbeats 128000000 in
/-- After removing its degree-7 and degree-8 substitution pieces, the cubic
shift consists of the BCH tail and three genuinely degree-at-least-nine
quadratic cross terms.  This is the compact identity checked independently by
`scripts/verify_C345_joint_residual_decomp.py`. -/
theorem septic_C3_joint_residual_decomp [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let x : 𝔸 := a' + b
    let z := bch (𝕂 := 𝕂) a' b
    let V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a')
    let V₃ : 𝔸 := bch_cubic_term 𝕂 a' b
    let V₄ : 𝔸 := bch_quartic_term 𝕂 a' b
    let V₅ : 𝔸 := bch_quintic_term 𝕂 a' b
    let V₆ : 𝔸 := bch_sextic_term 𝕂 a' b
    let R₇ : 𝔸 := z - x - V₂ - V₃ - V₄ - V₅ - V₆
    septic_C3_joint_residual (𝕂 := 𝕂) a b =
      septic_cubic_L (𝕂 := 𝕂) x R₇ a' +
      septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a' +
      septic_cubic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a' +
      septic_cubic_cross (𝕂 := 𝕂) V₃ (V₅ + V₆ + R₇) a' := by
  dsimp only [septic_C3_joint_residual]
  rw [R_T5_sept_decomp_eq (𝕂 := 𝕂) a b]
  unfold septic_d7_C3_poly septic_d8_C3_poly
  rw [septic_d7_P5_op_form (𝕂 := 𝕂) a b,
    septic_d7_cross_V2_V4_op_form (𝕂 := 𝕂) a b,
    septic_d7_P3_C3_quad_op_form (𝕂 := 𝕂) a b,
    septic_d8_P6_op_form (𝕂 := 𝕂) a b,
    septic_d8_cross_V2_V5_op_form (𝕂 := 𝕂) a b,
    septic_d8_cross_V3_V4_op_form (𝕂 := 𝕂) a b]
  unfold septic_cubic_L septic_cubic_Q septic_cubic_cross
  simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc,
    sub_neg_eq_add]
  match_scalars <;> ring

set_option maxHeartbeats 128000000 in
/-- After removing its degree-7 and degree-8 substitution pieces, the quartic
shift is a sum of four linear/quadratic templates whose weighted degree is at
least nine. -/
theorem septic_C4_joint_residual_decomp [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let x : 𝔸 := a' + b
    let z := bch (𝕂 := 𝕂) a' b
    let V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a')
    let V₃ : 𝔸 := bch_cubic_term 𝕂 a' b
    let V₄ : 𝔸 := bch_quartic_term 𝕂 a' b
    let V₅ : 𝔸 := bch_quintic_term 𝕂 a' b
    let V₆ : 𝔸 := bch_sextic_term 𝕂 a' b
    let R₇ : 𝔸 := z - x - V₂ - V₃ - V₄ - V₅ - V₆
    septic_C4_joint_residual (𝕂 := 𝕂) a b =
      septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a' +
      septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a' +
      septic_quartic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a' +
      septic_quartic_cross (𝕂 := 𝕂) V₃ (V₄ + V₅ + V₆ + R₇) a' := by
  dsimp only [septic_C4_joint_residual]
  rw [R_T6_sept_decomp_eq (𝕂 := 𝕂) a b]
  unfold septic_d7_C4_poly septic_d8_C4_poly
  rw [septic_d7_P4_op_form (𝕂 := 𝕂) a b,
    septic_d7_cross_V2_V3_op_form (𝕂 := 𝕂) a b,
    septic_d8_P5_op_form (𝕂 := 𝕂) a b,
    septic_d8_cross_V2_V4_op_form (𝕂 := 𝕂) a b,
    septic_d8_P3_C4_quad_op_form (𝕂 := 𝕂) a b]
  unfold septic_quartic_L septic_quartic_Q septic_quartic_cross
  simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc,
    sub_neg_eq_add]
  match_scalars <;> ring

set_option maxHeartbeats 8000000 in
/-- The cubic-origin joint residual is uniformly `O(s⁹)`. -/
theorem norm_septic_C3_joint_residual_le
    [NormOneClass 𝔸] [CompleteSpace 𝔸] (a b : 𝔸)
    (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖septic_C3_joint_residual (𝕂 := 𝕂) a b‖ ≤
      200000000 * (‖a‖ + ‖b‖) ^ 9 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set x : 𝔸 := a' + b with hx_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  set V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a') with hV2_def
  set V₃ : 𝔸 := bch_cubic_term 𝕂 a' b with hV3_def
  set V₄ : 𝔸 := bch_quartic_term 𝕂 a' b with hV4_def
  set V₅ : 𝔸 := bch_quintic_term 𝕂 a' b with hV5_def
  set V₆ : 𝔸 := bch_sextic_term 𝕂 a' b with hV6_def
  set R₇ : 𝔸 := z - x - V₂ - V₃ - V₄ - V₅ - V₆ with hR7_def
  have hs_nn : 0 ≤ s := by positivity
  have hs_le_one : s ≤ 1 := by linarith
  have hs9_nn : (0 : ℝ) ≤ s ^ 9 := pow_nonneg hs_nn 9
  have hs5_quarter : s ^ 5 ≤ s ^ 4 / 4 := by
    calc s ^ 5 = s ^ 4 * s := by ring
      _ ≤ s ^ 4 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg hs_nn 4)
      _ = s ^ 4 / 4 := by ring
  have hs6_quarter : s ^ 6 ≤ s ^ 5 / 4 := by
    calc s ^ 6 = s ^ 5 * s := by ring
      _ ≤ s ^ 5 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg hs_nn 5)
      _ = s ^ 5 / 4 := by ring
  have hs7_quarter : s ^ 7 ≤ s ^ 6 / 4 := by
    calc s ^ 7 = s ^ 6 * s := by ring
      _ ≤ s ^ 6 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg hs_nn 6)
      _ = s ^ 6 / 4 := by ring
  have hs7_sixteenth : s ^ 7 ≤ s ^ 5 / 16 := by nlinarith [hs6_quarter, hs7_quarter]
  have hs7_sixtyfourth : s ^ 7 ≤ s ^ 4 / 64 := by
    nlinarith [hs5_quarter, hs7_sixteenth]
  have ha_s : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have ha'_a : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := by
          rw [ha'_def]; exact norm_smul_le _ _
      _ = ‖a‖ / 2 := by rw [h_half_norm]; ring
  have ha'_s : ‖a'‖ ≤ s / 2 := by nlinarith [ha'_a, ha_s]
  set s1 := ‖a'‖ + ‖b‖ with hs1_def
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs1_le : s1 ≤ s := by
    rw [hs1_def, hs_def]
    linarith [ha'_a, norm_nonneg a]
  have hx_s : ‖x‖ ≤ s := by
    calc ‖x‖ = ‖a' + b‖ := by rw [hx_def]
      _ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ = s1 := hs1_def.symm
      _ ≤ s := hs1_le
  have hV2_s2 : ‖V₂‖ ≤ s ^ 2 / 2 := by
    have hcomm : ‖a' * b - b * a'‖ ≤ 2 * ‖a'‖ * ‖b‖ := by
      calc ‖a' * b - b * a'‖ ≤ ‖a' * b‖ + ‖b * a'‖ := norm_sub_le _ _
        _ ≤ ‖a'‖ * ‖b‖ + ‖b‖ * ‖a'‖ := by gcongr <;> exact norm_mul_le _ _
        _ = 2 * ‖a'‖ * ‖b‖ := by ring
    rw [hV2_def]
    calc ‖(2 : 𝕂)⁻¹ • (a' * b - b * a')‖
        ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a' * b - b * a'‖ := norm_smul_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (2 * ‖a'‖ * ‖b‖) := by rw [h_half_norm]; gcongr
      _ = ‖a'‖ * ‖b‖ := by ring
      _ ≤ (s / 2) * s := by gcongr <;> linarith [norm_nonneg a]
      _ = s ^ 2 / 2 := by ring
  have hV3_s3 : ‖V₃‖ ≤ s ^ 3 := by
    calc ‖V₃‖ ≤ (‖a'‖ + ‖b‖) ^ 3 := by
          rw [hV3_def]; exact norm_bch_cubic_term_le _ _
      _ = s1 ^ 3 := by rw [hs1_def]
      _ ≤ s ^ 3 := pow_le_pow_left₀ hs1_nn hs1_le 3
  have hV4_s4 : ‖V₄‖ ≤ s ^ 4 := by
    calc ‖V₄‖ ≤ (‖a'‖ + ‖b‖) ^ 4 := by
          rw [hV4_def]; exact norm_bch_quartic_term_le _ _
      _ ≤ s ^ 4 := pow_le_pow_left₀ hs1_nn hs1_le 4
  have hV5_s5 : ‖V₅‖ ≤ s ^ 5 := by
    calc ‖V₅‖ ≤ (‖a'‖ + ‖b‖) ^ 5 := by
          rw [hV5_def]; exact norm_bch_quintic_term_le _ _
      _ ≤ s ^ 5 := pow_le_pow_left₀ hs1_nn hs1_le 5
  have hV6_s6 : ‖V₆‖ ≤ s ^ 6 := by
    calc ‖V₆‖ ≤ (‖a'‖ + ‖b‖) ^ 6 := by
          rw [hV6_def]; exact norm_bch_sextic_term_le _ _
      _ ≤ s ^ 6 := pow_le_pow_left₀ hs1_nn hs1_le 6
  have hR7_s7 : ‖R₇‖ ≤ 1500000 * s ^ 7 := by
    rw [hR7_def, hz_def, hx_def, hV2_def, hV3_def, hV4_def, hV5_def, hV6_def]
    simpa [ha'_def, hs_def] using
      (norm_bch_inner_septic_remainder_le (𝕂 := 𝕂) a b hab)
  have hT6 : ‖V₆ + R₇‖ ≤ 400000 * s ^ 6 := by
    calc ‖V₆ + R₇‖ ≤ ‖V₆‖ + ‖R₇‖ := norm_add_le _ _
      _ ≤ s ^ 6 + 1500000 * s ^ 7 := by linarith
      _ ≤ 400000 * s ^ 6 := by nlinarith [hs7_quarter, pow_nonneg hs_nn 6]
  have hT5 : ‖V₅ + V₆ + R₇‖ ≤ 100000 * s ^ 5 := by
    calc ‖V₅ + V₆ + R₇‖ ≤ ‖V₅ + V₆‖ + ‖R₇‖ := norm_add_le _ _
      _ ≤ ‖V₅‖ + ‖V₆‖ + ‖R₇‖ := by linarith [norm_add_le V₅ V₆]
      _ ≤ s ^ 5 + s ^ 6 + 1500000 * s ^ 7 := by linarith
      _ ≤ 100000 * s ^ 5 := by
        nlinarith [hs6_quarter, hs7_sixteenth, pow_nonneg hs_nn 5]
  have hS4 : ‖V₄ + V₅ + V₆ + R₇‖ ≤ 25000 * s ^ 4 := by
    calc ‖V₄ + V₅ + V₆ + R₇‖ ≤ ‖V₄ + V₅ + V₆‖ + ‖R₇‖ := norm_add_le _ _
      _ ≤ ‖V₄ + V₅‖ + ‖V₆‖ + ‖R₇‖ := by linarith [norm_add_le (V₄ + V₅) V₆]
      _ ≤ ‖V₄‖ + ‖V₅‖ + ‖V₆‖ + ‖R₇‖ := by linarith [norm_add_le V₄ V₅]
      _ ≤ s ^ 4 + s ^ 5 + s ^ 6 + 1500000 * s ^ 7 := by linarith
      _ ≤ 25000 * s ^ 4 := by
        nlinarith [hs5_quarter, hs6_quarter, hs7_sixtyfourth,
          pow_nonneg hs_nn 4, pow_nonneg hs_nn 5]
  have hL : ‖septic_cubic_L (𝕂 := 𝕂) x R₇ a'‖ ≤ 2000000 * s ^ 9 := by
    calc _ ≤ (‖x‖ + ‖a'‖) * ‖R₇‖ * ‖a'‖ := norm_septic_cubic_L_le _ _ _
      _ ≤ (s + s / 2) * (1500000 * s ^ 7) * (s / 2) := by gcongr
      _ ≤ 2000000 * s ^ 9 := by nlinarith [hs9_nn]
  have h26 : ‖septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a'‖ ≤
      100000 * s ^ 9 := by
    calc _ ≤ (2 / 3 : ℝ) * ‖V₂‖ * ‖V₆ + R₇‖ * ‖a'‖ :=
          norm_septic_cubic_cross_le _ _ _
      _ ≤ (2 / 3 : ℝ) * (s ^ 2 / 2) * (400000 * s ^ 6) * (s / 2) := by gcongr
      _ ≤ 100000 * s ^ 9 := by nlinarith [hs9_nn]
  have hQ : ‖septic_cubic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ ≤
      105000000 * s ^ 9 := by
    calc _ ≤ (1 / 3 : ℝ) * ‖V₄ + V₅ + V₆ + R₇‖ ^ 2 * ‖a'‖ :=
          norm_septic_cubic_Q_le _ _
      _ ≤ (1 / 3 : ℝ) * (25000 * s ^ 4) ^ 2 * (s / 2) := by gcongr
      _ ≤ 105000000 * s ^ 9 := by nlinarith [hs9_nn]
  have h35 : ‖septic_cubic_cross (𝕂 := 𝕂) V₃ (V₅ + V₆ + R₇) a'‖ ≤
      100000 * s ^ 9 := by
    calc _ ≤ (2 / 3 : ℝ) * ‖V₃‖ * ‖V₅ + V₆ + R₇‖ * ‖a'‖ :=
          norm_septic_cubic_cross_le _ _ _
      _ ≤ (2 / 3 : ℝ) * s ^ 3 * (100000 * s ^ 5) * (s / 2) := by gcongr
      _ ≤ 100000 * s ^ 9 := by nlinarith [hs9_nn]
  rw [septic_C3_joint_residual_decomp (𝕂 := 𝕂) a b]
  calc
    ‖septic_cubic_L (𝕂 := 𝕂) x R₇ a' +
        septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a' +
        septic_cubic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a' +
        septic_cubic_cross (𝕂 := 𝕂) V₃ (V₅ + V₆ + R₇) a'‖
      ≤ ‖septic_cubic_L (𝕂 := 𝕂) x R₇ a' +
          septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a' +
          septic_cubic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ +
        ‖septic_cubic_cross (𝕂 := 𝕂) V₃ (V₅ + V₆ + R₇) a'‖ := norm_add_le _ _
    _ ≤ ‖septic_cubic_L (𝕂 := 𝕂) x R₇ a' +
          septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a'‖ +
        ‖septic_cubic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ +
        ‖septic_cubic_cross (𝕂 := 𝕂) V₃ (V₅ + V₆ + R₇) a'‖ := by
          linarith [norm_add_le
            (septic_cubic_L (𝕂 := 𝕂) x R₇ a' +
              septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a')
            (septic_cubic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a')]
    _ ≤ ‖septic_cubic_L (𝕂 := 𝕂) x R₇ a'‖ +
        ‖septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a'‖ +
        ‖septic_cubic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ +
        ‖septic_cubic_cross (𝕂 := 𝕂) V₃ (V₅ + V₆ + R₇) a'‖ := by
          linarith [norm_add_le (septic_cubic_L (𝕂 := 𝕂) x R₇ a')
            (septic_cubic_cross (𝕂 := 𝕂) V₂ (V₆ + R₇) a')]
    _ ≤ 200000000 * s ^ 9 := by linarith

set_option maxHeartbeats 8000000 in
/-- The quartic-origin joint residual is uniformly `O(s⁹)`. -/
theorem norm_septic_C4_joint_residual_le
    [NormOneClass 𝔸] [CompleteSpace 𝔸] (a b : 𝔸)
    (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖septic_C4_joint_residual (𝕂 := 𝕂) a b‖ ≤
      50000000 * (‖a‖ + ‖b‖) ^ 9 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set x : 𝔸 := a' + b with hx_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  set V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a') with hV2_def
  set V₃ : 𝔸 := bch_cubic_term 𝕂 a' b with hV3_def
  set V₄ : 𝔸 := bch_quartic_term 𝕂 a' b with hV4_def
  set V₅ : 𝔸 := bch_quintic_term 𝕂 a' b with hV5_def
  set V₆ : 𝔸 := bch_sextic_term 𝕂 a' b with hV6_def
  set R₇ : 𝔸 := z - x - V₂ - V₃ - V₄ - V₅ - V₆ with hR7_def
  have hs_nn : 0 ≤ s := by positivity
  have hs_le_one : s ≤ 1 := by linarith
  have hs9_nn : (0 : ℝ) ≤ s ^ 9 := pow_nonneg hs_nn 9
  have hs10_le : s ^ 10 ≤ s ^ 9 :=
    pow_le_pow_of_le_one hs_nn hs_le_one (by norm_num : 9 ≤ 10)
  have hs5_quarter : s ^ 5 ≤ s ^ 4 / 4 := by
    calc s ^ 5 = s ^ 4 * s := by ring
      _ ≤ s ^ 4 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg hs_nn 4)
      _ = s ^ 4 / 4 := by ring
  have hs6_quarter : s ^ 6 ≤ s ^ 5 / 4 := by
    calc s ^ 6 = s ^ 5 * s := by ring
      _ ≤ s ^ 5 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg hs_nn 5)
      _ = s ^ 5 / 4 := by ring
  have hs7_quarter : s ^ 7 ≤ s ^ 6 / 4 := by
    calc s ^ 7 = s ^ 6 * s := by ring
      _ ≤ s ^ 6 * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg hs_nn 6)
      _ = s ^ 6 / 4 := by ring
  have hs7_sixteenth : s ^ 7 ≤ s ^ 5 / 16 := by nlinarith [hs6_quarter, hs7_quarter]
  have hs7_sixtyfourth : s ^ 7 ≤ s ^ 4 / 64 := by
    nlinarith [hs5_quarter, hs7_sixteenth]
  have ha_s : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have ha'_a : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := by
          rw [ha'_def]; exact norm_smul_le _ _
      _ = ‖a‖ / 2 := by rw [h_half_norm]; ring
  have ha'_s : ‖a'‖ ≤ s / 2 := by nlinarith [ha'_a, ha_s]
  set s1 := ‖a'‖ + ‖b‖ with hs1_def
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs1_le : s1 ≤ s := by
    rw [hs1_def, hs_def]
    linarith [ha'_a, norm_nonneg a]
  have hx_s : ‖x‖ ≤ s := by
    calc ‖x‖ = ‖a' + b‖ := by rw [hx_def]
      _ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ = s1 := hs1_def.symm
      _ ≤ s := hs1_le
  have hV2_s2 : ‖V₂‖ ≤ s ^ 2 / 2 := by
    have hcomm : ‖a' * b - b * a'‖ ≤ 2 * ‖a'‖ * ‖b‖ := by
      calc ‖a' * b - b * a'‖ ≤ ‖a' * b‖ + ‖b * a'‖ := norm_sub_le _ _
        _ ≤ ‖a'‖ * ‖b‖ + ‖b‖ * ‖a'‖ := by gcongr <;> exact norm_mul_le _ _
        _ = 2 * ‖a'‖ * ‖b‖ := by ring
    rw [hV2_def]
    calc ‖(2 : 𝕂)⁻¹ • (a' * b - b * a')‖
        ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a' * b - b * a'‖ := norm_smul_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (2 * ‖a'‖ * ‖b‖) := by rw [h_half_norm]; gcongr
      _ = ‖a'‖ * ‖b‖ := by ring
      _ ≤ (s / 2) * s := by gcongr <;> linarith [norm_nonneg a]
      _ = s ^ 2 / 2 := by ring
  have hV3_s3 : ‖V₃‖ ≤ s ^ 3 := by
    calc ‖V₃‖ ≤ (‖a'‖ + ‖b‖) ^ 3 := by
          rw [hV3_def]; exact norm_bch_cubic_term_le _ _
      _ ≤ s ^ 3 := pow_le_pow_left₀ hs1_nn hs1_le 3
  have hV4_s4 : ‖V₄‖ ≤ s ^ 4 := by
    calc ‖V₄‖ ≤ (‖a'‖ + ‖b‖) ^ 4 := by
          rw [hV4_def]; exact norm_bch_quartic_term_le _ _
      _ ≤ s ^ 4 := pow_le_pow_left₀ hs1_nn hs1_le 4
  have hV5_s5 : ‖V₅‖ ≤ s ^ 5 := by
    calc ‖V₅‖ ≤ (‖a'‖ + ‖b‖) ^ 5 := by
          rw [hV5_def]; exact norm_bch_quintic_term_le _ _
      _ ≤ s ^ 5 := pow_le_pow_left₀ hs1_nn hs1_le 5
  have hV6_s6 : ‖V₆‖ ≤ s ^ 6 := by
    calc ‖V₆‖ ≤ (‖a'‖ + ‖b‖) ^ 6 := by
          rw [hV6_def]; exact norm_bch_sextic_term_le _ _
      _ ≤ s ^ 6 := pow_le_pow_left₀ hs1_nn hs1_le 6
  have hR7_s7 : ‖R₇‖ ≤ 1500000 * s ^ 7 := by
    rw [hR7_def, hz_def, hx_def, hV2_def, hV3_def, hV4_def, hV5_def, hV6_def]
    simpa [ha'_def, hs_def] using
      (norm_bch_inner_septic_remainder_le (𝕂 := 𝕂) a b hab)
  have hT6 : ‖V₆ + R₇‖ ≤ 400000 * s ^ 6 := by
    calc ‖V₆ + R₇‖ ≤ ‖V₆‖ + ‖R₇‖ := norm_add_le _ _
      _ ≤ s ^ 6 + 1500000 * s ^ 7 := by linarith
      _ ≤ 400000 * s ^ 6 := by nlinarith [hs7_quarter, pow_nonneg hs_nn 6]
  have hT5 : ‖V₅ + V₆ + R₇‖ ≤ 100000 * s ^ 5 := by
    calc ‖V₅ + V₆ + R₇‖ ≤ ‖V₅ + V₆‖ + ‖R₇‖ := norm_add_le _ _
      _ ≤ ‖V₅‖ + ‖V₆‖ + ‖R₇‖ := by linarith [norm_add_le V₅ V₆]
      _ ≤ s ^ 5 + s ^ 6 + 1500000 * s ^ 7 := by linarith
      _ ≤ 100000 * s ^ 5 := by
        nlinarith [hs6_quarter, hs7_sixteenth, pow_nonneg hs_nn 5]
  have hS4 : ‖V₄ + V₅ + V₆ + R₇‖ ≤ 25000 * s ^ 4 := by
    calc ‖V₄ + V₅ + V₆ + R₇‖ ≤ ‖V₄ + V₅ + V₆‖ + ‖R₇‖ := norm_add_le _ _
      _ ≤ ‖V₄ + V₅‖ + ‖V₆‖ + ‖R₇‖ := by linarith [norm_add_le (V₄ + V₅) V₆]
      _ ≤ ‖V₄‖ + ‖V₅‖ + ‖V₆‖ + ‖R₇‖ := by linarith [norm_add_le V₄ V₅]
      _ ≤ s ^ 4 + s ^ 5 + s ^ 6 + 1500000 * s ^ 7 := by linarith
      _ ≤ 25000 * s ^ 4 := by
        nlinarith [hs5_quarter, hs6_quarter, hs7_sixtyfourth,
          pow_nonneg hs_nn 4, pow_nonneg hs_nn 5]
  have hL : ‖septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a'‖ ≤
      100000 * s ^ 9 := by
    calc _ ≤ (1 / 2 : ℝ) * (‖x‖ * ‖V₆ + R₇‖ * ‖a'‖ ^ 2) :=
          norm_septic_quartic_L_le _ _ _
      _ ≤ (1 / 2 : ℝ) * (s * (400000 * s ^ 6) * (s / 2) ^ 2) := by gcongr
      _ ≤ 100000 * s ^ 9 := by nlinarith [hs9_nn]
  have h25 : ‖septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a'‖ ≤
      10000 * s ^ 9 := by
    calc _ ≤ (1 / 2 : ℝ) * (‖V₂‖ * ‖V₅ + V₆ + R₇‖ * ‖a'‖ ^ 2) :=
          norm_septic_quartic_cross_le _ _ _
      _ ≤ (1 / 2 : ℝ) * ((s ^ 2 / 2) * (100000 * s ^ 5) * (s / 2) ^ 2) := by
          gcongr
      _ ≤ 10000 * s ^ 9 := by nlinarith [hs9_nn]
  have hQ : ‖septic_quartic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ ≤
      40000000 * s ^ 9 := by
    calc _ ≤ (1 / 4 : ℝ) * (‖V₄ + V₅ + V₆ + R₇‖ ^ 2 * ‖a'‖ ^ 2) :=
          norm_septic_quartic_Q_le _ _
      _ ≤ (1 / 4 : ℝ) * ((25000 * s ^ 4) ^ 2 * (s / 2) ^ 2) := by gcongr
      _ = 39062500 * s ^ 10 := by ring
      _ ≤ 40000000 * s ^ 9 := by nlinarith [hs10_le, hs9_nn]
  have h34 : ‖septic_quartic_cross (𝕂 := 𝕂) V₃ (V₄ + V₅ + V₆ + R₇) a'‖ ≤
      10000 * s ^ 9 := by
    calc _ ≤ (1 / 2 : ℝ) * (‖V₃‖ * ‖V₄ + V₅ + V₆ + R₇‖ * ‖a'‖ ^ 2) :=
          norm_septic_quartic_cross_le _ _ _
      _ ≤ (1 / 2 : ℝ) * (s ^ 3 * (25000 * s ^ 4) * (s / 2) ^ 2) := by gcongr
      _ ≤ 10000 * s ^ 9 := by nlinarith [hs9_nn]
  rw [septic_C4_joint_residual_decomp (𝕂 := 𝕂) a b]
  calc
    ‖septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a' +
        septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a' +
        septic_quartic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a' +
        septic_quartic_cross (𝕂 := 𝕂) V₃ (V₄ + V₅ + V₆ + R₇) a'‖
      ≤ ‖septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a' +
          septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a' +
          septic_quartic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ +
        ‖septic_quartic_cross (𝕂 := 𝕂) V₃ (V₄ + V₅ + V₆ + R₇) a'‖ :=
          norm_add_le _ _
    _ ≤ ‖septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a' +
          septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a'‖ +
        ‖septic_quartic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ +
        ‖septic_quartic_cross (𝕂 := 𝕂) V₃ (V₄ + V₅ + V₆ + R₇) a'‖ := by
          linarith [norm_add_le
            (septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a' +
              septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a')
            (septic_quartic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a')]
    _ ≤ ‖septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a'‖ +
        ‖septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a'‖ +
        ‖septic_quartic_Q (𝕂 := 𝕂) (V₄ + V₅ + V₆ + R₇) a'‖ +
        ‖septic_quartic_cross (𝕂 := 𝕂) V₃ (V₄ + V₅ + V₆ + R₇) a'‖ := by
          linarith [norm_add_le (septic_quartic_L (𝕂 := 𝕂) x (V₆ + R₇) a')
            (septic_quartic_cross (𝕂 := 𝕂) V₂ (V₅ + V₆ + R₇) a')]
    _ ≤ 50000000 * s ^ 9 := by linarith

set_option maxHeartbeats 8000000 in
/-- The old Group C+D expression, after all degree-7 and degree-8 pieces are
removed, is exactly the sum of the three named `C₃`, `C₄`, and `C₅` joint
residuals. -/
theorem septic_group_CD_sub_C345_eq_joint_residuals
    [NormOneClass 𝔸] [CompleteSpace 𝔸] (a b : 𝔸) :
    septic_group_CD_expr (𝕂 := 𝕂) a b -
        septic_d7_C3_poly (𝕂 := 𝕂) a b - septic_d7_C4_poly (𝕂 := 𝕂) a b -
        septic_d7_C5_poly (𝕂 := 𝕂) a b - septic_d8_C3_poly (𝕂 := 𝕂) a b -
        septic_d8_C4_poly (𝕂 := 𝕂) a b - septic_d8_C5_poly (𝕂 := 𝕂) a b =
      septic_C3_joint_residual (𝕂 := 𝕂) a b +
        septic_C4_joint_residual (𝕂 := 𝕂) a b +
        septic_C5_joint_residual (𝕂 := 𝕂) a b := by
  have h := group_CD_eq_three_residuals (𝕂 := 𝕂) a b
  dsimp only at h
  unfold septic_group_CD_expr septic_C3_joint_residual
    septic_C4_joint_residual septic_C5_joint_residual
  unfold septic_d8_P2_C5_lin_poly
  dsimp only
  linear_combination (norm := abel) h
  match_scalars <;> ring

set_option maxHeartbeats 8000000 in
/-- The full 15-piece Group C+D+E+F cancellation block is `O(s⁹)`. -/
theorem norm_septic_group_CDEF_le
    [NormOneClass 𝔸] [CompleteSpace 𝔸] (a b : 𝔸)
    (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖septic_group_CDEF_expr (𝕂 := 𝕂) a b‖ ≤
      300000000 * (‖a‖ + ‖b‖) ^ 9 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hs9_nn : (0 : ℝ) ≤ s ^ 9 := pow_nonneg hs_nn 9
  have h3 := norm_septic_C3_joint_residual_le (𝕂 := 𝕂) a b hab
  have h4 := norm_septic_C4_joint_residual_le (𝕂 := 𝕂) a b hab
  have h5raw := norm_septic_C5_joint_residual_le (𝕂 := 𝕂) a b hab
  have h5 : ‖septic_C5_joint_residual (𝕂 := 𝕂) a b‖ ≤ 5000000 * s ^ 9 := by
    simpa [septic_C5_joint_residual, hs_def] using h5raw
  have h6 := norm_septic_C6_joint_residual_le (𝕂 := 𝕂) a b hab
  have h7 := norm_septic_C7_joint_residual_le (𝕂 := 𝕂) a b hab
  rw [septic_group_CDEF_eq_joint_residuals (𝕂 := 𝕂) a b,
    septic_group_CD_sub_C345_eq_joint_residuals (𝕂 := 𝕂) a b]
  dsimp only at h6 h7 ⊢
  let C3 := septic_C3_joint_residual (𝕂 := 𝕂) a b
  let C4 := septic_C4_joint_residual (𝕂 := 𝕂) a b
  let C5 := septic_C5_joint_residual (𝕂 := 𝕂) a b
  let C6 := (bch_sextic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b)
      ((2 : 𝕂)⁻¹ • a) -
      bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a)) -
      septic_d7_C6_poly (𝕂 := 𝕂) a b - septic_d8_C6_poly (𝕂 := 𝕂) a b
  let C7 := (bch_septic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b)
      ((2 : 𝕂)⁻¹ • a) -
      bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a)) -
      septic_d8_C7_poly (𝕂 := 𝕂) a b
  change ‖(C3 + C4 + C5) + C6 + C7‖ ≤ _
  have htri : ‖(C3 + C4 + C5) + C6 + C7‖ ≤
      ‖C3‖ + ‖C4‖ + ‖C5‖ + ‖C6‖ + ‖C7‖ := by
    calc _ ≤ ‖(C3 + C4 + C5) + C6‖ + ‖C7‖ := norm_add_le _ _
      _ ≤ ‖C3 + C4 + C5‖ + ‖C6‖ + ‖C7‖ := by
        linarith [norm_add_le (C3 + C4 + C5) C6]
      _ ≤ ‖C3 + C4‖ + ‖C5‖ + ‖C6‖ + ‖C7‖ := by
        linarith [norm_add_le (C3 + C4) C5]
      _ ≤ ‖C3‖ + ‖C4‖ + ‖C5‖ + ‖C6‖ + ‖C7‖ := by
        linarith [norm_add_le C3 C4]
  calc ‖(C3 + C4 + C5) + C6 + C7‖
      ≤ ‖C3‖ + ‖C4‖ + ‖C5‖ + ‖C6‖ + ‖C7‖ := htri
    _ ≤ 200000000 * s ^ 9 + 50000000 * s ^ 9 + 5000000 * s ^ 9 +
        12000000 * s ^ 9 + 2000000 * s ^ 9 := by
      dsimp only [C3, C4, C5, C6, C7]
      rw [← hs_def] at h3 h4 h6 h7
      linarith
    _ ≤ 300000000 * s ^ 9 := by nlinarith [hs9_nn]



/-! ## Norm bounds for the smaller d8 pieces (2 cross + 1 Dynkin)

Direct polynomial norm bounds for d8 cross_V2_V4 (40 terms), cross_V3_V4
(66 terms), and the Dynkin sub-piece P_3_C4_quad (90 terms). The 4 larger
d8 parent pieces (P_2/P_3/P_5/P_6) and cross_V2_V5 would need split-half
emission; deferred to a future session.
-/

-- Per-Nat-index family for `septic_d8_cross_V2_V4_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8CrossV2V4TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-1 / 36864 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 1 => (1 / 36864 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 2 => (-1 / 36864 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 3 => (4 / 36864 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 4 => (-2 / 36864 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 5 => (2 / 36864 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 6 => (-4 / 36864 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 7 => (1 / 36864 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 8 => (3 / 36864 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 9 => (-6 / 36864 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 10 => (-6 / 36864 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 11 => (12 / 36864 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 12 => (-3 / 36864 : 𝕂) • (a * a * b * a * b * b * a * a)
  | 13 => (1 / 36864 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 14 => (-3 / 36864 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 15 => (3 / 36864 : 𝕂) • (a * a * b * b * a * b * a * a)
  | 16 => (-1 / 36864 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 17 => (-2 / 36864 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 18 => (4 / 36864 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 19 => (-2 / 36864 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 20 => (3 / 36864 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 21 => (4 / 36864 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 22 => (-12 / 36864 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 23 => (4 / 36864 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 24 => (-2 / 36864 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 25 => (2 / 36864 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 26 => (2 / 36864 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 27 => (-1 / 36864 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 28 => (2 / 36864 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 29 => (-4 / 36864 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 30 => (-1 / 36864 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 31 => (6 / 36864 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 32 => (-2 / 36864 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 33 => (-4 / 36864 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 34 => (6 / 36864 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 35 => (-4 / 36864 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 36 => (1 / 36864 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 37 => (2 / 36864 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 38 => (-3 / 36864 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 39 => (1 / 36864 : 𝕂) • (b * b * a * a * b * a * a * a)
  | _ => 0

/-- `Fin 40`-indexed wrapper for `SepticD8CrossV2V4TermN`. -/
noncomputable def SepticD8CrossV2V4Term (a b : 𝔸) (i : Fin 40) : 𝔸 :=
  SepticD8CrossV2V4TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d8_cross_V2_V4_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d8_cross_V2_V4_poly_eq_sum (a b : 𝔸) :
    septic_d8_cross_V2_V4_poly 𝕂 a b = ∑ i : Fin 40, SepticD8CrossV2V4Term (𝕂 := 𝕂) a b i := by
  unfold septic_d8_cross_V2_V4_poly SepticD8CrossV2V4Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8CrossV2V4TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8CrossV2V4TermN, zero_add]

-- Per-index uniform bound: `‖SepticD8CrossV2V4Term a b i‖ ≤ (12/36864) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8CrossV2V4Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 40, ‖SepticD8CrossV2V4Term (𝕂 := 𝕂) a b i‖ ≤ (12 / 36864 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-1 / 36864 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(1 / 36864 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-1 / 36864 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(4 / 36864 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-2 / 36864 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(2 / 36864 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-4 / 36864 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(1 / 36864 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(3 / 36864 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (3 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-6 / 36864 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-6 / 36864 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(12 / 36864 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-3 / 36864 : 𝕂) • (a * a * b * a * b * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-3 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a a s ha ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(1 / 36864 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-3 / 36864 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-3 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(3 / 36864 : 𝕂) • (a * a * b * b * a * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (3 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a a s ha ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-1 / 36864 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-2 / 36864 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(4 / 36864 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-2 / 36864 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(3 / 36864 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (3 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(4 / 36864 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-12 / 36864 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(4 / 36864 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-2 / 36864 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(2 / 36864 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(2 / 36864 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-1 / 36864 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(2 / 36864 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-4 / 36864 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-1 / 36864 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(6 / 36864 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-2 / 36864 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-4 / 36864 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(6 / 36864 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-4 / 36864 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(1 / 36864 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(2 / 36864 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-3 / 36864 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (-3 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(1 / 36864 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (12 / 36864 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 36864 : 𝕂) (12 / 36864 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨_ + 40, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_cross_V2_V4_poly`**:
`‖septic_d8_cross_V2_V4_poly(a,b)‖ ≤ (480/36864) · (‖a‖+‖b‖)⁸`.

40 explicit deg-8 terms, max |numerator| = 12, LCM = 36864.
Per-term uniform bound `(12/36864) · s^8` summed over Fin 40. -/
theorem norm_septic_d8_cross_V2_V4_poly_le (a b : 𝔸) :
    ‖septic_d8_cross_V2_V4_poly 𝕂 a b‖ ≤ (480 / 36864 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d8_cross_V2_V4_poly_eq_sum]
  calc ‖∑ i : Fin 40, SepticD8CrossV2V4Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 40, ‖SepticD8CrossV2V4Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 40, (12 / 36864 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8CrossV2V4Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 40 * ((12 / 36864 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (480 / 36864 : ℝ) * s^8 := by ring



-- Per-Nat-index family for `septic_d8_cross_V3_V4_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8CrossV3V4TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (1 / 110592 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 1 => (-2 / 110592 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 2 => (1 / 110592 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 3 => (2 / 110592 : 𝕂) • (a * a * a * b * b * a * b * b)
  | 4 => (-4 / 110592 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 5 => (2 / 110592 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 6 => (-4 / 110592 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 7 => (8 / 110592 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 8 => (1 / 110592 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 9 => (-2 / 110592 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 10 => (-6 / 110592 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 11 => (-4 / 110592 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 12 => (2 / 110592 : 𝕂) • (a * a * b * a * b * b * a * a)
  | 13 => (8 / 110592 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 14 => (-4 / 110592 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 15 => (-2 / 110592 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 16 => (5 / 110592 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 17 => (-2 / 110592 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 18 => (-2 / 110592 : 𝕂) • (a * a * b * b * a * b * a * a)
  | 19 => (4 / 110592 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 20 => (-2 / 110592 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 21 => (5 / 110592 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 22 => (-10 / 110592 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 23 => (-2 / 110592 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 24 => (14 / 110592 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 25 => (-5 / 110592 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 26 => (6 / 110592 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 27 => (-14 / 110592 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 28 => (8 / 110592 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 29 => (6 / 110592 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 30 => (-16 / 110592 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 31 => (8 / 110592 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 32 => (-1 / 110592 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 33 => (2 / 110592 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 34 => (-4 / 110592 : 𝕂) • (a * b * b * a * a * a * b * b)
  | 35 => (-1 / 110592 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 36 => (8 / 110592 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 37 => (-8 / 110592 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 38 => (2 / 110592 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 39 => (4 / 110592 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 40 => (-2 / 110592 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 41 => (-2 / 110592 : 𝕂) • (b * a * a * a * a * a * b * b)
  | 42 => (4 / 110592 : 𝕂) • (b * a * a * a * a * b * a * b)
  | 43 => (1 / 110592 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 44 => (-6 / 110592 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 45 => (2 / 110592 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 46 => (2 / 110592 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 47 => (-1 / 110592 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 48 => (-4 / 110592 : 𝕂) • (b * a * b * a * a * a * a * b)
  | 49 => (10 / 110592 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 50 => (-8 / 110592 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 51 => (-8 / 110592 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 52 => (2 / 110592 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 53 => (16 / 110592 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 54 => (-4 / 110592 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 55 => (-8 / 110592 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 56 => (4 / 110592 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 57 => (2 / 110592 : 𝕂) • (b * b * a * a * a * a * a * b)
  | 58 => (-5 / 110592 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 59 => (4 / 110592 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 60 => (4 / 110592 : 𝕂) • (b * b * a * a * a * b * b * a)
  | 61 => (-1 / 110592 : 𝕂) • (b * b * a * a * b * a * a * a)
  | 62 => (-8 / 110592 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 63 => (2 / 110592 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 64 => (4 / 110592 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 65 => (-2 / 110592 : 𝕂) • (b * b * a * b * b * a * a * a)
  | _ => 0

/-- `Fin 66`-indexed wrapper for `SepticD8CrossV3V4TermN`. -/
noncomputable def SepticD8CrossV3V4Term (a b : 𝔸) (i : Fin 66) : 𝔸 :=
  SepticD8CrossV3V4TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d8_cross_V3_V4_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d8_cross_V3_V4_poly_eq_sum (a b : 𝔸) :
    septic_d8_cross_V3_V4_poly 𝕂 a b = ∑ i : Fin 66, SepticD8CrossV3V4Term (𝕂 := 𝕂) a b i := by
  unfold septic_d8_cross_V3_V4_poly SepticD8CrossV3V4Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8CrossV3V4TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8CrossV3V4TermN, zero_add]

-- Per-index uniform bound: `‖SepticD8CrossV3V4Term a b i‖ ≤ (16/110592) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8CrossV3V4Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 66, ‖SepticD8CrossV3V4Term (𝕂 := 𝕂) a b i‖ ≤ (16 / 110592 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(1 / 110592 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(1 / 110592 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (a * a * a * b * b * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b b s ha ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-4 / 110592 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-4 / 110592 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(8 / 110592 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(1 / 110592 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-6 / 110592 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-4 / 110592 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (a * a * b * a * b * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a a s ha ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(8 / 110592 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-4 / 110592 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(5 / 110592 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (5 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * a * b * b * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a a s ha ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(4 / 110592 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(5 / 110592 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (5 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-10 / 110592 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-10 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(14 / 110592 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (14 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-5 / 110592 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-5 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(6 / 110592 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-14 / 110592 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-14 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(8 / 110592 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(6 / 110592 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-16 / 110592 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(8 / 110592 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-1 / 110592 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-4 / 110592 : 𝕂) • (a * b * b * a * a * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b b s ha hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-1 / 110592 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(8 / 110592 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-8 / 110592 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(4 / 110592 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (b * a * a * a * a * a * b * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b b s hb ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(4 / 110592 : 𝕂) • (b * a * a * a * a * b * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a b s hb ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(1 / 110592 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-6 / 110592 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-1 / 110592 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-4 / 110592 : 𝕂) • (b * a * b * a * a * a * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a b s hb ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(10 / 110592 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (10 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-8 / 110592 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-8 / 110592 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(16 / 110592 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-4 / 110592 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-8 / 110592 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(4 / 110592 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (b * b * a * a * a * a * a * b)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a b s hb hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-5 / 110592 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-5 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(4 / 110592 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(4 / 110592 : 𝕂) • (b * b * a * a * a * b * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b a s hb hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-1 / 110592 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-8 / 110592 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(2 / 110592 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(4 / 110592 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-2 / 110592 : 𝕂) • (b * b * a * b * b * a * a * a)‖ ≤ (16 / 110592 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 110592 : 𝕂) (16 / 110592 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a a s hb hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨_ + 66, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_cross_V3_V4_poly`**:
`‖septic_d8_cross_V3_V4_poly(a,b)‖ ≤ (1056/110592) · (‖a‖+‖b‖)⁸`.

66 explicit deg-8 terms, max |numerator| = 16, LCM = 110592.
Per-term uniform bound `(16/110592) · s^8` summed over Fin 66. -/
theorem norm_septic_d8_cross_V3_V4_poly_le (a b : 𝔸) :
    ‖septic_d8_cross_V3_V4_poly 𝕂 a b‖ ≤ (1056 / 110592 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d8_cross_V3_V4_poly_eq_sum]
  calc ‖∑ i : Fin 66, SepticD8CrossV3V4Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 66, ‖SepticD8CrossV3V4Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 66, (16 / 110592 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8CrossV3V4Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 66 * ((16 / 110592 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (1056 / 110592 : ℝ) * s^8 := by ring



-- Per-Nat-index family for `septic_d8_P3_C4_quad_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P3C4QuadTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-1 / 221184 : 𝕂) • (a * a * a * a * b * a * a * b)
  | 1 => (2 / 221184 : 𝕂) • (a * a * a * a * b * a * b * a)
  | 2 => (-2 / 221184 : 𝕂) • (a * a * a * a * b * a * b * b)
  | 3 => (-1 / 221184 : 𝕂) • (a * a * a * a * b * b * a * a)
  | 4 => (4 / 221184 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 5 => (-2 / 221184 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 6 => (4 / 221184 : 𝕂) • (a * a * a * b * a * a * a * b)
  | 7 => (-8 / 221184 : 𝕂) • (a * a * a * b * a * a * b * a)
  | 8 => (8 / 221184 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 9 => (4 / 221184 : 𝕂) • (a * a * a * b * a * b * a * a)
  | 10 => (-16 / 221184 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 11 => (8 / 221184 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 12 => (-2 / 221184 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 13 => (4 / 221184 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 14 => (-4 / 221184 : 𝕂) • (a * a * a * b * b * a * b * b)
  | 15 => (-2 / 221184 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 16 => (8 / 221184 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 17 => (-4 / 221184 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 18 => (-5 / 221184 : 𝕂) • (a * a * b * a * a * a * a * b)
  | 19 => (8 / 221184 : 𝕂) • (a * a * b * a * a * a * b * a)
  | 20 => (-10 / 221184 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 21 => (20 / 221184 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 22 => (-14 / 221184 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 23 => (-4 / 221184 : 𝕂) • (a * a * b * a * b * a * a * a)
  | 24 => (4 / 221184 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 25 => (8 / 221184 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 26 => (2 / 221184 : 𝕂) • (a * a * b * a * b * b * a * a)
  | 27 => (-16 / 221184 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 28 => (8 / 221184 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 29 => (1 / 221184 : 𝕂) • (a * a * b * b * a * a * a * a)
  | 30 => (2 / 221184 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 31 => (-4 / 221184 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 32 => (4 / 221184 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 33 => (-2 / 221184 : 𝕂) • (a * a * b * b * a * b * a * a)
  | 34 => (-8 / 221184 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 35 => (4 / 221184 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 36 => (2 / 221184 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 37 => (2 / 221184 : 𝕂) • (a * b * a * a * a * a * a * b)
  | 38 => (4 / 221184 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 39 => (-8 / 221184 : 𝕂) • (a * b * a * a * a * b * a * a)
  | 40 => (-8 / 221184 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 41 => (12 / 221184 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 42 => (8 / 221184 : 𝕂) • (a * b * a * a * b * a * a * a)
  | 43 => (-16 / 221184 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 44 => (4 / 221184 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 45 => (-2 / 221184 : 𝕂) • (a * b * a * b * a * a * a * a)
  | 46 => (-8 / 221184 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 47 => (16 / 221184 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 48 => (-16 / 221184 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 49 => (32 / 221184 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 50 => (-16 / 221184 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 51 => (-4 / 221184 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 52 => (4 / 221184 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 53 => (-12 / 221184 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 54 => (8 / 221184 : 𝕂) • (a * b * b * a * a * a * b * b)
  | 55 => (14 / 221184 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 56 => (-16 / 221184 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 57 => (-8 / 221184 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 58 => (16 / 221184 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 59 => (-4 / 221184 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 60 => (2 / 221184 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 61 => (-8 / 221184 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 62 => (4 / 221184 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 63 => (-2 / 221184 : 𝕂) • (b * a * a * a * a * a * b * a)
  | 64 => (5 / 221184 : 𝕂) • (b * a * a * a * a * b * a * a)
  | 65 => (-4 / 221184 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 66 => (-4 / 221184 : 𝕂) • (b * a * a * a * b * a * a * a)
  | 67 => (8 / 221184 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 68 => (-2 / 221184 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 69 => (1 / 221184 : 𝕂) • (b * a * a * b * a * a * a * a)
  | 70 => (-4 / 221184 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 71 => (2 / 221184 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 72 => (8 / 221184 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 73 => (-20 / 221184 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 74 => (16 / 221184 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 75 => (16 / 221184 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 76 => (-32 / 221184 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 77 => (8 / 221184 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 78 => (-4 / 221184 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 79 => (16 / 221184 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 80 => (-8 / 221184 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 81 => (-4 / 221184 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 82 => (10 / 221184 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 83 => (-8 / 221184 : 𝕂) • (b * b * a * a * a * b * b * a)
  | 84 => (-8 / 221184 : 𝕂) • (b * b * a * a * b * a * a * a)
  | 85 => (16 / 221184 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 86 => (-4 / 221184 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 87 => (2 / 221184 : 𝕂) • (b * b * a * b * a * a * a * a)
  | 88 => (-8 / 221184 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 89 => (4 / 221184 : 𝕂) • (b * b * a * b * b * a * a * a)
  | _ => 0

/-- `Fin 90`-indexed wrapper for `SepticD8P3C4QuadTermN`. -/
noncomputable def SepticD8P3C4QuadTerm (a b : 𝔸) (i : Fin 90) : 𝔸 :=
  SepticD8P3C4QuadTermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d8_P3_C4_quad_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d8_P3_C4_quad_poly_eq_sum (a b : 𝔸) :
    septic_d8_P3_C4_quad_poly 𝕂 a b = ∑ i : Fin 90, SepticD8P3C4QuadTerm (𝕂 := 𝕂) a b i := by
  unfold septic_d8_P3_C4_quad_poly SepticD8P3C4QuadTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P3C4QuadTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P3C4QuadTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P3C4QuadTerm a b i‖ ≤ (32/221184) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P3C4QuadTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 90, ‖SepticD8P3C4QuadTerm (𝕂 := 𝕂) a b i‖ ≤ (32 / 221184 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-1 / 221184 : 𝕂) • (a * a * a * a * b * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a b s ha ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (a * a * a * a * b * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b a s ha ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (a * a * a * a * b * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b b s ha ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-1 / 221184 : 𝕂) • (a * a * a * a * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a a s ha ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * a * a * b * a * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a b s ha ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (a * a * a * b * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b a s ha ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * a * a * b * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a a s ha ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-16 / 221184 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (a * a * a * b * b * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b b s ha ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-5 / 221184 : 𝕂) • (a * a * b * a * a * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-5 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a b s ha ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * a * b * a * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b a s ha ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-10 / 221184 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-10 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(20 / 221184 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-14 / 221184 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-14 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (a * a * b * a * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a a s ha ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (a * a * b * a * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a a s ha ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-16 / 221184 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(1 / 221184 : 𝕂) • (a * a * b * b * a * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a a s ha ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (a * a * b * b * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a a s ha ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (a * b * a * a * a * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a b s ha hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (a * b * a * a * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a a s ha hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(12 / 221184 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * b * a * a * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a a s ha hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-16 / 221184 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (a * b * a * b * a * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a a s ha hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(16 / 221184 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-16 / 221184 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(32 / 221184 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-16 / 221184 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-12 / 221184 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (a * b * b * a * a * a * b * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b b s ha hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(14 / 221184 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (14 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-16 / 221184 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(16 / 221184 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (b * a * a * a * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b a s hb ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(5 / 221184 : 𝕂) • (b * a * a * a * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (5 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a a s hb ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (b * a * a * a * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a a s hb ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-2 / 221184 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(1 / 221184 : 𝕂) • (b * a * a * b * a * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a a s hb ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-20 / 221184 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(16 / 221184 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(16 / 221184 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-32 / 221184 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(8 / 221184 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(16 / 221184 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(10 / 221184 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (10 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (b * b * a * a * a * b * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b a s hb hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(16 / 221184 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(-4 / 221184 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(2 / 221184 : 𝕂) • (b * b * a * b * a * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a a s hb hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(-8 / 221184 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(4 / 221184 : 𝕂) • (b * b * a * b * b * a * a * a)‖ ≤ (32 / 221184 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 221184 : 𝕂) (32 / 221184 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a a s hb hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨_ + 90, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_P3_C4_quad_poly`**:
`‖septic_d8_P3_C4_quad_poly(a,b)‖ ≤ (2880/221184) · (‖a‖+‖b‖)⁸`.

90 explicit deg-8 terms, max |numerator| = 32, LCM = 221184.
Per-term uniform bound `(32/221184) · s^8` summed over Fin 90. -/
theorem norm_septic_d8_P3_C4_quad_poly_le (a b : 𝔸) :
    ‖septic_d8_P3_C4_quad_poly 𝕂 a b‖ ≤ (2880 / 221184 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d8_P3_C4_quad_poly_eq_sum]
  calc ‖∑ i : Fin 90, SepticD8P3C4QuadTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 90, ‖SepticD8P3C4QuadTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 90, (32 / 221184 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P3C4QuadTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 90 * ((32 / 221184 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (2880 / 221184 : ℝ) * s^8 := by ring



/-! ## Norm bounds for the larger d8 parent pieces (split-half)

Direct polynomial norm bounds for the 5 d8 parent pieces that require
split-half Finset.sum emission (each has >124 terms; single-sum hits the
simp recursion limit):

  septic_d8_P2_poly         (186 terms)
  septic_d8_P3_poly         (166 terms)
  septic_d8_P5_poly         (146 terms)
  septic_d8_P6_poly         (126 terms)
  septic_d8_cross_V2_V5_poly (154 terms)

Combined with sessions 53-55, this completes the per-piece norm-bound
infrastructure for all 9 d8 parent pieces, all 9 non-Dynkin + 2 Dynkin
sub-pieces, and all 6 d7 parent pieces + 3 sub-pieces + 1 Dynkin
sub-piece.
-/

-- Per-Nat-index family for the first half of `septic_d8_P2_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P2FirstTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (62 / 7741440 : 𝕂) • (a * a * a * a * a * a * b * b)
  | 1 => (-64 / 7741440 : 𝕂) • (a * a * a * a * a * b * a * b)
  | 2 => (-308 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * a)
  | 3 => (-248 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * b)
  | 4 => (-267 / 7741440 : 𝕂) • (a * a * a * a * b * a * a * b)
  | 5 => (854 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * a)
  | 6 => (354 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * b)
  | 7 => (343 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * a)
  | 8 => (396 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 9 => (490 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 10 => (336 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * b)
  | 11 => (468 / 7741440 : 𝕂) • (a * a * a * b * a * a * a * b)
  | 12 => (-336 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * a)
  | 13 => (452 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 14 => (-1372 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * a)
  | 15 => (-1186 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 16 => (-1134 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 17 => (-644 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * b)
  | 18 => (-80 / 7741440 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 19 => (-238 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 20 => (56 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * b)
  | 21 => (-294 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 22 => (-448 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 23 => (-308 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 24 => (-176 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * b)
  | 25 => (-435 / 7741440 : 𝕂) • (a * a * b * a * a * a * a * b)
  | 26 => (336 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * a)
  | 27 => (-94 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 28 => (-1228 / 7741440 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 29 => (154 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 30 => (-476 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * b)
  | 31 => (1372 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * a)
  | 32 => (1726 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 33 => (2562 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 34 => (1400 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 35 => (266 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * a)
  | 36 => (560 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 37 => (924 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 38 => (496 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * b)
  | 39 => (-343 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * a)
  | 40 => (-276 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 41 => (-658 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 42 => (-392 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 43 => (-266 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * a)
  | 44 => (-224 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 45 => (-560 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 46 => (-400 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * b)
  | 47 => (294 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 48 => (224 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * b)
  | 49 => (560 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * a)
  | 50 => (160 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * b)
  | 51 => (160 / 7741440 : 𝕂) • (a * a * b * b * b * b * a * b)
  | 52 => (112 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * a)
  | 53 => (32 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * b)
  | 54 => (174 / 7741440 : 𝕂) • (a * b * a * a * a * a * a * b)
  | 55 => (32 / 7741440 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 56 => (-336 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * a)
  | 57 => (578 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 58 => (-518 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 59 => (-224 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * b)
  | 60 => (336 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * a)
  | 61 => (396 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * b)
  | 62 => (-70 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 63 => (756 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * b)
  | 64 => (658 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 65 => (672 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * b)
  | 66 => (196 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * a)
  | 67 => (384 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * b)
  | 68 => (-854 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * a)
  | 69 => (-1438 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 70 => (70 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 71 => (-28 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 72 => (-2562 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 73 => (-3136 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 74 => (-1120 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 75 => (-1184 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * b)
  | 76 => (238 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 77 => (336 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * b)
  | 78 => (720 / 7741440 : 𝕂) • (a * b * a * b * b * a * b * b)
  | 79 => (-560 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * a)
  | 80 => (-960 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * b)
  | 81 => (-336 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * a)
  | 82 => (-192 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * b)
  | 83 => (308 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * a)
  | 84 => (368 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 85 => (518 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 86 => (224 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * b)
  | 87 => (-154 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 88 => (140 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 89 => (-176 / 7741440 : 𝕂) • (a * b * b * a * a * b * b * b)
  | 90 => (1134 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 91 => (1092 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * b)
  | 92 => (1120 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * a)
  | _ => 0

/-- `Fin 93`-indexed wrapper for `SepticD8P2FirstTermN`. -/
noncomputable def SepticD8P2FirstTerm (a b : 𝔸) (i : Fin 93) : 𝔸 :=
  SepticD8P2FirstTermN (𝕂 := 𝕂) a b i.val

-- The explicit first-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P2First_explicit_eq_sum (a b : 𝔸) :
    (62 / 7741440 : 𝕂) • (a * a * a * a * a * a * b * b) +
      (-64 / 7741440 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (-308 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (-248 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * b) +
      (-267 / 7741440 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (854 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (354 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * b) +
      (343 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (396 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (490 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (336 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (468 / 7741440 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (-336 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (452 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (-1372 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-1186 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (-1134 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (-644 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-80 / 7741440 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (-238 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (56 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * b) +
      (-294 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (-448 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (-308 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (-176 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (-435 / 7741440 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (336 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (-94 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (-1228 / 7741440 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (154 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (-476 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (1372 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (1726 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (2562 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (1400 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (266 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * a) +
      (560 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (924 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (496 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-343 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (-276 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (-658 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (-392 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-266 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * a) +
      (-224 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (-560 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-400 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (294 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (224 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (560 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (160 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (160 / 7741440 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (112 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (32 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * b) +
      (174 / 7741440 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (32 / 7741440 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (-336 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (578 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (-518 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (-224 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (336 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (396 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (-70 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (756 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (658 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (672 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (196 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (384 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-854 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-1438 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (70 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (-28 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (-2562 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (-3136 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-1120 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (-1184 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (238 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (336 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (720 / 7741440 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-560 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (-960 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-336 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-192 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * b) +
      (308 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (368 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (518 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (224 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * b) +
      (-154 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (140 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-176 / 7741440 : 𝕂) • (a * b * b * a * a * b * b * b) +
      (1134 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (1092 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (1120 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * a) =
      ∑ i : Fin 93, SepticD8P2FirstTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P2FirstTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P2FirstTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P2FirstTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P2FirstTerm a b i‖ ≤ (3136/7741440) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P2FirstTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 93, ‖SepticD8P2FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (3136 / 7741440 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(62 / 7741440 : 𝕂) • (a * a * a * a * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (62 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b b s ha ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-64 / 7741440 : 𝕂) • (a * a * a * a * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a b s ha ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-308 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-308 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b a s ha ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-248 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-248 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b b s ha ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-267 / 7741440 : 𝕂) • (a * a * a * a * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-267 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a b s ha ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(854 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (854 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b a s ha ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(354 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (354 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b b s ha ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(343 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (343 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a a s ha ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(396 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (396 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(490 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (490 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b b s ha ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(468 / 7741440 : 𝕂) • (a * a * a * b * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (468 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a b s ha ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b a s ha ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(452 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (452 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-1372 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1372 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a a s ha ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-1186 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1186 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-1134 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1134 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-644 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-644 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b b s ha ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-80 / 7741440 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-238 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-238 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(56 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (56 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b b s ha ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-294 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-294 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-448 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-448 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-308 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-308 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-176 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-176 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b b s ha ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-435 / 7741440 : 𝕂) • (a * a * b * a * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-435 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a b s ha ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b a s ha ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-94 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-94 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-1228 / 7741440 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1228 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(154 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (154 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-476 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-476 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b b s ha ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(1372 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1372 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a a s ha ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(1726 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1726 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(2562 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (2562 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(1400 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1400 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(266 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (266 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a a s ha ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(560 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(924 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (924 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(496 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (496 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b b s ha ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-343 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-343 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a a s ha ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-276 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-276 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-658 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-658 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-392 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-392 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-266 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-266 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a a s ha ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-224 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-560 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-400 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-400 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b b s ha ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(294 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (294 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(224 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a b s ha ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(560 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b a s ha ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(160 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (160 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b b s ha ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(160 / 7741440 : 𝕂) • (a * a * b * b * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (160 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a b s ha ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(112 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b a s ha ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(32 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b b s ha ha hb hb hb hb hb hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(174 / 7741440 : 𝕂) • (a * b * a * a * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (174 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a b s ha hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(32 / 7741440 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a a s ha hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(578 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (578 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-518 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-518 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-224 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b b s ha hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a a s ha hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(396 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (396 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a b s ha hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-70 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-70 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(756 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (756 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b b s ha hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(658 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (658 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(672 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (672 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a b s ha hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(196 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (196 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b a s ha hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(384 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (384 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b b s ha hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-854 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-854 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a a s ha hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(-1438 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1438 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(70 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (70 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-28 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-28 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-2562 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-2562 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-3136 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-3136 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-1120 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1120 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-1184 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1184 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b b s ha hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(238 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (238 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a b s ha hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(720 / 7741440 : 𝕂) • (a * b * a * b * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (720 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b b s ha hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(-560 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a a s ha hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(-960 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-960 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a b s ha hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b a s ha hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-192 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b b s ha hb ha hb hb hb hb hb (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(308 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (308 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a a s ha hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(368 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (368 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(518 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (518 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(224 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b b s ha hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-154 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-154 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(140 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (140 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(-176 / 7741440 : 𝕂) • (a * b * b * a * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-176 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b b s ha hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(1134 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1134 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(1092 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1092 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a b s ha hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(1120 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1120 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨_ + 93, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the first half.
theorem norm_SepticD8P2FirstSum_le (a b : 𝔸) :
    ‖∑ i : Fin 93, SepticD8P2FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (93 * 3136 / 7741440 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 93, SepticD8P2FirstTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 93, ‖SepticD8P2FirstTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 93, (3136 / 7741440 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P2FirstTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 93 * ((3136 / 7741440 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (93 * 3136 / 7741440 : ℝ) * s^8 := by ring

-- Per-Nat-index family for the second half of `septic_d8_P2_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P2SecondTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (1056 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * b)
  | 1 => (560 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 2 => (720 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * b)
  | 3 => (560 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * a)
  | 4 => (480 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * b)
  | 5 => (-490 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 6 => (-560 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * b)
  | 7 => (-196 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * a)
  | 8 => (-176 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * b)
  | 9 => (-924 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 10 => (-1184 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * b)
  | 11 => (-560 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * a)
  | 12 => (-640 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * b)
  | 13 => (308 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 14 => (384 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * b)
  | 15 => (336 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * a)
  | 16 => (480 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * b)
  | 17 => (-112 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * a)
  | 18 => (-192 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * b)
  | 19 => (-174 / 7741440 : 𝕂) • (b * a * a * a * a * a * b * a)
  | 20 => (435 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * a)
  | 21 => (336 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * b)
  | 22 => (-368 / 7741440 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 23 => (-468 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * a)
  | 24 => (-1680 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * b)
  | 25 => (1438 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 26 => (-336 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * b)
  | 27 => (276 / 7741440 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 28 => (560 / 7741440 : 𝕂) • (b * a * a * a * b * b * b * a)
  | 29 => (267 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * a)
  | 30 => (1680 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * b)
  | 31 => (-396 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * a)
  | 32 => (840 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * b)
  | 33 => (-1726 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 34 => (-336 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * b)
  | 35 => (-1092 / 7741440 : 𝕂) • (b * a * a * b * a * b * b * a)
  | 36 => (80 / 7741440 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 37 => (-336 / 7741440 : 𝕂) • (b * a * a * b * b * a * b * a)
  | 38 => (-224 / 7741440 : 𝕂) • (b * a * a * b * b * b * a * a)
  | 39 => (-384 / 7741440 : 𝕂) • (b * a * a * b * b * b * b * a)
  | 40 => (64 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * a)
  | 41 => (-336 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * b)
  | 42 => (-578 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 43 => (-504 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * b)
  | 44 => (1228 / 7741440 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 45 => (-140 / 7741440 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 46 => (1186 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 47 => (336 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * b)
  | 48 => (3136 / 7741440 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 49 => (224 / 7741440 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 50 => (1184 / 7741440 : 𝕂) • (b * a * b * a * b * b * b * a)
  | 51 => (-396 / 7741440 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 52 => (-672 / 7741440 : 𝕂) • (b * a * b * b * a * a * b * a)
  | 53 => (-560 / 7741440 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 54 => (-720 / 7741440 : 𝕂) • (b * a * b * b * a * b * b * a)
  | 55 => (448 / 7741440 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 56 => (960 / 7741440 : 𝕂) • (b * a * b * b * b * a * b * a)
  | 57 => (-160 / 7741440 : 𝕂) • (b * a * b * b * b * b * a * a)
  | 58 => (192 / 7741440 : 𝕂) • (b * a * b * b * b * b * b * a)
  | 59 => (-62 / 7741440 : 𝕂) • (b * b * a * a * a * a * a * a)
  | 60 => (-32 / 7741440 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 61 => (94 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 62 => (504 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * b)
  | 63 => (-224 / 7741440 : 𝕂) • (b * b * a * a * a * b * b * a)
  | 64 => (-452 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * a)
  | 65 => (-840 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * b)
  | 66 => (28 / 7741440 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 67 => (392 / 7741440 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 68 => (176 / 7741440 : 𝕂) • (b * b * a * a * b * b * b * a)
  | 69 => (-354 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * a)
  | 70 => (336 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * b)
  | 71 => (-756 / 7741440 : 𝕂) • (b * b * a * b * a * a * b * a)
  | 72 => (-1400 / 7741440 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 73 => (-1056 / 7741440 : 𝕂) • (b * b * a * b * a * b * b * a)
  | 74 => (-56 / 7741440 : 𝕂) • (b * b * a * b * b * a * a * a)
  | 75 => (-720 / 7741440 : 𝕂) • (b * b * a * b * b * a * b * a)
  | 76 => (-160 / 7741440 : 𝕂) • (b * b * a * b * b * b * a * a)
  | 77 => (-480 / 7741440 : 𝕂) • (b * b * a * b * b * b * b * a)
  | 78 => (248 / 7741440 : 𝕂) • (b * b * b * a * a * a * a * a)
  | 79 => (224 / 7741440 : 𝕂) • (b * b * b * a * a * a * b * a)
  | 80 => (476 / 7741440 : 𝕂) • (b * b * b * a * a * b * a * a)
  | 81 => (176 / 7741440 : 𝕂) • (b * b * b * a * a * b * b * a)
  | 82 => (644 / 7741440 : 𝕂) • (b * b * b * a * b * a * a * a)
  | 83 => (1184 / 7741440 : 𝕂) • (b * b * b * a * b * a * b * a)
  | 84 => (400 / 7741440 : 𝕂) • (b * b * b * a * b * b * a * a)
  | 85 => (640 / 7741440 : 𝕂) • (b * b * b * a * b * b * b * a)
  | 86 => (-336 / 7741440 : 𝕂) • (b * b * b * b * a * a * a * a)
  | 87 => (-384 / 7741440 : 𝕂) • (b * b * b * b * a * a * b * a)
  | 88 => (-496 / 7741440 : 𝕂) • (b * b * b * b * a * b * a * a)
  | 89 => (-480 / 7741440 : 𝕂) • (b * b * b * b * a * b * b * a)
  | 90 => (176 / 7741440 : 𝕂) • (b * b * b * b * b * a * a * a)
  | 91 => (192 / 7741440 : 𝕂) • (b * b * b * b * b * a * b * a)
  | 92 => (-32 / 7741440 : 𝕂) • (b * b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 93`-indexed wrapper for `SepticD8P2SecondTermN`. -/
noncomputable def SepticD8P2SecondTerm (a b : 𝔸) (i : Fin 93) : 𝔸 :=
  SepticD8P2SecondTermN (𝕂 := 𝕂) a b i.val

-- The explicit second-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P2Second_explicit_eq_sum (a b : 𝔸) :
    (1056 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * b) +
      (560 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (720 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (560 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (480 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * b) +
      (-490 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-560 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (-196 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (-176 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * b) +
      (-924 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (-1184 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-560 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (-640 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * b) +
      (308 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (384 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (336 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (480 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * b) +
      (-112 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * a) +
      (-192 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * b) +
      (-174 / 7741440 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (435 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (336 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (-368 / 7741440 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (-468 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (-1680 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (1438 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-336 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (276 / 7741440 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (560 / 7741440 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (267 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (1680 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (-396 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (840 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (-1726 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (-336 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (-1092 / 7741440 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (80 / 7741440 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (-336 / 7741440 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-224 / 7741440 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (-384 / 7741440 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (64 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (-336 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (-578 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (-504 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * b) +
      (1228 / 7741440 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (-140 / 7741440 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (1186 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (336 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (3136 / 7741440 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (224 / 7741440 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (1184 / 7741440 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-396 / 7741440 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (-672 / 7741440 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (-560 / 7741440 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (-720 / 7741440 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (448 / 7741440 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (960 / 7741440 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (-160 / 7741440 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (192 / 7741440 : 𝕂) • (b * a * b * b * b * b * b * a) +
      (-62 / 7741440 : 𝕂) • (b * b * a * a * a * a * a * a) +
      (-32 / 7741440 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (94 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (504 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * b) +
      (-224 / 7741440 : 𝕂) • (b * b * a * a * a * b * b * a) +
      (-452 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (-840 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (28 / 7741440 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (392 / 7741440 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (176 / 7741440 : 𝕂) • (b * b * a * a * b * b * b * a) +
      (-354 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * a) +
      (336 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (-756 / 7741440 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (-1400 / 7741440 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (-1056 / 7741440 : 𝕂) • (b * b * a * b * a * b * b * a) +
      (-56 / 7741440 : 𝕂) • (b * b * a * b * b * a * a * a) +
      (-720 / 7741440 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-160 / 7741440 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-480 / 7741440 : 𝕂) • (b * b * a * b * b * b * b * a) +
      (248 / 7741440 : 𝕂) • (b * b * b * a * a * a * a * a) +
      (224 / 7741440 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (476 / 7741440 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (176 / 7741440 : 𝕂) • (b * b * b * a * a * b * b * a) +
      (644 / 7741440 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (1184 / 7741440 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (400 / 7741440 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (640 / 7741440 : 𝕂) • (b * b * b * a * b * b * b * a) +
      (-336 / 7741440 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (-384 / 7741440 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (-496 / 7741440 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (-480 / 7741440 : 𝕂) • (b * b * b * b * a * b * b * a) +
      (176 / 7741440 : 𝕂) • (b * b * b * b * b * a * a * a) +
      (192 / 7741440 : 𝕂) • (b * b * b * b * b * a * b * a) +
      (-32 / 7741440 : 𝕂) • (b * b * b * b * b * b * a * a) =
      ∑ i : Fin 93, SepticD8P2SecondTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P2SecondTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P2SecondTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P2SecondTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P2SecondTerm a b i‖ ≤ (3136/7741440) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P2SecondTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 93, ‖SepticD8P2SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (3136 / 7741440 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(1056 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1056 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b b s ha hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(560 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(720 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (720 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a b s ha hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(560 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b a s ha hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(480 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (480 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b b s ha hb hb ha hb hb hb hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-490 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-490 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-560 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a b s ha hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-196 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-196 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b a s ha hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-176 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-176 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b b s ha hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-924 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-924 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-1184 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1184 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a b s ha hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-560 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b a s ha hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-640 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-640 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b b s ha hb hb hb ha hb hb hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(308 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (308 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(384 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (384 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a b s ha hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b a s ha hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(480 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (480 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b b s ha hb hb hb hb ha hb hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-112 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a a s ha hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-192 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a b s ha hb hb hb hb hb ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-174 / 7741440 : 𝕂) • (b * a * a * a * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-174 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b a s hb ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(435 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (435 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a a s hb ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a b s hb ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-368 / 7741440 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-368 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-468 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-468 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a a s hb ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-1680 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1680 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a b s hb ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(1438 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1438 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b b s hb ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(276 / 7741440 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (276 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(560 / 7741440 : 𝕂) • (b * a * a * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b a s hb ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(267 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (267 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a a s hb ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(1680 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1680 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a b s hb ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-396 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-396 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b a s hb ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(840 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (840 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b b s hb ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-1726 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1726 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a b s hb ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-1092 / 7741440 : 𝕂) • (b * a * a * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1092 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b a s hb ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(80 / 7741440 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (b * a * a * b * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b a s hb ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-224 / 7741440 : 𝕂) • (b * a * a * b * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a a s hb ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-384 / 7741440 : 𝕂) • (b * a * a * b * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-384 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b a s hb ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(64 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a a s hb ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a b s hb ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-578 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-578 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-504 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-504 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b b s hb ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(1228 / 7741440 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1228 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-140 / 7741440 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-140 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(1186 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1186 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a b s hb ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(3136 / 7741440 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (3136 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(224 / 7741440 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(1184 / 7741440 : 𝕂) • (b * a * b * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1184 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b a s hb ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-396 / 7741440 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-396 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-672 / 7741440 : 𝕂) • (b * a * b * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-672 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b a s hb ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-560 / 7741440 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-560 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-720 / 7741440 : 𝕂) • (b * a * b * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-720 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b a s hb ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(448 / 7741440 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (448 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(960 / 7741440 : 𝕂) • (b * a * b * b * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (960 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b a s hb ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-160 / 7741440 : 𝕂) • (b * a * b * b * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-160 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a a s hb ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(192 / 7741440 : 𝕂) • (b * a * b * b * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b b a s hb ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-62 / 7741440 : 𝕂) • (b * b * a * a * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-62 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a a s hb hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-32 / 7741440 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(94 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (94 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(504 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (504 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a b s hb hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-224 / 7741440 : 𝕂) • (b * b * a * a * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b a s hb hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-452 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-452 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-840 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-840 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a b s hb hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(28 / 7741440 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (28 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(392 / 7741440 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (392 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(176 / 7741440 : 𝕂) • (b * b * a * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (176 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b a s hb hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(-354 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-354 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a a s hb hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(336 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * b)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a b s hb hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-756 / 7741440 : 𝕂) • (b * b * a * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-756 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b a s hb hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-1400 / 7741440 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1400 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-1056 / 7741440 : 𝕂) • (b * b * a * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-1056 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b a s hb hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-56 / 7741440 : 𝕂) • (b * b * a * b * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-56 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a a s hb hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-720 / 7741440 : 𝕂) • (b * b * a * b * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-720 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b a s hb hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-160 / 7741440 : 𝕂) • (b * b * a * b * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-160 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a a s hb hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(-480 / 7741440 : 𝕂) • (b * b * a * b * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-480 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b b a s hb hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(248 / 7741440 : 𝕂) • (b * b * b * a * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (248 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a a s hb hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(224 / 7741440 : 𝕂) • (b * b * b * a * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b a s hb hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(476 / 7741440 : 𝕂) • (b * b * b * a * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (476 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a a s hb hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(176 / 7741440 : 𝕂) • (b * b * b * a * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (176 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b a s hb hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(644 / 7741440 : 𝕂) • (b * b * b * a * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (644 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a a s hb hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(1184 / 7741440 : 𝕂) • (b * b * b * a * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (1184 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b a s hb hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(400 / 7741440 : 𝕂) • (b * b * b * a * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (400 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a a s hb hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(640 / 7741440 : 𝕂) • (b * b * b * a * b * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (640 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b b a s hb hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(-336 / 7741440 : 𝕂) • (b * b * b * b * a * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a a s hb hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-384 / 7741440 : 𝕂) • (b * b * b * b * a * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-384 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b a s hb hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(-496 / 7741440 : 𝕂) • (b * b * b * b * a * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-496 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a a s hb hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(-480 / 7741440 : 𝕂) • (b * b * b * b * a * b * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-480 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b b a s hb hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(176 / 7741440 : 𝕂) • (b * b * b * b * b * a * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (176 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a a s hb hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(192 / 7741440 : 𝕂) • (b * b * b * b * b * a * b * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a b a s hb hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(-32 / 7741440 : 𝕂) • (b * b * b * b * b * b * a * a)‖ ≤ (3136 / 7741440 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 7741440 : 𝕂) (3136 / 7741440 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b b a a s hb hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 93, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the second half.
theorem norm_SepticD8P2SecondSum_le (a b : 𝔸) :
    ‖∑ i : Fin 93, SepticD8P2SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (93 * 3136 / 7741440 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 93, SepticD8P2SecondTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 93, ‖SepticD8P2SecondTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 93, (3136 / 7741440 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P2SecondTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 93 * ((3136 / 7741440 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (93 * 3136 / 7741440 : ℝ) * s^8 := by ring

-- Split `septic_d8_P2_poly` into two explicit halves.
set_option maxHeartbeats 16000000 in
theorem septic_d8_P2_poly_split (a b : 𝔸) :
    septic_d8_P2_poly 𝕂 a b =
    ((62 / 7741440 : 𝕂) • (a * a * a * a * a * a * b * b) +
      (-64 / 7741440 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (-308 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (-248 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * b) +
      (-267 / 7741440 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (854 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (354 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * b) +
      (343 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (396 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (490 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (336 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (468 / 7741440 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (-336 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (452 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (-1372 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-1186 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (-1134 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (-644 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-80 / 7741440 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (-238 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (56 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * b) +
      (-294 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (-448 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (-308 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (-176 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (-435 / 7741440 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (336 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (-94 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (-1228 / 7741440 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (154 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (-476 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (1372 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (1726 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (2562 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (1400 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (266 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * a) +
      (560 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (924 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (496 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-343 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (-276 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (-658 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (-392 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-266 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * a) +
      (-224 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (-560 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-400 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (294 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (224 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (560 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (160 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (160 / 7741440 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (112 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (32 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * b) +
      (174 / 7741440 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (32 / 7741440 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (-336 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (578 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (-518 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (-224 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (336 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (396 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (-70 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (756 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (658 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (672 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (196 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (384 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-854 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-1438 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (70 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (-28 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (-2562 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (-3136 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-1120 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (-1184 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (238 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (336 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (720 / 7741440 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-560 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (-960 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-336 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-192 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * b) +
      (308 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (368 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (518 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (224 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * b) +
      (-154 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (140 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-176 / 7741440 : 𝕂) • (a * b * b * a * a * b * b * b) +
      (1134 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (1092 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (1120 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * a)) +
    ((1056 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * b) +
      (560 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (720 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (560 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (480 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * b) +
      (-490 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-560 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (-196 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (-176 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * b) +
      (-924 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (-1184 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-560 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (-640 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * b) +
      (308 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (384 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (336 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (480 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * b) +
      (-112 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * a) +
      (-192 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * b) +
      (-174 / 7741440 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (435 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (336 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (-368 / 7741440 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (-468 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (-1680 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (1438 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-336 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (276 / 7741440 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (560 / 7741440 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (267 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (1680 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (-396 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (840 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (-1726 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (-336 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (-1092 / 7741440 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (80 / 7741440 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (-336 / 7741440 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-224 / 7741440 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (-384 / 7741440 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (64 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (-336 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (-578 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (-504 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * b) +
      (1228 / 7741440 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (-140 / 7741440 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (1186 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (336 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (3136 / 7741440 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (224 / 7741440 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (1184 / 7741440 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-396 / 7741440 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (-672 / 7741440 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (-560 / 7741440 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (-720 / 7741440 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (448 / 7741440 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (960 / 7741440 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (-160 / 7741440 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (192 / 7741440 : 𝕂) • (b * a * b * b * b * b * b * a) +
      (-62 / 7741440 : 𝕂) • (b * b * a * a * a * a * a * a) +
      (-32 / 7741440 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (94 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (504 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * b) +
      (-224 / 7741440 : 𝕂) • (b * b * a * a * a * b * b * a) +
      (-452 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (-840 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (28 / 7741440 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (392 / 7741440 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (176 / 7741440 : 𝕂) • (b * b * a * a * b * b * b * a) +
      (-354 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * a) +
      (336 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (-756 / 7741440 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (-1400 / 7741440 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (-1056 / 7741440 : 𝕂) • (b * b * a * b * a * b * b * a) +
      (-56 / 7741440 : 𝕂) • (b * b * a * b * b * a * a * a) +
      (-720 / 7741440 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-160 / 7741440 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-480 / 7741440 : 𝕂) • (b * b * a * b * b * b * b * a) +
      (248 / 7741440 : 𝕂) • (b * b * b * a * a * a * a * a) +
      (224 / 7741440 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (476 / 7741440 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (176 / 7741440 : 𝕂) • (b * b * b * a * a * b * b * a) +
      (644 / 7741440 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (1184 / 7741440 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (400 / 7741440 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (640 / 7741440 : 𝕂) • (b * b * b * a * b * b * b * a) +
      (-336 / 7741440 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (-384 / 7741440 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (-496 / 7741440 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (-480 / 7741440 : 𝕂) • (b * b * b * b * a * b * b * a) +
      (176 / 7741440 : 𝕂) • (b * b * b * b * b * a * a * a) +
      (192 / 7741440 : 𝕂) • (b * b * b * b * b * a * b * a) +
      (-32 / 7741440 : 𝕂) • (b * b * b * b * b * b * a * a)) := by
  unfold septic_d8_P2_poly
  abel

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_P2_poly`**:
`‖septic_d8_P2_poly(a,b)‖ ≤ (583296/7741440) · (‖a‖+‖b‖)^8`.

186 explicit deg-8 terms (split 93/93), max |numerator| = 3136, LCM = 7741440.
Uses the **split-half** Finset.sum approach: `≤ ‖first‖ + ‖second‖`. -/
theorem norm_septic_d8_P2_poly_le (a b : 𝔸) :
    ‖septic_d8_P2_poly 𝕂 a b‖ ≤ (583296 / 7741440 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hsdeg_nn : 0 ≤ s ^ 8 := pow_nonneg hs_nn 8
  rw [septic_d8_P2_poly_split,
      SepticD8P2First_explicit_eq_sum,
      SepticD8P2Second_explicit_eq_sum]
  calc ‖(∑ i : Fin 93, SepticD8P2FirstTerm (𝕂 := 𝕂) a b i) + (∑ i : Fin 93, SepticD8P2SecondTerm (𝕂 := 𝕂) a b i)‖
      ≤ ‖∑ i : Fin 93, SepticD8P2FirstTerm (𝕂 := 𝕂) a b i‖ +
          ‖∑ i : Fin 93, SepticD8P2SecondTerm (𝕂 := 𝕂) a b i‖ := norm_add_le _ _
    _ ≤ (93 * 3136 / 7741440 : ℝ) * s^8 +
          (93 * 3136 / 7741440 : ℝ) * s^8 :=
        add_le_add (norm_SepticD8P2FirstSum_le a b) (norm_SepticD8P2SecondSum_le a b)
    _ = (583296 / 7741440 : ℝ) * s^8 := by ring



-- Per-Nat-index family for the first half of `septic_d8_P3_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P3FirstTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-3 / 1105920 : 𝕂) • (a * a * a * a * a * a * a * b)
  | 1 => (21 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * a)
  | 2 => (6 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * b)
  | 3 => (-63 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * a)
  | 4 => (-45 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b)
  | 5 => (9 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a)
  | 6 => (10 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * b)
  | 7 => (105 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * a)
  | 8 => (112 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b)
  | 9 => (1 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a)
  | 10 => (20 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * b)
  | 11 => (-23 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a)
  | 12 => (-64 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 13 => (-6 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 14 => (-24 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * b)
  | 15 => (-105 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * a)
  | 16 => (-118 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b)
  | 17 => (-94 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a)
  | 18 => (-90 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 19 => (92 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a)
  | 20 => (136 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 21 => (-36 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 22 => (4 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b)
  | 23 => (-34 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 24 => (188 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 25 => (56 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * b)
  | 26 => (-64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 27 => (64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 28 => (-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 29 => (8 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * b)
  | 30 => (63 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * a)
  | 31 => (65 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b)
  | 32 => (94 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a)
  | 33 => (24 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 34 => (80 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 35 => (118 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 36 => (92 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b)
  | 37 => (-92 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a)
  | 38 => (-80 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 39 => (-408 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 40 => (-172 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 41 => (140 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a)
  | 42 => (-112 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 43 => (88 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 44 => (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b)
  | 45 => (23 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a)
  | 46 => (40 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 47 => (62 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 48 => (124 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 49 => (-140 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a)
  | 50 => (-212 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 51 => (-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 52 => (-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b)
  | 53 => (64 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 54 => (52 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b)
  | 55 => (28 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a)
  | 56 => (48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b)
  | 57 => (-40 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b)
  | 58 => (8 / 1105920 : 𝕂) • (a * a * b * b * b * b * b * a)
  | 59 => (-21 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * a)
  | 60 => (-26 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b)
  | 61 => (16 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 62 => (-94 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a)
  | 63 => (-128 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 64 => (16 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 65 => (94 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a)
  | 66 => (192 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b)
  | 67 => (-160 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 68 => (48 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b)
  | 69 => (-62 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 70 => (-192 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b)
  | 71 => (-40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a)
  | 72 => (-32 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b)
  | 73 => (-1 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a)
  | 74 => (-128 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 75 => (160 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 76 => (-352 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 77 => (408 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 78 => (992 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 79 => (-40 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 80 => (96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b)
  | 81 => (-188 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 82 => (-192 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b)
  | _ => 0

/-- `Fin 83`-indexed wrapper for `SepticD8P3FirstTermN`. -/
noncomputable def SepticD8P3FirstTerm (a b : 𝔸) (i : Fin 83) : 𝔸 :=
  SepticD8P3FirstTermN (𝕂 := 𝕂) a b i.val

-- The explicit first-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P3First_explicit_eq_sum (a b : 𝔸) :
    (-3 / 1105920 : 𝕂) • (a * a * a * a * a * a * a * b) +
      (21 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * a) +
      (6 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * b) +
      (-63 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * a) +
      (-45 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (9 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (10 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * b) +
      (105 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * a) +
      (112 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (1 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (20 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * b) +
      (-23 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (-64 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-6 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-24 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (-105 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * a) +
      (-118 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (-94 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (-90 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (92 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (136 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (-36 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (4 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-34 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (188 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (56 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * b) +
      (-64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (8 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (63 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * a) +
      (65 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (94 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (24 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (80 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (118 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (92 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (-92 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (-80 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (-408 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (-172 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (140 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a) +
      (-112 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (88 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (23 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (40 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (62 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (124 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-140 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a) +
      (-212 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (64 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (52 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (28 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (-40 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (-21 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * a) +
      (-26 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (-94 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (-128 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (94 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (192 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (-160 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (-62 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (-192 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (-40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (-32 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-1 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-128 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (160 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (-352 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (408 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (992 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-40 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-188 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (-192 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b) =
      ∑ i : Fin 83, SepticD8P3FirstTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P3FirstTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P3FirstTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P3FirstTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P3FirstTerm a b i‖ ≤ (992/1105920) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P3FirstTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 83, ‖SepticD8P3FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (992 / 1105920 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-3 / 1105920 : 𝕂) • (a * a * a * a * a * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-3 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a a b s ha ha ha ha ha ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(21 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (21 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b a s ha ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(6 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b b s ha ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-63 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-63 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a a s ha ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-45 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-45 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a b s ha ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(9 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (9 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b a s ha ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(10 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (10 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b b s ha ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(105 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (105 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a a s ha ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(112 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a b s ha ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(1 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b a s ha ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(20 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b b s ha ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-23 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-23 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a a s ha ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-6 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b b s ha ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-105 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-105 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a a s ha ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-118 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-118 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a b s ha ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-94 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-94 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b a s ha ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-90 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-90 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(92 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (92 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a a s ha ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(136 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (136 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-36 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(4 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b b s ha ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-34 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-34 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(188 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (188 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(56 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (56 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b b s ha ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-28 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b b s ha ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(63 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (63 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a a s ha ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(65 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (65 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a b s ha ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(94 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (94 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b a s ha ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(80 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(118 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (118 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(92 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (92 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b b s ha ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-92 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-92 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a a s ha ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-80 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-408 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-408 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-172 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-172 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(140 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (140 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a a s ha ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-112 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(88 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (88 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b b s ha ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(23 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (23 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a a s ha ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(62 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (62 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(124 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (124 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-140 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-140 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a a s ha ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-212 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-212 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b b s ha ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(52 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (52 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a b s ha ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(28 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (28 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b a s ha ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b b s ha ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a b s ha ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * b * b * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b a s ha ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-21 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-21 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a a s ha hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-26 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-26 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a b s ha hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-94 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-94 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a a s ha hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-128 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-128 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(94 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (94 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a a s ha hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(192 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a b s ha hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-160 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-160 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b b s ha hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(-62 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-62 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-192 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a b s ha hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b a s ha hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b b s ha hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-1 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a a s ha hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-128 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-128 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(160 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (160 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-352 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-352 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(408 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (408 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(992 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (992 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b b s ha hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-188 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-188 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-192 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a b s ha hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨_ + 83, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the first half.
theorem norm_SepticD8P3FirstSum_le (a b : 𝔸) :
    ‖∑ i : Fin 83, SepticD8P3FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (83 * 992 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 83, SepticD8P3FirstTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 83, ‖SepticD8P3FirstTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 83, (992 / 1105920 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P3FirstTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 83 * ((992 / 1105920 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (83 * 992 / 1105920 : ℝ) * s^8 := by ring

-- Per-Nat-index family for the second half of `septic_d8_P3_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P3SecondTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b)
  | 1 => (-28 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a)
  | 2 => (64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b)
  | 3 => (-32 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a)
  | 4 => (-9 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a)
  | 5 => (16 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 6 => (-16 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 7 => (152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b)
  | 8 => (-118 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 9 => (-352 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 10 => (16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b)
  | 11 => (36 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 12 => (48 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b)
  | 13 => (40 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 14 => (-96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b)
  | 15 => (32 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 16 => (-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b)
  | 17 => (80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a)
  | 18 => (6 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 19 => (40 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a)
  | 20 => (16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b)
  | 21 => (-88 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 22 => (96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b)
  | 23 => (-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a)
  | 24 => (28 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 25 => (-32 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b)
  | 26 => (32 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a)
  | 27 => (-8 / 1105920 : 𝕂) • (a * b * b * b * b * b * a * a)
  | 28 => (3 / 1105920 : 𝕂) • (b * a * a * a * a * a * a * a)
  | 29 => (26 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a)
  | 30 => (-65 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a)
  | 31 => (-16 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 32 => (118 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a)
  | 33 => (128 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 34 => (-40 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 35 => (-112 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a)
  | 36 => (-192 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a)
  | 37 => (80 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 38 => (-48 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a)
  | 39 => (34 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 40 => (192 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a)
  | 41 => (-52 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a)
  | 42 => (32 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a)
  | 43 => (45 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a)
  | 44 => (128 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 45 => (-80 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 46 => (352 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 47 => (-136 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 48 => (-992 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 49 => (212 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 50 => (-96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a)
  | 51 => (64 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 52 => (192 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a)
  | 53 => (112 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 54 => (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a)
  | 55 => (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 56 => (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a)
  | 57 => (40 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a)
  | 58 => (-6 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * a)
  | 59 => (-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 60 => (-24 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 61 => (-152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a)
  | 62 => (90 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a)
  | 63 => (352 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 64 => (-124 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 65 => (-16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a)
  | 66 => (-20 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * a)
  | 67 => (-48 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a)
  | 68 => (172 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 69 => (96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a)
  | 70 => (-56 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * a)
  | 71 => (48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a)
  | 72 => (-48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a)
  | 73 => (-10 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * a)
  | 74 => (-92 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a)
  | 75 => (-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a)
  | 76 => (-4 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a)
  | 77 => (-96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a)
  | 78 => (32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a)
  | 79 => (24 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * a)
  | 80 => (32 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a)
  | 81 => (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)
  | 82 => (-8 / 1105920 : 𝕂) • (b * b * b * b * b * a * a * a)
  | _ => 0

/-- `Fin 83`-indexed wrapper for `SepticD8P3SecondTermN`. -/
noncomputable def SepticD8P3SecondTerm (a b : 𝔸) (i : Fin 83) : 𝔸 :=
  SepticD8P3SecondTermN (𝕂 := 𝕂) a b i.val

-- The explicit second-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P3Second_explicit_eq_sum (a b : 𝔸) :
    (-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-28 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-32 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-9 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (16 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b) +
      (-118 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (-352 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b) +
      (36 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (40 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (-96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b) +
      (32 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (6 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (40 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b) +
      (-88 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (28 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (-32 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (32 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (-8 / 1105920 : 𝕂) • (a * b * b * b * b * b * a * a) +
      (3 / 1105920 : 𝕂) • (b * a * a * a * a * a * a * a) +
      (26 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (-65 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (118 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (128 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-40 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-112 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (-192 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (80 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (34 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (192 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-52 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (32 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (45 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (128 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (-80 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (352 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (-136 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-992 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (212 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (-96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (64 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (192 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (112 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (40 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-6 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (-24 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (-152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a) +
      (90 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (352 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (-124 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a) +
      (-20 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * a) +
      (-48 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (172 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a) +
      (-56 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-10 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * a) +
      (-92 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a) +
      (-4 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (-96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (24 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (32 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (-8 / 1105920 : 𝕂) • (b * b * b * b * b * a * a * a) =
      ∑ i : Fin 83, SepticD8P3SecondTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P3SecondTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P3SecondTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P3SecondTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P3SecondTerm a b i‖ ≤ (992/1105920) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P3SecondTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 83, ‖SepticD8P3SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (992 / 1105920 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b b s ha hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-28 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-28 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a a s ha hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a b s ha hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b a s ha hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-9 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-9 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a a s ha hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (152 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b b s ha hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-118 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-118 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-352 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-352 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b b s ha hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(36 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a b s ha hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b b s ha hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a b s ha hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b a s ha hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(6 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b a s ha hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b b s ha hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-88 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-88 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a b s ha hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b a s ha hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(28 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (28 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a b s ha hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b a s ha hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * b * b * b * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a a s ha hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(3 / 1105920 : 𝕂) • (b * a * a * a * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (3 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a a a s hb ha ha ha ha ha ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(26 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (26 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b a s hb ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-65 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-65 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a a s hb ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(118 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (118 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a a s hb ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(128 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (128 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-112 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a a s hb ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-192 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b a s hb ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(80 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b a s hb ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(34 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (34 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(192 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b a s hb ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-52 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-52 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a a s hb ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b a s hb ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(45 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (45 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a a s hb ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(128 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (128 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-80 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(352 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (352 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-136 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-136 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-992 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-992 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(212 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (212 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b a s hb ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(192 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b a s hb ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(112 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b a s hb ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b a s hb ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a a s hb ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-6 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a a s hb hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-152 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b a s hb hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(90 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (90 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(352 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (352 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-124 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-124 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b a s hb hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-20 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a a s hb hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b a s hb hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(172 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (172 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b a s hb hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-56 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-56 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a a s hb hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b a s hb hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a a s hb hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-10 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-10 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a a s hb hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-92 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-92 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a a s hb hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b a s hb hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-4 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a a s hb hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b a s hb hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a a s hb hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a a s hb hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b a s hb hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a a s hb hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (b * b * b * b * b * a * a * a)‖ ≤ (992 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (992 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a a s hb hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨_ + 83, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the second half.
theorem norm_SepticD8P3SecondSum_le (a b : 𝔸) :
    ‖∑ i : Fin 83, SepticD8P3SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (83 * 992 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 83, SepticD8P3SecondTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 83, ‖SepticD8P3SecondTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 83, (992 / 1105920 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P3SecondTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 83 * ((992 / 1105920 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (83 * 992 / 1105920 : ℝ) * s^8 := by ring

-- Split `septic_d8_P3_poly` into two explicit halves.
set_option maxHeartbeats 16000000 in
theorem septic_d8_P3_poly_split (a b : 𝔸) :
    septic_d8_P3_poly 𝕂 a b =
    ((-3 / 1105920 : 𝕂) • (a * a * a * a * a * a * a * b) +
      (21 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * a) +
      (6 / 1105920 : 𝕂) • (a * a * a * a * a * a * b * b) +
      (-63 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * a) +
      (-45 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (9 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (10 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * b) +
      (105 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * a) +
      (112 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (1 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (20 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * b) +
      (-23 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (-64 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-6 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-24 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (-105 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * a) +
      (-118 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (-94 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (-90 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (92 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (136 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (-36 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (4 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-34 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (188 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (56 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * b) +
      (-64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (64 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (-28 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (8 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (63 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * a) +
      (65 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (94 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (24 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (80 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (118 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (92 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (-92 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (-80 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (-408 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (-172 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (140 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * a) +
      (-112 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (88 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (23 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (40 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (62 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (124 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-140 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * a) +
      (-212 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (64 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (52 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (28 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (-40 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (-21 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * a) +
      (-26 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (-94 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (-128 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (94 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (192 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (-160 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (-62 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (-192 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (-40 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (-32 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-1 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-128 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (160 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (-352 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (408 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (992 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-40 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-188 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (-192 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b)) +
    ((-48 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-28 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-32 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-9 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (16 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (152 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * b) +
      (-118 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (-352 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * b * a * a * b * b * b) +
      (36 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (40 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (-96 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * b) +
      (32 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (6 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (40 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (16 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * b) +
      (-88 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (28 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (-32 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (32 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (-8 / 1105920 : 𝕂) • (a * b * b * b * b * b * a * a) +
      (3 / 1105920 : 𝕂) • (b * a * a * a * a * a * a * a) +
      (26 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (-65 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (118 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (128 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-40 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-112 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (-192 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (80 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (34 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (192 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-52 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (32 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (45 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (128 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (-80 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (352 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (-136 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-992 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (212 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (-96 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (64 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (192 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (112 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (40 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-6 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (-24 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (-152 / 1105920 : 𝕂) • (b * b * a * a * a * b * b * a) +
      (90 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (352 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (-124 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * a * a * b * b * b * a) +
      (-20 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * a) +
      (-48 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (172 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * b * a * b * a * b * b * a) +
      (-56 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-10 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * a) +
      (-92 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * b * a) +
      (-4 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (-96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (24 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (32 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (-8 / 1105920 : 𝕂) • (b * b * b * b * b * a * a * a)) := by
  unfold septic_d8_P3_poly
  abel

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_P3_poly`**:
`‖septic_d8_P3_poly(a,b)‖ ≤ (164672/1105920) · (‖a‖+‖b‖)^8`.

166 explicit deg-8 terms (split 83/83), max |numerator| = 992, LCM = 1105920.
Uses the **split-half** Finset.sum approach: `≤ ‖first‖ + ‖second‖`. -/
theorem norm_septic_d8_P3_poly_le (a b : 𝔸) :
    ‖septic_d8_P3_poly 𝕂 a b‖ ≤ (164672 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hsdeg_nn : 0 ≤ s ^ 8 := pow_nonneg hs_nn 8
  rw [septic_d8_P3_poly_split,
      SepticD8P3First_explicit_eq_sum,
      SepticD8P3Second_explicit_eq_sum]
  calc ‖(∑ i : Fin 83, SepticD8P3FirstTerm (𝕂 := 𝕂) a b i) + (∑ i : Fin 83, SepticD8P3SecondTerm (𝕂 := 𝕂) a b i)‖
      ≤ ‖∑ i : Fin 83, SepticD8P3FirstTerm (𝕂 := 𝕂) a b i‖ +
          ‖∑ i : Fin 83, SepticD8P3SecondTerm (𝕂 := 𝕂) a b i‖ := norm_add_le _ _
    _ ≤ (83 * 992 / 1105920 : ℝ) * s^8 +
          (83 * 992 / 1105920 : ℝ) * s^8 :=
        add_le_add (norm_SepticD8P3FirstSum_le a b) (norm_SepticD8P3SecondSum_le a b)
    _ = (164672 / 1105920 : ℝ) * s^8 := by ring



-- Per-Nat-index family for the first half of `septic_d8_P5_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P5FirstTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-1 / 2211840 : 𝕂) • (a * a * a * a * a * a * a * b)
  | 1 => (7 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * a)
  | 2 => (10 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * b)
  | 3 => (-21 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * a)
  | 4 => (-24 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * b)
  | 5 => (-36 / 2211840 : 𝕂) • (a * a * a * a * a * b * b * a)
  | 6 => (35 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * a)
  | 7 => (16 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * b)
  | 8 => (88 / 2211840 : 𝕂) • (a * a * a * a * b * a * b * a)
  | 9 => (46 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * a)
  | 10 => (32 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 11 => (-32 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 12 => (-40 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * b)
  | 13 => (-35 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * a)
  | 14 => (-24 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * b)
  | 15 => (8 / 2211840 : 𝕂) • (a * a * a * b * a * a * b * a)
  | 16 => (-184 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * a)
  | 17 => (-48 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 18 => (48 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 19 => (80 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * b)
  | 20 => (-48 / 2211840 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 21 => (16 / 2211840 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 22 => (32 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 23 => (64 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 24 => (16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 25 => (16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * b)
  | 26 => (21 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * a)
  | 27 => (20 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * b)
  | 28 => (-8 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * a)
  | 29 => (-32 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 30 => (96 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 31 => (16 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * b)
  | 32 => (184 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * a)
  | 33 => (240 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 34 => (-336 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 35 => (-144 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 36 => (-128 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 37 => (-48 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * b)
  | 38 => (-46 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * a)
  | 39 => (-80 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 40 => (144 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 41 => (96 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 42 => (-240 / 2211840 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 43 => (192 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 44 => (32 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * b)
  | 45 => (-32 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 46 => (80 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * b)
  | 47 => (-112 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * a)
  | 48 => (32 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * b)
  | 49 => (-80 / 2211840 : 𝕂) • (a * a * b * b * b * b * a * b)
  | 50 => (16 / 2211840 : 𝕂) • (a * a * b * b * b * b * b * a)
  | 51 => (-7 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * a)
  | 52 => (-8 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * b)
  | 53 => (32 / 2211840 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 54 => (8 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * a)
  | 55 => (-16 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 56 => (-48 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 57 => (64 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * b)
  | 58 => (-8 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * a)
  | 59 => (-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * b)
  | 60 => (240 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 61 => (-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * b)
  | 62 => (-144 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 63 => (-192 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * b)
  | 64 => (64 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * a)
  | 65 => (-32 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * b)
  | 66 => (-88 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * a)
  | 67 => (-16 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 68 => (-240 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 69 => (-96 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 70 => (336 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 71 => (768 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 72 => (-96 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * a)
  | _ => 0

/-- `Fin 73`-indexed wrapper for `SepticD8P5FirstTermN`. -/
noncomputable def SepticD8P5FirstTerm (a b : 𝔸) (i : Fin 73) : 𝔸 :=
  SepticD8P5FirstTermN (𝕂 := 𝕂) a b i.val

-- The explicit first-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P5First_explicit_eq_sum (a b : 𝔸) :
    (-1 / 2211840 : 𝕂) • (a * a * a * a * a * a * a * b) +
      (7 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * a) +
      (10 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * b) +
      (-21 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * a) +
      (-24 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (-36 / 2211840 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (35 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * a) +
      (16 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (88 / 2211840 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (46 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (32 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-32 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-40 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (-35 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * a) +
      (-24 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (8 / 2211840 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (-184 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-48 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (48 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (80 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-48 / 2211840 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (16 / 2211840 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (32 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (64 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (21 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * a) +
      (20 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (-8 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (-32 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (96 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (16 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (184 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (240 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (-336 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (-144 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (-128 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-48 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-46 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (-80 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (144 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (96 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-240 / 2211840 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (192 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (32 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (-32 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (80 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (-112 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (32 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (-80 / 2211840 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (16 / 2211840 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (-7 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * a) +
      (-8 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (32 / 2211840 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (8 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (-16 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (-48 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (64 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-8 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (240 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (-144 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (-192 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (64 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (-32 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-88 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-16 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (-240 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (-96 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (336 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (768 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-96 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * a) =
      ∑ i : Fin 73, SepticD8P5FirstTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P5FirstTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P5FirstTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P5FirstTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P5FirstTerm a b i‖ ≤ (768/2211840) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P5FirstTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 73, ‖SepticD8P5FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (768 / 2211840 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-1 / 2211840 : 𝕂) • (a * a * a * a * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a a b s ha ha ha ha ha ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(7 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (7 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b a s ha ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(10 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (10 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b b s ha ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-21 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-21 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a a s ha ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-24 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a b s ha ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-36 / 2211840 : 𝕂) • (a * a * a * a * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b a s ha ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(35 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (35 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a a s ha ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a b s ha ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(88 / 2211840 : 𝕂) • (a * a * a * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (88 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b a s ha ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(46 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (46 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a a s ha ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-40 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b b s ha ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-35 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-35 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a a s ha ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-24 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a b s ha ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(8 / 2211840 : 𝕂) • (a * a * a * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b a s ha ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-184 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-184 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a a s ha ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-48 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(48 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(80 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b b s ha ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-48 / 2211840 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(64 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b b s ha ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(21 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (21 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a a s ha ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(20 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a b s ha ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-8 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b a s ha ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b b s ha ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(184 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (184 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a a s ha ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(240 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (240 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-336 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-336 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-144 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-144 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-128 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-128 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-48 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b b s ha ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-46 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-46 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a a s ha ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-80 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(144 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (144 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-240 / 2211840 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-240 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(192 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b b s ha ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(80 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a b s ha ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-112 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b a s ha ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b b s ha ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-80 / 2211840 : 𝕂) • (a * a * b * b * b * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a b s ha ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (a * a * b * b * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b a s ha ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-7 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-7 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a a s ha hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-8 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a b s ha hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(8 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a a s ha hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-48 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(64 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b b s ha hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-8 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a a s ha hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a b s ha hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(240 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (240 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b b s ha hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-144 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-144 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-192 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a b s ha hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(64 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b a s ha hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b b s ha hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-88 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-88 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a a s ha hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-240 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-240 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(336 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (336 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(768 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (768 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨_ + 73, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the first half.
theorem norm_SepticD8P5FirstSum_le (a b : 𝔸) :
    ‖∑ i : Fin 73, SepticD8P5FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (73 * 768 / 2211840 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 73, SepticD8P5FirstTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 73, ‖SepticD8P5FirstTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 73, (768 / 2211840 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P5FirstTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 73 * ((768 / 2211840 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (73 * 768 / 2211840 : ℝ) * s^8 := by ring

-- Per-Nat-index family for the second half of `septic_d8_P5_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P5SecondTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (128 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * b)
  | 1 => (-16 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 2 => (-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * b)
  | 3 => (-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * b * b)
  | 4 => (112 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * a)
  | 5 => (256 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * b)
  | 6 => (-32 / 2211840 : 𝕂) • (a * b * a * b * b * b * b * a)
  | 7 => (36 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * a)
  | 8 => (32 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 9 => (48 / 2211840 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 10 => (-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 11 => (-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 12 => (-48 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 13 => (-96 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * b)
  | 14 => (96 / 2211840 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 15 => (-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 16 => (-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * b)
  | 17 => (32 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 18 => (64 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * b)
  | 19 => (-64 / 2211840 : 𝕂) • (a * b * b * b * a * a * b * a)
  | 20 => (128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 21 => (128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * b)
  | 22 => (-16 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 23 => (-32 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * b)
  | 24 => (32 / 2211840 : 𝕂) • (a * b * b * b * b * a * b * a)
  | 25 => (-16 / 2211840 : 𝕂) • (a * b * b * b * b * b * a * a)
  | 26 => (1 / 2211840 : 𝕂) • (b * a * a * a * a * a * a * a)
  | 27 => (8 / 2211840 : 𝕂) • (b * a * a * a * a * a * b * a)
  | 28 => (-20 / 2211840 : 𝕂) • (b * a * a * a * a * b * a * a)
  | 29 => (-32 / 2211840 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 30 => (24 / 2211840 : 𝕂) • (b * a * a * a * b * a * a * a)
  | 31 => (16 / 2211840 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 32 => (80 / 2211840 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 33 => (-64 / 2211840 : 𝕂) • (b * a * a * a * b * b * b * a)
  | 34 => (-16 / 2211840 : 𝕂) • (b * a * a * b * a * a * a * a)
  | 35 => (96 / 2211840 : 𝕂) • (b * a * a * b * a * a * b * a)
  | 36 => (-240 / 2211840 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 37 => (96 / 2211840 : 𝕂) • (b * a * a * b * a * b * b * a)
  | 38 => (48 / 2211840 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 39 => (192 / 2211840 : 𝕂) • (b * a * a * b * b * a * b * a)
  | 40 => (-80 / 2211840 : 𝕂) • (b * a * a * b * b * b * a * a)
  | 41 => (32 / 2211840 : 𝕂) • (b * a * a * b * b * b * b * a)
  | 42 => (24 / 2211840 : 𝕂) • (b * a * b * a * a * a * a * a)
  | 43 => (16 / 2211840 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 44 => (96 / 2211840 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 45 => (48 / 2211840 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 46 => (-768 / 2211840 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 47 => (240 / 2211840 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 48 => (-128 / 2211840 : 𝕂) • (b * a * b * a * b * b * b * a)
  | 49 => (-32 / 2211840 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 50 => (192 / 2211840 : 𝕂) • (b * a * b * b * a * a * b * a)
  | 51 => (192 / 2211840 : 𝕂) • (b * a * b * b * a * b * b * a)
  | 52 => (-64 / 2211840 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 53 => (-256 / 2211840 : 𝕂) • (b * a * b * b * b * a * b * a)
  | 54 => (80 / 2211840 : 𝕂) • (b * a * b * b * b * b * a * a)
  | 55 => (-10 / 2211840 : 𝕂) • (b * b * a * a * a * a * a * a)
  | 56 => (-32 / 2211840 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 57 => (32 / 2211840 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 58 => (96 / 2211840 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 59 => (-96 / 2211840 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 60 => (96 / 2211840 : 𝕂) • (b * b * a * b * a * a * b * a)
  | 61 => (144 / 2211840 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 62 => (192 / 2211840 : 𝕂) • (b * b * a * b * b * a * b * a)
  | 63 => (-32 / 2211840 : 𝕂) • (b * b * a * b * b * b * a * a)
  | 64 => (-64 / 2211840 : 𝕂) • (b * b * b * a * a * a * b * a)
  | 65 => (-16 / 2211840 : 𝕂) • (b * b * b * a * a * b * a * a)
  | 66 => (-80 / 2211840 : 𝕂) • (b * b * b * a * b * a * a * a)
  | 67 => (-128 / 2211840 : 𝕂) • (b * b * b * a * b * a * b * a)
  | 68 => (-32 / 2211840 : 𝕂) • (b * b * b * a * b * b * a * a)
  | 69 => (40 / 2211840 : 𝕂) • (b * b * b * b * a * a * a * a)
  | 70 => (32 / 2211840 : 𝕂) • (b * b * b * b * a * a * b * a)
  | 71 => (48 / 2211840 : 𝕂) • (b * b * b * b * a * b * a * a)
  | 72 => (-16 / 2211840 : 𝕂) • (b * b * b * b * b * a * a * a)
  | _ => 0

/-- `Fin 73`-indexed wrapper for `SepticD8P5SecondTermN`. -/
noncomputable def SepticD8P5SecondTerm (a b : 𝔸) (i : Fin 73) : 𝔸 :=
  SepticD8P5SecondTermN (𝕂 := 𝕂) a b i.val

-- The explicit second-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P5Second_explicit_eq_sum (a b : 𝔸) :
    (128 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-16 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (112 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (256 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-32 / 2211840 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (36 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (32 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (48 / 2211840 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-48 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (-96 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (96 / 2211840 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (32 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (64 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (-64 / 2211840 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-16 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (-32 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (32 / 2211840 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (-16 / 2211840 : 𝕂) • (a * b * b * b * b * b * a * a) +
      (1 / 2211840 : 𝕂) • (b * a * a * a * a * a * a * a) +
      (8 / 2211840 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (-20 / 2211840 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (-32 / 2211840 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (24 / 2211840 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (16 / 2211840 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (80 / 2211840 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-64 / 2211840 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (-16 / 2211840 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (96 / 2211840 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (-240 / 2211840 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (96 / 2211840 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (48 / 2211840 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (192 / 2211840 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-80 / 2211840 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (32 / 2211840 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (24 / 2211840 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (16 / 2211840 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (96 / 2211840 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (48 / 2211840 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-768 / 2211840 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (240 / 2211840 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (-128 / 2211840 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-32 / 2211840 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (192 / 2211840 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (192 / 2211840 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (-64 / 2211840 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (-256 / 2211840 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (80 / 2211840 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-10 / 2211840 : 𝕂) • (b * b * a * a * a * a * a * a) +
      (-32 / 2211840 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (32 / 2211840 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (96 / 2211840 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (-96 / 2211840 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (96 / 2211840 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (144 / 2211840 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (192 / 2211840 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-32 / 2211840 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-64 / 2211840 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (-16 / 2211840 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (-80 / 2211840 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (-128 / 2211840 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (-32 / 2211840 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (40 / 2211840 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (32 / 2211840 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (48 / 2211840 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (-16 / 2211840 : 𝕂) • (b * b * b * b * b * a * a * a) =
      ∑ i : Fin 73, SepticD8P5SecondTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P5SecondTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P5SecondTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P5SecondTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P5SecondTerm a b i‖ ≤ (768/2211840) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P5SecondTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 73, ‖SepticD8P5SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (768 / 2211840 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(128 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (128 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b b s ha hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a b s ha hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * b * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b b s ha hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(112 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a a s ha hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(256 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (256 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a b s ha hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (a * b * a * b * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b a s ha hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(36 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a a s ha hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(48 / 2211840 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-48 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a b s ha hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a b s ha hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(64 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a b s ha hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-64 / 2211840 : 𝕂) • (a * b * b * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b a s ha hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (128 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (128 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a b s ha hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * b)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a b s ha hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (a * b * b * b * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b a s ha hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (a * b * b * b * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a a s ha hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(1 / 2211840 : 𝕂) • (b * a * a * a * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a a a s hb ha ha ha ha ha ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(8 / 2211840 : 𝕂) • (b * a * a * a * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b a s hb ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-20 / 2211840 : 𝕂) • (b * a * a * a * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a a s hb ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(24 / 2211840 : 𝕂) • (b * a * a * a * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a a s hb ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(80 / 2211840 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-64 / 2211840 : 𝕂) • (b * a * a * a * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b a s hb ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (b * a * a * b * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a a s hb ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (b * a * a * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b a s hb ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-240 / 2211840 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-240 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (b * a * a * b * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b a s hb ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(48 / 2211840 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(192 / 2211840 : 𝕂) • (b * a * a * b * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b a s hb ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-80 / 2211840 : 𝕂) • (b * a * a * b * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a a s hb ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (b * a * a * b * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b a s hb ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(24 / 2211840 : 𝕂) • (b * a * b * a * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a a s hb ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(16 / 2211840 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(48 / 2211840 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-768 / 2211840 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-768 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(240 / 2211840 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (240 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-128 / 2211840 : 𝕂) • (b * a * b * a * b * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-128 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b a s hb ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(192 / 2211840 : 𝕂) • (b * a * b * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b a s hb ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(192 / 2211840 : 𝕂) • (b * a * b * b * a * b * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b a s hb ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-64 / 2211840 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-256 / 2211840 : 𝕂) • (b * a * b * b * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-256 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b a s hb ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(80 / 2211840 : 𝕂) • (b * a * b * b * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a a s hb ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-10 / 2211840 : 𝕂) • (b * b * a * a * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-10 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a a s hb hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-96 / 2211840 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(96 / 2211840 : 𝕂) • (b * b * a * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b a s hb hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(144 / 2211840 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (144 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(192 / 2211840 : 𝕂) • (b * b * a * b * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b a s hb hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (b * b * a * b * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a a s hb hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-64 / 2211840 : 𝕂) • (b * b * b * a * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b a s hb hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (b * b * b * a * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a a s hb hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-80 / 2211840 : 𝕂) • (b * b * b * a * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a a s hb hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-128 / 2211840 : 𝕂) • (b * b * b * a * b * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-128 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b a s hb hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-32 / 2211840 : 𝕂) • (b * b * b * a * b * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a a s hb hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(40 / 2211840 : 𝕂) • (b * b * b * b * a * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a a s hb hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(32 / 2211840 : 𝕂) • (b * b * b * b * a * a * b * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b a s hb hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(48 / 2211840 : 𝕂) • (b * b * b * b * a * b * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a a s hb hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-16 / 2211840 : 𝕂) • (b * b * b * b * b * a * a * a)‖ ≤ (768 / 2211840 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 2211840 : 𝕂) (768 / 2211840 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a a s hb hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨_ + 73, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the second half.
theorem norm_SepticD8P5SecondSum_le (a b : 𝔸) :
    ‖∑ i : Fin 73, SepticD8P5SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (73 * 768 / 2211840 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 73, SepticD8P5SecondTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 73, ‖SepticD8P5SecondTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 73, (768 / 2211840 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P5SecondTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 73 * ((768 / 2211840 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (73 * 768 / 2211840 : ℝ) * s^8 := by ring

-- Split `septic_d8_P5_poly` into two explicit halves.
set_option maxHeartbeats 16000000 in
theorem septic_d8_P5_poly_split (a b : 𝔸) :
    septic_d8_P5_poly 𝕂 a b =
    ((-1 / 2211840 : 𝕂) • (a * a * a * a * a * a * a * b) +
      (7 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * a) +
      (10 / 2211840 : 𝕂) • (a * a * a * a * a * a * b * b) +
      (-21 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * a) +
      (-24 / 2211840 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (-36 / 2211840 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (35 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * a) +
      (16 / 2211840 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (88 / 2211840 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (46 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (32 / 2211840 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-32 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-40 / 2211840 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (-35 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * a) +
      (-24 / 2211840 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (8 / 2211840 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (-184 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-48 / 2211840 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (48 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (80 / 2211840 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-48 / 2211840 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (16 / 2211840 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (32 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (64 / 2211840 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (16 / 2211840 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (21 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * a) +
      (20 / 2211840 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (-8 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (-32 / 2211840 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (96 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (16 / 2211840 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (184 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (240 / 2211840 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (-336 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (-144 / 2211840 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (-128 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-48 / 2211840 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-46 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (-80 / 2211840 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (144 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (96 / 2211840 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-240 / 2211840 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (192 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (32 / 2211840 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (-32 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (80 / 2211840 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (-112 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (32 / 2211840 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (-80 / 2211840 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (16 / 2211840 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (-7 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * a) +
      (-8 / 2211840 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (32 / 2211840 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (8 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (-16 / 2211840 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (-48 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (64 / 2211840 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-8 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (240 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (-96 / 2211840 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (-144 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (-192 / 2211840 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (64 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (-32 / 2211840 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-88 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-16 / 2211840 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (-240 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (-96 / 2211840 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (336 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (768 / 2211840 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-96 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * a)) +
    ((128 / 2211840 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-16 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (-192 / 2211840 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (112 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (256 / 2211840 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-32 / 2211840 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (36 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (32 / 2211840 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (48 / 2211840 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (-96 / 2211840 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-48 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (-96 / 2211840 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (96 / 2211840 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (-192 / 2211840 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (32 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (64 / 2211840 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (-64 / 2211840 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (128 / 2211840 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-16 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (-32 / 2211840 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (32 / 2211840 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (-16 / 2211840 : 𝕂) • (a * b * b * b * b * b * a * a) +
      (1 / 2211840 : 𝕂) • (b * a * a * a * a * a * a * a) +
      (8 / 2211840 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (-20 / 2211840 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (-32 / 2211840 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (24 / 2211840 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (16 / 2211840 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (80 / 2211840 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-64 / 2211840 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (-16 / 2211840 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (96 / 2211840 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (-240 / 2211840 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (96 / 2211840 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (48 / 2211840 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (192 / 2211840 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-80 / 2211840 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (32 / 2211840 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (24 / 2211840 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (16 / 2211840 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (96 / 2211840 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (48 / 2211840 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-768 / 2211840 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (240 / 2211840 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (-128 / 2211840 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-32 / 2211840 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (192 / 2211840 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (192 / 2211840 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (-64 / 2211840 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (-256 / 2211840 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (80 / 2211840 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-10 / 2211840 : 𝕂) • (b * b * a * a * a * a * a * a) +
      (-32 / 2211840 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (32 / 2211840 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (96 / 2211840 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (-96 / 2211840 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (96 / 2211840 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (144 / 2211840 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (192 / 2211840 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-32 / 2211840 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-64 / 2211840 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (-16 / 2211840 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (-80 / 2211840 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (-128 / 2211840 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (-32 / 2211840 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (40 / 2211840 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (32 / 2211840 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (48 / 2211840 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (-16 / 2211840 : 𝕂) • (b * b * b * b * b * a * a * a)) := by
  unfold septic_d8_P5_poly
  abel

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_P5_poly`**:
`‖septic_d8_P5_poly(a,b)‖ ≤ (112128/2211840) · (‖a‖+‖b‖)^8`.

146 explicit deg-8 terms (split 73/73), max |numerator| = 768, LCM = 2211840.
Uses the **split-half** Finset.sum approach: `≤ ‖first‖ + ‖second‖`. -/
theorem norm_septic_d8_P5_poly_le (a b : 𝔸) :
    ‖septic_d8_P5_poly 𝕂 a b‖ ≤ (112128 / 2211840 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hsdeg_nn : 0 ≤ s ^ 8 := pow_nonneg hs_nn 8
  rw [septic_d8_P5_poly_split,
      SepticD8P5First_explicit_eq_sum,
      SepticD8P5Second_explicit_eq_sum]
  calc ‖(∑ i : Fin 73, SepticD8P5FirstTerm (𝕂 := 𝕂) a b i) + (∑ i : Fin 73, SepticD8P5SecondTerm (𝕂 := 𝕂) a b i)‖
      ≤ ‖∑ i : Fin 73, SepticD8P5FirstTerm (𝕂 := 𝕂) a b i‖ +
          ‖∑ i : Fin 73, SepticD8P5SecondTerm (𝕂 := 𝕂) a b i‖ := norm_add_le _ _
    _ ≤ (73 * 768 / 2211840 : ℝ) * s^8 +
          (73 * 768 / 2211840 : ℝ) * s^8 :=
        add_le_add (norm_SepticD8P5FirstSum_le a b) (norm_SepticD8P5SecondSum_le a b)
    _ = (112128 / 2211840 : ℝ) * s^8 := by ring



-- Per-Nat-index family for the first half of `septic_d8_P6_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P6FirstTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-1 / 552960 : 𝕂) • (a * a * a * a * a * b * b * b)
  | 1 => (4 / 552960 : 𝕂) • (a * a * a * a * b * a * b * b)
  | 2 => (2 / 552960 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 3 => (-1 / 552960 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 4 => (8 / 552960 : 𝕂) • (a * a * a * a * b * b * b * b)
  | 5 => (-6 / 552960 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 6 => (-8 / 552960 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 7 => (4 / 552960 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 8 => (-12 / 552960 : 𝕂) • (a * a * a * b * a * b * b * b)
  | 9 => (-12 / 552960 : 𝕂) • (a * a * a * b * b * a * b * b)
  | 10 => (-16 / 552960 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 11 => (8 / 552960 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 12 => (-4 / 552960 : 𝕂) • (a * a * a * b * b * b * b * b)
  | 13 => (4 / 552960 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 14 => (12 / 552960 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 15 => (-6 / 552960 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 16 => (-12 / 552960 : 𝕂) • (a * a * b * a * a * b * b * b)
  | 17 => (48 / 552960 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 18 => (24 / 552960 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 19 => (-12 / 552960 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 20 => (16 / 552960 : 𝕂) • (a * a * b * a * b * b * b * b)
  | 21 => (-12 / 552960 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 22 => (24 / 552960 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 23 => (-12 / 552960 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 24 => (-24 / 552960 : 𝕂) • (a * a * b * b * a * b * b * b)
  | 25 => (16 / 552960 : 𝕂) • (a * a * b * b * b * a * b * b)
  | 26 => (8 / 552960 : 𝕂) • (a * a * b * b * b * b * a * b)
  | 27 => (-4 / 552960 : 𝕂) • (a * a * b * b * b * b * b * a)
  | 28 => (-1 / 552960 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 29 => (-8 / 552960 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 30 => (4 / 552960 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 31 => (8 / 552960 : 𝕂) • (a * b * a * a * a * b * b * b)
  | 32 => (-12 / 552960 : 𝕂) • (a * b * a * a * b * a * b * b)
  | 33 => (24 / 552960 : 𝕂) • (a * b * a * a * b * b * a * b)
  | 34 => (-12 / 552960 : 𝕂) • (a * b * a * a * b * b * b * a)
  | 35 => (-4 / 552960 : 𝕂) • (a * b * a * a * b * b * b * b)
  | 36 => (-12 / 552960 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 37 => (-96 / 552960 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 38 => (48 / 552960 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 39 => (16 / 552960 : 𝕂) • (a * b * a * b * a * b * b * b)
  | 40 => (-24 / 552960 : 𝕂) • (a * b * a * b * b * a * b * b)
  | 41 => (-32 / 552960 : 𝕂) • (a * b * a * b * b * b * a * b)
  | 42 => (16 / 552960 : 𝕂) • (a * b * a * b * b * b * b * a)
  | 43 => (1 / 552960 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 44 => (-4 / 552960 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 45 => (6 / 552960 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 46 => (36 / 552960 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 47 => (-4 / 552960 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 48 => (12 / 552960 : 𝕂) • (a * b * b * a * b * a * a * b)
  | 49 => (-48 / 552960 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 50 => (12 / 552960 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 51 => (72 / 552960 : 𝕂) • (a * b * b * a * b * b * a * b)
  | 52 => (-40 / 552960 : 𝕂) • (a * b * b * a * b * b * b * a)
  | 53 => (1 / 552960 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 54 => (-8 / 552960 : 𝕂) • (a * b * b * b * a * a * a * b)
  | 55 => (12 / 552960 : 𝕂) • (a * b * b * b * a * a * b * a)
  | 56 => (12 / 552960 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 57 => (-48 / 552960 : 𝕂) • (a * b * b * b * a * b * a * b)
  | 58 => (40 / 552960 : 𝕂) • (a * b * b * b * a * b * b * a)
  | 59 => (-8 / 552960 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 60 => (4 / 552960 : 𝕂) • (a * b * b * b * b * a * a * b)
  | 61 => (-16 / 552960 : 𝕂) • (a * b * b * b * b * a * b * a)
  | 62 => (4 / 552960 : 𝕂) • (a * b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 63`-indexed wrapper for `SepticD8P6FirstTermN`. -/
noncomputable def SepticD8P6FirstTerm (a b : 𝔸) (i : Fin 63) : 𝔸 :=
  SepticD8P6FirstTermN (𝕂 := 𝕂) a b i.val

-- The explicit first-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P6First_explicit_eq_sum (a b : 𝔸) :
    (-1 / 552960 : 𝕂) • (a * a * a * a * a * b * b * b) +
      (4 / 552960 : 𝕂) • (a * a * a * a * b * a * b * b) +
      (2 / 552960 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-1 / 552960 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (8 / 552960 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (-6 / 552960 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (-8 / 552960 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (4 / 552960 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (-12 / 552960 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * a * a * b * b * a * b * b) +
      (-16 / 552960 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (8 / 552960 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (-4 / 552960 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (4 / 552960 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (12 / 552960 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (-6 / 552960 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (-12 / 552960 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (48 / 552960 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (24 / 552960 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (-12 / 552960 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (16 / 552960 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (24 / 552960 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (-12 / 552960 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-24 / 552960 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (16 / 552960 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (8 / 552960 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (-4 / 552960 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (-1 / 552960 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (-8 / 552960 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (4 / 552960 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (8 / 552960 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (24 / 552960 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (-12 / 552960 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (-4 / 552960 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (-96 / 552960 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (48 / 552960 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (16 / 552960 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-24 / 552960 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-32 / 552960 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (16 / 552960 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (1 / 552960 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-4 / 552960 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (6 / 552960 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (36 / 552960 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-4 / 552960 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (12 / 552960 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (-48 / 552960 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (12 / 552960 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (72 / 552960 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (-40 / 552960 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (1 / 552960 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-8 / 552960 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (12 / 552960 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (12 / 552960 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (-48 / 552960 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (40 / 552960 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (-8 / 552960 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (4 / 552960 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (-16 / 552960 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (4 / 552960 : 𝕂) • (a * b * b * b * b * b * a * a) =
      ∑ i : Fin 63, SepticD8P6FirstTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P6FirstTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P6FirstTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P6FirstTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P6FirstTerm a b i‖ ≤ (96/552960) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P6FirstTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 63, ‖SepticD8P6FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (96 / 552960 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-1 / 552960 : 𝕂) • (a * a * a * a * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b b s ha ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (a * a * a * a * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b b s ha ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(2 / 552960 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-1 / 552960 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (a * a * a * a * b * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b b s ha ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-6 / 552960 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * a * a * b * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b b s ha ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * a * a * b * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b b s ha ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-16 / 552960 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (a * a * a * b * b * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b b s ha ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-6 / 552960 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * a * b * a * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b b s ha ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(48 / 552960 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(16 / 552960 : 𝕂) • (a * a * b * a * b * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b b s ha ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (a * a * b * b * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b b s ha ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(16 / 552960 : 𝕂) • (a * a * b * b * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b b s ha ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (a * a * b * b * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a b s ha ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (a * a * b * b * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b a s ha ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-1 / 552960 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (a * b * a * a * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b b s ha hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * b * a * a * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b b s ha hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (a * b * a * a * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a b s ha hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * b * a * a * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b a s ha hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (a * b * a * a * b * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b b s ha hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-96 / 552960 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(48 / 552960 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(16 / 552960 : 𝕂) • (a * b * a * b * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b b s ha hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (a * b * a * b * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b b s ha hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-32 / 552960 : 𝕂) • (a * b * a * b * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a b s ha hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(16 / 552960 : 𝕂) • (a * b * a * b * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b a s ha hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(1 / 552960 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(6 / 552960 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(36 / 552960 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (a * b * b * a * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a b s ha hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-48 / 552960 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(72 / 552960 : 𝕂) • (a * b * b * a * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (72 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a b s ha hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-40 / 552960 : 𝕂) • (a * b * b * a * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b a s ha hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(1 / 552960 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (a * b * b * b * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a b s ha hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (a * b * b * b * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b a s ha hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-48 / 552960 : 𝕂) • (a * b * b * b * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a b s ha hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(40 / 552960 : 𝕂) • (a * b * b * b * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b a s ha hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (a * b * b * b * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a b s ha hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-16 / 552960 : 𝕂) • (a * b * b * b * b * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b a s ha hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (a * b * b * b * b * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a a s ha hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 63, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the first half.
theorem norm_SepticD8P6FirstSum_le (a b : 𝔸) :
    ‖∑ i : Fin 63, SepticD8P6FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (63 * 96 / 552960 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 63, SepticD8P6FirstTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 63, ‖SepticD8P6FirstTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 63, (96 / 552960 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P6FirstTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 63 * ((96 / 552960 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (63 * 96 / 552960 : ℝ) * s^8 := by ring

-- Per-Nat-index family for the second half of `septic_d8_P6_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8P6SecondTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (2 / 552960 : 𝕂) • (b * a * a * a * a * a * b * b)
  | 1 => (-8 / 552960 : 𝕂) • (b * a * a * a * a * b * a * b)
  | 2 => (-1 / 552960 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 3 => (-16 / 552960 : 𝕂) • (b * a * a * a * a * b * b * b)
  | 4 => (20 / 552960 : 𝕂) • (b * a * a * a * b * a * a * b)
  | 5 => (24 / 552960 : 𝕂) • (b * a * a * a * b * a * b * b)
  | 6 => (24 / 552960 : 𝕂) • (b * a * a * a * b * b * a * b)
  | 7 => (8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * a)
  | 8 => (8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * b)
  | 9 => (-20 / 552960 : 𝕂) • (b * a * a * b * a * a * a * b)
  | 10 => (24 / 552960 : 𝕂) • (b * a * a * b * a * a * b * b)
  | 11 => (-96 / 552960 : 𝕂) • (b * a * a * b * a * b * a * b)
  | 12 => (-12 / 552960 : 𝕂) • (b * a * a * b * a * b * b * a)
  | 13 => (-32 / 552960 : 𝕂) • (b * a * a * b * a * b * b * b)
  | 14 => (48 / 552960 : 𝕂) • (b * a * a * b * b * a * b * b)
  | 15 => (-32 / 552960 : 𝕂) • (b * a * a * b * b * b * a * b)
  | 16 => (-4 / 552960 : 𝕂) • (b * a * a * b * b * b * b * a)
  | 17 => (8 / 552960 : 𝕂) • (b * a * b * a * a * a * a * b)
  | 18 => (8 / 552960 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 19 => (-12 / 552960 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 20 => (-36 / 552960 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 21 => (8 / 552960 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 22 => (96 / 552960 : 𝕂) • (b * a * b * a * b * a * a * b)
  | 23 => (96 / 552960 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 24 => (-24 / 552960 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 25 => (48 / 552960 : 𝕂) • (b * a * b * a * b * b * b * a)
  | 26 => (-2 / 552960 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 27 => (-24 / 552960 : 𝕂) • (b * a * b * b * a * a * a * b)
  | 28 => (-24 / 552960 : 𝕂) • (b * a * b * b * a * a * b * a)
  | 29 => (-24 / 552960 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 30 => (-72 / 552960 : 𝕂) • (b * a * b * b * a * b * b * a)
  | 31 => (16 / 552960 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 32 => (32 / 552960 : 𝕂) • (b * a * b * b * b * a * a * b)
  | 33 => (32 / 552960 : 𝕂) • (b * a * b * b * b * a * b * a)
  | 34 => (-8 / 552960 : 𝕂) • (b * a * b * b * b * b * a * a)
  | 35 => (-2 / 552960 : 𝕂) • (b * b * a * a * a * a * a * b)
  | 36 => (1 / 552960 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 37 => (-4 / 552960 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 38 => (6 / 552960 : 𝕂) • (b * b * a * a * b * a * a * a)
  | 39 => (-24 / 552960 : 𝕂) • (b * b * a * a * b * a * a * b)
  | 40 => (12 / 552960 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 41 => (12 / 552960 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 42 => (-4 / 552960 : 𝕂) • (b * b * a * b * a * a * a * a)
  | 43 => (-24 / 552960 : 𝕂) • (b * b * a * b * a * a * a * b)
  | 44 => (12 / 552960 : 𝕂) • (b * b * a * b * a * a * b * a)
  | 45 => (-48 / 552960 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 46 => (12 / 552960 : 𝕂) • (b * b * a * b * b * a * a * a)
  | 47 => (-48 / 552960 : 𝕂) • (b * b * a * b * b * a * a * b)
  | 48 => (24 / 552960 : 𝕂) • (b * b * a * b * b * a * b * a)
  | 49 => (-16 / 552960 : 𝕂) • (b * b * a * b * b * b * a * a)
  | 50 => (1 / 552960 : 𝕂) • (b * b * b * a * a * a * a * a)
  | 51 => (16 / 552960 : 𝕂) • (b * b * b * a * a * a * a * b)
  | 52 => (-8 / 552960 : 𝕂) • (b * b * b * a * a * a * b * a)
  | 53 => (12 / 552960 : 𝕂) • (b * b * b * a * a * b * a * a)
  | 54 => (12 / 552960 : 𝕂) • (b * b * b * a * b * a * a * a)
  | 55 => (32 / 552960 : 𝕂) • (b * b * b * a * b * a * a * b)
  | 56 => (-16 / 552960 : 𝕂) • (b * b * b * a * b * a * b * a)
  | 57 => (24 / 552960 : 𝕂) • (b * b * b * a * b * b * a * a)
  | 58 => (-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * a)
  | 59 => (-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * b)
  | 60 => (4 / 552960 : 𝕂) • (b * b * b * b * a * a * b * a)
  | 61 => (-16 / 552960 : 𝕂) • (b * b * b * b * a * b * a * a)
  | 62 => (4 / 552960 : 𝕂) • (b * b * b * b * b * a * a * a)
  | _ => 0

/-- `Fin 63`-indexed wrapper for `SepticD8P6SecondTermN`. -/
noncomputable def SepticD8P6SecondTerm (a b : 𝔸) (i : Fin 63) : 𝔸 :=
  SepticD8P6SecondTermN (𝕂 := 𝕂) a b i.val

-- The explicit second-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8P6Second_explicit_eq_sum (a b : 𝔸) :
    (2 / 552960 : 𝕂) • (b * a * a * a * a * a * b * b) +
      (-8 / 552960 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (-1 / 552960 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (-16 / 552960 : 𝕂) • (b * a * a * a * a * b * b * b) +
      (20 / 552960 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (24 / 552960 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (24 / 552960 : 𝕂) • (b * a * a * a * b * b * a * b) +
      (8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * b) +
      (-20 / 552960 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (24 / 552960 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (-96 / 552960 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (-12 / 552960 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (-32 / 552960 : 𝕂) • (b * a * a * b * a * b * b * b) +
      (48 / 552960 : 𝕂) • (b * a * a * b * b * a * b * b) +
      (-32 / 552960 : 𝕂) • (b * a * a * b * b * b * a * b) +
      (-4 / 552960 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (8 / 552960 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (8 / 552960 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (-12 / 552960 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (-36 / 552960 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (8 / 552960 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (96 / 552960 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (96 / 552960 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (-24 / 552960 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (48 / 552960 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-2 / 552960 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (-24 / 552960 : 𝕂) • (b * a * b * b * a * a * a * b) +
      (-24 / 552960 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (-24 / 552960 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (-72 / 552960 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (16 / 552960 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (32 / 552960 : 𝕂) • (b * a * b * b * b * a * a * b) +
      (32 / 552960 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (-8 / 552960 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-2 / 552960 : 𝕂) • (b * b * a * a * a * a * a * b) +
      (1 / 552960 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (-4 / 552960 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (6 / 552960 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (-24 / 552960 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (12 / 552960 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (12 / 552960 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (-4 / 552960 : 𝕂) • (b * b * a * b * a * a * a * a) +
      (-24 / 552960 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (12 / 552960 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (-48 / 552960 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (12 / 552960 : 𝕂) • (b * b * a * b * b * a * a * a) +
      (-48 / 552960 : 𝕂) • (b * b * a * b * b * a * a * b) +
      (24 / 552960 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-16 / 552960 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (1 / 552960 : 𝕂) • (b * b * b * a * a * a * a * a) +
      (16 / 552960 : 𝕂) • (b * b * b * a * a * a * a * b) +
      (-8 / 552960 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (12 / 552960 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (12 / 552960 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (32 / 552960 : 𝕂) • (b * b * b * a * b * a * a * b) +
      (-16 / 552960 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (24 / 552960 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * b) +
      (4 / 552960 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (-16 / 552960 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (4 / 552960 : 𝕂) • (b * b * b * b * b * a * a * a) =
      ∑ i : Fin 63, SepticD8P6SecondTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8P6SecondTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8P6SecondTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8P6SecondTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8P6SecondTerm a b i‖ ≤ (96/552960) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8P6SecondTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 63, ‖SepticD8P6SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (96 / 552960 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(2 / 552960 : 𝕂) • (b * a * a * a * a * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (2 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b b s hb ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (b * a * a * a * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a b s hb ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-1 / 552960 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-16 / 552960 : 𝕂) • (b * a * a * a * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b b s hb ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(20 / 552960 : 𝕂) • (b * a * a * a * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a b s hb ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (b * a * a * a * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b b s hb ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (b * a * a * a * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a b s hb ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b a s hb ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b b s hb ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-20 / 552960 : 𝕂) • (b * a * a * b * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a b s hb ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (b * a * a * b * a * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b b s hb ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-96 / 552960 : 𝕂) • (b * a * a * b * a * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a b s hb ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (b * a * a * b * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b a s hb ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-32 / 552960 : 𝕂) • (b * a * a * b * a * b * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b b s hb ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(48 / 552960 : 𝕂) • (b * a * a * b * b * a * b * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b b s hb ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-32 / 552960 : 𝕂) • (b * a * a * b * b * b * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a b s hb ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (b * a * a * b * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b a s hb ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (b * a * b * a * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a b s hb ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-12 / 552960 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-36 / 552960 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(8 / 552960 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(96 / 552960 : 𝕂) • (b * a * b * a * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a b s hb ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(96 / 552960 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(48 / 552960 : 𝕂) • (b * a * b * a * b * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b a s hb ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-2 / 552960 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (b * a * b * b * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a b s hb ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (b * a * b * b * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b a s hb ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-72 / 552960 : 𝕂) • (b * a * b * b * a * b * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-72 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b a s hb ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(16 / 552960 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(32 / 552960 : 𝕂) • (b * a * b * b * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a b s hb ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(32 / 552960 : 𝕂) • (b * a * b * b * b * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b a s hb ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (b * a * b * b * b * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a a s hb ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-2 / 552960 : 𝕂) • (b * b * a * a * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-2 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a b s hb hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(1 / 552960 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(6 / 552960 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (b * b * a * a * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a b s hb hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-4 / 552960 : 𝕂) • (b * b * a * b * a * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a a s hb hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-24 / 552960 : 𝕂) • (b * b * a * b * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a b s hb hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (b * b * a * b * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b a s hb hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-48 / 552960 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (b * b * a * b * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a a s hb hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-48 / 552960 : 𝕂) • (b * b * a * b * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a b s hb hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (b * b * a * b * b * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b a s hb hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-16 / 552960 : 𝕂) • (b * b * a * b * b * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a a s hb hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(1 / 552960 : 𝕂) • (b * b * b * a * a * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a a s hb hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(16 / 552960 : 𝕂) • (b * b * b * a * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a b s hb hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (b * b * b * a * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b a s hb hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (b * b * b * a * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a a s hb hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(12 / 552960 : 𝕂) • (b * b * b * a * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a a s hb hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(32 / 552960 : 𝕂) • (b * b * b * a * b * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a b s hb hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-16 / 552960 : 𝕂) • (b * b * b * a * b * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b a s hb hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(24 / 552960 : 𝕂) • (b * b * b * a * b * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a a s hb hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a a s hb hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * b)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a b s hb hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (b * b * b * b * a * a * b * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b a s hb hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-16 / 552960 : 𝕂) • (b * b * b * b * a * b * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a a s hb hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(4 / 552960 : 𝕂) • (b * b * b * b * b * a * a * a)‖ ≤ (96 / 552960 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 552960 : 𝕂) (96 / 552960 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a a s hb hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨_ + 63, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the second half.
theorem norm_SepticD8P6SecondSum_le (a b : 𝔸) :
    ‖∑ i : Fin 63, SepticD8P6SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (63 * 96 / 552960 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 63, SepticD8P6SecondTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 63, ‖SepticD8P6SecondTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 63, (96 / 552960 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8P6SecondTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 63 * ((96 / 552960 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (63 * 96 / 552960 : ℝ) * s^8 := by ring

-- Split `septic_d8_P6_poly` into two explicit halves.
set_option maxHeartbeats 16000000 in
theorem septic_d8_P6_poly_split (a b : 𝔸) :
    septic_d8_P6_poly 𝕂 a b =
    ((-1 / 552960 : 𝕂) • (a * a * a * a * a * b * b * b) +
      (4 / 552960 : 𝕂) • (a * a * a * a * b * a * b * b) +
      (2 / 552960 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-1 / 552960 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (8 / 552960 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (-6 / 552960 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (-8 / 552960 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (4 / 552960 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (-12 / 552960 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * a * a * b * b * a * b * b) +
      (-16 / 552960 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (8 / 552960 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (-4 / 552960 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (4 / 552960 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (12 / 552960 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (-6 / 552960 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (-12 / 552960 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (48 / 552960 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (24 / 552960 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (-12 / 552960 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (16 / 552960 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (24 / 552960 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (-12 / 552960 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-24 / 552960 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (16 / 552960 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (8 / 552960 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (-4 / 552960 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (-1 / 552960 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (-8 / 552960 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (4 / 552960 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (8 / 552960 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (24 / 552960 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (-12 / 552960 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (-4 / 552960 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-12 / 552960 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (-96 / 552960 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (48 / 552960 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (16 / 552960 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-24 / 552960 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-32 / 552960 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (16 / 552960 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (1 / 552960 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-4 / 552960 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (6 / 552960 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (36 / 552960 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-4 / 552960 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (12 / 552960 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (-48 / 552960 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (12 / 552960 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (72 / 552960 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (-40 / 552960 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (1 / 552960 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-8 / 552960 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (12 / 552960 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (12 / 552960 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (-48 / 552960 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (40 / 552960 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (-8 / 552960 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (4 / 552960 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (-16 / 552960 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (4 / 552960 : 𝕂) • (a * b * b * b * b * b * a * a)) +
    ((2 / 552960 : 𝕂) • (b * a * a * a * a * a * b * b) +
      (-8 / 552960 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (-1 / 552960 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (-16 / 552960 : 𝕂) • (b * a * a * a * a * b * b * b) +
      (20 / 552960 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (24 / 552960 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (24 / 552960 : 𝕂) • (b * a * a * a * b * b * a * b) +
      (8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (8 / 552960 : 𝕂) • (b * a * a * a * b * b * b * b) +
      (-20 / 552960 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (24 / 552960 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (-96 / 552960 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (-12 / 552960 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (-32 / 552960 : 𝕂) • (b * a * a * b * a * b * b * b) +
      (48 / 552960 : 𝕂) • (b * a * a * b * b * a * b * b) +
      (-32 / 552960 : 𝕂) • (b * a * a * b * b * b * a * b) +
      (-4 / 552960 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (8 / 552960 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (8 / 552960 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (-12 / 552960 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (-36 / 552960 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (8 / 552960 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (96 / 552960 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (96 / 552960 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (-24 / 552960 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (48 / 552960 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-2 / 552960 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (-24 / 552960 : 𝕂) • (b * a * b * b * a * a * a * b) +
      (-24 / 552960 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (-24 / 552960 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (-72 / 552960 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (16 / 552960 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (32 / 552960 : 𝕂) • (b * a * b * b * b * a * a * b) +
      (32 / 552960 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (-8 / 552960 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-2 / 552960 : 𝕂) • (b * b * a * a * a * a * a * b) +
      (1 / 552960 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (-4 / 552960 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (6 / 552960 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (-24 / 552960 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (12 / 552960 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (12 / 552960 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (-4 / 552960 : 𝕂) • (b * b * a * b * a * a * a * a) +
      (-24 / 552960 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (12 / 552960 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (-48 / 552960 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (12 / 552960 : 𝕂) • (b * b * a * b * b * a * a * a) +
      (-48 / 552960 : 𝕂) • (b * b * a * b * b * a * a * b) +
      (24 / 552960 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-16 / 552960 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (1 / 552960 : 𝕂) • (b * b * b * a * a * a * a * a) +
      (16 / 552960 : 𝕂) • (b * b * b * a * a * a * a * b) +
      (-8 / 552960 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (12 / 552960 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (12 / 552960 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (32 / 552960 : 𝕂) • (b * b * b * a * b * a * a * b) +
      (-16 / 552960 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (24 / 552960 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (-8 / 552960 : 𝕂) • (b * b * b * b * a * a * a * b) +
      (4 / 552960 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (-16 / 552960 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (4 / 552960 : 𝕂) • (b * b * b * b * b * a * a * a)) := by
  unfold septic_d8_P6_poly
  abel

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_P6_poly`**:
`‖septic_d8_P6_poly(a,b)‖ ≤ (12096/552960) · (‖a‖+‖b‖)^8`.

126 explicit deg-8 terms (split 63/63), max |numerator| = 96, LCM = 552960.
Uses the **split-half** Finset.sum approach: `≤ ‖first‖ + ‖second‖`. -/
theorem norm_septic_d8_P6_poly_le (a b : 𝔸) :
    ‖septic_d8_P6_poly 𝕂 a b‖ ≤ (12096 / 552960 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hsdeg_nn : 0 ≤ s ^ 8 := pow_nonneg hs_nn 8
  rw [septic_d8_P6_poly_split,
      SepticD8P6First_explicit_eq_sum,
      SepticD8P6Second_explicit_eq_sum]
  calc ‖(∑ i : Fin 63, SepticD8P6FirstTerm (𝕂 := 𝕂) a b i) + (∑ i : Fin 63, SepticD8P6SecondTerm (𝕂 := 𝕂) a b i)‖
      ≤ ‖∑ i : Fin 63, SepticD8P6FirstTerm (𝕂 := 𝕂) a b i‖ +
          ‖∑ i : Fin 63, SepticD8P6SecondTerm (𝕂 := 𝕂) a b i‖ := norm_add_le _ _
    _ ≤ (63 * 96 / 552960 : ℝ) * s^8 +
          (63 * 96 / 552960 : ℝ) * s^8 :=
        add_le_add (norm_SepticD8P6FirstSum_le a b) (norm_SepticD8P6SecondSum_le a b)
    _ = (12096 / 552960 : ℝ) * s^8 := by ring



-- Per-Nat-index family for the first half of `septic_d8_cross_V2_V5_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8CrossV2V5FirstTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-1 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b)
  | 1 => (1 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a)
  | 2 => (6 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b)
  | 3 => (-7 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a)
  | 4 => (1 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a)
  | 5 => (8 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 6 => (-8 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 7 => (-14 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b)
  | 8 => (18 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a)
  | 9 => (-4 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a)
  | 10 => (-12 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 11 => (12 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 12 => (-28 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 13 => (36 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 14 => (-8 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 15 => (16 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 16 => (-16 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 17 => (15 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b)
  | 18 => (-18 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a)
  | 19 => (8 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 20 => (-24 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 21 => (16 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b)
  | 22 => (4 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a)
  | 23 => (60 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 24 => (-36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 25 => (-24 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 26 => (-48 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 27 => (40 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 28 => (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b)
  | 29 => (-1 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a)
  | 30 => (20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 31 => (-36 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 32 => (-24 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 33 => (72 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 34 => (32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b)
  | 35 => (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 36 => (-40 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b)
  | 37 => (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a)
  | 38 => (-48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b)
  | 39 => (24 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b)
  | 40 => (-6 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b)
  | 41 => (-24 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 42 => (18 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a)
  | 43 => (44 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 44 => (36 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 45 => (-48 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b)
  | 46 => (-18 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a)
  | 47 => (48 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b)
  | 48 => (-180 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 49 => (72 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b)
  | 50 => (36 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 51 => (48 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b)
  | 52 => (-8 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a)
  | 53 => (24 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b)
  | 54 => (7 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a)
  | 55 => (-132 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 56 => (180 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 57 => (72 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 58 => (36 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 59 => (-192 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 60 => (-48 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 61 => (-96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b)
  | 62 => (-36 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 63 => (96 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b)
  | 64 => (144 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b)
  | 65 => (-8 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a)
  | 66 => (-64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b)
  | 67 => (-16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a)
  | 68 => (-1 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a)
  | 69 => (32 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 70 => (-36 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 71 => (-24 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 72 => (-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 73 => (24 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b)
  | 74 => (48 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 75 => (-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b)
  | 76 => (80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a)
  | _ => 0

/-- `Fin 77`-indexed wrapper for `SepticD8CrossV2V5FirstTermN`. -/
noncomputable def SepticD8CrossV2V5FirstTerm (a b : 𝔸) (i : Fin 77) : 𝔸 :=
  SepticD8CrossV2V5FirstTermN (𝕂 := 𝕂) a b i.val

-- The explicit first-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8CrossV2V5First_explicit_eq_sum (a b : 𝔸) :
    (-1 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (1 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (6 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (-7 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (1 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (8 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-8 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-14 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (18 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (-4 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-12 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (12 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (-28 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (36 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (-16 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (15 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (-18 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (-24 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (4 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (60 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (-36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (-24 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (-48 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (40 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-1 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (-36 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (-24 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (72 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (-40 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (24 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (-6 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (-24 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (18 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (44 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (36 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (-48 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-18 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (-180 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (72 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (36 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (-8 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (24 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (7 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-132 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (180 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (72 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (36 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (-192 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-48 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (-96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-36 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (96 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (144 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-8 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (-64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-1 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (32 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-36 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (-24 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (24 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (48 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a) =
      ∑ i : Fin 77, SepticD8CrossV2V5FirstTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8CrossV2V5FirstTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8CrossV2V5FirstTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8CrossV2V5FirstTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8CrossV2V5FirstTerm a b i‖ ≤ (192/1105920) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8CrossV2V5FirstTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 77, ‖SepticD8CrossV2V5FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (192 / 1105920 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-1 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a b s ha ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(1 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b a s ha ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(6 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a b s ha ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-7 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-7 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b a s ha ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(1 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a a s ha ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-14 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-14 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a b s ha ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(18 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (18 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b a s ha ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-4 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-4 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a a s ha ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-12 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(12 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-28 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-28 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(36 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(15 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (15 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a b s ha ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-18 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-18 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b a s ha ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b b s ha ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(4 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (4 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a a s ha ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(60 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (60 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b b s ha ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-1 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a a s ha ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (20 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-36 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(72 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (72 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b b s ha ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a b s ha ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b a s ha ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b b s ha ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a b s ha ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-6 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a b s ha hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(18 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (18 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a a s ha hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(44 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (44 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(36 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b b s ha hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-18 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-18 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a a s ha hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a b s ha hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-180 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-180 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(72 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (72 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b b s ha hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(36 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a b s ha hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b a s ha hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b b s ha hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(7 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (7 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a a s ha hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-132 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-132 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(180 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (180 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(72 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (72 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(36 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-192 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b b s ha hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-36 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a b s ha hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(144 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (144 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b b s ha hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a a s ha hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a b s ha hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b a s ha hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-1 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-1 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a a s ha hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-36 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-36 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-12 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a b s ha hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a b s ha hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (80 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b a s ha hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨_ + 77, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the first half.
theorem norm_SepticD8CrossV2V5FirstSum_le (a b : 𝔸) :
    ‖∑ i : Fin 77, SepticD8CrossV2V5FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (77 * 192 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 77, SepticD8CrossV2V5FirstTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 77, ‖SepticD8CrossV2V5FirstTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 77, (192 / 1105920 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8CrossV2V5FirstTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 77 * ((192 / 1105920 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (77 * 192 / 1105920 : ℝ) * s^8 := by ring

-- Per-Nat-index family for the second half of `septic_d8_cross_V2_V5_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD8CrossV2V5SecondTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (8 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 1 => (-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b)
  | 2 => (8 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a)
  | 3 => (-40 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 4 => (32 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b)
  | 5 => (-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a)
  | 6 => (16 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 7 => (8 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b)
  | 8 => (16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a)
  | 9 => (6 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a)
  | 10 => (16 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b)
  | 11 => (-15 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a)
  | 12 => (-24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b)
  | 13 => (-32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 14 => (32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b)
  | 15 => (14 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a)
  | 16 => (-40 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b)
  | 17 => (132 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 18 => (-48 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b)
  | 19 => (-20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 20 => (-48 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b)
  | 21 => (16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a)
  | 22 => (-16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b)
  | 23 => (-6 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a)
  | 24 => (40 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b)
  | 25 => (-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a)
  | 26 => (-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b)
  | 27 => (-60 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 28 => (192 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b)
  | 29 => (-24 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a)
  | 30 => (64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b)
  | 31 => (28 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 32 => (-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a)
  | 33 => (-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b)
  | 34 => (40 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a)
  | 35 => (64 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b)
  | 36 => (-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a)
  | 37 => (1 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a)
  | 38 => (24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b)
  | 39 => (-44 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 40 => (24 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 41 => (24 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 42 => (12 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 43 => (-192 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b)
  | 44 => (192 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 45 => (-72 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 46 => (-32 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a)
  | 47 => (-8 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 48 => (48 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b)
  | 49 => (-48 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a)
  | 50 => (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 51 => (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a)
  | 52 => (-16 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 53 => (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b)
  | 54 => (64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a)
  | 55 => (-24 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a)
  | 56 => (-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b)
  | 57 => (24 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 58 => (-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 59 => (48 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b)
  | 60 => (-72 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 61 => (24 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 62 => (48 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b)
  | 63 => (-72 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a)
  | 64 => (24 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 65 => (96 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b)
  | 66 => (-144 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a)
  | 67 => (48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a)
  | 68 => (-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b)
  | 69 => (48 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a)
  | 70 => (-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a)
  | 71 => (-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b)
  | 72 => (96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a)
  | 73 => (-32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a)
  | 74 => (16 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b)
  | 75 => (-24 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a)
  | 76 => (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)
  | _ => 0

/-- `Fin 77`-indexed wrapper for `SepticD8CrossV2V5SecondTermN`. -/
noncomputable def SepticD8CrossV2V5SecondTerm (a b : 𝔸) (i : Fin 77) : 𝔸 :=
  SepticD8CrossV2V5SecondTermN (𝕂 := 𝕂) a b i.val

-- The explicit second-half sum equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem SepticD8CrossV2V5Second_explicit_eq_sum (a b : 𝔸) :
    (8 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (8 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (-40 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (32 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (16 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (8 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (6 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (16 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b) +
      (-15 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (-24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (-32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b) +
      (14 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (-40 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (132 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (-20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b) +
      (16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (-16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b) +
      (-6 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (40 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (-60 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (192 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (-24 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b) +
      (28 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b) +
      (40 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (64 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b) +
      (-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (1 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (-44 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (24 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (24 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (12 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-192 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (192 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (-72 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (-32 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b) +
      (-48 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (-16 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b) +
      (64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (-24 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b) +
      (24 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (-72 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (24 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (-72 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (24 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b) +
      (-144 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b) +
      (48 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b) +
      (96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (-32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b) +
      (-24 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a) =
      ∑ i : Fin 77, SepticD8CrossV2V5SecondTerm (𝕂 := 𝕂) a b i := by
  unfold SepticD8CrossV2V5SecondTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD8CrossV2V5SecondTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD8CrossV2V5SecondTermN, zero_add]

-- Per-index uniform bound: `‖SepticD8CrossV2V5SecondTerm a b i‖ ≤ (192/1105920) · s^8`.
set_option maxHeartbeats 8000000 in
lemma SepticD8CrossV2V5SecondTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 77, ‖SepticD8CrossV2V5SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (192 / 1105920 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a b s ha hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b a s ha hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a b s ha hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-80 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b a s ha hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a b s ha hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b a s ha hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(6 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (6 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b a s hb ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b b s hb ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-15 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-15 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a a s hb ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a b s hb ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b b s hb ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(14 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (14 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a a s hb ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-40 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-40 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a b s hb ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(132 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (132 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b b s hb ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-20 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a b s hb ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b a s hb ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b b s hb ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-6 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-6 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a a s hb ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a b s hb ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b a s hb ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b b s hb ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-60 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-60 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(192 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a b s hb ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b a s hb ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b b s hb ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(28 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (28 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b a s hb ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-96 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b b s hb ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(40 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (40 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a a s hb ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a b s hb ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b a s hb ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(1 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (1 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a a s hb ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a b s hb ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-44 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-44 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(12 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (12 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-192 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-192 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a b s hb ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(192 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (192 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-72 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-72 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b a s hb ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a b s hb ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-48 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b a s hb ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b a s hb ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a b s hb ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b a s hb ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a a s hb ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a b s hb hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a b s hb hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-72 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-72 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a b s hb hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-72 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-72 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b a s hb hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(24 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a b s hb hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-144 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-144 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b a s hb hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a a s hb hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a b s hb hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(48 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (48 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b a s hb hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a a s hb hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a b s hb hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (96 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b a s hb hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-32 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a a s hb hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(16 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (16 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a b s hb hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-24 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (-24 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b a s hb hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)‖ ≤ (192 / 1105920 : ℝ) * s^8 from
      deg8_smul_word_le (8 / 1105920 : 𝕂) (192 / 1105920 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a a s hb hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨_ + 77, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the second half.
theorem norm_SepticD8CrossV2V5SecondSum_le (a b : 𝔸) :
    ‖∑ i : Fin 77, SepticD8CrossV2V5SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (77 * 192 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 77, SepticD8CrossV2V5SecondTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 77, ‖SepticD8CrossV2V5SecondTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 77, (192 / 1105920 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => SepticD8CrossV2V5SecondTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 77 * ((192 / 1105920 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (77 * 192 / 1105920 : ℝ) * s^8 := by ring

-- Split `septic_d8_cross_V2_V5_poly` into two explicit halves.
set_option maxHeartbeats 16000000 in
theorem septic_d8_cross_V2_V5_poly_split (a b : 𝔸) :
    septic_d8_cross_V2_V5_poly 𝕂 a b =
    ((-1 / 1105920 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (1 / 1105920 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (6 / 1105920 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (-7 / 1105920 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (1 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (8 / 1105920 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (-8 / 1105920 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (-14 / 1105920 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (18 / 1105920 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (-4 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-12 / 1105920 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (12 / 1105920 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (-28 / 1105920 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (36 / 1105920 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (-16 / 1105920 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (15 / 1105920 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (-18 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (-24 / 1105920 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (16 / 1105920 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (4 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (60 / 1105920 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (-36 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (-24 / 1105920 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (-48 / 1105920 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (40 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-1 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (20 / 1105920 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (-36 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (-24 / 1105920 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (72 / 1105920 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (32 / 1105920 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (-40 / 1105920 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (8 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (24 / 1105920 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (-6 / 1105920 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (-24 / 1105920 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (18 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (44 / 1105920 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (36 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (-48 / 1105920 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (-18 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (-180 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (72 / 1105920 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (36 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (48 / 1105920 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (-8 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (24 / 1105920 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (7 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-132 / 1105920 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (180 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (72 / 1105920 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (36 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (-192 / 1105920 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-48 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (-96 / 1105920 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-36 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (96 / 1105920 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (144 / 1105920 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-8 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (-64 / 1105920 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-16 / 1105920 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-1 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * a) +
      (32 / 1105920 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (-36 / 1105920 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (-24 / 1105920 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-12 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (24 / 1105920 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (48 / 1105920 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (80 / 1105920 : 𝕂) • (a * b * b * a * b * b * b * a)) +
    ((8 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-16 / 1105920 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (8 / 1105920 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (-40 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (32 / 1105920 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-80 / 1105920 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (16 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (8 / 1105920 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (16 / 1105920 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (6 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (16 / 1105920 : 𝕂) • (b * a * a * a * a * a * b * b) +
      (-15 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (-24 / 1105920 : 𝕂) • (b * a * a * a * a * b * a * b) +
      (-32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (32 / 1105920 : 𝕂) • (b * a * a * a * a * b * b * b) +
      (14 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (-40 / 1105920 : 𝕂) • (b * a * a * a * b * a * a * b) +
      (132 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * a * b * a * b * b) +
      (-20 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * a * b * b * a * b) +
      (16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (-16 / 1105920 : 𝕂) • (b * a * a * a * b * b * b * b) +
      (-6 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (40 / 1105920 : 𝕂) • (b * a * a * b * a * a * a * b) +
      (-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (-48 / 1105920 : 𝕂) • (b * a * a * b * a * a * b * b) +
      (-60 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (192 / 1105920 : 𝕂) • (b * a * a * b * a * b * a * b) +
      (-24 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (64 / 1105920 : 𝕂) • (b * a * a * b * a * b * b * b) +
      (28 / 1105920 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-96 / 1105920 : 𝕂) • (b * a * a * b * b * a * b * b) +
      (40 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (64 / 1105920 : 𝕂) • (b * a * a * b * b * b * a * b) +
      (-8 / 1105920 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (1 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (24 / 1105920 : 𝕂) • (b * a * b * a * a * a * a * b) +
      (-44 / 1105920 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (24 / 1105920 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (24 / 1105920 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (12 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (-192 / 1105920 : 𝕂) • (b * a * b * a * b * a * a * b) +
      (192 / 1105920 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (-72 / 1105920 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (-32 / 1105920 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-8 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * a * a * b) +
      (-48 / 1105920 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (-16 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (-64 / 1105920 : 𝕂) • (b * a * b * b * b * a * a * b) +
      (64 / 1105920 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (-24 / 1105920 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (-16 / 1105920 : 𝕂) • (b * b * a * a * a * a * a * b) +
      (24 / 1105920 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (-8 / 1105920 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * a * b * a * a * b) +
      (-72 / 1105920 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (24 / 1105920 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * a * a * a * b) +
      (-72 / 1105920 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (24 / 1105920 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (96 / 1105920 : 𝕂) • (b * b * a * b * b * a * a * b) +
      (-144 / 1105920 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (48 / 1105920 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-32 / 1105920 : 𝕂) • (b * b * b * a * a * a * a * b) +
      (48 / 1105920 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (-16 / 1105920 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (-64 / 1105920 : 𝕂) • (b * b * b * a * b * a * a * b) +
      (96 / 1105920 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (-32 / 1105920 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (16 / 1105920 : 𝕂) • (b * b * b * b * a * a * a * b) +
      (-24 / 1105920 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (8 / 1105920 : 𝕂) • (b * b * b * b * a * b * a * a)) := by
  unfold septic_d8_cross_V2_V5_poly
  abel

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d8_cross_V2_V5_poly`**:
`‖septic_d8_cross_V2_V5_poly(a,b)‖ ≤ (29568/1105920) · (‖a‖+‖b‖)^8`.

154 explicit deg-8 terms (split 77/77), max |numerator| = 192, LCM = 1105920.
Uses the **split-half** Finset.sum approach: `≤ ‖first‖ + ‖second‖`. -/
theorem norm_septic_d8_cross_V2_V5_poly_le (a b : 𝔸) :
    ‖septic_d8_cross_V2_V5_poly 𝕂 a b‖ ≤ (29568 / 1105920 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hsdeg_nn : 0 ≤ s ^ 8 := pow_nonneg hs_nn 8
  rw [septic_d8_cross_V2_V5_poly_split,
      SepticD8CrossV2V5First_explicit_eq_sum,
      SepticD8CrossV2V5Second_explicit_eq_sum]
  calc ‖(∑ i : Fin 77, SepticD8CrossV2V5FirstTerm (𝕂 := 𝕂) a b i) + (∑ i : Fin 77, SepticD8CrossV2V5SecondTerm (𝕂 := 𝕂) a b i)‖
      ≤ ‖∑ i : Fin 77, SepticD8CrossV2V5FirstTerm (𝕂 := 𝕂) a b i‖ +
          ‖∑ i : Fin 77, SepticD8CrossV2V5SecondTerm (𝕂 := 𝕂) a b i‖ := norm_add_le _ _
    _ ≤ (77 * 192 / 1105920 : ℝ) * s^8 +
          (77 * 192 / 1105920 : ℝ) * s^8 :=
        add_le_add (norm_SepticD8CrossV2V5FirstSum_le a b) (norm_SepticD8CrossV2V5SecondSum_le a b)
    _ = (29568 / 1105920 : ℝ) * s^8 := by ring



/-! ## Norm bound: `‖septic_d7_perturbation_poly(a, b)‖ ≤ (‖a‖+‖b‖)⁷`

116 explicit deg-7 terms, max |numerator| = 1280, LCM = 276480.
Uniform per-term bound: 1280/276480·s⁷. Σ ≤ 116·1280/276480 =
148480/276480 ≈ 0.5370 ≤ 1, so `‖d7_perturbation‖ ≤ s⁷`.
(Actual Σ|num|/276480 ≈ 0.0509.)

Uses the `Finset.sum` approach mirroring `norm_symmetric_bch_septic_correction_poly_le`.
-/

-- Per-Nat-index family of terms in `septic_d7_perturbation_poly a b`.
set_option maxHeartbeats 1600000 in
noncomputable def septicD7PerturbationTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-9 / 276480 : 𝕂) • (a * a * a * a * a * a * b)
  | 1 => (54 / 276480 : 𝕂) • (a * a * a * a * a * b * a)
  | 2 => (43 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  | 3 => (-135 / 276480 : 𝕂) • (a * a * a * a * b * a * a)
  | 4 => (-122 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  | 5 => (-93 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  | 6 => (-64 / 276480 : 𝕂) • (a * a * a * a * b * b * b)
  | 7 => (180 / 276480 : 𝕂) • (a * a * a * b * a * a * a)
  | 8 => (120 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  | 9 => (248 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  | 10 => (108 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  | 11 => (62 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  | 12 => (144 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  | 13 => (4 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  | 14 => (52 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  | 15 => (-135 / 276480 : 𝕂) • (a * a * b * a * a * a * a)
  | 16 => (-120 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  | 17 => (76 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  | 18 => (-372 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  | 19 => (-512 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  | 20 => (36 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  | 21 => (-88 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  | 22 => (62 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  | 23 => (32 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  | 24 => (16 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  | 25 => (-8 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  | 26 => (-32 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  | 27 => (-128 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  | 28 => (68 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  | 29 => (-16 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  | 30 => (54 / 276480 : 𝕂) • (a * b * a * a * a * a * a)
  | 31 => (60 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  | 32 => (-68 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  | 33 => (232 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  | 34 => (-180 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  | 35 => (-40 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  | 36 => (248 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  | 37 => (152 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  | 38 => (256 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  | 39 => (160 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  | 40 => (16 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  | 41 => (160 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  | 42 => (-64 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  | 43 => (32 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  | 44 => (-93 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  | 45 => (-12 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  | 46 => (-180 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  | 47 => (-160 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  | 48 => (36 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  | 49 => (320 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  | 50 => (-144 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  | 51 => (16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  | 52 => (4 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  | 53 => (-80 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  | 54 => (-64 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  | 55 => (-64 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  | 56 => (68 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  | 57 => (80 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  | 58 => (-32 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  | 59 => (-9 / 276480 : 𝕂) • (b * a * a * a * a * a * a)
  | 60 => (-24 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  | 61 => (60 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  | 62 => (76 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  | 63 => (-120 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  | 64 => (-224 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  | 65 => (-12 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  | 66 => (-80 / 276480 : 𝕂) • (b * a * a * a * b * b * b)
  | 67 => (120 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  | 68 => (144 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  | 69 => (152 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  | 70 => (120 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  | 71 => (32 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  | 72 => (240 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  | 73 => (-80 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  | 74 => (48 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  | 75 => (-122 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  | 76 => (-224 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  | 77 => (232 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  | 78 => (280 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  | 79 => (-512 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  | 80 => (-1280 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  | 81 => (320 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  | 82 => (-160 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  | 83 => (144 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  | 84 => (240 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  | 85 => (160 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  | 86 => (144 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  | 87 => (-128 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  | 88 => (-192 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  | 89 => (80 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  | 90 => (43 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  | 91 => (76 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  | 92 => (-68 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  | 93 => (-80 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  | 94 => (76 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  | 95 => (280 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  | 96 => (-160 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  | 97 => (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  | 98 => (108 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  | 99 => (120 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  | 100 => (160 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  | 101 => (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  | 102 => (-8 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  | 103 => (144 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  | 104 => (-64 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  | 105 => (-64 / 276480 : 𝕂) • (b * b * b * a * a * a * a)
  | 106 => (-80 / 276480 : 𝕂) • (b * b * b * a * a * a * b)
  | 107 => (-40 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  | 108 => (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  | 109 => (-88 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  | 110 => (-160 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  | 111 => (16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  | 112 => (52 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  | 113 => (48 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  | 114 => (32 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  | 115 => (-16 / 276480 : 𝕂) • (b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 116`-indexed wrapper around `septicD7PerturbationTermN`. -/
noncomputable def septicD7PerturbationTerm (a b : 𝔸) (i : Fin 116) : 𝔸 :=
  septicD7PerturbationTermN (𝕂 := 𝕂) a b i.val

-- The 116-term sum equals `septic_d7_perturbation_poly`.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_perturbation_poly_eq_sum (a b : 𝔸) :
    septic_d7_perturbation_poly 𝕂 a b =
      ∑ i : Fin 116, septicD7PerturbationTerm (𝕂 := 𝕂) a b i := by
  unfold septic_d7_perturbation_poly septicD7PerturbationTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => septicD7PerturbationTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    septicD7PerturbationTermN, zero_add]

-- Per-index uniform bound: `‖septicD7PerturbationTerm a b i‖ ≤ (1280/276480) · s^7`
set_option maxHeartbeats 4000000 in
lemma septicD7PerturbationTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 116, ‖septicD7PerturbationTerm (𝕂 := 𝕂) a b i‖ ≤ (1280 / 276480 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-9 / 276480 : 𝕂) • (a * a * a * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-9 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b s ha ha ha ha ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(54 / 276480 : 𝕂) • (a * a * a * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (54 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a s ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(43 / 276480 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (43 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-135 / 276480 : 𝕂) • (a * a * a * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-135 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a s ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-122 / 276480 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-122 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-93 / 276480 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-93 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (a * a * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b s ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(180 / 276480 : 𝕂) • (a * a * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (180 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a s ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(248 / 276480 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (248 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(108 / 276480 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (108 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(62 / 276480 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (62 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(52 / 276480 : 𝕂) • (a * a * a * b * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (52 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b s ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-135 / 276480 : 𝕂) • (a * a * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-135 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a s ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-120 / 276480 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(76 / 276480 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (76 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-372 / 276480 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-372 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-512 / 276480 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-512 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(36 / 276480 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (36 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-88 / 276480 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-88 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(62 / 276480 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (62 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-32 / 276480 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-128 / 276480 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-128 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(68 / 276480 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a s ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (a * a * b * b * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b s ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(54 / 276480 : 𝕂) • (a * b * a * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (54 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a s ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(60 / 276480 : 𝕂) • (a * b * a * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (60 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b s ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-68 / 276480 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(232 / 276480 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (232 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-180 / 276480 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-180 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (a * b * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b s ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(248 / 276480 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (248 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(152 / 276480 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (152 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(256 / 276480 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (256 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (a * b * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b s ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * a * b * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b s ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-93 / 276480 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-93 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-180 / 276480 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-180 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(36 / 276480 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (36 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(320 / 276480 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (320 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-144 / 276480 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b s ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (a * b * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b s ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (a * b * b * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b s ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(68 / 276480 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(80 / 276480 : 𝕂) • (a * b * b * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b s ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-32 / 276480 : 𝕂) • (a * b * b * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a s ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-9 / 276480 : 𝕂) • (b * a * a * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-9 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a a s hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(60 / 276480 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (60 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(76 / 276480 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (76 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-120 / 276480 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-224 / 276480 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-224 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * a * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b s hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * a * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b s hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(152 / 276480 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (152 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (b * a * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b s hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(240 / 276480 : 𝕂) • (b * a * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (240 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b s hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * a * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a s hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * a * a * b * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b s hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-122 / 276480 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-122 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-224 / 276480 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-224 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(232 / 276480 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (232 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(280 / 276480 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (280 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(-512 / 276480 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-512 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(-1280 / 276480 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-1280 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(320 / 276480 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (320 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (b * a * b * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b s hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(240 / 276480 : 𝕂) • (b * a * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (240 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b s hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (b * a * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a s hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * a * b * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b s hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-128 / 276480 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-128 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(-192 / 276480 : 𝕂) • (b * a * b * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-192 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b s hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(80 / 276480 : 𝕂) • (b * a * b * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a s hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(43 / 276480 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (43 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(76 / 276480 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (76 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(-68 / 276480 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨93, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * b * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b s hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨94, _⟩ =>
    show ‖(76 / 276480 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (76 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨95, _⟩ =>
    show ‖(280 / 276480 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (280 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨96, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨97, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b s hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨98, _⟩ =>
    show ‖(108 / 276480 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (108 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨99, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (b * b * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b s hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨100, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨101, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b s hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨102, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨103, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * b * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b s hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨104, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * b * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a s hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨105, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * b * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a s hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨106, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * b * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b s hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨107, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (b * b * b * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a s hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨108, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b s hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨109, _⟩ =>
    show ‖(-88 / 276480 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-88 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨110, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (b * b * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b s hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨111, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a s hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨112, _⟩ =>
    show ‖(52 / 276480 : 𝕂) • (b * b * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (52 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a s hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨113, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * b * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b s hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨114, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * b * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a s hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨115, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a s hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 116, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_perturbation_poly`**:
`‖septic_d7_perturbation(a, b)‖ ≤ (‖a‖+‖b‖)⁷`.

Uniform per-i bound `1280/276480` (max |scaled coef|), giving
Σ ≤ 116·1280/276480 = 148480/276480 ≈ 0.5370 ≤ 1.
Actual Σ|num|/276480 ≈ 0.0509.

Companion to `norm_symmetric_bch_septic_correction_poly_le` (the same
polynomial − ½·[C₆(½a,b), ½a]). -/
theorem norm_septic_d7_perturbation_poly_le (a b : 𝔸) :
    ‖septic_d7_perturbation_poly 𝕂 a b‖ ≤ (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  have hs7_nn : 0 ≤ s ^ 7 := pow_nonneg hs_nn 7
  rw [septic_d7_perturbation_poly_eq_sum]
  calc ‖∑ i : Fin 116, septicD7PerturbationTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 116, ‖septicD7PerturbationTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 116, (1280 / 276480 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => septicD7PerturbationTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 116 * ((1280 / 276480 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ 1 * s^7 := by nlinarith [hs7_nn]
    _ = s ^ 7 := one_mul _

/-! ### T2-F7e-septic Phase D: Septic extended hdecomp identity

The algebraic decomposition of `sym_bch_cubic - sym_E₃ - sym_E₅ - sym_E₇` into
20 sub-pieces. Deg-9 analog of `symmetric_bch_quintic_extended_hdecomp` (the
13-piece quintic version at one degree lower).

The 20 sub-pieces are organized into 6 groups:

**Group A (nonic-related, 3 sub-pieces)**:
- `R₁_nonic` = bch(a',b) − [(a'+b) + ½[a',b] + C₃ + ... + C₈](a',b)
- `R₂_nonic` = bch(z,a') − [(z+a') + ½[z,a'] + C₃ + ... + C₈](z,a')
- `½·[R₁_nonic, a']`

**Group B-octic (C₈ extras, 2 sub-pieces, NEW for septic)**:
- `½·[C₈(a',b), a']`
- `C₈(z,a') − C₈(a'+b, a')`

**Group C-quintic (Phase B deg-5 cancellation group, 4 sub-pieces; retained from quintic)**:
- `T₅` = C₃(z,a') − C₃(a'+b,a') + (1/96)·[b, [a, [a, b]]]
- `T₆` = C₄(z,a') − C₄(a'+b, a')
- `½·[C₄(a',b), a']`
- `−quintic_correction`

**Group D-quintic (Phase C deg-6 cancellation group, 4 sub-pieces; retained)**:
- `½·[C₅(a',b), a']`
- `C₆(a',b)`
- `C₆(a'+b, a')`
- `C₅(z,a') − C₅(a'+b, a')`

**Group E-septic (Phase B deg-7 cancellation group, 3 sub-pieces, NEW)**:
- `C₇(z,a') − C₇(a'+b, a')`
- `½·[C₆(a',b), a']`
- `−septic_correction`

**Group F-septic (Phase C deg-8 cancellation group, 4 sub-pieces, NEW)**:
- `½·[C₇(a',b), a']`
- `C₈(a',b)`
- `C₈(a'+b, a')`
- `C₆(z,a') − C₆(a'+b, a')`

CAS-verified at `scripts/verify_septic_extended_hdecomp.py`: LHS = RHS as
polynomials in 𝕂⟨a, b⟩ truncated at degree 9 (both have 435 non-zero deg-9
words). Palindromic vanishing of even degrees ensures the LHS sits entirely
at deg 9 (no deg 2, 4, 6, 8 residue).

The proof extends the quintic template by:
1. Substituting the sym_E₃ alt-form (via `symmetric_bch_cubic_poly_alt_form`).
2. Substituting the sym_E₅ alt-form (via `symmetric_bch_quintic_poly_alt_form`).
3. Substituting the sym_E₇ alt-form (via `symmetric_bch_septic_poly_alt_form`, NEW).
4. Using R-nonic definitions instead of R-sept (two more BCH expansion degrees).
5. Using the quartic identity for deg-4 cancellation.
-/
set_option maxHeartbeats 128000000 in
theorem symmetric_bch_septic_extended_hdecomp
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let z := bch (𝕂 := 𝕂) a' b
    let R₁_nonic := z - (a' + b) - (2 : 𝕂)⁻¹ • (a' * b - b * a') -
                    bch_cubic_term 𝕂 a' b - bch_quartic_term 𝕂 a' b -
                    bch_quintic_term 𝕂 a' b - bch_sextic_term 𝕂 a' b -
                    bch_septic_term 𝕂 a' b - bch_octic_term 𝕂 a' b
    let R₂_nonic := bch (𝕂 := 𝕂) z a' - (z + a') - (2 : 𝕂)⁻¹ • (z * a' - a' * z) -
                    bch_cubic_term 𝕂 z a' - bch_quartic_term 𝕂 z a' -
                    bch_quintic_term 𝕂 z a' - bch_sextic_term 𝕂 z a' -
                    bch_septic_term 𝕂 z a' - bch_octic_term 𝕂 z a'
    let DC_a : 𝔸 := a * (a * b - b * a) - (a * b - b * a) * a
    symmetric_bch_cubic 𝕂 a b - symmetric_bch_cubic_poly 𝕂 a b
        - symmetric_bch_quintic_poly 𝕂 a b
        - symmetric_bch_septic_poly 𝕂 a b =
      -- Group A: nonic-related (3 sub-pieces)
      R₁_nonic + R₂_nonic +
      (2 : 𝕂)⁻¹ • (R₁_nonic * a' - a' * R₁_nonic) +
      -- Group B-octic: C₈ extras (2 sub-pieces, NEW)
      (2 : 𝕂)⁻¹ • (bch_octic_term 𝕂 a' b * a' - a' * bch_octic_term 𝕂 a' b) +
      (bch_octic_term 𝕂 z a' - bch_octic_term 𝕂 (a' + b) a') +
      -- Group C-quintic: Phase B deg-5 cancellation group (4 sub-pieces, retained)
      (bch_cubic_term 𝕂 z a' - bch_cubic_term 𝕂 (a' + b) a' -
        -((96 : 𝕂)⁻¹ • (b * DC_a - DC_a * b))) +
      (bch_quartic_term 𝕂 z a' - bch_quartic_term 𝕂 (a' + b) a') +
      (2 : 𝕂)⁻¹ • (bch_quartic_term 𝕂 a' b * a' - a' * bch_quartic_term 𝕂 a' b) +
      -symmetric_bch_quintic_correction_poly 𝕂 a b +
      -- Group D-quintic: Phase C deg-6 cancellation group (4 sub-pieces, retained)
      (2 : 𝕂)⁻¹ • (bch_quintic_term 𝕂 a' b * a' - a' * bch_quintic_term 𝕂 a' b) +
      bch_sextic_term 𝕂 a' b +
      bch_sextic_term 𝕂 (a' + b) a' +
      (bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 (a' + b) a') +
      -- Group E-septic: Phase B deg-7 cancellation group (3 sub-pieces, NEW)
      (bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a') +
      (2 : 𝕂)⁻¹ • (bch_sextic_term 𝕂 a' b * a' - a' * bch_sextic_term 𝕂 a' b) +
      -symmetric_bch_septic_correction_poly 𝕂 a b +
      -- Group F-septic: Phase C deg-8 cancellation group (4 sub-pieces, NEW)
      (2 : 𝕂)⁻¹ • (bch_septic_term 𝕂 a' b * a' - a' * bch_septic_term 𝕂 a' b) +
      bch_octic_term 𝕂 a' b +
      bch_octic_term 𝕂 (a' + b) a' +
      (bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a') := by
  intro a' z R₁_nonic R₂_nonic DC_a
  -- Use sym_E₃ alt-form.
  rw [symmetric_bch_cubic_poly_alt_form (𝕂 := 𝕂)]
  -- Use sym_E₅ alt-form.
  rw [symmetric_bch_quintic_poly_alt_form (𝕂 := 𝕂)]
  -- Use sym_E₇ alt-form (NEW for septic).
  rw [symmetric_bch_septic_poly_alt_form (𝕂 := 𝕂)]
  -- Make a' and z explicit (let-bindings unfold).
  show bch (𝕂 := 𝕂) (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) - (a + b) -
      (bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b +
       bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) -
       (16 : 𝕂)⁻¹ • (a * (a * b - b * a) - (a * b - b * a) * a)) -
      (bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b +
       bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) +
       symmetric_bch_quintic_correction_poly 𝕂 a b) -
      (bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b +
       bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) +
       symmetric_bch_septic_correction_poly 𝕂 a b) = _
  have hbch_inner : bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b = z := rfl
  -- Express bch(z, a') via R₂_nonic definition (extends through C₈).
  have hbch_z_a' : bch (𝕂 := 𝕂) z a' = (z + a') + (2 : 𝕂)⁻¹ • (z * a' - a' * z) +
      bch_cubic_term 𝕂 z a' + bch_quartic_term 𝕂 z a' +
      bch_quintic_term 𝕂 z a' + bch_sextic_term 𝕂 z a' +
      bch_septic_term 𝕂 z a' + bch_octic_term 𝕂 z a' + R₂_nonic := by
    show bch (𝕂 := 𝕂) z a' = (z + a') + (2 : 𝕂)⁻¹ • (z * a' - a' * z) +
        bch_cubic_term 𝕂 z a' + bch_quartic_term 𝕂 z a' +
        bch_quintic_term 𝕂 z a' + bch_sextic_term 𝕂 z a' +
        bch_septic_term 𝕂 z a' + bch_octic_term 𝕂 z a' +
        (bch (𝕂 := 𝕂) z a' - (z + a') - (2 : 𝕂)⁻¹ • (z * a' - a' * z) -
         bch_cubic_term 𝕂 z a' - bch_quartic_term 𝕂 z a' -
         bch_quintic_term 𝕂 z a' - bch_sextic_term 𝕂 z a' -
         bch_septic_term 𝕂 z a' - bch_octic_term 𝕂 z a')
    abel
  -- z·a' - a'·z split via z = (a'+b) + W.
  have hzcom : z * a' - a' * z = (a' + b) * a' - a' * (a' + b) +
      ((z - (a' + b)) * a' - a' * (z - (a' + b))) := by noncomm_ring
  -- W = z - (a'+b) (extends through C₈).
  have hW_eq : z - (a' + b) =
      (2 : 𝕂)⁻¹ • (a' * b - b * a') + bch_cubic_term 𝕂 a' b +
        bch_quartic_term 𝕂 a' b + bch_quintic_term 𝕂 a' b +
        bch_sextic_term 𝕂 a' b + bch_septic_term 𝕂 a' b +
        bch_octic_term 𝕂 a' b + R₁_nonic := by
    show z - (a' + b) =
        (2 : 𝕂)⁻¹ • (a' * b - b * a') + bch_cubic_term 𝕂 a' b +
        bch_quartic_term 𝕂 a' b + bch_quintic_term 𝕂 a' b +
        bch_sextic_term 𝕂 a' b + bch_septic_term 𝕂 a' b +
        bch_octic_term 𝕂 a' b +
        (z - (a' + b) - (2 : 𝕂)⁻¹ • (a' * b - b * a') -
         bch_cubic_term 𝕂 a' b - bch_quartic_term 𝕂 a' b -
         bch_quintic_term 𝕂 a' b - bch_sextic_term 𝕂 a' b -
         bch_septic_term 𝕂 a' b - bch_octic_term 𝕂 a' b)
    abel
  -- z = (a'+b) + W.
  have hz_eq : z = a' + b + (2 : 𝕂)⁻¹ • (a' * b - b * a') + bch_cubic_term 𝕂 a' b +
      bch_quartic_term 𝕂 a' b + bch_quintic_term 𝕂 a' b +
      bch_sextic_term 𝕂 a' b + bch_septic_term 𝕂 a' b +
      bch_octic_term 𝕂 a' b + R₁_nonic := by
    rw [show z = (z - (a' + b)) + (a' + b) from by abel, hW_eq]; abel
  -- Quartic identity rearrangement.
  have hQI := symmetric_bch_quartic_identity (𝕂 := 𝕂) a b
  have hQI_rearr : bch_quartic_term 𝕂 (a' + b) a' =
      -((2 : 𝕂)⁻¹ • (bch_cubic_term 𝕂 a' b * a' - a' * bch_cubic_term 𝕂 a' b)) -
      bch_quartic_term 𝕂 a' b +
      (96 : 𝕂)⁻¹ • (b * DC_a - DC_a * b) := by
    have h := hQI
    have h' : ((2 : 𝕂)⁻¹ • (bch_cubic_term 𝕂 a' b * a' - a' * bch_cubic_term 𝕂 a' b) +
                bch_quartic_term 𝕂 a' b +
                -((96 : 𝕂)⁻¹ • (b * DC_a - DC_a * b))) +
               bch_quartic_term 𝕂 (a' + b) a' = 0 := by
      show _ = _
      convert h using 2
    have hW := eq_neg_of_add_eq_zero_right h'
    rw [hW]; abel
  -- Apply the rewrites in sequence (mirrors quintic proof).
  rw [hbch_inner, hbch_z_a', hzcom, hW_eq]
  rw [hQI_rearr]
  nth_rewrite 1 [hz_eq]
  -- Unfold a' to (2:𝕂)⁻¹•a to align all atoms.
  simp only [show a' = ((2 : 𝕂)⁻¹ • a : 𝔸) from rfl]
  -- Distribute smul through products and use match_scalars + ring.
  simp only [smul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    add_mul, mul_add, sub_mul, mul_sub]
  match_scalars <;> ring

/-- The 20-piece extended decomposition, regrouped into the directly bounded
`AB` block and the jointly cancelled `CDEF` block. -/
theorem symmetric_bch_septic_extended_hdecomp_grouped
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) :
    symmetric_bch_cubic 𝕂 a b - symmetric_bch_cubic_poly 𝕂 a b -
        symmetric_bch_quintic_poly 𝕂 a b - symmetric_bch_septic_poly 𝕂 a b =
      septic_group_AB_expr (𝕂 := 𝕂) a b + septic_group_CDEF_expr (𝕂 := 𝕂) a b := by
  rw [symmetric_bch_septic_extended_hdecomp (𝕂 := 𝕂) a b]
  unfold septic_group_AB_expr septic_group_CDEF_expr septic_group_CD_expr
  dsimp only
  abel

/-! ### T2-F7e-septic Phase A+B bounds: Group A + Group B-octic combined ≤ K·s⁹

The first 5 pieces of `symmetric_bch_septic_extended_hdecomp` (3 from Group A
nonic + 2 from Group B-octic) are bounded directly via existing Phase A nonic
remainders + deg-8 BCH term bounds + Lipschitz. These pieces are all
intrinsically O(s⁹) (no algebraic cancellation needed).

Per-piece bounds:
* `‖R₁_nonic‖ ≤ 2·10⁸·s⁹` (via `norm_bch_inner_nonic_remainder_le`).
* `‖R₂_nonic‖ ≤ 2.5·10¹¹·s⁹` (via the sharpened
  `norm_bch_outer_nonic_remainder_le`).
* `‖½·[R₁_nonic, a']‖ ≤ ‖R₁_nonic‖·‖a'‖ ≤ 2·10⁸·s⁹·(s/2) = 10⁸·s¹⁰ ≤
  2.5·10⁷·s⁹` (using `s < 1/4`).
* `‖½·[C₈(a',b), a']‖ ≤ s⁸·(s/2) = s⁹/2` (using `norm_bch_octic_term_le`
  and `norm_half_smul_bracket_le`).
* `‖C₈(z,a') - C₈(a'+b, a')‖ ≤ 8·M⁷·‖z-(a'+b)‖ ≤ 8·(45/11)⁷·(48/11)·s⁹ ≈
  806000·s⁹` (using `norm_bch_octic_term_diff_le` + the standard
  `M ≤ (45/11)·s` and `‖z-(a'+b)‖ ≤ (48/11)·s²` bounds).

Combined: `≤ 3·10¹¹·s⁹` (sum of 5 piece bounds plus margin).  This reserves
`7·10¹¹·s⁹` of the public theorem's budget for the joint C+D+E+F residual.

This factors out 5 of the 20 pieces of `symmetric_bch_septic_extended_hdecomp`;
the remaining 15 pieces (Groups C/D-quintic + E/F-septic) require algebraic
cancellation at degrees 5, 6, 7, 8 (the Phase B/C-quintic and Phase B/C-septic
identities). -/
set_option maxHeartbeats 4000000 in
theorem norm_septic_group_AB_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖(bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b - ((2 : 𝕂)⁻¹ • a + b) -
        (2 : 𝕂)⁻¹ • ((2 : 𝕂)⁻¹ • a * b - b * ((2 : 𝕂)⁻¹ • a)) -
        bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_quartic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) +
     (bch (𝕂 := 𝕂) (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b + (2 : 𝕂)⁻¹ • a) -
        (2 : 𝕂)⁻¹ • (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                     ((2 : 𝕂)⁻¹ • a) * bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) -
        bch_cubic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_quartic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_quintic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_sextic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_septic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_octic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a)) +
     (2 : 𝕂)⁻¹ • ((bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b - ((2 : 𝕂)⁻¹ • a + b) -
        (2 : 𝕂)⁻¹ • ((2 : 𝕂)⁻¹ • a * b - b * ((2 : 𝕂)⁻¹ • a)) -
        bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_quartic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) * ((2 : 𝕂)⁻¹ • a) -
        ((2 : 𝕂)⁻¹ • a) * (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b - ((2 : 𝕂)⁻¹ • a + b) -
        (2 : 𝕂)⁻¹ • ((2 : 𝕂)⁻¹ • a * b - b * ((2 : 𝕂)⁻¹ • a)) -
        bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_quartic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b -
        bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b)) +
     (2 : 𝕂)⁻¹ • (bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                  ((2 : 𝕂)⁻¹ • a) * bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) +
     (bch_octic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a))‖ ≤
    300000000000 * (‖a‖ + ‖b‖) ^ 9 := by
  -- SETUP: mirrors quintic parent.
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set s := ‖a‖ + ‖b‖ with hs_def
  set s₁ := ‖a'‖ + ‖b‖ with hs₁_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by rw [norm_inv, RCLike.norm_ofNat]
  have ha'_le : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := norm_smul_le _ _
      _ = ‖a‖ / 2 := by rw [h_half_norm]; ring
  have hs_nn : 0 ≤ s := by positivity
  have hs_lt : s < 1 / 4 := hab
  have ha_s : ‖a‖ ≤ s := by have := norm_nonneg b; linarith
  have hb_s : ‖b‖ ≤ s := by have := norm_nonneg a; linarith
  have ha'_s : ‖a'‖ ≤ s / 2 := by
    calc ‖a'‖ ≤ ‖a‖ / 2 := ha'_le
      _ ≤ s / 2 := by linarith
  have hs₁_le : s₁ ≤ s := by
    show ‖a'‖ + ‖b‖ ≤ ‖a‖ + ‖b‖; linarith [ha'_le, norm_nonneg a]
  have hs₁_nn : 0 ≤ s₁ := by positivity
  have hs9_nn : (0 : ℝ) ≤ s ^ 9 := pow_nonneg hs_nn 9
  -- TERM 1: ‖R₁_nonic‖ ≤ 2·10⁸·s⁹.
  have hR1_le := norm_bch_inner_nonic_remainder_le (𝕂 := 𝕂) a b hab
  -- TERM 2: ‖R₂_nonic‖ ≤ 2.5·10¹¹·s⁹.
  have hR2_le := norm_bch_outer_nonic_remainder_le (𝕂 := 𝕂) a b hab
  -- TERM 3: ‖½·[R₁_nonic, a']‖ ≤ ‖R₁_nonic‖·‖a'‖ ≤ 2·10⁸·s⁹·(s/2) ≤ 2.5·10⁷·s⁹.
  set R₁ : 𝔸 :=
      bch (𝕂 := 𝕂) a' b - (a' + b) - (2 : 𝕂)⁻¹ • (a' * b - b * a') -
        bch_cubic_term 𝕂 a' b - bch_quartic_term 𝕂 a' b -
        bch_quintic_term 𝕂 a' b - bch_sextic_term 𝕂 a' b -
        bch_septic_term 𝕂 a' b - bch_octic_term 𝕂 a' b with hR1_def
  have hR1_norm_le : ‖R₁‖ ≤ 200000000 * s ^ 9 := hR1_le
  have hT3 : ‖(2 : 𝕂)⁻¹ • (R₁ * a' - a' * R₁)‖ ≤ 25000000 * s ^ 9 := by
    calc ‖(2 : 𝕂)⁻¹ • (R₁ * a' - a' * R₁)‖
        ≤ ‖R₁‖ * ‖a'‖ := norm_half_smul_bracket_le R₁ a'
      _ ≤ (200000000 * s ^ 9) * (s / 2) :=
          mul_le_mul hR1_norm_le ha'_s (norm_nonneg _) (by positivity)
      _ ≤ 25000000 * s ^ 9 := by nlinarith [hs9_nn, hs_lt]
  -- TERM 4: ‖½·[C₈(a',b), a']‖ ≤ s⁹/2.
  have hC8_ab_le : ‖bch_octic_term 𝕂 a' b‖ ≤ s ^ 8 := by
    calc ‖bch_octic_term 𝕂 a' b‖ ≤ (‖a'‖ + ‖b‖) ^ 8 := norm_bch_octic_term_le a' b
      _ = s₁ ^ 8 := by rw [← hs₁_def]
      _ ≤ s ^ 8 := pow_le_pow_left₀ hs₁_nn hs₁_le 8
  have hT4 : ‖(2 : 𝕂)⁻¹ • (bch_octic_term 𝕂 a' b * a' -
                            a' * bch_octic_term 𝕂 a' b)‖ ≤ s ^ 9 := by
    calc ‖(2 : 𝕂)⁻¹ • (bch_octic_term 𝕂 a' b * a' -
                        a' * bch_octic_term 𝕂 a' b)‖
        ≤ ‖bch_octic_term 𝕂 a' b‖ * ‖a'‖ :=
          norm_half_smul_bracket_le (bch_octic_term 𝕂 a' b) a'
      _ ≤ s ^ 8 * (s / 2) :=
          mul_le_mul hC8_ab_le ha'_s (norm_nonneg _) (by positivity)
      _ ≤ s ^ 9 := by nlinarith [hs9_nn, hs_lt]
  -- SETUP for TERM 5: bounds on ‖z‖, ‖a'+b‖, ‖z-(a'+b)‖.
  have hln2 : (1 : ℝ) / 4 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
    linarith [real_exp_third_order_le_cube (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ)/4 < 5/6)]
  have hs₁_lt_log2 : s₁ < Real.log 2 := by linarith
  have hexp_s₁_lt : Real.exp s₁ < 2 := by
    calc _ < Real.exp (Real.log 2) := Real.exp_strictMono hs₁_lt_log2
      _ = 2 := Real.exp_log (by norm_num)
  have hdenom₁ : 0 < 2 - Real.exp s₁ := by linarith
  have hexp_le : Real.exp s₁ ≤ 1 + s₁ + s₁ ^ 2 := by
    nlinarith [real_exp_third_order_le_cube hs₁_nn (by linarith : s₁ < 5/6)]
  have hdenom_lb : (11 : ℝ) / 16 ≤ 2 - Real.exp s₁ := by nlinarith
  have hW_le : ‖z - (a' + b)‖ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by
    rw [hz_def]; exact norm_bch_sub_add_le (𝕂 := 𝕂) a' b hs₁_lt_log2
  have hW_s2 : ‖z - (a' + b)‖ ≤ 48 / 11 * s ^ 2 := by
    have hs₁_sq_le : s₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₁_nn hs₁_le 2
    calc ‖z - (a' + b)‖ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) := hW_le
      _ ≤ 3 * s ^ 2 / (11 / 16) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
          exact mul_le_mul_of_nonneg_left hs₁_sq_le (by norm_num)
      _ = 48 / 11 * s ^ 2 := by ring
  have hz_le : ‖z‖ ≤ s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by
    calc ‖z‖ = ‖(z - (a' + b)) + (a' + b)‖ := by congr 1; abel
      _ ≤ ‖z - (a' + b)‖ + ‖a' + b‖ := norm_add_le _ _
      _ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) + s₁ := by
          have hsum : ‖a' + b‖ ≤ s₁ := norm_add_le _ _
          linarith
      _ = s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by ring
  have hz_mult : ‖z‖ ≤ 23/11 * s := by
    have h1 : 3 * s₁ ^ 2 / (2 - Real.exp s₁) ≤ 12 * s / 11 := by
      rw [div_le_iff₀ hdenom₁]
      nlinarith [hdenom_lb, hs₁_nn, sq_nonneg s₁, hs₁_le, hs_nn,
        mul_nonneg hs₁_nn hs_nn, hab]
    calc ‖z‖ ≤ s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := hz_le
      _ ≤ s + 12 * s / 11 := by linarith
      _ = 23/11 * s := by ring
  have hp_s : ‖a' + b‖ ≤ 3 / 2 * s := by
    calc ‖a' + b‖ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ ≤ s / 2 + s := by linarith
      _ = 3 / 2 * s := by ring
  -- TERM 5: ‖C₈(z,a') - C₈(a'+b,a')‖ ≤ 8·M⁷·‖z-(a'+b)‖ where M ≤ (45/11)·s.
  have hM_le : ‖z‖ + ‖a' + b‖ + ‖a'‖ ≤ 45/11 * s := by
    have h1 : ‖z‖ + ‖a' + b‖ + ‖a'‖ ≤ 23/11 * s + 3/2 * s + s/2 := by
      linarith [hz_mult, hp_s, ha'_s]
    linarith
  have hM_nn : (0 : ℝ) ≤ ‖z‖ + ‖a' + b‖ + ‖a'‖ := by positivity
  have hT5 : ‖bch_octic_term 𝕂 z a' - bch_octic_term 𝕂 (a' + b) a'‖ ≤
              1000000 * s ^ 9 := by
    have h := norm_bch_octic_term_diff_le (𝕂 := 𝕂) z (a' + b) a'
    -- h: ‖.‖ ≤ 8 · (‖z‖+‖a'+b‖+‖a'‖)^7 · ‖z-(a'+b)‖
    -- Bound: 8 · (45/11·s)^7 · (48/11·s²) = 8·(45/11)^7·(48/11)·s^9
    --      ≤ 8·23120·(48/11)·s^9 ≈ 806712·s^9 < 1000000·s^9.
    have hM_pow_le : (‖z‖ + ‖a' + b‖ + ‖a'‖) ^ 7 ≤ (45/11 * s) ^ 7 :=
      pow_le_pow_left₀ hM_nn hM_le 7
    have hM_pow_eq : (45/11 * s) ^ 7 = (45/11 : ℝ) ^ 7 * s ^ 7 := by ring
    have h_45_7 : ((45 : ℝ) / 11) ^ 7 ≤ 23120 := by norm_num
    have hs7_nn : (0 : ℝ) ≤ s ^ 7 := pow_nonneg hs_nn 7
    have h8_nn : (0 : ℝ) ≤ 8 := by norm_num
    calc _ ≤ 8 * (‖z‖ + ‖a' + b‖ + ‖a'‖) ^ 7 * ‖z - (a' + b)‖ := h
      _ ≤ 8 * (45/11 * s) ^ 7 * (48/11 * s ^ 2) := by
          apply mul_le_mul _ hW_s2 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hM_pow_le h8_nn
      _ = 8 * ((45/11 : ℝ) ^ 7 * s ^ 7) * (48/11 * s ^ 2) := by rw [hM_pow_eq]
      _ ≤ 8 * (23120 * s ^ 7) * (48/11 * s ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right h_45_7 hs7_nn
      _ ≤ 1000000 * s ^ 9 := by nlinarith [hs9_nn]
  -- Now bound the 5-piece sum by triangle inequality.
  -- The goal has the 5 pieces in the exact form: R₁_nonic + R₂_nonic + ½·[R₁_nonic, a']
  -- + ½·[C₈(a',b), a'] + (C₈(z,a') - C₈(a'+b, a')).
  -- We need to relate the goal's R₁/R₂_nonic to our hR1_le/hR2_le.
  -- The goal's R₁_nonic is the same as hR1_le's LHS (modulo let-bindings).
  -- After `set R₁ := ...`, the goal still has the explicit form. Use convert/abel.
  -- Strategy: show ‖A + B + C + D + E‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖+‖E‖, then sum the bounds.
  set R₂ : 𝔸 :=
      bch (𝕂 := 𝕂) z a' - (z + a') - (2 : 𝕂)⁻¹ • (z * a' - a' * z) -
        bch_cubic_term 𝕂 z a' - bch_quartic_term 𝕂 z a' -
        bch_quintic_term 𝕂 z a' - bch_sextic_term 𝕂 z a' -
        bch_septic_term 𝕂 z a' - bch_octic_term 𝕂 z a' with hR2_def
  have hR2_norm_le : ‖R₂‖ ≤ 250000000000 * s ^ 9 := hR2_le
  set T₄ : 𝔸 := (2 : 𝕂)⁻¹ • (bch_octic_term 𝕂 a' b * a' -
                              a' * bch_octic_term 𝕂 a' b) with hT₄_def
  set T₅ : 𝔸 := bch_octic_term 𝕂 z a' - bch_octic_term 𝕂 (a' + b) a' with hT₅_def
  set T₃ : 𝔸 := (2 : 𝕂)⁻¹ • (R₁ * a' - a' * R₁) with hT₃_def
  -- Triangle inequality on 5 pieces.
  have htriangle : ‖R₁ + R₂ + T₃ + T₄ + T₅‖ ≤
      ‖R₁‖ + ‖R₂‖ + ‖T₃‖ + ‖T₄‖ + ‖T₅‖ := by
    have a4 := norm_add_le (R₁ + R₂ + T₃ + T₄) T₅
    have a3 := norm_add_le (R₁ + R₂ + T₃) T₄
    have a2 := norm_add_le (R₁ + R₂) T₃
    have a1 := norm_add_le R₁ R₂
    linarith
  calc ‖R₁ + R₂ + T₃ + T₄ + T₅‖
      ≤ ‖R₁‖ + ‖R₂‖ + ‖T₃‖ + ‖T₄‖ + ‖T₅‖ := htriangle
    _ ≤ 200000000 * s ^ 9 + 250000000000 * s ^ 9 + 25000000 * s ^ 9 +
        s ^ 9 + 1000000 * s ^ 9 := by
          linarith [hR1_norm_le, hR2_norm_le, hT3, hT4, hT5]
    _ = 250226000001 * s ^ 9 := by ring
    _ ≤ 300000000000 * s ^ 9 := by nlinarith [hs9_nn]

/-- Named-definition wrapper for the directly bounded Group A+B block. -/
theorem norm_septic_group_AB_expr_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖septic_group_AB_expr (𝕂 := 𝕂) a b‖ ≤
      300000000000 * (‖a‖ + ‖b‖) ^ 9 := by
  simpa [septic_group_AB_expr] using norm_septic_group_AB_le (𝕂 := 𝕂) a b hab

/-! ### T2-F7e-septic Phase E.1 bound: Group E-septic ≤ K·s⁷

Group E-septic (3 sub-pieces of `symmetric_bch_septic_extended_hdecomp`):

  (C₇(z, a') − C₇(a'+b, a'))
  + ½·[C₆(a', b), a']
  − symmetric_bch_septic_correction_poly(a, b).

By `septic_d7_cancellation_poly_form` (`d7_pert + ½·[C₆(a',b), a']
= correction_poly`), this rewrites as

  (C₇(z, a') − C₇(a'+b, a')) − septic_d7_perturbation_poly(a, b).

Per-piece bounds:
* `‖C₇(z, a') − C₇(a'+b, a')‖ ≤ 7·(45/11)⁶·(48/11)·s⁸ ≈ 143564·s⁸`
  via `norm_bch_septic_term_diff_le` + the standard `M ≤ (45/11)·s`,
  `‖z−(a'+b)‖ ≤ (48/11)·s²` bounds.
* `‖septic_d7_perturbation_poly(a, b)‖ ≤ s⁷` via
  `norm_septic_d7_perturbation_poly_le`.

Combined via triangle inequality and the `s < 1/4` fold s⁸ → s⁷:
  ≤ 200000·s⁸ + s⁷ ≤ 50001·s⁷ ≤ 10⁶·s⁷.

This is the 6th piece (out of 20) of `symmetric_bch_septic_extended_hdecomp`.
Companion to `norm_septic_group_AB_le` (which covers pieces 1-5). The
remaining 14 pieces (Groups C/D-quintic + F-septic) require joint algebraic
cancellation at degrees 5, 6, 8 and will be assembled in future sessions
using the analogous `septic_d8_cancellation_poly_form` identity. -/
set_option maxHeartbeats 4000000 in
theorem norm_septic_group_E_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖(bch_septic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a)) +
     (2 : 𝕂)⁻¹ • (bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                  ((2 : 𝕂)⁻¹ • a) * bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) +
     -symmetric_bch_septic_correction_poly 𝕂 a b‖ ≤
      1000000 * (‖a‖ + ‖b‖) ^ 7 := by
  -- ALGEBRAIC step: use septic_d7_cancellation_poly_form to absorb
  -- ½·[C₆, a'] − correction = −d7_pert.
  have hd7 := septic_d7_cancellation_poly_form (𝕂 := 𝕂) a b
  have halg :
      (bch_septic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
          bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a)) +
      (2 : 𝕂)⁻¹ • (bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                    ((2 : 𝕂)⁻¹ • a) * bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) +
      -symmetric_bch_septic_correction_poly 𝕂 a b =
      (bch_septic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
          bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a)) -
      septic_d7_perturbation_poly 𝕂 a b := by
    linear_combination (norm := abel) hd7
  rw [halg]
  -- SETUP: mirrors `norm_septic_group_AB_le`.
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set s := ‖a‖ + ‖b‖ with hs_def
  set s₁ := ‖a'‖ + ‖b‖ with hs₁_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by rw [norm_inv, RCLike.norm_ofNat]
  have ha'_le : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := norm_smul_le _ _
      _ = ‖a‖ / 2 := by rw [h_half_norm]; ring
  have hs_nn : 0 ≤ s := by positivity
  have hs_lt : s < 1 / 4 := hab
  have ha_s : ‖a‖ ≤ s := by have := norm_nonneg b; linarith
  have hb_s : ‖b‖ ≤ s := by have := norm_nonneg a; linarith
  have ha'_s : ‖a'‖ ≤ s / 2 := by
    calc ‖a'‖ ≤ ‖a‖ / 2 := ha'_le
      _ ≤ s / 2 := by linarith
  have hs₁_le : s₁ ≤ s := by
    show ‖a'‖ + ‖b‖ ≤ ‖a‖ + ‖b‖; linarith [ha'_le, norm_nonneg a]
  have hs₁_nn : 0 ≤ s₁ := by positivity
  have hs7_nn : (0 : ℝ) ≤ s ^ 7 := pow_nonneg hs_nn 7
  have hs8_nn : (0 : ℝ) ≤ s ^ 8 := pow_nonneg hs_nn 8
  -- Lipschitz setup for ‖C₇(z, a') − C₇(a'+b, a')‖.
  have hln2 : (1 : ℝ) / 4 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
    linarith [real_exp_third_order_le_cube (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ)/4 < 5/6)]
  have hs₁_lt_log2 : s₁ < Real.log 2 := by linarith
  have hexp_s₁_lt : Real.exp s₁ < 2 := by
    calc _ < Real.exp (Real.log 2) := Real.exp_strictMono hs₁_lt_log2
      _ = 2 := Real.exp_log (by norm_num)
  have hdenom₁ : 0 < 2 - Real.exp s₁ := by linarith
  have hexp_le : Real.exp s₁ ≤ 1 + s₁ + s₁ ^ 2 := by
    nlinarith [real_exp_third_order_le_cube hs₁_nn (by linarith : s₁ < 5/6)]
  have hdenom_lb : (11 : ℝ) / 16 ≤ 2 - Real.exp s₁ := by nlinarith
  have hW_le : ‖z - (a' + b)‖ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by
    rw [hz_def]; exact norm_bch_sub_add_le (𝕂 := 𝕂) a' b hs₁_lt_log2
  have hW_s2 : ‖z - (a' + b)‖ ≤ 48 / 11 * s ^ 2 := by
    have hs₁_sq_le : s₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₁_nn hs₁_le 2
    calc ‖z - (a' + b)‖ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) := hW_le
      _ ≤ 3 * s ^ 2 / (11 / 16) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
          exact mul_le_mul_of_nonneg_left hs₁_sq_le (by norm_num)
      _ = 48 / 11 * s ^ 2 := by ring
  have hz_le : ‖z‖ ≤ s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by
    calc ‖z‖ = ‖(z - (a' + b)) + (a' + b)‖ := by congr 1; abel
      _ ≤ ‖z - (a' + b)‖ + ‖a' + b‖ := norm_add_le _ _
      _ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) + s₁ := by
          have hsum : ‖a' + b‖ ≤ s₁ := norm_add_le _ _
          linarith
      _ = s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by ring
  have hz_mult : ‖z‖ ≤ 23/11 * s := by
    have h1 : 3 * s₁ ^ 2 / (2 - Real.exp s₁) ≤ 12 * s / 11 := by
      rw [div_le_iff₀ hdenom₁]
      nlinarith [hdenom_lb, hs₁_nn, sq_nonneg s₁, hs₁_le, hs_nn,
        mul_nonneg hs₁_nn hs_nn, hab]
    calc ‖z‖ ≤ s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := hz_le
      _ ≤ s + 12 * s / 11 := by linarith
      _ = 23/11 * s := by ring
  have hp_s : ‖a' + b‖ ≤ 3 / 2 * s := by
    calc ‖a' + b‖ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ ≤ s / 2 + s := by linarith
      _ = 3 / 2 * s := by ring
  have hM_le : ‖z‖ + ‖a' + b‖ + ‖a'‖ ≤ 45/11 * s := by
    have h1 : ‖z‖ + ‖a' + b‖ + ‖a'‖ ≤ 23/11 * s + 3/2 * s + s/2 := by
      linarith [hz_mult, hp_s, ha'_s]
    linarith
  have hM_nn : (0 : ℝ) ≤ ‖z‖ + ‖a' + b‖ + ‖a'‖ := by positivity
  -- TERM A: ‖C₇(z, a') − C₇(a'+b, a')‖ ≤ 200000·s⁸.
  have hCA : ‖bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a'‖ ≤
              200000 * s ^ 8 := by
    have h := norm_bch_septic_term_diff_le (𝕂 := 𝕂) z (a' + b) a'
    -- h : ‖.‖ ≤ 7 · M⁶ · ‖z − (a'+b)‖, M ≤ (45/11)·s, ‖W‖ ≤ (48/11)·s².
    -- 7·(45/11)⁶·(48/11)·s⁸ = 7·4700·48/11·s⁸ ≈ 143564·s⁸ < 200000·s⁸.
    have hM_pow_le : (‖z‖ + ‖a' + b‖ + ‖a'‖) ^ 6 ≤ (45/11 * s) ^ 6 :=
      pow_le_pow_left₀ hM_nn hM_le 6
    have hM_pow_eq : (45/11 * s) ^ 6 = (45/11 : ℝ) ^ 6 * s ^ 6 := by ring
    have h_45_6 : ((45 : ℝ) / 11) ^ 6 ≤ 4700 := by norm_num
    have hs6_nn : (0 : ℝ) ≤ s ^ 6 := pow_nonneg hs_nn 6
    have h7_nn : (0 : ℝ) ≤ 7 := by norm_num
    calc _ ≤ 7 * (‖z‖ + ‖a' + b‖ + ‖a'‖) ^ 6 * ‖z - (a' + b)‖ := h
      _ ≤ 7 * (45/11 * s) ^ 6 * (48/11 * s ^ 2) := by
          apply mul_le_mul _ hW_s2 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hM_pow_le h7_nn
      _ = 7 * ((45/11 : ℝ) ^ 6 * s ^ 6) * (48/11 * s ^ 2) := by rw [hM_pow_eq]
      _ ≤ 7 * (4700 * s ^ 6) * (48/11 * s ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right h_45_6 hs6_nn
      _ ≤ 200000 * s ^ 8 := by nlinarith [hs8_nn]
  -- TERM B: ‖septic_d7_perturbation_poly(a, b)‖ ≤ s⁷.
  have hDp : ‖septic_d7_perturbation_poly 𝕂 a b‖ ≤ s ^ 7 :=
    norm_septic_d7_perturbation_poly_le a b
  -- Triangle inequality on the 2-piece difference + final fold s⁸ → s⁷.
  have hsubtriangle :
      ‖(bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a') -
        septic_d7_perturbation_poly 𝕂 a b‖ ≤
      ‖bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a'‖ +
      ‖septic_d7_perturbation_poly 𝕂 a b‖ := by
    rw [sub_eq_add_neg]
    calc _ ≤ _ + ‖-(septic_d7_perturbation_poly 𝕂 a b)‖ := norm_add_le _ _
      _ = _ + ‖septic_d7_perturbation_poly 𝕂 a b‖ := by rw [norm_neg]
  calc _ ≤ ‖bch_septic_term 𝕂 z a' - bch_septic_term 𝕂 (a' + b) a'‖ +
          ‖septic_d7_perturbation_poly 𝕂 a b‖ := hsubtriangle
    _ ≤ 200000 * s ^ 8 + s ^ 7 := by linarith [hCA, hDp]
    _ ≤ 1000000 * s ^ 7 := by nlinarith [hs7_nn, hs_lt]

/-! ### T2-F7e-septic Phase F.1 bound: Group F-septic ≤ K·s⁷

Group F-septic (4 sub-pieces of `symmetric_bch_septic_extended_hdecomp`):

  ½·[C₇(a', b), a'] + C₈(a', b) + C₈(a'+b, a')
  + (C₆(z, a') − C₆(a'+b, a')).

By `septic_d8_cancellation_poly_form` (`d8_pert + C₈(a',b) + ½·[C₇(a',b), a']
+ C₈(a'+b, a') = 0`), this rewrites as

  (C₆(z, a') − C₆(a'+b, a')) − septic_d8_perturbation_poly(a, b).

Per-piece bounds:
* `‖C₆(z, a') − C₆(a'+b, a')‖ ≤ (45/11)⁵·(48/11)·s⁷ ≈ 5236·s⁷`
  via `norm_bch_sextic_term_diff_le` + standard `M ≤ (45/11)·s`,
  `‖z−(a'+b)‖ ≤ (48/11)·s²` bounds.
* `‖septic_d8_perturbation_poly(a, b)‖ ≤ s⁸` via
  `norm_septic_d8_perturbation_poly_le`.

Combined via triangle inequality + the `s < 1/4` fold s⁸ → s⁷:
  ≤ 6000·s⁷ + s⁸ ≤ 6001·s⁷ ≤ 10⁴·s⁷.

This covers the 17th-20th of 20 pieces of `symmetric_bch_septic_extended_hdecomp`.
Companion to `norm_septic_group_E_le` (Phase B-septic deg-7 cancellation).
Together with `norm_septic_group_AB_le`, this brings the total to 12 of 20
pieces. The remaining 8 pieces (Groups C-quintic + D-quintic) carry the
deg-5/6 leading parts that combine with these septic residuals to drop to
deg-9; that combined-group identity remains for a future session. -/
set_option maxHeartbeats 4000000 in
theorem norm_septic_group_F_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖(2 : 𝕂)⁻¹ • (bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                  ((2 : 𝕂)⁻¹ • a) * bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) +
     bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b +
     bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) +
     (bch_sextic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a))‖ ≤
      10000 * (‖a‖ + ‖b‖) ^ 7 := by
  -- ALGEBRAIC step: use septic_d8_cancellation_poly_form to absorb
  -- ½·[C₇, a'] + C₈(a',b) + C₈(a'+b, a') = −d8_pert.
  have hd8 := septic_d8_cancellation_poly_form (𝕂 := 𝕂) a b
  have halg :
      (2 : 𝕂)⁻¹ • (bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                    ((2 : 𝕂)⁻¹ • a) * bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) +
      bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b +
      bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) +
      (bch_sextic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a)) =
      (bch_sextic_term 𝕂 (bch (𝕂 := 𝕂) ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) -
        bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a)) -
      septic_d8_perturbation_poly 𝕂 a b := by
    linear_combination (norm := abel) hd8
  rw [halg]
  -- SETUP: mirrors `norm_septic_group_E_le`.
  set a' : 𝔸 := (2 : 𝕂)⁻¹ • a with ha'_def
  set s := ‖a‖ + ‖b‖ with hs_def
  set s₁ := ‖a'‖ + ‖b‖ with hs₁_def
  set z := bch (𝕂 := 𝕂) a' b with hz_def
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by rw [norm_inv, RCLike.norm_ofNat]
  have ha'_le : ‖a'‖ ≤ ‖a‖ / 2 := by
    calc ‖a'‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := norm_smul_le _ _
      _ = ‖a‖ / 2 := by rw [h_half_norm]; ring
  have hs_nn : 0 ≤ s := by positivity
  have hs_lt : s < 1 / 4 := hab
  have ha_s : ‖a‖ ≤ s := by have := norm_nonneg b; linarith
  have hb_s : ‖b‖ ≤ s := by have := norm_nonneg a; linarith
  have ha'_s : ‖a'‖ ≤ s / 2 := by
    calc ‖a'‖ ≤ ‖a‖ / 2 := ha'_le
      _ ≤ s / 2 := by linarith
  have hs₁_le : s₁ ≤ s := by
    show ‖a'‖ + ‖b‖ ≤ ‖a‖ + ‖b‖; linarith [ha'_le, norm_nonneg a]
  have hs₁_nn : 0 ≤ s₁ := by positivity
  have hs7_nn : (0 : ℝ) ≤ s ^ 7 := pow_nonneg hs_nn 7
  have hs8_nn : (0 : ℝ) ≤ s ^ 8 := pow_nonneg hs_nn 8
  -- Lipschitz setup for ‖C₆(z, a') − C₆(a'+b, a')‖.
  have hln2 : (1 : ℝ) / 4 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
    linarith [real_exp_third_order_le_cube (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ)/4 < 5/6)]
  have hs₁_lt_log2 : s₁ < Real.log 2 := by linarith
  have hexp_s₁_lt : Real.exp s₁ < 2 := by
    calc _ < Real.exp (Real.log 2) := Real.exp_strictMono hs₁_lt_log2
      _ = 2 := Real.exp_log (by norm_num)
  have hdenom₁ : 0 < 2 - Real.exp s₁ := by linarith
  have hexp_le : Real.exp s₁ ≤ 1 + s₁ + s₁ ^ 2 := by
    nlinarith [real_exp_third_order_le_cube hs₁_nn (by linarith : s₁ < 5/6)]
  have hdenom_lb : (11 : ℝ) / 16 ≤ 2 - Real.exp s₁ := by nlinarith
  have hW_le : ‖z - (a' + b)‖ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by
    rw [hz_def]; exact norm_bch_sub_add_le (𝕂 := 𝕂) a' b hs₁_lt_log2
  have hW_s2 : ‖z - (a' + b)‖ ≤ 48 / 11 * s ^ 2 := by
    have hs₁_sq_le : s₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₁_nn hs₁_le 2
    calc ‖z - (a' + b)‖ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) := hW_le
      _ ≤ 3 * s ^ 2 / (11 / 16) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hdenom_lb
          exact mul_le_mul_of_nonneg_left hs₁_sq_le (by norm_num)
      _ = 48 / 11 * s ^ 2 := by ring
  have hz_le : ‖z‖ ≤ s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by
    calc ‖z‖ = ‖(z - (a' + b)) + (a' + b)‖ := by congr 1; abel
      _ ≤ ‖z - (a' + b)‖ + ‖a' + b‖ := norm_add_le _ _
      _ ≤ 3 * s₁ ^ 2 / (2 - Real.exp s₁) + s₁ := by
          have hsum : ‖a' + b‖ ≤ s₁ := norm_add_le _ _
          linarith
      _ = s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := by ring
  have hz_mult : ‖z‖ ≤ 23/11 * s := by
    have h1 : 3 * s₁ ^ 2 / (2 - Real.exp s₁) ≤ 12 * s / 11 := by
      rw [div_le_iff₀ hdenom₁]
      nlinarith [hdenom_lb, hs₁_nn, sq_nonneg s₁, hs₁_le, hs_nn,
        mul_nonneg hs₁_nn hs_nn, hab]
    calc ‖z‖ ≤ s₁ + 3 * s₁ ^ 2 / (2 - Real.exp s₁) := hz_le
      _ ≤ s + 12 * s / 11 := by linarith
      _ = 23/11 * s := by ring
  have hp_s : ‖a' + b‖ ≤ 3 / 2 * s := by
    calc ‖a' + b‖ ≤ ‖a'‖ + ‖b‖ := norm_add_le _ _
      _ ≤ s / 2 + s := by linarith
      _ = 3 / 2 * s := by ring
  have hM_le : ‖z‖ + ‖a' + b‖ + ‖a'‖ ≤ 45/11 * s := by
    have h1 : ‖z‖ + ‖a' + b‖ + ‖a'‖ ≤ 23/11 * s + 3/2 * s + s/2 := by
      linarith [hz_mult, hp_s, ha'_s]
    linarith
  have hM_nn : (0 : ℝ) ≤ ‖z‖ + ‖a' + b‖ + ‖a'‖ := by positivity
  -- TERM A: ‖C₆(z, a') − C₆(a'+b, a')‖ ≤ 6000·s⁷.
  have hCA : ‖bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a'‖ ≤
              6000 * s ^ 7 := by
    have h := norm_bch_sextic_term_diff_le (𝕂 := 𝕂) z (a' + b) a'
    -- h : ‖.‖ ≤ M⁵ · ‖z − (a'+b)‖, M ≤ (45/11)·s, ‖W‖ ≤ (48/11)·s².
    -- (45/11)⁵·(48/11)·s⁷ ≈ 1146·4.36·s⁷ ≈ 5001·s⁷ < 6000·s⁷.
    have hM_pow_le : (‖z‖ + ‖a' + b‖ + ‖a'‖) ^ 5 ≤ (45/11 * s) ^ 5 :=
      pow_le_pow_left₀ hM_nn hM_le 5
    have hM_pow_eq : (45/11 * s) ^ 5 = (45/11 : ℝ) ^ 5 * s ^ 5 := by ring
    have h_45_5 : ((45 : ℝ) / 11) ^ 5 ≤ 1146 := by norm_num
    have hs5_nn : (0 : ℝ) ≤ s ^ 5 := pow_nonneg hs_nn 5
    calc _ ≤ (‖z‖ + ‖a' + b‖ + ‖a'‖) ^ 5 * ‖z - (a' + b)‖ := h
      _ ≤ (45/11 * s) ^ 5 * (48/11 * s ^ 2) := by
          apply mul_le_mul hM_pow_le hW_s2 (norm_nonneg _) (by positivity)
      _ = ((45/11 : ℝ) ^ 5 * s ^ 5) * (48/11 * s ^ 2) := by rw [hM_pow_eq]
      _ ≤ (1146 * s ^ 5) * (48/11 * s ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right h_45_5 hs5_nn
      _ ≤ 6000 * s ^ 7 := by nlinarith [hs7_nn]
  -- TERM B: ‖septic_d8_perturbation_poly(a, b)‖ ≤ s⁸.
  have hDp : ‖septic_d8_perturbation_poly 𝕂 a b‖ ≤ s ^ 8 :=
    norm_septic_d8_perturbation_poly_le a b
  -- Triangle inequality on the 2-piece difference + final fold s⁸ → s⁷.
  have hsubtriangle :
      ‖(bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a') -
        septic_d8_perturbation_poly 𝕂 a b‖ ≤
      ‖bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a'‖ +
      ‖septic_d8_perturbation_poly 𝕂 a b‖ := by
    rw [sub_eq_add_neg]
    calc _ ≤ _ + ‖-(septic_d8_perturbation_poly 𝕂 a b)‖ := norm_add_le _ _
      _ = _ + ‖septic_d8_perturbation_poly 𝕂 a b‖ := by rw [norm_neg]
  calc _ ≤ ‖bch_sextic_term 𝕂 z a' - bch_sextic_term 𝕂 (a' + b) a'‖ +
          ‖septic_d8_perturbation_poly 𝕂 a b‖ := hsubtriangle
    _ ≤ 6000 * s ^ 7 + s ^ 8 := by linarith [hCA, hDp]
    _ ≤ 10000 * s ^ 7 := by nlinarith [hs7_nn, hs_lt]

/-! ### T2-F7e-septic Group C+D-quintic wrapper

The 8 retained sub-pieces (Group C-quintic 4 + Group D-quintic 4) in
`symmetric_bch_septic_extended_hdecomp` have IDENTICAL definitions to the
8 Group C + Group D pieces of `symmetric_bch_quintic_extended_hdecomp`.

This thin wrapper re-exposes `symmetric_bch_quintic_group_CD_le` in the
septic-section namespace so that the eventual parent discharge can chain
the four per-Group bounds (`AB`, `E`, `F`, `CD_quintic`) uniformly.

Note: the coarse `10⁸·s⁷` bound from the quintic discharge does NOT yet
contract to deg-9 — a future joint Phase B-septic + Phase C-septic
identity will combine these 8 pieces with `Group E` + `Group F` to drop
to `O(s⁹)`. For now this wrapper just packages the existing quintic
infrastructure for septic-side consumers. -/
theorem norm_septic_group_CD_quintic_le
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let z := bch (𝕂 := 𝕂) a' b
    let DC_a : 𝔸 := a * (a * b - b * a) - (a * b - b * a) * a
    ‖-- Group C-quintic: Phase B deg-5 cancellation group (4 sub-pieces)
     (bch_cubic_term 𝕂 z a' - bch_cubic_term 𝕂 (a' + b) a' -
       -((96 : 𝕂)⁻¹ • (b * DC_a - DC_a * b))) +
     (bch_quartic_term 𝕂 z a' - bch_quartic_term 𝕂 (a' + b) a') +
     (2 : 𝕂)⁻¹ • (bch_quartic_term 𝕂 a' b * a' - a' * bch_quartic_term 𝕂 a' b) +
     -symmetric_bch_quintic_correction_poly 𝕂 a b +
     -- Group D-quintic: Phase C deg-6 cancellation group (4 sub-pieces)
     (2 : 𝕂)⁻¹ • (bch_quintic_term 𝕂 a' b * a' - a' * bch_quintic_term 𝕂 a' b) +
     bch_sextic_term 𝕂 a' b +
     bch_sextic_term 𝕂 (a' + b) a' +
     (bch_quintic_term 𝕂 z a' - bch_quintic_term 𝕂 (a' + b) a')‖ ≤
      100000000 * (‖a‖ + ‖b‖) ^ 7 :=
  symmetric_bch_quintic_group_CD_le (𝕂 := 𝕂) a b hab

end SymmetricSepticAltForm


/-!
## Septic Taylor bridge for the 3-factor symmetric BCH (B1.c-septic)

`norm_symmetric_bch_septic_sub_poly_le` asserts that after subtracting the
cubic, quintic, AND septic polynomials, the residual of `symmetric_bch_cubic`
decays as `O(s⁹)`. By palindromic symmetry of `log(exp(a/2)·exp(b)·exp(a/2))`,
every even-degree Taylor coefficient vanishes — so degree 8 is zero, and the
first non-zero residual sits at degree 9.

This is the one-degree-higher analog of `norm_symmetric_bch_quintic_sub_poly_le`
(which gives an `O(s⁷)` bound after subtracting `sym_E₃ + sym_E₅`).

### Proof status

**Proved without axioms.**  The 20-piece extended decomposition is grouped
into the directly bounded nonic/octic `AB` block and the joint `CDEF` block.
The latter is first regrouped by its `C₃` through `C₇` origins; all degree-7
and degree-8 contributions cancel exactly, and the five surviving residuals
are bounded at order nine.  The coarse constant `10^12` leaves ample margin
over the resulting `300300000000`. -/

section SepticTaylorBridge

variable {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*}
  [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

include 𝕂 in
/-- **B1.c-septic (public)**: deg-9 bound on the symmetric BCH residual.
This is the axiom-free joint `AB + CDEF` discharge. -/
theorem norm_symmetric_bch_septic_sub_poly_le (a b : 𝔸)
    (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖symmetric_bch_cubic 𝕂 a b - symmetric_bch_cubic_poly 𝕂 a b -
       symmetric_bch_quintic_poly 𝕂 a b -
       symmetric_bch_septic_poly 𝕂 a b‖ ≤
      1000000000000 * (‖a‖ + ‖b‖) ^ 9 := by
  rw [symmetric_bch_septic_extended_hdecomp_grouped (𝕂 := 𝕂) a b]
  have hAB := norm_septic_group_AB_expr_le (𝕂 := 𝕂) a b hab
  have hCDEF := norm_septic_group_CDEF_le (𝕂 := 𝕂) a b hab
  have hs9_nn : (0 : ℝ) ≤ (‖a‖ + ‖b‖) ^ 9 := by positivity
  calc
    ‖septic_group_AB_expr (𝕂 := 𝕂) a b + septic_group_CDEF_expr (𝕂 := 𝕂) a b‖
        ≤ ‖septic_group_AB_expr (𝕂 := 𝕂) a b‖ +
          ‖septic_group_CDEF_expr (𝕂 := 𝕂) a b‖ := norm_add_le _ _
    _ ≤ 300000000000 * (‖a‖ + ‖b‖) ^ 9 +
        300000000 * (‖a‖ + ‖b‖) ^ 9 := by linarith
    _ ≤ 1000000000000 * (‖a‖ + ‖b‖) ^ 9 := by nlinarith [hs9_nn]

end SepticTaylorBridge

end BCH
