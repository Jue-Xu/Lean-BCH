import BCH.SymmetricQuinticCore

namespace BCH

/-! ## Septic alt-form decomposition (deg-9 T2-F7e foundation)

CAS-derived (`scripts/discover_septic_alt_form.py`):

    sym_E₇(a, b) = bch_septic_term(½a, b)
                 + bch_septic_term(½a + b, ½a)
                 + symmetric_bch_septic_correction_poly(a, b)

The correction polynomial is a 117-term degree-7 polynomial in `{a, b}` with
common denominator `276480`. Σ|numerators|/276480 = 15688/276480 ≈ 0.0567,
giving `‖correction‖ ≤ s⁷` with comfortable margin.

This is the deg-9 analog of `symmetric_bch_quintic_poly_alt_form` (T2-B) at
one degree higher, and is the key infrastructure for discharging the Stage-2
septic axiom `symmetric_bch_septic_sub_poly_axiom` via the deg-9-parent
T2-F7e-octic discharge.
-/

section SymmetricSepticAltForm

set_option maxHeartbeats 64000000

variable {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- **Septic correction polynomial** — the 117-term degree-7 polynomial in
`{a, b}` that captures `sym_E₇(a, b) − bch_septic_term(½a, b) −
bch_septic_term(½a+b, ½a)`. CAS-derived; common denominator `276480`.
Σ|numerators|/276480 = 15688/276480 ≈ 0.0567.
Deg-9 analog of `symmetric_bch_quintic_correction_poly` at one degree higher. -/
noncomputable def symmetric_bch_septic_correction_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-9 / 276480 : 𝕂) • (a * a * a * a * a * a * b)
  + (54 / 276480 : 𝕂) • (a * a * a * a * a * b * a)
  + (46 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  + (-135 / 276480 : 𝕂) • (a * a * a * a * b * a * a)
  + (-134 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  + (-96 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  + (-88 / 276480 : 𝕂) • (a * a * a * a * b * b * b)
  + (180 / 276480 : 𝕂) • (a * a * a * b * a * a * a)
  + (138 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  + (260 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  + (144 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  + (62 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  + (180 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  + (28 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  + (64 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  + (-135 / 276480 : 𝕂) • (a * a * b * a * a * a * a)
  + (-132 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  + (-18 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  + (112 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  + (-372 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  + (-656 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  + (-136 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  + (62 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  + (68 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  + (-20 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  + (64 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  + (-32 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  + (-176 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  + (56 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  + (-16 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  + (54 / 276480 : 𝕂) • (a * b * a * a * a * a * a)
  + (60 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  + (24 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  + (-68 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  + (-18 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  + (232 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  + (-252 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  + (-40 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  + (260 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  + (152 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  + (544 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  + (160 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  + (-20 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  + (160 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  + (32 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  + (32 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  + (-96 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  + (-12 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  + (-252 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  + (-160 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  + (320 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  + (-288 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  + (16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  + (28 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  + (-80 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  + (32 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  + (-64 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  + (56 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  + (80 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  + (-32 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  + (-9 / 276480 : 𝕂) • (b * a * a * a * a * a * a)
  + (-24 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  + (60 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  + (76 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  + (-132 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  + (-224 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  + (-12 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  + (-80 / 276480 : 𝕂) • (b * a * a * a * b * b * b)
  + (138 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  + (144 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  + (152 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  + (120 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  + (68 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  + (240 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  + (-80 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  + (48 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  + (-134 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  + (-224 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  + (232 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  + (280 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  + (-656 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  + (-1280 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  + (320 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  + (-160 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  + (180 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  + (240 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  + (160 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  + (144 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  + (-176 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  + (-192 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  + (80 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  + (46 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  + (76 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  + (-68 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  + (-80 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  + (112 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  + (280 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  + (-160 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  + (144 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  + (120 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  + (160 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  + (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  + (64 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  + (144 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  + (-64 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  + (-88 / 276480 : 𝕂) • (b * b * b * a * a * a * a)
  + (-80 / 276480 : 𝕂) • (b * b * b * a * a * a * b)
  + (-40 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  + (-136 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  + (-160 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  + (16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  + (64 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  + (48 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  + (32 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * b * b * b * a * a)

/-- **Alt-form decomposition of `symmetric_bch_septic_poly`** (T2-B-septic
analog, deg-9 foundation):

    sym_E₇(a, b) = bch_septic_term(½a, b)
                 + bch_septic_term(½a + b, ½a)
                 + symmetric_bch_septic_correction_poly(a, b)

CAS-derived and CAS-verified (`scripts/discover_septic_alt_form.py`
confirms the decomposition is exact: residual = 0 across all 128 7-letter
words).

This is a pure polynomial identity in `{a, b}`. Proved via:
1. `unfold` all definitions on both sides.
2. `simp only [smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
    mul_add, add_mul]` to fully distribute scalars and products.
3. `match_scalars` reduces to a sequence of scalar identities (one per
    {a,b}-word in the basis).
4. `ring` (commutative `𝕂`-arithmetic) closes each scalar goal.

Same pattern as `symmetric_bch_quintic_poly_alt_form` at one degree higher;
needs increased heartbeats due to ~128·128 = 16K monomial expansion. -/
theorem symmetric_bch_septic_poly_alt_form (a b : 𝔸) :
    symmetric_bch_septic_poly 𝕂 a b =
      bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b +
      bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) +
      symmetric_bch_septic_correction_poly 𝕂 a b := by
  unfold symmetric_bch_septic_poly bch_septic_term
    symmetric_bch_septic_correction_poly
  simp only [smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
    mul_add, add_mul]
  match_scalars <;> ring

/-! ## Norm bound: `‖symmetric_bch_septic_correction_poly(a, b)‖ ≤ (‖a‖+‖b‖)⁷`

117 explicit terms, max |numerator| = 1280, LCM = 276480.
Uniform per-term bound: 1280/276480·s⁷. Σ ≤ 117·1280/276480 =
149760/276480 ≈ 0.5417 ≤ 1, so `‖correction‖ ≤ s⁷`.

Uses the `Finset.sum` approach mirroring `norm_symmetric_bch_septic_poly_le`.
-/

-- Per-Nat-index family of terms in `symmetric_bch_septic_correction_poly a b`.
set_option maxHeartbeats 1600000 in
noncomputable def correctionSepticTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-9 / 276480 : 𝕂) • (a * a * a * a * a * a * b)
  | 1 => (54 / 276480 : 𝕂) • (a * a * a * a * a * b * a)
  | 2 => (46 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  | 3 => (-135 / 276480 : 𝕂) • (a * a * a * a * b * a * a)
  | 4 => (-134 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  | 5 => (-96 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  | 6 => (-88 / 276480 : 𝕂) • (a * a * a * a * b * b * b)
  | 7 => (180 / 276480 : 𝕂) • (a * a * a * b * a * a * a)
  | 8 => (138 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  | 9 => (260 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  | 10 => (144 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  | 11 => (62 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  | 12 => (180 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  | 13 => (28 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  | 14 => (64 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  | 15 => (-135 / 276480 : 𝕂) • (a * a * b * a * a * a * a)
  | 16 => (-132 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  | 17 => (-18 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  | 18 => (112 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  | 19 => (-372 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  | 20 => (-656 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  | 21 => (-136 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  | 22 => (62 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  | 23 => (68 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  | 24 => (-20 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  | 25 => (64 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  | 26 => (-32 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  | 27 => (-176 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  | 28 => (56 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  | 29 => (-16 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  | 30 => (54 / 276480 : 𝕂) • (a * b * a * a * a * a * a)
  | 31 => (60 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  | 32 => (24 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  | 33 => (-68 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  | 34 => (-18 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  | 35 => (232 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  | 36 => (-252 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  | 37 => (-40 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  | 38 => (260 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  | 39 => (152 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  | 40 => (544 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  | 41 => (160 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  | 42 => (-20 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  | 43 => (160 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  | 44 => (32 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  | 45 => (32 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  | 46 => (-96 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  | 47 => (-12 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  | 48 => (-252 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  | 49 => (-160 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  | 50 => (320 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  | 51 => (-288 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  | 52 => (16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  | 53 => (28 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  | 54 => (-80 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  | 55 => (32 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  | 56 => (-64 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  | 57 => (56 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  | 58 => (80 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  | 59 => (-32 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  | 60 => (-9 / 276480 : 𝕂) • (b * a * a * a * a * a * a)
  | 61 => (-24 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  | 62 => (60 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  | 63 => (76 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  | 64 => (-132 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  | 65 => (-224 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  | 66 => (-12 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  | 67 => (-80 / 276480 : 𝕂) • (b * a * a * a * b * b * b)
  | 68 => (138 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  | 69 => (144 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  | 70 => (152 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  | 71 => (120 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  | 72 => (68 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  | 73 => (240 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  | 74 => (-80 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  | 75 => (48 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  | 76 => (-134 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  | 77 => (-224 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  | 78 => (232 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  | 79 => (280 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  | 80 => (-656 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  | 81 => (-1280 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  | 82 => (320 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  | 83 => (-160 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  | 84 => (180 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  | 85 => (240 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  | 86 => (160 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  | 87 => (144 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  | 88 => (-176 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  | 89 => (-192 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  | 90 => (80 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  | 91 => (46 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  | 92 => (76 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  | 93 => (-68 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  | 94 => (-80 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  | 95 => (112 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  | 96 => (280 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  | 97 => (-160 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  | 98 => (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  | 99 => (144 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  | 100 => (120 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  | 101 => (160 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  | 102 => (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  | 103 => (64 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  | 104 => (144 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  | 105 => (-64 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  | 106 => (-88 / 276480 : 𝕂) • (b * b * b * a * a * a * a)
  | 107 => (-80 / 276480 : 𝕂) • (b * b * b * a * a * a * b)
  | 108 => (-40 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  | 109 => (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  | 110 => (-136 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  | 111 => (-160 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  | 112 => (16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  | 113 => (64 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  | 114 => (48 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  | 115 => (32 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  | 116 => (-16 / 276480 : 𝕂) • (b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 117`-indexed wrapper around `correctionSepticTermN`. -/
noncomputable def correctionSepticTerm (a b : 𝔸) (i : Fin 117) : 𝔸 :=
  correctionSepticTermN (𝕂 := 𝕂) a b i.val

-- The 117-term sum equals `symmetric_bch_septic_correction_poly`.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem symmetric_bch_septic_correction_poly_eq_sum (a b : 𝔸) :
    symmetric_bch_septic_correction_poly 𝕂 a b =
      ∑ i : Fin 117, correctionSepticTerm (𝕂 := 𝕂) a b i := by
  unfold symmetric_bch_septic_correction_poly correctionSepticTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => correctionSepticTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    correctionSepticTermN, zero_add]
  try abel

-- Per-index uniform bound: `‖correctionSepticTerm a b i‖ ≤ (1280/276480) · s^7`
set_option maxHeartbeats 4000000 in
lemma correctionSepticTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 117, ‖correctionSepticTerm (𝕂 := 𝕂) a b i‖ ≤ (1280 / 276480 : ℝ) * s^7 := fun i =>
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
    show ‖(46 / 276480 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (46 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-135 / 276480 : 𝕂) • (a * a * a * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-135 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a s ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-134 / 276480 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-134 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-96 / 276480 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-96 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-88 / 276480 : 𝕂) • (a * a * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-88 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b s ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(180 / 276480 : 𝕂) • (a * a * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (180 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a s ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(138 / 276480 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (138 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(260 / 276480 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (260 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(62 / 276480 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (62 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(180 / 276480 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (180 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(28 / 276480 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (28 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(64 / 276480 : 𝕂) • (a * a * a * b * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b s ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-135 / 276480 : 𝕂) • (a * a * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-135 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a s ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-132 / 276480 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-132 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-18 / 276480 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(112 / 276480 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (112 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-372 / 276480 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-372 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-656 / 276480 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-656 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-136 / 276480 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-136 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(62 / 276480 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (62 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(68 / 276480 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-20 / 276480 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(64 / 276480 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-32 / 276480 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-176 / 276480 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-176 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(56 / 276480 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (56 / 276480 : 𝕂) (1280 / 276480 : ℝ)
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
    show ‖(24 / 276480 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-68 / 276480 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-18 / 276480 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(232 / 276480 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (232 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-252 / 276480 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-252 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (a * b * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b s ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(260 / 276480 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (260 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(152 / 276480 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (152 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(544 / 276480 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (544 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-20 / 276480 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (a * b * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b s ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * a * b * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b s ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-96 / 276480 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-96 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-252 / 276480 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-252 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(320 / 276480 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (320 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-288 / 276480 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-288 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b s ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(28 / 276480 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (28 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (a * b * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b s ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (a * b * b * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b s ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(56 / 276480 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (56 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(80 / 276480 : 𝕂) • (a * b * b * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b s ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-32 / 276480 : 𝕂) • (a * b * b * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a s ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-9 / 276480 : 𝕂) • (b * a * a * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-9 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a a s hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(60 / 276480 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (60 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(76 / 276480 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (76 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-132 / 276480 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-132 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-224 / 276480 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-224 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * a * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b s hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(138 / 276480 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (138 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * a * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b s hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(152 / 276480 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (152 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (b * a * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b s hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(68 / 276480 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(240 / 276480 : 𝕂) • (b * a * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (240 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b s hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * a * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a s hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * a * a * b * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b s hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-134 / 276480 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-134 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(-224 / 276480 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-224 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(232 / 276480 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (232 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(280 / 276480 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (280 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(-656 / 276480 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-656 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-1280 / 276480 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-1280 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(320 / 276480 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (320 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (b * a * b * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b s hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(180 / 276480 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (180 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(240 / 276480 : 𝕂) • (b * a * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (240 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b s hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (b * a * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a s hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * a * b * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b s hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(-176 / 276480 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-176 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(-192 / 276480 : 𝕂) • (b * a * b * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-192 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b s hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(80 / 276480 : 𝕂) • (b * a * b * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a s hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(46 / 276480 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (46 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(76 / 276480 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (76 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨93, _⟩ =>
    show ‖(-68 / 276480 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-68 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨94, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * b * a * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b s hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨95, _⟩ =>
    show ‖(112 / 276480 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (112 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨96, _⟩ =>
    show ‖(280 / 276480 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (280 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨97, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨98, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b s hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨99, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨100, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (b * b * a * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b s hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨101, _⟩ =>
    show ‖(160 / 276480 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨102, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b s hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨103, _⟩ =>
    show ‖(64 / 276480 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨104, _⟩ =>
    show ‖(144 / 276480 : 𝕂) • (b * b * a * b * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (144 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b s hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨105, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * b * a * b * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a s hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨106, _⟩ =>
    show ‖(-88 / 276480 : 𝕂) • (b * b * b * a * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-88 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a s hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨107, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * b * b * a * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b s hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨108, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (b * b * b * a * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a s hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨109, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b s hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨110, _⟩ =>
    show ‖(-136 / 276480 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-136 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨111, _⟩ =>
    show ‖(-160 / 276480 : 𝕂) • (b * b * b * a * b * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-160 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b s hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨112, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a s hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨113, _⟩ =>
    show ‖(64 / 276480 : 𝕂) • (b * b * b * b * a * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (64 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a s hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨114, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * b * b * b * a * a * b)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b s hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨115, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * b * b * b * a * b * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a s hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨116, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * b * b * b * a * a)‖ ≤ (1280 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (1280 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a s hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 117, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `symmetric_bch_septic_correction_poly`** (T2-G-septic):
`‖correction(a, b)‖ ≤ (‖a‖+‖b‖)⁷`.

Uniform per-i bound `1280/276480` (max |scaled coef|), giving
Σ ≤ 117·1280/276480 = 149760/276480 ≈ 0.5417 ≤ 1.
Actual Σ|num|/276480 ≈ 0.0567.

Deg-9 analog of `norm_symmetric_bch_quintic_correction_poly_le` at one
degree higher. -/
theorem norm_symmetric_bch_septic_correction_poly_le (a b : 𝔸) :
    ‖symmetric_bch_septic_correction_poly 𝕂 a b‖ ≤ (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  have hs7_nn : 0 ≤ s ^ 7 := pow_nonneg hs_nn 7
  rw [symmetric_bch_septic_correction_poly_eq_sum]
  calc ‖∑ i : Fin 117, correctionSepticTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 117, ‖correctionSepticTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 117, (1280 / 276480 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => correctionSepticTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 117 * ((1280 / 276480 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ 1 * s^7 := by nlinarith [hs7_nn]
    _ = s ^ 7 := one_mul _


-- 49 terms, LCM = 92160, Σ|num| = 716
-- Σ|num|/LCM ≈ 0.0078

/-- **Sub-lemma (Phase B-septic, piece for ½·[C₆(½a, b), ½a])**:
`½·[bch_sextic_term(½a, b), ½a]` equals an explicit deg-7 polynomial in
`{a, b}`. CAS-derived: denominator 92160, 49 terms.

Deg-7 analog of `half_C4_bracket_eq` (quintic Phase B piece for
`½·[bch_quartic_term(½a, b), ½a]`) at one degree higher.
(Section-level `maxHeartbeats 64000000` covers this proof.) -/
theorem half_C6_bracket_eq
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    (2 : 𝕂)⁻¹ • (bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                  ((2 : 𝕂)⁻¹ • a) * bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) =
      (1 / 92160 : 𝕂) • (a * a * a * a * a * b * b)
    + (-4 / 92160 : 𝕂) • (a * a * a * a * b * a * b)
    + (-1 / 92160 : 𝕂) • (a * a * a * a * b * b * a)
    + (-8 / 92160 : 𝕂) • (a * a * a * a * b * b * b)
    + (6 / 92160 : 𝕂) • (a * a * a * b * a * a * b)
    + (4 / 92160 : 𝕂) • (a * a * a * b * a * b * a)
    + (12 / 92160 : 𝕂) • (a * a * a * b * a * b * b)
    + (12 / 92160 : 𝕂) • (a * a * a * b * b * a * b)
    + (8 / 92160 : 𝕂) • (a * a * a * b * b * b * a)
    + (4 / 92160 : 𝕂) • (a * a * a * b * b * b * b)
    + (-4 / 92160 : 𝕂) • (a * a * b * a * a * a * b)
    + (-6 / 92160 : 𝕂) • (a * a * b * a * a * b * a)
    + (12 / 92160 : 𝕂) • (a * a * b * a * a * b * b)
    + (-48 / 92160 : 𝕂) • (a * a * b * a * b * a * b)
    + (-12 / 92160 : 𝕂) • (a * a * b * a * b * b * a)
    + (-16 / 92160 : 𝕂) • (a * a * b * a * b * b * b)
    + (12 / 92160 : 𝕂) • (a * a * b * b * a * a * b)
    + (-12 / 92160 : 𝕂) • (a * a * b * b * a * b * a)
    + (24 / 92160 : 𝕂) • (a * a * b * b * a * b * b)
    + (-16 / 92160 : 𝕂) • (a * a * b * b * b * a * b)
    + (-4 / 92160 : 𝕂) • (a * a * b * b * b * b * a)
    + (8 / 92160 : 𝕂) • (a * b * a * a * a * b * a)
    + (-6 / 92160 : 𝕂) • (a * b * a * a * b * a * a)
    + (-24 / 92160 : 𝕂) • (a * b * a * a * b * b * a)
    + (4 / 92160 : 𝕂) • (a * b * a * b * a * a * a)
    + (96 / 92160 : 𝕂) • (a * b * a * b * a * b * a)
    + (-12 / 92160 : 𝕂) • (a * b * a * b * b * a * a)
    + (32 / 92160 : 𝕂) • (a * b * a * b * b * b * a)
    + (-1 / 92160 : 𝕂) • (a * b * b * a * a * a * a)
    + (-24 / 92160 : 𝕂) • (a * b * b * a * a * b * a)
    + (-12 / 92160 : 𝕂) • (a * b * b * a * b * a * a)
    + (-48 / 92160 : 𝕂) • (a * b * b * a * b * b * a)
    + (8 / 92160 : 𝕂) • (a * b * b * b * a * a * a)
    + (32 / 92160 : 𝕂) • (a * b * b * b * a * b * a)
    + (-4 / 92160 : 𝕂) • (a * b * b * b * b * a * a)
    + (-4 / 92160 : 𝕂) • (b * a * a * a * b * a * a)
    + (6 / 92160 : 𝕂) • (b * a * a * b * a * a * a)
    + (12 / 92160 : 𝕂) • (b * a * a * b * b * a * a)
    + (-4 / 92160 : 𝕂) • (b * a * b * a * a * a * a)
    + (-48 / 92160 : 𝕂) • (b * a * b * a * b * a * a)
    + (12 / 92160 : 𝕂) • (b * a * b * b * a * a * a)
    + (-16 / 92160 : 𝕂) • (b * a * b * b * b * a * a)
    + (1 / 92160 : 𝕂) • (b * b * a * a * a * a * a)
    + (12 / 92160 : 𝕂) • (b * b * a * a * b * a * a)
    + (12 / 92160 : 𝕂) • (b * b * a * b * a * a * a)
    + (24 / 92160 : 𝕂) • (b * b * a * b * b * a * a)
    + (-8 / 92160 : 𝕂) • (b * b * b * a * a * a * a)
    + (-16 / 92160 : 𝕂) • (b * b * b * a * b * a * a)
    + (4 / 92160 : 𝕂) • (b * b * b * b * a * a * a)
    := by
  unfold bch_sextic_term
  simp only [smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
  match_scalars <;> ring

-- C8_inner_eq: 124 terms, LCM=15482880, Σ|num|=57768, Σ|num|/LCM ≈ 0.0037
/-- **Sub-lemma (Phase C-septic, piece 4)**: `bch_octic_term(½a, b)` equals an explicit deg-8 polynomial in `{a, b}`. CAS-derived; denominator 15482880. Deg-8 analog of `C6_inner_eq` (Phase C-quintic piece) at one degree higher.
(Section-level `maxHeartbeats 64000000` covers this proof.) -/
theorem C8_inner_eq
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b =
        (4 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * b)
      - (24 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * b)
      - (48 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * b)
      + (60 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * b)
      + (120 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * b)
      + (120 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * b)
      + (184 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * b)
      - (80 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * b)
      - (48 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * b)
      - (384 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * b)
      - (320 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * b)
      - (48 / 15482880 : 𝕂) • (a * a * a * b * b * a * a * b)
      - (96 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * b)
      - (320 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * b)
      - (192 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * b)
      + (60 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * b)
      - (48 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * b)
      + (288 / 15482880 : 𝕂) • (a * a * b * a * a * b * a * b)
      - (96 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * b)
      + (288 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * b)
      + (576 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * b)
      + (576 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * b)
      + (480 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * b)
      - (48 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * b)
      - (432 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * b)
      + (576 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * b)
      - (192 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * b)
      - (96 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * b)
      - (192 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * b)
      + (480 / 15482880 : 𝕂) • (a * a * b * b * b * b * a * b)
      + (64 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * b)
      - (24 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * b)
      + (120 / 15482880 : 𝕂) • (a * b * a * a * a * a * b * b)
      - (384 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * b)
      - (320 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * b)
      + (288 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * b)
      + (576 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * b)
      + (576 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * b)
      + (480 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * b)
      - (384 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * b)
      + (576 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * b)
      - (3456 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * b)
      - (1536 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * b)
      + (576 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * b)
      + (1152 / 15482880 : 𝕂) • (a * b * a * b * b * a * b * b)
      - (1536 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * b)
      - (384 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * b)
      + (120 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * b)
      - (96 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * b)
      + (576 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * b)
      - (192 / 15482880 : 𝕂) • (a * b * b * a * a * b * b * b)
      + (576 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * b)
      + (1152 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * b)
      + (1152 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * b)
      + (960 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * b)
      - (320 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * b)
      - (192 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * b)
      - (1536 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * b)
      - (1280 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * b)
      + (480 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * b)
      + (960 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * b)
      - (384 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * b)
      + (24 / 15482880 : 𝕂) • (b * a * a * a * a * a * b * a)
      - (60 / 15482880 : 𝕂) • (b * a * a * a * a * b * a * a)
      - (120 / 15482880 : 𝕂) • (b * a * a * a * a * b * b * a)
      + (80 / 15482880 : 𝕂) • (b * a * a * a * b * a * a * a)
      + (384 / 15482880 : 𝕂) • (b * a * a * a * b * a * b * a)
      + (48 / 15482880 : 𝕂) • (b * a * a * a * b * b * a * a)
      + (320 / 15482880 : 𝕂) • (b * a * a * a * b * b * b * a)
      - (60 / 15482880 : 𝕂) • (b * a * a * b * a * a * a * a)
      - (288 / 15482880 : 𝕂) • (b * a * a * b * a * a * b * a)
      - (288 / 15482880 : 𝕂) • (b * a * a * b * a * b * a * a)
      - (576 / 15482880 : 𝕂) • (b * a * a * b * a * b * b * a)
      + (48 / 15482880 : 𝕂) • (b * a * a * b * b * a * a * a)
      - (576 / 15482880 : 𝕂) • (b * a * a * b * b * a * b * a)
      + (96 / 15482880 : 𝕂) • (b * a * a * b * b * b * a * a)
      - (480 / 15482880 : 𝕂) • (b * a * a * b * b * b * b * a)
      + (24 / 15482880 : 𝕂) • (b * a * b * a * a * a * a * a)
      + (384 / 15482880 : 𝕂) • (b * a * b * a * a * a * b * a)
      - (288 / 15482880 : 𝕂) • (b * a * b * a * a * b * a * a)
      - (576 / 15482880 : 𝕂) • (b * a * b * a * a * b * b * a)
      + (384 / 15482880 : 𝕂) • (b * a * b * a * b * a * a * a)
      + (3456 / 15482880 : 𝕂) • (b * a * b * a * b * a * b * a)
      - (576 / 15482880 : 𝕂) • (b * a * b * a * b * b * a * a)
      + (1536 / 15482880 : 𝕂) • (b * a * b * a * b * b * b * a)
      - (120 / 15482880 : 𝕂) • (b * a * b * b * a * a * a * a)
      - (576 / 15482880 : 𝕂) • (b * a * b * b * a * a * b * a)
      - (576 / 15482880 : 𝕂) • (b * a * b * b * a * b * a * a)
      - (1152 / 15482880 : 𝕂) • (b * a * b * b * a * b * b * a)
      + (320 / 15482880 : 𝕂) • (b * a * b * b * b * a * a * a)
      + (1536 / 15482880 : 𝕂) • (b * a * b * b * b * a * b * a)
      - (480 / 15482880 : 𝕂) • (b * a * b * b * b * b * a * a)
      + (384 / 15482880 : 𝕂) • (b * a * b * b * b * b * b * a)
      - (4 / 15482880 : 𝕂) • (b * b * a * a * a * a * a * a)
      - (120 / 15482880 : 𝕂) • (b * b * a * a * a * a * b * a)
      + (48 / 15482880 : 𝕂) • (b * b * a * a * a * b * a * a)
      + (96 / 15482880 : 𝕂) • (b * b * a * a * a * b * b * a)
      + (48 / 15482880 : 𝕂) • (b * b * a * a * b * a * a * a)
      - (576 / 15482880 : 𝕂) • (b * b * a * a * b * a * b * a)
      + (432 / 15482880 : 𝕂) • (b * b * a * a * b * b * a * a)
      + (192 / 15482880 : 𝕂) • (b * b * a * a * b * b * b * a)
      - (120 / 15482880 : 𝕂) • (b * b * a * b * a * a * a * a)
      - (576 / 15482880 : 𝕂) • (b * b * a * b * a * a * b * a)
      - (576 / 15482880 : 𝕂) • (b * b * a * b * a * b * a * a)
      - (1152 / 15482880 : 𝕂) • (b * b * a * b * a * b * b * a)
      + (96 / 15482880 : 𝕂) • (b * b * a * b * b * a * a * a)
      - (1152 / 15482880 : 𝕂) • (b * b * a * b * b * a * b * a)
      + (192 / 15482880 : 𝕂) • (b * b * a * b * b * b * a * a)
      - (960 / 15482880 : 𝕂) • (b * b * a * b * b * b * b * a)
      + (48 / 15482880 : 𝕂) • (b * b * b * a * a * a * a * a)
      + (320 / 15482880 : 𝕂) • (b * b * b * a * a * a * b * a)
      + (96 / 15482880 : 𝕂) • (b * b * b * a * a * b * a * a)
      + (192 / 15482880 : 𝕂) • (b * b * b * a * a * b * b * a)
      + (320 / 15482880 : 𝕂) • (b * b * b * a * b * a * a * a)
      + (1536 / 15482880 : 𝕂) • (b * b * b * a * b * a * b * a)
      + (192 / 15482880 : 𝕂) • (b * b * b * a * b * b * a * a)
      + (1280 / 15482880 : 𝕂) • (b * b * b * a * b * b * b * a)
      - (184 / 15482880 : 𝕂) • (b * b * b * b * a * a * a * a)
      - (480 / 15482880 : 𝕂) • (b * b * b * b * a * a * b * a)
      - (480 / 15482880 : 𝕂) • (b * b * b * b * a * b * a * a)
      - (960 / 15482880 : 𝕂) • (b * b * b * b * a * b * b * a)
      + (192 / 15482880 : 𝕂) • (b * b * b * b * b * a * a * a)
      + (384 / 15482880 : 𝕂) • (b * b * b * b * b * a * b * a)
      - (64 / 15482880 : 𝕂) • (b * b * b * b * b * b * a * a)
    := by
  unfold bch_octic_term
  simp only [smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
  match_scalars <;> ring

-- C8_static_eq: 182 terms, LCM=15482880, Σ|num|=211448, Σ|num|/LCM ≈ 0.0137
/-- **Sub-lemma (Phase C-septic, piece 5)**: `bch_octic_term(½a+b, ½a)` equals an explicit deg-8 polynomial in `{a, b}`. CAS-derived; denominator 15482880. Deg-8 analog of `C6_static_eq` (Phase C-quintic piece) at one degree higher.
(Section-level `maxHeartbeats 64000000` covers this proof.) -/
theorem C8_static_eq
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) =
        (51 / 15482880 : 𝕂) • (a * a * a * a * a * a * a * b)
      - (357 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * a)
      - (306 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * b)
      + (1071 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * a)
      + (1122 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * b)
      + (714 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * a)
      + (692 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * b)
      - (1785 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * a)
      - (1734 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * b)
      - (2142 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * a)
      - (1660 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * b)
      - (714 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * a)
      - (876 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * b)
      - (924 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * a)
      - (728 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * b)
      + (1785 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * a)
      + (1836 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * b)
      + (1428 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * a)
      + (552 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * b)
      + (2856 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * a)
      + (3520 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * b)
      + (2016 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * a)
      + (1680 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * b)
      - (64 / 15482880 : 𝕂) • (a * a * a * b * b * a * a * b)
      + (112 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * a)
      - (448 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * b)
      + (784 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * a)
      + (1120 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * b)
      + (560 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * a)
      + (352 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * b)
      - (1071 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * a)
      - (1020 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * b)
      - (1428 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * a)
      - (232 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * b)
      - (1072 / 15482880 : 𝕂) • (a * a * b * a * a * b * a * b)
      + (112 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * a)
      + (112 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * b)
      - (2856 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * a)
      - (2192 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * b)
      - (4032 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * a)
      - (1792 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * b)
      - (1120 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * a)
      - (1792 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * b)
      - (1680 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * a)
      - (992 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * b)
      + (714 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * a)
      + (552 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * b)
      + (728 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * a)
      + (784 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * b)
      + (1120 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * a)
      + (448 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * b)
      + (1120 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * a)
      + (800 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * b)
      - (784 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * a)
      - (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * b)
      - (1120 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * a)
      - (320 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * b)
      - (320 / 15482880 : 𝕂) • (a * a * b * b * b * b * a * b)
      - (224 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * a)
      - (64 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * b)
      + (357 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * a)
      + (408 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * b)
      - (736 / 15482880 : 𝕂) • (a * b * a * a * a * a * b * b)
      + (1428 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * a)
      + (2624 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * b)
      + (784 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * a)
      + (1120 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * b)
      - (1428 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * a)
      - (2304 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * b)
      - (1120 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * a)
      - (2352 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * b)
      - (728 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * a)
      - (672 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * b)
      - (560 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * a)
      - (768 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * b)
      + (2142 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * a)
      + (2624 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * b)
      + (1120 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * a)
      - (112 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * b)
      + (4032 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * a)
      + (6272 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * b)
      + (2240 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * a)
      + (2368 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * b)
      - (112 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * a)
      - (672 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * b)
      - (1440 / 15482880 : 𝕂) • (a * b * a * b * b * a * b * b)
      + (1120 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * a)
      + (1920 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * b)
      + (672 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * a)
      + (384 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * b)
      - (714 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * a)
      - (736 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * b)
      - (784 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * a)
      - (448 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * b)
      - (112 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * a)
      - (112 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * b)
      + (352 / 15482880 : 𝕂) • (a * b * b * a * a * b * b * b)
      - (2016 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * a)
      - (2352 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * b)
      - (2240 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * a)
      - (2112 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * b)
      - (1120 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * a)
      - (1440 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * b)
      - (1120 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * a)
      - (960 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * b)
      + (924 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * a)
      + (1120 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * b)
      + (560 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * a)
      + (352 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * b)
      + (1680 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * a)
      + (2368 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * b)
      + (1120 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * a)
      + (1280 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * b)
      - (560 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * a)
      - (768 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * b)
      - (672 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * a)
      - (960 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * b)
      + (224 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * a)
      + (384 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * b)
      - (51 / 15482880 : 𝕂) • (b * a * a * a * a * a * a * a)
      - (408 / 15482880 : 𝕂) • (b * a * a * a * a * a * b * a)
      + (1020 / 15482880 : 𝕂) • (b * a * a * a * a * b * a * a)
      + (736 / 15482880 : 𝕂) • (b * a * a * a * a * b * b * a)
      - (1836 / 15482880 : 𝕂) • (b * a * a * a * b * a * a * a)
      - (2624 / 15482880 : 𝕂) • (b * a * a * a * b * a * b * a)
      - (552 / 15482880 : 𝕂) • (b * a * a * a * b * b * a * a)
      - (1120 / 15482880 : 𝕂) • (b * a * a * a * b * b * b * a)
      + (1734 / 15482880 : 𝕂) • (b * a * a * b * a * a * a * a)
      + (2304 / 15482880 : 𝕂) • (b * a * a * b * a * a * b * a)
      + (2192 / 15482880 : 𝕂) • (b * a * a * b * a * b * a * a)
      + (2352 / 15482880 : 𝕂) • (b * a * a * b * a * b * b * a)
      + (64 / 15482880 : 𝕂) • (b * a * a * b * b * a * a * a)
      + (672 / 15482880 : 𝕂) • (b * a * a * b * b * a * b * a)
      + (448 / 15482880 : 𝕂) • (b * a * a * b * b * b * a * a)
      + (768 / 15482880 : 𝕂) • (b * a * a * b * b * b * b * a)
      - (1122 / 15482880 : 𝕂) • (b * a * b * a * a * a * a * a)
      - (2624 / 15482880 : 𝕂) • (b * a * b * a * a * a * b * a)
      + (1072 / 15482880 : 𝕂) • (b * a * b * a * a * b * a * a)
      + (112 / 15482880 : 𝕂) • (b * a * b * a * a * b * b * a)
      - (3520 / 15482880 : 𝕂) • (b * a * b * a * b * a * a * a)
      - (6272 / 15482880 : 𝕂) • (b * a * b * a * b * a * b * a)
      - (448 / 15482880 : 𝕂) • (b * a * b * a * b * b * a * a)
      - (2368 / 15482880 : 𝕂) • (b * a * b * a * b * b * b * a)
      + (876 / 15482880 : 𝕂) • (b * a * b * b * a * a * a * a)
      + (672 / 15482880 : 𝕂) • (b * a * b * b * a * a * b * a)
      + (1792 / 15482880 : 𝕂) • (b * a * b * b * a * b * a * a)
      + (1440 / 15482880 : 𝕂) • (b * a * b * b * a * b * b * a)
      - (1120 / 15482880 : 𝕂) • (b * a * b * b * b * a * a * a)
      - (1920 / 15482880 : 𝕂) • (b * a * b * b * b * a * b * a)
      + (320 / 15482880 : 𝕂) • (b * a * b * b * b * b * a * a)
      - (384 / 15482880 : 𝕂) • (b * a * b * b * b * b * b * a)
      + (306 / 15482880 : 𝕂) • (b * b * a * a * a * a * a * a)
      + (736 / 15482880 : 𝕂) • (b * b * a * a * a * a * b * a)
      + (232 / 15482880 : 𝕂) • (b * b * a * a * a * b * a * a)
      + (448 / 15482880 : 𝕂) • (b * b * a * a * a * b * b * a)
      - (552 / 15482880 : 𝕂) • (b * b * a * a * b * a * a * a)
      + (112 / 15482880 : 𝕂) • (b * b * a * a * b * a * b * a)
      - (784 / 15482880 : 𝕂) • (b * b * a * a * b * b * a * a)
      - (352 / 15482880 : 𝕂) • (b * b * a * a * b * b * b * a)
      + (1660 / 15482880 : 𝕂) • (b * b * a * b * a * a * a * a)
      + (2352 / 15482880 : 𝕂) • (b * b * a * b * a * a * b * a)
      + (1792 / 15482880 : 𝕂) • (b * b * a * b * a * b * a * a)
      + (2112 / 15482880 : 𝕂) • (b * b * a * b * a * b * b * a)
      + (448 / 15482880 : 𝕂) • (b * b * a * b * b * a * a * a)
      + (1440 / 15482880 : 𝕂) • (b * b * a * b * b * a * b * a)
      + (320 / 15482880 : 𝕂) • (b * b * a * b * b * b * a * a)
      + (960 / 15482880 : 𝕂) • (b * b * a * b * b * b * b * a)
      - (692 / 15482880 : 𝕂) • (b * b * b * a * a * a * a * a)
      - (1120 / 15482880 : 𝕂) • (b * b * b * a * a * a * b * a)
      - (112 / 15482880 : 𝕂) • (b * b * b * a * a * b * a * a)
      - (352 / 15482880 : 𝕂) • (b * b * b * a * a * b * b * a)
      - (1680 / 15482880 : 𝕂) • (b * b * b * a * b * a * a * a)
      - (2368 / 15482880 : 𝕂) • (b * b * b * a * b * a * b * a)
      - (800 / 15482880 : 𝕂) • (b * b * b * a * b * b * a * a)
      - (1280 / 15482880 : 𝕂) • (b * b * b * a * b * b * b * a)
      + (728 / 15482880 : 𝕂) • (b * b * b * b * a * a * a * a)
      + (768 / 15482880 : 𝕂) • (b * b * b * b * a * a * b * a)
      + (992 / 15482880 : 𝕂) • (b * b * b * b * a * b * a * a)
      + (960 / 15482880 : 𝕂) • (b * b * b * b * a * b * b * a)
      - (352 / 15482880 : 𝕂) • (b * b * b * b * b * a * a * a)
      - (384 / 15482880 : 𝕂) • (b * b * b * b * b * a * b * a)
      + (64 / 15482880 : 𝕂) • (b * b * b * b * b * b * a * a)
    := by
  unfold bch_octic_term
  simp only [smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
  match_scalars <;> ring

-- 166 terms, LCM = 7741440, Σ|num| = 36508, Σ|num|/LCM ≈ 0.0047

/-- **Sub-lemma (Phase C-septic, piece 3)**: `½·[bch_septic_term(½a, b), ½a]`
equals an explicit deg-8 polynomial in `{a, b}`. CAS-derived: denominator 7741440.

Deg-8 analog of `half_C5_bracket_eq` (Phase C-quintic piece for
`½·[bch_quintic_term(½a, b), ½a]`) at one degree higher.
(Section-level `maxHeartbeats 64000000` covers this proof.) -/
theorem half_C7_bracket_eq
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    (2 : 𝕂)⁻¹ • (bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                  ((2 : 𝕂)⁻¹ • a) * bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) =
      (-1 / 7741440 : 𝕂) • (a * a * a * a * a * a * a * b)
    + (7 / 7741440 : 𝕂) • (a * a * a * a * a * a * b * a)
    + (12 / 7741440 : 𝕂) • (a * a * a * a * a * a * b * b)
    + (-21 / 7741440 : 𝕂) • (a * a * a * a * a * b * a * a)
    + (-30 / 7741440 : 𝕂) • (a * a * a * a * a * b * a * b)
    + (-42 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * a)
    + (-32 / 7741440 : 𝕂) • (a * a * a * a * a * b * b * b)
    + (35 / 7741440 : 𝕂) • (a * a * a * a * b * a * a * a)
    + (12 / 7741440 : 𝕂) • (a * a * a * a * b * a * a * b)
    + (126 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * a)
    + (24 / 7741440 : 𝕂) • (a * a * a * a * b * a * b * b)
    + (42 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * a)
    + (24 / 7741440 : 𝕂) • (a * a * a * a * b * b * a * b)
    + (112 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * a)
    + (-64 / 7741440 : 𝕂) • (a * a * a * a * b * b * b * b)
    + (-35 / 7741440 : 𝕂) • (a * a * a * b * a * a * a * a)
    + (12 / 7741440 : 𝕂) • (a * a * a * b * a * a * a * b)
    + (-84 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * a)
    + (108 / 7741440 : 𝕂) • (a * a * a * b * a * a * b * b)
    + (-168 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * a)
    + (-144 / 7741440 : 𝕂) • (a * a * a * b * a * b * a * b)
    + (-168 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * a)
    + (48 / 7741440 : 𝕂) • (a * a * a * b * a * b * b * b)
    + (108 / 7741440 : 𝕂) • (a * a * a * b * b * a * a * b)
    + (-168 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * a)
    + (216 / 7741440 : 𝕂) • (a * a * a * b * b * a * b * b)
    + (-56 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * a)
    + (48 / 7741440 : 𝕂) • (a * a * a * b * b * b * a * b)
    + (-56 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * a)
    + (96 / 7741440 : 𝕂) • (a * a * a * b * b * b * b * b)
    + (21 / 7741440 : 𝕂) • (a * a * b * a * a * a * a * a)
    + (-30 / 7741440 : 𝕂) • (a * a * b * a * a * a * a * b)
    + (84 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * a)
    + (24 / 7741440 : 𝕂) • (a * a * b * a * a * a * b * b)
    + (-144 / 7741440 : 𝕂) • (a * a * b * a * a * b * a * b)
    + (-252 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * a)
    + (48 / 7741440 : 𝕂) • (a * a * b * a * a * b * b * b)
    + (168 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * a)
    + (-144 / 7741440 : 𝕂) • (a * a * b * a * b * a * a * b)
    + (1008 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * a)
    + (-288 / 7741440 : 𝕂) • (a * a * b * a * b * a * b * b)
    + (-288 / 7741440 : 𝕂) • (a * a * b * a * b * b * a * b)
    + (336 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * a)
    + (-240 / 7741440 : 𝕂) • (a * a * b * a * b * b * b * b)
    + (-42 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * a)
    + (24 / 7741440 : 𝕂) • (a * a * b * b * a * a * a * b)
    + (-252 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * a)
    + (216 / 7741440 : 𝕂) • (a * a * b * b * a * a * b * b)
    + (-288 / 7741440 : 𝕂) • (a * a * b * b * a * b * a * b)
    + (-504 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * a)
    + (96 / 7741440 : 𝕂) • (a * a * b * b * a * b * b * b)
    + (56 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * a)
    + (48 / 7741440 : 𝕂) • (a * a * b * b * b * a * a * b)
    + (336 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * a)
    + (96 / 7741440 : 𝕂) • (a * a * b * b * b * a * b * b)
    + (-240 / 7741440 : 𝕂) • (a * a * b * b * b * b * a * b)
    + (-32 / 7741440 : 𝕂) • (a * a * b * b * b * b * b * b)
    + (-7 / 7741440 : 𝕂) • (a * b * a * a * a * a * a * a)
    + (12 / 7741440 : 𝕂) • (a * b * a * a * a * a * a * b)
    + (-60 / 7741440 : 𝕂) • (a * b * a * a * a * a * b * b)
    + (-84 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * a)
    + (192 / 7741440 : 𝕂) • (a * b * a * a * a * b * a * b)
    + (160 / 7741440 : 𝕂) • (a * b * a * a * a * b * b * b)
    + (84 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * a)
    + (-144 / 7741440 : 𝕂) • (a * b * a * a * b * a * a * b)
    + (-288 / 7741440 : 𝕂) • (a * b * a * a * b * a * b * b)
    + (252 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * a)
    + (-288 / 7741440 : 𝕂) • (a * b * a * a * b * b * a * b)
    + (-240 / 7741440 : 𝕂) • (a * b * a * a * b * b * b * b)
    + (-126 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * a)
    + (192 / 7741440 : 𝕂) • (a * b * a * b * a * a * a * b)
    + (-288 / 7741440 : 𝕂) • (a * b * a * b * a * a * b * b)
    + (-1008 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * a)
    + (1728 / 7741440 : 𝕂) • (a * b * a * b * a * b * a * b)
    + (768 / 7741440 : 𝕂) • (a * b * a * b * a * b * b * b)
    + (168 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * a)
    + (-288 / 7741440 : 𝕂) • (a * b * a * b * b * a * a * b)
    + (-576 / 7741440 : 𝕂) • (a * b * a * b * b * a * b * b)
    + (-336 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * a)
    + (768 / 7741440 : 𝕂) • (a * b * a * b * b * b * a * b)
    + (192 / 7741440 : 𝕂) • (a * b * a * b * b * b * b * b)
    + (42 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * a)
    + (-60 / 7741440 : 𝕂) • (a * b * b * a * a * a * a * b)
    + (48 / 7741440 : 𝕂) • (a * b * b * a * a * a * b * b)
    + (252 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * a)
    + (-288 / 7741440 : 𝕂) • (a * b * b * a * a * b * a * b)
    + (96 / 7741440 : 𝕂) • (a * b * b * a * a * b * b * b)
    + (168 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * a)
    + (-288 / 7741440 : 𝕂) • (a * b * b * a * b * a * a * b)
    + (-576 / 7741440 : 𝕂) • (a * b * b * a * b * a * b * b)
    + (504 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * a)
    + (-576 / 7741440 : 𝕂) • (a * b * b * a * b * b * a * b)
    + (-480 / 7741440 : 𝕂) • (a * b * b * a * b * b * b * b)
    + (-112 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * a)
    + (160 / 7741440 : 𝕂) • (a * b * b * b * a * a * a * b)
    + (96 / 7741440 : 𝕂) • (a * b * b * b * a * a * b * b)
    + (-336 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * a)
    + (768 / 7741440 : 𝕂) • (a * b * b * b * a * b * a * b)
    + (640 / 7741440 : 𝕂) • (a * b * b * b * a * b * b * b)
    + (56 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * a)
    + (-240 / 7741440 : 𝕂) • (a * b * b * b * b * a * a * b)
    + (-480 / 7741440 : 𝕂) • (a * b * b * b * b * a * b * b)
    + (192 / 7741440 : 𝕂) • (a * b * b * b * b * b * a * b)
    + (1 / 7741440 : 𝕂) • (b * a * a * a * a * a * a * a)
    + (-12 / 7741440 : 𝕂) • (b * a * a * a * a * a * b * a)
    + (30 / 7741440 : 𝕂) • (b * a * a * a * a * b * a * a)
    + (60 / 7741440 : 𝕂) • (b * a * a * a * a * b * b * a)
    + (-12 / 7741440 : 𝕂) • (b * a * a * a * b * a * a * a)
    + (-192 / 7741440 : 𝕂) • (b * a * a * a * b * a * b * a)
    + (-24 / 7741440 : 𝕂) • (b * a * a * a * b * b * a * a)
    + (-160 / 7741440 : 𝕂) • (b * a * a * a * b * b * b * a)
    + (-12 / 7741440 : 𝕂) • (b * a * a * b * a * a * a * a)
    + (144 / 7741440 : 𝕂) • (b * a * a * b * a * a * b * a)
    + (144 / 7741440 : 𝕂) • (b * a * a * b * a * b * a * a)
    + (288 / 7741440 : 𝕂) • (b * a * a * b * a * b * b * a)
    + (-108 / 7741440 : 𝕂) • (b * a * a * b * b * a * a * a)
    + (288 / 7741440 : 𝕂) • (b * a * a * b * b * a * b * a)
    + (-48 / 7741440 : 𝕂) • (b * a * a * b * b * b * a * a)
    + (240 / 7741440 : 𝕂) • (b * a * a * b * b * b * b * a)
    + (30 / 7741440 : 𝕂) • (b * a * b * a * a * a * a * a)
    + (-192 / 7741440 : 𝕂) • (b * a * b * a * a * a * b * a)
    + (144 / 7741440 : 𝕂) • (b * a * b * a * a * b * a * a)
    + (288 / 7741440 : 𝕂) • (b * a * b * a * a * b * b * a)
    + (144 / 7741440 : 𝕂) • (b * a * b * a * b * a * a * a)
    + (-1728 / 7741440 : 𝕂) • (b * a * b * a * b * a * b * a)
    + (288 / 7741440 : 𝕂) • (b * a * b * a * b * b * a * a)
    + (-768 / 7741440 : 𝕂) • (b * a * b * a * b * b * b * a)
    + (-24 / 7741440 : 𝕂) • (b * a * b * b * a * a * a * a)
    + (288 / 7741440 : 𝕂) • (b * a * b * b * a * a * b * a)
    + (288 / 7741440 : 𝕂) • (b * a * b * b * a * b * a * a)
    + (576 / 7741440 : 𝕂) • (b * a * b * b * a * b * b * a)
    + (-48 / 7741440 : 𝕂) • (b * a * b * b * b * a * a * a)
    + (-768 / 7741440 : 𝕂) • (b * a * b * b * b * a * b * a)
    + (240 / 7741440 : 𝕂) • (b * a * b * b * b * b * a * a)
    + (-192 / 7741440 : 𝕂) • (b * a * b * b * b * b * b * a)
    + (-12 / 7741440 : 𝕂) • (b * b * a * a * a * a * a * a)
    + (60 / 7741440 : 𝕂) • (b * b * a * a * a * a * b * a)
    + (-24 / 7741440 : 𝕂) • (b * b * a * a * a * b * a * a)
    + (-48 / 7741440 : 𝕂) • (b * b * a * a * a * b * b * a)
    + (-108 / 7741440 : 𝕂) • (b * b * a * a * b * a * a * a)
    + (288 / 7741440 : 𝕂) • (b * b * a * a * b * a * b * a)
    + (-216 / 7741440 : 𝕂) • (b * b * a * a * b * b * a * a)
    + (-96 / 7741440 : 𝕂) • (b * b * a * a * b * b * b * a)
    + (-24 / 7741440 : 𝕂) • (b * b * a * b * a * a * a * a)
    + (288 / 7741440 : 𝕂) • (b * b * a * b * a * a * b * a)
    + (288 / 7741440 : 𝕂) • (b * b * a * b * a * b * a * a)
    + (576 / 7741440 : 𝕂) • (b * b * a * b * a * b * b * a)
    + (-216 / 7741440 : 𝕂) • (b * b * a * b * b * a * a * a)
    + (576 / 7741440 : 𝕂) • (b * b * a * b * b * a * b * a)
    + (-96 / 7741440 : 𝕂) • (b * b * a * b * b * b * a * a)
    + (480 / 7741440 : 𝕂) • (b * b * a * b * b * b * b * a)
    + (32 / 7741440 : 𝕂) • (b * b * b * a * a * a * a * a)
    + (-160 / 7741440 : 𝕂) • (b * b * b * a * a * a * b * a)
    + (-48 / 7741440 : 𝕂) • (b * b * b * a * a * b * a * a)
    + (-96 / 7741440 : 𝕂) • (b * b * b * a * a * b * b * a)
    + (-48 / 7741440 : 𝕂) • (b * b * b * a * b * a * a * a)
    + (-768 / 7741440 : 𝕂) • (b * b * b * a * b * a * b * a)
    + (-96 / 7741440 : 𝕂) • (b * b * b * a * b * b * a * a)
    + (-640 / 7741440 : 𝕂) • (b * b * b * a * b * b * b * a)
    + (64 / 7741440 : 𝕂) • (b * b * b * b * a * a * a * a)
    + (240 / 7741440 : 𝕂) • (b * b * b * b * a * a * b * a)
    + (240 / 7741440 : 𝕂) • (b * b * b * b * a * b * a * a)
    + (480 / 7741440 : 𝕂) • (b * b * b * b * a * b * b * a)
    + (-96 / 7741440 : 𝕂) • (b * b * b * b * b * a * a * a)
    + (-192 / 7741440 : 𝕂) • (b * b * b * b * b * a * b * a)
    + (32 / 7741440 : 𝕂) • (b * b * b * b * b * b * a * a)
    := by
  unfold bch_septic_term
  simp only [smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
  match_scalars <;> ring

/-! ### Phase C-septic: combined deg-8 perturbation polynomial

CAS-derived: bch(z, ½a)_d8 = 0 (palindromic vanishing), so the deg-8
contributions cancel as a polynomial identity in {a, b}:

    C_8(½a, b) + ½·[C_7(½a, b), ½a] + (deg-8 perturbation poly) + C_8(½a+b, ½a) = 0.

The 'deg-8 perturbation poly' has 182 non-zero words
(LCM 15482880, Σ|num|/LCM ≈ 0.0126). It captures the COMBINED
perturbation of C_k(z, ½a) for k = 3..7 at deg 8 in {a, b} (linear-in-V_k for
various k, quadratic-in-V₂, cubic-in-V₂, etc.) -/

noncomputable def septic_d8_perturbation_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-49 / 15482880 : 𝕂) • (a * a * a * a * a * a * a * b)
  + (343 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * a)
  + (278 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * b)
  + (-1029 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * a)
  + (-1038 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * b)
  + (-630 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * a)
  + (-580 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * b)
  + (1715 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * a)
  + (1650 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * b)
  + (1890 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * a)
  + (1492 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * b)
  + (630 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * a)
  + (708 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * b)
  + (700 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * a)
  + (672 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * b)
  + (-1715 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * a)
  + (-1780 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * b)
  + (-1260 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * a)
  + (-720 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * b)
  + (-2520 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * a)
  + (-2848 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * b)
  + (-1680 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * a)
  + (-1456 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * b)
  + (-104 / 15482880 : 𝕂) • (a * a * a * b * b * a * a * b)
  + (224 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * a)
  + (112 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * b)
  + (-672 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * a)
  + (-896 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * b)
  + (-448 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * a)
  + (-352 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * b)
  + (1029 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * a)
  + (1020 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * b)
  + (1260 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * a)
  + (232 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * b)
  + (1072 / 15482880 : 𝕂) • (a * a * b * a * a * b * a * b)
  + (392 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * a)
  + (-112 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * b)
  + (2520 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * a)
  + (2192 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * b)
  + (2016 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * a)
  + (1792 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * b)
  + (1120 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * a)
  + (1792 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * b)
  + (1008 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * a)
  + (992 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * b)
  + (-630 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * a)
  + (-552 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * b)
  + (-224 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * a)
  + (-784 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * b)
  + (-1120 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * a)
  + (-448 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * b)
  + (-112 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * a)
  + (-800 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * b)
  + (672 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * a)
  + (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * b)
  + (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * a)
  + (320 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * b)
  + (320 / 15482880 : 𝕂) • (a * a * b * b * b * b * a * b)
  + (224 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * a)
  + (64 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * b)
  + (-343 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * a)
  + (-408 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * b)
  + (736 / 15482880 : 𝕂) • (a * b * a * a * a * a * b * b)
  + (-1260 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * a)
  + (-2624 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * b)
  + (-784 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * a)
  + (-1120 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * b)
  + (1260 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * a)
  + (2304 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * b)
  + (1120 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * a)
  + (2352 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * b)
  + (224 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * a)
  + (672 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * b)
  + (560 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * a)
  + (768 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * b)
  + (-1890 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * a)
  + (-2624 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * b)
  + (-1120 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * a)
  + (112 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * b)
  + (-2016 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * a)
  + (-6272 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * b)
  + (-2240 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * a)
  + (-2368 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * b)
  + (-224 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * a)
  + (672 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * b)
  + (1440 / 15482880 : 𝕂) • (a * b * a * b * b * a * b * b)
  + (-448 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * a)
  + (-1920 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * b)
  + (-672 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * a)
  + (-384 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * b)
  + (630 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * a)
  + (736 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * b)
  + (784 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * a)
  + (448 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * b)
  + (-392 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * a)
  + (112 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * b)
  + (-352 / 15482880 : 𝕂) • (a * b * b * a * a * b * b * b)
  + (1680 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * a)
  + (2352 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * b)
  + (2240 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * a)
  + (2112 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * b)
  + (112 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * a)
  + (1440 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * b)
  + (1120 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * a)
  + (960 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * b)
  + (-700 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * a)
  + (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * b)
  + (-560 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * a)
  + (-352 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * b)
  + (-1008 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * a)
  + (-2368 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * b)
  + (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * a)
  + (-1280 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * b)
  + (448 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * a)
  + (768 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * b)
  + (672 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * a)
  + (960 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * b)
  + (-224 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * a)
  + (-384 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * b)
  + (49 / 15482880 : 𝕂) • (b * a * a * a * a * a * a * a)
  + (408 / 15482880 : 𝕂) • (b * a * a * a * a * a * b * a)
  + (-1020 / 15482880 : 𝕂) • (b * a * a * a * a * b * a * a)
  + (-736 / 15482880 : 𝕂) • (b * a * a * a * a * b * b * a)
  + (1780 / 15482880 : 𝕂) • (b * a * a * a * b * a * a * a)
  + (2624 / 15482880 : 𝕂) • (b * a * a * a * b * a * b * a)
  + (552 / 15482880 : 𝕂) • (b * a * a * a * b * b * a * a)
  + (1120 / 15482880 : 𝕂) • (b * a * a * a * b * b * b * a)
  + (-1650 / 15482880 : 𝕂) • (b * a * a * b * a * a * a * a)
  + (-2304 / 15482880 : 𝕂) • (b * a * a * b * a * a * b * a)
  + (-2192 / 15482880 : 𝕂) • (b * a * a * b * a * b * a * a)
  + (-2352 / 15482880 : 𝕂) • (b * a * a * b * a * b * b * a)
  + (104 / 15482880 : 𝕂) • (b * a * a * b * b * a * a * a)
  + (-672 / 15482880 : 𝕂) • (b * a * a * b * b * a * b * a)
  + (-448 / 15482880 : 𝕂) • (b * a * a * b * b * b * a * a)
  + (-768 / 15482880 : 𝕂) • (b * a * a * b * b * b * b * a)
  + (1038 / 15482880 : 𝕂) • (b * a * b * a * a * a * a * a)
  + (2624 / 15482880 : 𝕂) • (b * a * b * a * a * a * b * a)
  + (-1072 / 15482880 : 𝕂) • (b * a * b * a * a * b * a * a)
  + (-112 / 15482880 : 𝕂) • (b * a * b * a * a * b * b * a)
  + (2848 / 15482880 : 𝕂) • (b * a * b * a * b * a * a * a)
  + (6272 / 15482880 : 𝕂) • (b * a * b * a * b * a * b * a)
  + (448 / 15482880 : 𝕂) • (b * a * b * a * b * b * a * a)
  + (2368 / 15482880 : 𝕂) • (b * a * b * a * b * b * b * a)
  + (-708 / 15482880 : 𝕂) • (b * a * b * b * a * a * a * a)
  + (-672 / 15482880 : 𝕂) • (b * a * b * b * a * a * b * a)
  + (-1792 / 15482880 : 𝕂) • (b * a * b * b * a * b * a * a)
  + (-1440 / 15482880 : 𝕂) • (b * a * b * b * a * b * b * a)
  + (896 / 15482880 : 𝕂) • (b * a * b * b * b * a * a * a)
  + (1920 / 15482880 : 𝕂) • (b * a * b * b * b * a * b * a)
  + (-320 / 15482880 : 𝕂) • (b * a * b * b * b * b * a * a)
  + (384 / 15482880 : 𝕂) • (b * a * b * b * b * b * b * a)
  + (-278 / 15482880 : 𝕂) • (b * b * a * a * a * a * a * a)
  + (-736 / 15482880 : 𝕂) • (b * b * a * a * a * a * b * a)
  + (-232 / 15482880 : 𝕂) • (b * b * a * a * a * b * a * a)
  + (-448 / 15482880 : 𝕂) • (b * b * a * a * a * b * b * a)
  + (720 / 15482880 : 𝕂) • (b * b * a * a * b * a * a * a)
  + (-112 / 15482880 : 𝕂) • (b * b * a * a * b * a * b * a)
  + (784 / 15482880 : 𝕂) • (b * b * a * a * b * b * a * a)
  + (352 / 15482880 : 𝕂) • (b * b * a * a * b * b * b * a)
  + (-1492 / 15482880 : 𝕂) • (b * b * a * b * a * a * a * a)
  + (-2352 / 15482880 : 𝕂) • (b * b * a * b * a * a * b * a)
  + (-1792 / 15482880 : 𝕂) • (b * b * a * b * a * b * a * a)
  + (-2112 / 15482880 : 𝕂) • (b * b * a * b * a * b * b * a)
  + (-112 / 15482880 : 𝕂) • (b * b * a * b * b * a * a * a)
  + (-1440 / 15482880 : 𝕂) • (b * b * a * b * b * a * b * a)
  + (-320 / 15482880 : 𝕂) • (b * b * a * b * b * b * a * a)
  + (-960 / 15482880 : 𝕂) • (b * b * a * b * b * b * b * a)
  + (580 / 15482880 : 𝕂) • (b * b * b * a * a * a * a * a)
  + (1120 / 15482880 : 𝕂) • (b * b * b * a * a * a * b * a)
  + (112 / 15482880 : 𝕂) • (b * b * b * a * a * b * a * a)
  + (352 / 15482880 : 𝕂) • (b * b * b * a * a * b * b * a)
  + (1456 / 15482880 : 𝕂) • (b * b * b * a * b * a * a * a)
  + (2368 / 15482880 : 𝕂) • (b * b * b * a * b * a * b * a)
  + (800 / 15482880 : 𝕂) • (b * b * b * a * b * b * a * a)
  + (1280 / 15482880 : 𝕂) • (b * b * b * a * b * b * b * a)
  + (-672 / 15482880 : 𝕂) • (b * b * b * b * a * a * a * a)
  + (-768 / 15482880 : 𝕂) • (b * b * b * b * a * a * b * a)
  + (-992 / 15482880 : 𝕂) • (b * b * b * b * a * b * a * a)
  + (-960 / 15482880 : 𝕂) • (b * b * b * b * a * b * b * a)
  + (352 / 15482880 : 𝕂) • (b * b * b * b * b * a * a * a)
  + (384 / 15482880 : 𝕂) • (b * b * b * b * b * a * b * a)
  + (-64 / 15482880 : 𝕂) • (b * b * b * b * b * b * a * a)

/-- **Phase C-septic deg-8 cancellation identity (polynomial form)**:

  septic_d8_perturbation_poly(a, b)
  + bch_octic_term(½a, b)
  + ½·[bch_septic_term(½a, b), ½a]
  + bch_octic_term(½a+b, ½a)
  = 0.

This is a pure polynomial identity in {a, b}. Both sides are deg-8
polynomials with rational scalars; after expansion the sum cancels
identically.

CAS-derived (`scripts/gen_septic_d8_perturbation_poly.py`): the
perturbation poly was DEFINED as the negative of the other three
summands' polynomial forms, so the identity is structurally trivial
once the polynomial forms are matched via the sub-lemmas
`C8_inner_eq`, `C8_static_eq`, `half_C7_bracket_eq`.

Equivalent to bch(z, ½a)_d8 = 0 by palindromic vanishing of even
degrees in `log(exp(½a)·exp(b)·exp(½a))`, where z = bch(½a, b).

Deg-8 polynomial-form analog of the Phase C-quintic identity
`symmetric_bch_quintic_deg6_cancellation_pure_identity` at one
degree higher. Note: this form does NOT yet decompose the
perturbation poly into commutator/Lie expressions (ΔC_k operators);
that structural decomposition is left for a future session.
(Section-level `maxHeartbeats 64000000` covers this proof.) -/
theorem septic_d8_cancellation_poly_form
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    septic_d8_perturbation_poly 𝕂 a b +
      bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b +
      (2 : 𝕂)⁻¹ • (bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                    ((2 : 𝕂)⁻¹ • a) * bch_septic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) +
      bch_octic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) = 0 := by
  unfold septic_d8_perturbation_poly bch_octic_term bch_septic_term
  simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
  match_scalars <;> ring

/-! ## Norm bound: `‖septic_d8_perturbation_poly(a, b)‖ ≤ (‖a‖+‖b‖)⁸`

182 explicit deg-8 terms, max |numerator| = 6272, LCM = 15482880.
Uses the **split-half** Finset.sum approach: the 182-term def is split
into two 91-term halves at definition time, each provable via the
Finset.sum_range_succ pattern (which works reliably at ≤124 terms but
hits a simp recursion limit at 182). The two halves are combined via
`abel` and triangle inequality.

Combined bound: Σ ≤ 182·6272/15482880 = 1141504/15482880 ≈ 0.0737 ≤ 1, so `‖d8_perturbation‖ ≤ s⁸`.
(Actual Σ|num|/15482880 ≈ 0.0126.)
-/

-- Per-Nat-index family for the first half of `septic_d8_perturbation_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def septicD8FirstTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-49 / 15482880 : 𝕂) • (a * a * a * a * a * a * a * b)
  | 1 => (343 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * a)
  | 2 => (278 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * b)
  | 3 => (-1029 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * a)
  | 4 => (-1038 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * b)
  | 5 => (-630 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * a)
  | 6 => (-580 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * b)
  | 7 => (1715 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * a)
  | 8 => (1650 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * b)
  | 9 => (1890 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * a)
  | 10 => (1492 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * b)
  | 11 => (630 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * a)
  | 12 => (708 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * b)
  | 13 => (700 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * a)
  | 14 => (672 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * b)
  | 15 => (-1715 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * a)
  | 16 => (-1780 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * b)
  | 17 => (-1260 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * a)
  | 18 => (-720 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * b)
  | 19 => (-2520 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * a)
  | 20 => (-2848 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * b)
  | 21 => (-1680 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * a)
  | 22 => (-1456 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * b)
  | 23 => (-104 / 15482880 : 𝕂) • (a * a * a * b * b * a * a * b)
  | 24 => (224 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * a)
  | 25 => (112 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * b)
  | 26 => (-672 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * a)
  | 27 => (-896 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * b)
  | 28 => (-448 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * a)
  | 29 => (-352 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * b)
  | 30 => (1029 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * a)
  | 31 => (1020 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * b)
  | 32 => (1260 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * a)
  | 33 => (232 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * b)
  | 34 => (1072 / 15482880 : 𝕂) • (a * a * b * a * a * b * a * b)
  | 35 => (392 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * a)
  | 36 => (-112 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * b)
  | 37 => (2520 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * a)
  | 38 => (2192 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * b)
  | 39 => (2016 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * a)
  | 40 => (1792 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * b)
  | 41 => (1120 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * a)
  | 42 => (1792 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * b)
  | 43 => (1008 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * a)
  | 44 => (992 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * b)
  | 45 => (-630 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * a)
  | 46 => (-552 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * b)
  | 47 => (-224 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * a)
  | 48 => (-784 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * b)
  | 49 => (-1120 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * a)
  | 50 => (-448 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * b)
  | 51 => (-112 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * a)
  | 52 => (-800 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * b)
  | 53 => (672 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * a)
  | 54 => (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * b)
  | 55 => (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * a)
  | 56 => (320 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * b)
  | 57 => (320 / 15482880 : 𝕂) • (a * a * b * b * b * b * a * b)
  | 58 => (224 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * a)
  | 59 => (64 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * b)
  | 60 => (-343 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * a)
  | 61 => (-408 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * b)
  | 62 => (736 / 15482880 : 𝕂) • (a * b * a * a * a * a * b * b)
  | 63 => (-1260 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * a)
  | 64 => (-2624 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * b)
  | 65 => (-784 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * a)
  | 66 => (-1120 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * b)
  | 67 => (1260 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * a)
  | 68 => (2304 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * b)
  | 69 => (1120 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * a)
  | 70 => (2352 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * b)
  | 71 => (224 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * a)
  | 72 => (672 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * b)
  | 73 => (560 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * a)
  | 74 => (768 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * b)
  | 75 => (-1890 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * a)
  | 76 => (-2624 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * b)
  | 77 => (-1120 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * a)
  | 78 => (112 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * b)
  | 79 => (-2016 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * a)
  | 80 => (-6272 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * b)
  | 81 => (-2240 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * a)
  | 82 => (-2368 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * b)
  | 83 => (-224 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * a)
  | 84 => (672 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * b)
  | 85 => (1440 / 15482880 : 𝕂) • (a * b * a * b * b * a * b * b)
  | 86 => (-448 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * a)
  | 87 => (-1920 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * b)
  | 88 => (-672 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * a)
  | 89 => (-384 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * b)
  | 90 => (630 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * a)
  | _ => 0

/-- `Fin 91`-indexed wrapper. -/
noncomputable def septicD8FirstTerm (a b : 𝔸) (i : Fin 91) : 𝔸 :=
  septicD8FirstTermN (𝕂 := 𝕂) a b i.val

-- The explicit first-half sum equals the Finset.sum form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septicD8First_explicit_eq_sum (a b : 𝔸) :
    (-49 / 15482880 : 𝕂) • (a * a * a * a * a * a * a * b) +
      (343 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * a) +
      (278 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * b) +
      (-1029 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * a) +
      (-1038 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * b) +
      (-630 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * a) +
      (-580 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * b) +
      (1715 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * a) +
      (1650 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * b) +
      (1890 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * a) +
      (1492 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * b) +
      (630 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * a) +
      (708 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * b) +
      (700 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * a) +
      (672 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * b) +
      (-1715 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * a) +
      (-1780 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * b) +
      (-1260 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * a) +
      (-720 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * b) +
      (-2520 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * a) +
      (-2848 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * b) +
      (-1680 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * a) +
      (-1456 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * b) +
      (-104 / 15482880 : 𝕂) • (a * a * a * b * b * a * a * b) +
      (224 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * a) +
      (112 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * b) +
      (-672 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * a) +
      (-896 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * b) +
      (-448 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * a) +
      (-352 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * b) +
      (1029 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * a) +
      (1020 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * b) +
      (1260 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * a) +
      (232 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * b) +
      (1072 / 15482880 : 𝕂) • (a * a * b * a * a * b * a * b) +
      (392 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * a) +
      (-112 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * b) +
      (2520 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * a) +
      (2192 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * b) +
      (2016 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * a) +
      (1792 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * b) +
      (1120 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * a) +
      (1792 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * b) +
      (1008 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * a) +
      (992 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * b) +
      (-630 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * a) +
      (-552 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * b) +
      (-224 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * a) +
      (-784 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * b) +
      (-1120 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * a) +
      (-448 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * b) +
      (-112 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * a) +
      (-800 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * b) +
      (672 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * a) +
      (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * b) +
      (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * a) +
      (320 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * b) +
      (320 / 15482880 : 𝕂) • (a * a * b * b * b * b * a * b) +
      (224 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * a) +
      (64 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * b) +
      (-343 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * a) +
      (-408 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * b) +
      (736 / 15482880 : 𝕂) • (a * b * a * a * a * a * b * b) +
      (-1260 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * a) +
      (-2624 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * b) +
      (-784 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * a) +
      (-1120 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * b) +
      (1260 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * a) +
      (2304 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * b) +
      (1120 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * a) +
      (2352 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * b) +
      (224 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * a) +
      (672 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * b) +
      (560 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * a) +
      (768 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * b) +
      (-1890 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * a) +
      (-2624 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * b) +
      (-1120 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * a) +
      (112 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * b) +
      (-2016 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * a) +
      (-6272 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * b) +
      (-2240 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * a) +
      (-2368 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * b) +
      (-224 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * a) +
      (672 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * b) +
      (1440 / 15482880 : 𝕂) • (a * b * a * b * b * a * b * b) +
      (-448 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * a) +
      (-1920 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * b) +
      (-672 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * a) +
      (-384 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * b) +
      (630 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * a) =
      ∑ i : Fin 91, septicD8FirstTerm (𝕂 := 𝕂) a b i := by
  unfold septicD8FirstTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => septicD8FirstTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    septicD8FirstTermN, zero_add]

-- Per-index uniform bound: `‖septicD8FirstTerm a b i‖ ≤ (6272/15482880) · s^8`
set_option maxHeartbeats 8000000 in
lemma septicD8FirstTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 91, ‖septicD8FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (6272 / 15482880 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-49 / 15482880 : 𝕂) • (a * a * a * a * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-49 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a a b s ha ha ha ha ha ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(343 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (343 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b a s ha ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(278 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (278 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b b s ha ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-1029 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1029 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a a s ha ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-1038 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1038 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a b s ha ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-630 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-630 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b a s ha ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-580 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-580 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b b s ha ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(1715 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1715 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a a s ha ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(1650 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1650 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a b s ha ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(1890 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1890 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b a s ha ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(1492 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1492 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b b s ha ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(630 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (630 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a a s ha ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(708 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (708 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a b s ha ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(700 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (700 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b a s ha ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(672 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b b s ha ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-1715 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1715 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a a s ha ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-1780 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1780 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a b s ha ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-1260 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1260 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b a s ha ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-720 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-720 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b b s ha ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-2520 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2520 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a a s ha ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-2848 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2848 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a b s ha ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-1680 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1680 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b a s ha ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-1456 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1456 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b b s ha ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-104 / 15482880 : 𝕂) • (a * a * a * b * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-104 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a b s ha ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(224 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b a s ha ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(112 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b b s ha ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-672 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a a s ha ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-896 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-896 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a b s ha ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-448 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b a s ha ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-352 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b b s ha ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(1029 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1029 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a a s ha ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(1020 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1020 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a b s ha ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(1260 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1260 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b a s ha ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(232 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (232 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b b s ha ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(1072 / 15482880 : 𝕂) • (a * a * b * a * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1072 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a b s ha ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(392 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (392 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b a s ha ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-112 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b b s ha ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(2520 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2520 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a a s ha ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(2192 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2192 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a b s ha ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(2016 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2016 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b a s ha ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(1792 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1792 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b b s ha ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(1120 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a a s ha ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(1792 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1792 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a b s ha ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(1008 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1008 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b a s ha ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(992 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (992 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b b s ha ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-630 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-630 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a a s ha ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-552 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-552 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a b s ha ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-224 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b a s ha ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-784 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-784 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b b s ha ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-1120 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a a s ha ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-448 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a b s ha ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-112 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b a s ha ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-800 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-800 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b b s ha ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(672 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a a s ha ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(448 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a b s ha ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(448 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b a s ha ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(320 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (320 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b b s ha ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(320 / 15482880 : 𝕂) • (a * a * b * b * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (320 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a b s ha ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(224 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b a s ha ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(64 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (64 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b b s ha ha hb hb hb hb hb hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-343 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-343 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a a s ha hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-408 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-408 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a b s ha hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(736 / 15482880 : 𝕂) • (a * b * a * a * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (736 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b b s ha hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-1260 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1260 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a a s ha hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-2624 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2624 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a b s ha hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-784 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-784 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b a s ha hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(-1120 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b b s ha hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(1260 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1260 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a a s ha hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(2304 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2304 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a b s ha hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(1120 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b a s ha hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(2352 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b b s ha hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(224 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (224 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a a s ha hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(672 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a b s ha hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(560 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (560 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b a s ha hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(768 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (768 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b b s ha hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-1890 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1890 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a a s ha hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-2624 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2624 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a b s ha hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(-1120 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b a s ha hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(112 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b b s ha hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(-2016 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2016 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a a s ha hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(-6272 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-6272 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a b s ha hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-2240 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2240 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b a s ha hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-2368 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2368 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b b s ha hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(-224 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a a s ha hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(672 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a b s ha hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(1440 / 15482880 : 𝕂) • (a * b * a * b * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1440 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b b s ha hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(-448 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a a s ha hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-1920 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1920 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a b s ha hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(-672 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b a s ha hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(-384 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-384 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b b s ha hb ha hb hb hb hb hb (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(630 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (630 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a a s ha hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨_ + 91, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the first half (Finset.sum form).
theorem norm_septicD8FirstSum_le (a b : 𝔸) :
    ‖∑ i : Fin 91, septicD8FirstTerm (𝕂 := 𝕂) a b i‖ ≤ (91 * 6272 / 15482880 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 91, septicD8FirstTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 91, ‖septicD8FirstTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 91, (6272 / 15482880 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => septicD8FirstTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 91 * ((6272 / 15482880 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (91 * 6272 / 15482880 : ℝ) * s^8 := by ring

-- Per-Nat-index family for the second half of `septic_d8_perturbation_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def septicD8SecondTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (736 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * b)
  | 1 => (784 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * a)
  | 2 => (448 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * b)
  | 3 => (-392 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * a)
  | 4 => (112 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * b)
  | 5 => (-352 / 15482880 : 𝕂) • (a * b * b * a * a * b * b * b)
  | 6 => (1680 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * a)
  | 7 => (2352 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * b)
  | 8 => (2240 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * a)
  | 9 => (2112 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * b)
  | 10 => (112 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * a)
  | 11 => (1440 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * b)
  | 12 => (1120 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * a)
  | 13 => (960 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * b)
  | 14 => (-700 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * a)
  | 15 => (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * b)
  | 16 => (-560 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * a)
  | 17 => (-352 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * b)
  | 18 => (-1008 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * a)
  | 19 => (-2368 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * b)
  | 20 => (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * a)
  | 21 => (-1280 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * b)
  | 22 => (448 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * a)
  | 23 => (768 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * b)
  | 24 => (672 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * a)
  | 25 => (960 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * b)
  | 26 => (-224 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * a)
  | 27 => (-384 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * b)
  | 28 => (49 / 15482880 : 𝕂) • (b * a * a * a * a * a * a * a)
  | 29 => (408 / 15482880 : 𝕂) • (b * a * a * a * a * a * b * a)
  | 30 => (-1020 / 15482880 : 𝕂) • (b * a * a * a * a * b * a * a)
  | 31 => (-736 / 15482880 : 𝕂) • (b * a * a * a * a * b * b * a)
  | 32 => (1780 / 15482880 : 𝕂) • (b * a * a * a * b * a * a * a)
  | 33 => (2624 / 15482880 : 𝕂) • (b * a * a * a * b * a * b * a)
  | 34 => (552 / 15482880 : 𝕂) • (b * a * a * a * b * b * a * a)
  | 35 => (1120 / 15482880 : 𝕂) • (b * a * a * a * b * b * b * a)
  | 36 => (-1650 / 15482880 : 𝕂) • (b * a * a * b * a * a * a * a)
  | 37 => (-2304 / 15482880 : 𝕂) • (b * a * a * b * a * a * b * a)
  | 38 => (-2192 / 15482880 : 𝕂) • (b * a * a * b * a * b * a * a)
  | 39 => (-2352 / 15482880 : 𝕂) • (b * a * a * b * a * b * b * a)
  | 40 => (104 / 15482880 : 𝕂) • (b * a * a * b * b * a * a * a)
  | 41 => (-672 / 15482880 : 𝕂) • (b * a * a * b * b * a * b * a)
  | 42 => (-448 / 15482880 : 𝕂) • (b * a * a * b * b * b * a * a)
  | 43 => (-768 / 15482880 : 𝕂) • (b * a * a * b * b * b * b * a)
  | 44 => (1038 / 15482880 : 𝕂) • (b * a * b * a * a * a * a * a)
  | 45 => (2624 / 15482880 : 𝕂) • (b * a * b * a * a * a * b * a)
  | 46 => (-1072 / 15482880 : 𝕂) • (b * a * b * a * a * b * a * a)
  | 47 => (-112 / 15482880 : 𝕂) • (b * a * b * a * a * b * b * a)
  | 48 => (2848 / 15482880 : 𝕂) • (b * a * b * a * b * a * a * a)
  | 49 => (6272 / 15482880 : 𝕂) • (b * a * b * a * b * a * b * a)
  | 50 => (448 / 15482880 : 𝕂) • (b * a * b * a * b * b * a * a)
  | 51 => (2368 / 15482880 : 𝕂) • (b * a * b * a * b * b * b * a)
  | 52 => (-708 / 15482880 : 𝕂) • (b * a * b * b * a * a * a * a)
  | 53 => (-672 / 15482880 : 𝕂) • (b * a * b * b * a * a * b * a)
  | 54 => (-1792 / 15482880 : 𝕂) • (b * a * b * b * a * b * a * a)
  | 55 => (-1440 / 15482880 : 𝕂) • (b * a * b * b * a * b * b * a)
  | 56 => (896 / 15482880 : 𝕂) • (b * a * b * b * b * a * a * a)
  | 57 => (1920 / 15482880 : 𝕂) • (b * a * b * b * b * a * b * a)
  | 58 => (-320 / 15482880 : 𝕂) • (b * a * b * b * b * b * a * a)
  | 59 => (384 / 15482880 : 𝕂) • (b * a * b * b * b * b * b * a)
  | 60 => (-278 / 15482880 : 𝕂) • (b * b * a * a * a * a * a * a)
  | 61 => (-736 / 15482880 : 𝕂) • (b * b * a * a * a * a * b * a)
  | 62 => (-232 / 15482880 : 𝕂) • (b * b * a * a * a * b * a * a)
  | 63 => (-448 / 15482880 : 𝕂) • (b * b * a * a * a * b * b * a)
  | 64 => (720 / 15482880 : 𝕂) • (b * b * a * a * b * a * a * a)
  | 65 => (-112 / 15482880 : 𝕂) • (b * b * a * a * b * a * b * a)
  | 66 => (784 / 15482880 : 𝕂) • (b * b * a * a * b * b * a * a)
  | 67 => (352 / 15482880 : 𝕂) • (b * b * a * a * b * b * b * a)
  | 68 => (-1492 / 15482880 : 𝕂) • (b * b * a * b * a * a * a * a)
  | 69 => (-2352 / 15482880 : 𝕂) • (b * b * a * b * a * a * b * a)
  | 70 => (-1792 / 15482880 : 𝕂) • (b * b * a * b * a * b * a * a)
  | 71 => (-2112 / 15482880 : 𝕂) • (b * b * a * b * a * b * b * a)
  | 72 => (-112 / 15482880 : 𝕂) • (b * b * a * b * b * a * a * a)
  | 73 => (-1440 / 15482880 : 𝕂) • (b * b * a * b * b * a * b * a)
  | 74 => (-320 / 15482880 : 𝕂) • (b * b * a * b * b * b * a * a)
  | 75 => (-960 / 15482880 : 𝕂) • (b * b * a * b * b * b * b * a)
  | 76 => (580 / 15482880 : 𝕂) • (b * b * b * a * a * a * a * a)
  | 77 => (1120 / 15482880 : 𝕂) • (b * b * b * a * a * a * b * a)
  | 78 => (112 / 15482880 : 𝕂) • (b * b * b * a * a * b * a * a)
  | 79 => (352 / 15482880 : 𝕂) • (b * b * b * a * a * b * b * a)
  | 80 => (1456 / 15482880 : 𝕂) • (b * b * b * a * b * a * a * a)
  | 81 => (2368 / 15482880 : 𝕂) • (b * b * b * a * b * a * b * a)
  | 82 => (800 / 15482880 : 𝕂) • (b * b * b * a * b * b * a * a)
  | 83 => (1280 / 15482880 : 𝕂) • (b * b * b * a * b * b * b * a)
  | 84 => (-672 / 15482880 : 𝕂) • (b * b * b * b * a * a * a * a)
  | 85 => (-768 / 15482880 : 𝕂) • (b * b * b * b * a * a * b * a)
  | 86 => (-992 / 15482880 : 𝕂) • (b * b * b * b * a * b * a * a)
  | 87 => (-960 / 15482880 : 𝕂) • (b * b * b * b * a * b * b * a)
  | 88 => (352 / 15482880 : 𝕂) • (b * b * b * b * b * a * a * a)
  | 89 => (384 / 15482880 : 𝕂) • (b * b * b * b * b * a * b * a)
  | 90 => (-64 / 15482880 : 𝕂) • (b * b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 91`-indexed wrapper. -/
noncomputable def septicD8SecondTerm (a b : 𝔸) (i : Fin 91) : 𝔸 :=
  septicD8SecondTermN (𝕂 := 𝕂) a b i.val

-- The explicit second-half sum equals the Finset.sum form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septicD8Second_explicit_eq_sum (a b : 𝔸) :
    (736 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * b) +
      (784 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * a) +
      (448 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * b) +
      (-392 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * a) +
      (112 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * b) +
      (-352 / 15482880 : 𝕂) • (a * b * b * a * a * b * b * b) +
      (1680 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * a) +
      (2352 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * b) +
      (2240 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * a) +
      (2112 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * b) +
      (112 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * a) +
      (1440 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * b) +
      (1120 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * a) +
      (960 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * b) +
      (-700 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * a) +
      (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * b) +
      (-560 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * a) +
      (-352 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * b) +
      (-1008 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * a) +
      (-2368 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * b) +
      (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * a) +
      (-1280 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * b) +
      (448 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * a) +
      (768 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * b) +
      (672 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * a) +
      (960 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * b) +
      (-224 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * a) +
      (-384 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * b) +
      (49 / 15482880 : 𝕂) • (b * a * a * a * a * a * a * a) +
      (408 / 15482880 : 𝕂) • (b * a * a * a * a * a * b * a) +
      (-1020 / 15482880 : 𝕂) • (b * a * a * a * a * b * a * a) +
      (-736 / 15482880 : 𝕂) • (b * a * a * a * a * b * b * a) +
      (1780 / 15482880 : 𝕂) • (b * a * a * a * b * a * a * a) +
      (2624 / 15482880 : 𝕂) • (b * a * a * a * b * a * b * a) +
      (552 / 15482880 : 𝕂) • (b * a * a * a * b * b * a * a) +
      (1120 / 15482880 : 𝕂) • (b * a * a * a * b * b * b * a) +
      (-1650 / 15482880 : 𝕂) • (b * a * a * b * a * a * a * a) +
      (-2304 / 15482880 : 𝕂) • (b * a * a * b * a * a * b * a) +
      (-2192 / 15482880 : 𝕂) • (b * a * a * b * a * b * a * a) +
      (-2352 / 15482880 : 𝕂) • (b * a * a * b * a * b * b * a) +
      (104 / 15482880 : 𝕂) • (b * a * a * b * b * a * a * a) +
      (-672 / 15482880 : 𝕂) • (b * a * a * b * b * a * b * a) +
      (-448 / 15482880 : 𝕂) • (b * a * a * b * b * b * a * a) +
      (-768 / 15482880 : 𝕂) • (b * a * a * b * b * b * b * a) +
      (1038 / 15482880 : 𝕂) • (b * a * b * a * a * a * a * a) +
      (2624 / 15482880 : 𝕂) • (b * a * b * a * a * a * b * a) +
      (-1072 / 15482880 : 𝕂) • (b * a * b * a * a * b * a * a) +
      (-112 / 15482880 : 𝕂) • (b * a * b * a * a * b * b * a) +
      (2848 / 15482880 : 𝕂) • (b * a * b * a * b * a * a * a) +
      (6272 / 15482880 : 𝕂) • (b * a * b * a * b * a * b * a) +
      (448 / 15482880 : 𝕂) • (b * a * b * a * b * b * a * a) +
      (2368 / 15482880 : 𝕂) • (b * a * b * a * b * b * b * a) +
      (-708 / 15482880 : 𝕂) • (b * a * b * b * a * a * a * a) +
      (-672 / 15482880 : 𝕂) • (b * a * b * b * a * a * b * a) +
      (-1792 / 15482880 : 𝕂) • (b * a * b * b * a * b * a * a) +
      (-1440 / 15482880 : 𝕂) • (b * a * b * b * a * b * b * a) +
      (896 / 15482880 : 𝕂) • (b * a * b * b * b * a * a * a) +
      (1920 / 15482880 : 𝕂) • (b * a * b * b * b * a * b * a) +
      (-320 / 15482880 : 𝕂) • (b * a * b * b * b * b * a * a) +
      (384 / 15482880 : 𝕂) • (b * a * b * b * b * b * b * a) +
      (-278 / 15482880 : 𝕂) • (b * b * a * a * a * a * a * a) +
      (-736 / 15482880 : 𝕂) • (b * b * a * a * a * a * b * a) +
      (-232 / 15482880 : 𝕂) • (b * b * a * a * a * b * a * a) +
      (-448 / 15482880 : 𝕂) • (b * b * a * a * a * b * b * a) +
      (720 / 15482880 : 𝕂) • (b * b * a * a * b * a * a * a) +
      (-112 / 15482880 : 𝕂) • (b * b * a * a * b * a * b * a) +
      (784 / 15482880 : 𝕂) • (b * b * a * a * b * b * a * a) +
      (352 / 15482880 : 𝕂) • (b * b * a * a * b * b * b * a) +
      (-1492 / 15482880 : 𝕂) • (b * b * a * b * a * a * a * a) +
      (-2352 / 15482880 : 𝕂) • (b * b * a * b * a * a * b * a) +
      (-1792 / 15482880 : 𝕂) • (b * b * a * b * a * b * a * a) +
      (-2112 / 15482880 : 𝕂) • (b * b * a * b * a * b * b * a) +
      (-112 / 15482880 : 𝕂) • (b * b * a * b * b * a * a * a) +
      (-1440 / 15482880 : 𝕂) • (b * b * a * b * b * a * b * a) +
      (-320 / 15482880 : 𝕂) • (b * b * a * b * b * b * a * a) +
      (-960 / 15482880 : 𝕂) • (b * b * a * b * b * b * b * a) +
      (580 / 15482880 : 𝕂) • (b * b * b * a * a * a * a * a) +
      (1120 / 15482880 : 𝕂) • (b * b * b * a * a * a * b * a) +
      (112 / 15482880 : 𝕂) • (b * b * b * a * a * b * a * a) +
      (352 / 15482880 : 𝕂) • (b * b * b * a * a * b * b * a) +
      (1456 / 15482880 : 𝕂) • (b * b * b * a * b * a * a * a) +
      (2368 / 15482880 : 𝕂) • (b * b * b * a * b * a * b * a) +
      (800 / 15482880 : 𝕂) • (b * b * b * a * b * b * a * a) +
      (1280 / 15482880 : 𝕂) • (b * b * b * a * b * b * b * a) +
      (-672 / 15482880 : 𝕂) • (b * b * b * b * a * a * a * a) +
      (-768 / 15482880 : 𝕂) • (b * b * b * b * a * a * b * a) +
      (-992 / 15482880 : 𝕂) • (b * b * b * b * a * b * a * a) +
      (-960 / 15482880 : 𝕂) • (b * b * b * b * a * b * b * a) +
      (352 / 15482880 : 𝕂) • (b * b * b * b * b * a * a * a) +
      (384 / 15482880 : 𝕂) • (b * b * b * b * b * a * b * a) +
      (-64 / 15482880 : 𝕂) • (b * b * b * b * b * b * a * a) =
      ∑ i : Fin 91, septicD8SecondTerm (𝕂 := 𝕂) a b i := by
  unfold septicD8SecondTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => septicD8SecondTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    septicD8SecondTermN, zero_add]

-- Per-index uniform bound: `‖septicD8SecondTerm a b i‖ ≤ (6272/15482880) · s^8`
set_option maxHeartbeats 8000000 in
lemma septicD8SecondTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 91, ‖septicD8SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (6272 / 15482880 : ℝ) * s^8 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(736 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (736 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a b s ha hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(784 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (784 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b a s ha hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(448 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b b s ha hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-392 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-392 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a a s ha hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(112 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a b s ha hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-352 / 15482880 : 𝕂) • (a * b * b * a * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b b s ha hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(1680 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1680 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a a s ha hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(2352 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a b s ha hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(2240 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2240 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b a s ha hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(2112 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b b s ha hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(112 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a a s ha hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(1440 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1440 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a b s ha hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(1120 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b a s ha hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(960 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (960 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b b s ha hb hb ha hb hb hb hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-700 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-700 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a a s ha hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-1120 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a b s ha hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-560 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-560 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b a s ha hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-352 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b b s ha hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-1008 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1008 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a a s ha hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-2368 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2368 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a b s ha hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-1120 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b a s ha hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-1280 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1280 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b b s ha hb hb hb ha hb hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(448 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a a s ha hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(768 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (768 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a b s ha hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(672 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b a s ha hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(960 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (960 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b b s ha hb hb hb hb ha hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-224 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-224 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a a s ha hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-384 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * b)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-384 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a b s ha hb hb hb hb hb ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(49 / 15482880 : 𝕂) • (b * a * a * a * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (49 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a a a s hb ha ha ha ha ha ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(408 / 15482880 : 𝕂) • (b * a * a * a * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (408 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b a s hb ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-1020 / 15482880 : 𝕂) • (b * a * a * a * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1020 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a a s hb ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-736 / 15482880 : 𝕂) • (b * a * a * a * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-736 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b a s hb ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(1780 / 15482880 : 𝕂) • (b * a * a * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1780 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a a s hb ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(2624 / 15482880 : 𝕂) • (b * a * a * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2624 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b a s hb ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(552 / 15482880 : 𝕂) • (b * a * a * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (552 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a a s hb ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(1120 / 15482880 : 𝕂) • (b * a * a * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b a s hb ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-1650 / 15482880 : 𝕂) • (b * a * a * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1650 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a a s hb ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-2304 / 15482880 : 𝕂) • (b * a * a * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2304 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b a s hb ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-2192 / 15482880 : 𝕂) • (b * a * a * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2192 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a a s hb ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-2352 / 15482880 : 𝕂) • (b * a * a * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b a s hb ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(104 / 15482880 : 𝕂) • (b * a * a * b * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (104 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a a s hb ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-672 / 15482880 : 𝕂) • (b * a * a * b * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b a s hb ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-448 / 15482880 : 𝕂) • (b * a * a * b * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a a s hb ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-768 / 15482880 : 𝕂) • (b * a * a * b * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-768 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b a s hb ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(1038 / 15482880 : 𝕂) • (b * a * b * a * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1038 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a a s hb ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(2624 / 15482880 : 𝕂) • (b * a * b * a * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2624 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b a s hb ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-1072 / 15482880 : 𝕂) • (b * a * b * a * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1072 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a a s hb ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-112 / 15482880 : 𝕂) • (b * a * b * a * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b a s hb ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(2848 / 15482880 : 𝕂) • (b * a * b * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2848 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a a s hb ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(6272 / 15482880 : 𝕂) • (b * a * b * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (6272 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b a s hb ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(448 / 15482880 : 𝕂) • (b * a * b * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a a s hb ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(2368 / 15482880 : 𝕂) • (b * a * b * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2368 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b a s hb ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-708 / 15482880 : 𝕂) • (b * a * b * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-708 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a a s hb ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-672 / 15482880 : 𝕂) • (b * a * b * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b a s hb ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-1792 / 15482880 : 𝕂) • (b * a * b * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1792 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a a s hb ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-1440 / 15482880 : 𝕂) • (b * a * b * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1440 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b a s hb ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(896 / 15482880 : 𝕂) • (b * a * b * b * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (896 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a a s hb ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(1920 / 15482880 : 𝕂) • (b * a * b * b * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1920 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b a s hb ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-320 / 15482880 : 𝕂) • (b * a * b * b * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-320 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a a s hb ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(384 / 15482880 : 𝕂) • (b * a * b * b * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (384 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b b a s hb ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-278 / 15482880 : 𝕂) • (b * b * a * a * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-278 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a a s hb hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-736 / 15482880 : 𝕂) • (b * b * a * a * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-736 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b a s hb hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-232 / 15482880 : 𝕂) • (b * b * a * a * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-232 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a a s hb hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-448 / 15482880 : 𝕂) • (b * b * a * a * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-448 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b a s hb hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(720 / 15482880 : 𝕂) • (b * b * a * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (720 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a a s hb hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-112 / 15482880 : 𝕂) • (b * b * a * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b a s hb hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(784 / 15482880 : 𝕂) • (b * b * a * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (784 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a a s hb hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(352 / 15482880 : 𝕂) • (b * b * a * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b a s hb hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(-1492 / 15482880 : 𝕂) • (b * b * a * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1492 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a a s hb hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(-2352 / 15482880 : 𝕂) • (b * b * a * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b a s hb hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-1792 / 15482880 : 𝕂) • (b * b * a * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1792 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a a s hb hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-2112 / 15482880 : 𝕂) • (b * b * a * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-2112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b a s hb hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-112 / 15482880 : 𝕂) • (b * b * a * b * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a a s hb hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-1440 / 15482880 : 𝕂) • (b * b * a * b * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-1440 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b a s hb hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-320 / 15482880 : 𝕂) • (b * b * a * b * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-320 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a a s hb hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-960 / 15482880 : 𝕂) • (b * b * a * b * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-960 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b b a s hb hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(580 / 15482880 : 𝕂) • (b * b * b * a * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (580 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a a s hb hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(1120 / 15482880 : 𝕂) • (b * b * b * a * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1120 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b a s hb hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(112 / 15482880 : 𝕂) • (b * b * b * a * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (112 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a a s hb hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(352 / 15482880 : 𝕂) • (b * b * b * a * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b a s hb hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(1456 / 15482880 : 𝕂) • (b * b * b * a * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1456 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a a s hb hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(2368 / 15482880 : 𝕂) • (b * b * b * a * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (2368 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b a s hb hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(800 / 15482880 : 𝕂) • (b * b * b * a * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (800 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a a s hb hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(1280 / 15482880 : 𝕂) • (b * b * b * a * b * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (1280 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b b a s hb hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(-672 / 15482880 : 𝕂) • (b * b * b * b * a * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-672 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a a s hb hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(-768 / 15482880 : 𝕂) • (b * b * b * b * a * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-768 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b a s hb hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(-992 / 15482880 : 𝕂) • (b * b * b * b * a * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-992 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a a s hb hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-960 / 15482880 : 𝕂) • (b * b * b * b * a * b * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-960 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b b a s hb hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(352 / 15482880 : 𝕂) • (b * b * b * b * b * a * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (352 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a a s hb hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(384 / 15482880 : 𝕂) • (b * b * b * b * b * a * b * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (384 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a b a s hb hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(-64 / 15482880 : 𝕂) • (b * b * b * b * b * b * a * a)‖ ≤ (6272 / 15482880 : ℝ) * s^8 from
      deg8_smul_word_le (-64 / 15482880 : 𝕂) (6272 / 15482880 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b b a a s hb hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 91, h⟩ => absurd h (by omega)

set_option maxHeartbeats 1600000 in
-- Norm bound on the second half (Finset.sum form).
theorem norm_septicD8SecondSum_le (a b : 𝔸) :
    ‖∑ i : Fin 91, septicD8SecondTerm (𝕂 := 𝕂) a b i‖ ≤ (91 * 6272 / 15482880 : ℝ) * (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  calc ‖∑ i : Fin 91, septicD8SecondTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 91, ‖septicD8SecondTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 91, (6272 / 15482880 : ℝ) * s^8 :=
        Finset.sum_le_sum (fun i _ => septicD8SecondTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 91 * ((6272 / 15482880 : ℝ) * s^8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (91 * 6272 / 15482880 : ℝ) * s^8 := by ring

-- The full 182-term def equals the sum of the two halves' explicit forms.
-- Reassociation of a 182-term `+`-tree via `abel` (handles add_assoc/comm).
set_option maxHeartbeats 64000000 in
theorem septic_d8_perturbation_poly_split (a b : 𝔸) :
    septic_d8_perturbation_poly 𝕂 a b =
      ((-49 / 15482880 : 𝕂) • (a * a * a * a * a * a * a * b) +
        (343 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * a) +
        (278 / 15482880 : 𝕂) • (a * a * a * a * a * a * b * b) +
        (-1029 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * a) +
        (-1038 / 15482880 : 𝕂) • (a * a * a * a * a * b * a * b) +
        (-630 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * a) +
        (-580 / 15482880 : 𝕂) • (a * a * a * a * a * b * b * b) +
        (1715 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * a) +
        (1650 / 15482880 : 𝕂) • (a * a * a * a * b * a * a * b) +
        (1890 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * a) +
        (1492 / 15482880 : 𝕂) • (a * a * a * a * b * a * b * b) +
        (630 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * a) +
        (708 / 15482880 : 𝕂) • (a * a * a * a * b * b * a * b) +
        (700 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * a) +
        (672 / 15482880 : 𝕂) • (a * a * a * a * b * b * b * b) +
        (-1715 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * a) +
        (-1780 / 15482880 : 𝕂) • (a * a * a * b * a * a * a * b) +
        (-1260 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * a) +
        (-720 / 15482880 : 𝕂) • (a * a * a * b * a * a * b * b) +
        (-2520 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * a) +
        (-2848 / 15482880 : 𝕂) • (a * a * a * b * a * b * a * b) +
        (-1680 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * a) +
        (-1456 / 15482880 : 𝕂) • (a * a * a * b * a * b * b * b) +
        (-104 / 15482880 : 𝕂) • (a * a * a * b * b * a * a * b) +
        (224 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * a) +
        (112 / 15482880 : 𝕂) • (a * a * a * b * b * a * b * b) +
        (-672 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * a) +
        (-896 / 15482880 : 𝕂) • (a * a * a * b * b * b * a * b) +
        (-448 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * a) +
        (-352 / 15482880 : 𝕂) • (a * a * a * b * b * b * b * b) +
        (1029 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * a) +
        (1020 / 15482880 : 𝕂) • (a * a * b * a * a * a * a * b) +
        (1260 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * a) +
        (232 / 15482880 : 𝕂) • (a * a * b * a * a * a * b * b) +
        (1072 / 15482880 : 𝕂) • (a * a * b * a * a * b * a * b) +
        (392 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * a) +
        (-112 / 15482880 : 𝕂) • (a * a * b * a * a * b * b * b) +
        (2520 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * a) +
        (2192 / 15482880 : 𝕂) • (a * a * b * a * b * a * a * b) +
        (2016 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * a) +
        (1792 / 15482880 : 𝕂) • (a * a * b * a * b * a * b * b) +
        (1120 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * a) +
        (1792 / 15482880 : 𝕂) • (a * a * b * a * b * b * a * b) +
        (1008 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * a) +
        (992 / 15482880 : 𝕂) • (a * a * b * a * b * b * b * b) +
        (-630 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * a) +
        (-552 / 15482880 : 𝕂) • (a * a * b * b * a * a * a * b) +
        (-224 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * a) +
        (-784 / 15482880 : 𝕂) • (a * a * b * b * a * a * b * b) +
        (-1120 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * a) +
        (-448 / 15482880 : 𝕂) • (a * a * b * b * a * b * a * b) +
        (-112 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * a) +
        (-800 / 15482880 : 𝕂) • (a * a * b * b * a * b * b * b) +
        (672 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * a) +
        (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * a * b) +
        (448 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * a) +
        (320 / 15482880 : 𝕂) • (a * a * b * b * b * a * b * b) +
        (320 / 15482880 : 𝕂) • (a * a * b * b * b * b * a * b) +
        (224 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * a) +
        (64 / 15482880 : 𝕂) • (a * a * b * b * b * b * b * b) +
        (-343 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * a) +
        (-408 / 15482880 : 𝕂) • (a * b * a * a * a * a * a * b) +
        (736 / 15482880 : 𝕂) • (a * b * a * a * a * a * b * b) +
        (-1260 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * a) +
        (-2624 / 15482880 : 𝕂) • (a * b * a * a * a * b * a * b) +
        (-784 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * a) +
        (-1120 / 15482880 : 𝕂) • (a * b * a * a * a * b * b * b) +
        (1260 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * a) +
        (2304 / 15482880 : 𝕂) • (a * b * a * a * b * a * a * b) +
        (1120 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * a) +
        (2352 / 15482880 : 𝕂) • (a * b * a * a * b * a * b * b) +
        (224 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * a) +
        (672 / 15482880 : 𝕂) • (a * b * a * a * b * b * a * b) +
        (560 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * a) +
        (768 / 15482880 : 𝕂) • (a * b * a * a * b * b * b * b) +
        (-1890 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * a) +
        (-2624 / 15482880 : 𝕂) • (a * b * a * b * a * a * a * b) +
        (-1120 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * a) +
        (112 / 15482880 : 𝕂) • (a * b * a * b * a * a * b * b) +
        (-2016 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * a) +
        (-6272 / 15482880 : 𝕂) • (a * b * a * b * a * b * a * b) +
        (-2240 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * a) +
        (-2368 / 15482880 : 𝕂) • (a * b * a * b * a * b * b * b) +
        (-224 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * a) +
        (672 / 15482880 : 𝕂) • (a * b * a * b * b * a * a * b) +
        (1440 / 15482880 : 𝕂) • (a * b * a * b * b * a * b * b) +
        (-448 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * a) +
        (-1920 / 15482880 : 𝕂) • (a * b * a * b * b * b * a * b) +
        (-672 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * a) +
        (-384 / 15482880 : 𝕂) • (a * b * a * b * b * b * b * b) +
        (630 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * a)) +
      ((736 / 15482880 : 𝕂) • (a * b * b * a * a * a * a * b) +
        (784 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * a) +
        (448 / 15482880 : 𝕂) • (a * b * b * a * a * a * b * b) +
        (-392 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * a) +
        (112 / 15482880 : 𝕂) • (a * b * b * a * a * b * a * b) +
        (-352 / 15482880 : 𝕂) • (a * b * b * a * a * b * b * b) +
        (1680 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * a) +
        (2352 / 15482880 : 𝕂) • (a * b * b * a * b * a * a * b) +
        (2240 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * a) +
        (2112 / 15482880 : 𝕂) • (a * b * b * a * b * a * b * b) +
        (112 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * a) +
        (1440 / 15482880 : 𝕂) • (a * b * b * a * b * b * a * b) +
        (1120 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * a) +
        (960 / 15482880 : 𝕂) • (a * b * b * a * b * b * b * b) +
        (-700 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * a) +
        (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * a * a * b) +
        (-560 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * a) +
        (-352 / 15482880 : 𝕂) • (a * b * b * b * a * a * b * b) +
        (-1008 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * a) +
        (-2368 / 15482880 : 𝕂) • (a * b * b * b * a * b * a * b) +
        (-1120 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * a) +
        (-1280 / 15482880 : 𝕂) • (a * b * b * b * a * b * b * b) +
        (448 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * a) +
        (768 / 15482880 : 𝕂) • (a * b * b * b * b * a * a * b) +
        (672 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * a) +
        (960 / 15482880 : 𝕂) • (a * b * b * b * b * a * b * b) +
        (-224 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * a) +
        (-384 / 15482880 : 𝕂) • (a * b * b * b * b * b * a * b) +
        (49 / 15482880 : 𝕂) • (b * a * a * a * a * a * a * a) +
        (408 / 15482880 : 𝕂) • (b * a * a * a * a * a * b * a) +
        (-1020 / 15482880 : 𝕂) • (b * a * a * a * a * b * a * a) +
        (-736 / 15482880 : 𝕂) • (b * a * a * a * a * b * b * a) +
        (1780 / 15482880 : 𝕂) • (b * a * a * a * b * a * a * a) +
        (2624 / 15482880 : 𝕂) • (b * a * a * a * b * a * b * a) +
        (552 / 15482880 : 𝕂) • (b * a * a * a * b * b * a * a) +
        (1120 / 15482880 : 𝕂) • (b * a * a * a * b * b * b * a) +
        (-1650 / 15482880 : 𝕂) • (b * a * a * b * a * a * a * a) +
        (-2304 / 15482880 : 𝕂) • (b * a * a * b * a * a * b * a) +
        (-2192 / 15482880 : 𝕂) • (b * a * a * b * a * b * a * a) +
        (-2352 / 15482880 : 𝕂) • (b * a * a * b * a * b * b * a) +
        (104 / 15482880 : 𝕂) • (b * a * a * b * b * a * a * a) +
        (-672 / 15482880 : 𝕂) • (b * a * a * b * b * a * b * a) +
        (-448 / 15482880 : 𝕂) • (b * a * a * b * b * b * a * a) +
        (-768 / 15482880 : 𝕂) • (b * a * a * b * b * b * b * a) +
        (1038 / 15482880 : 𝕂) • (b * a * b * a * a * a * a * a) +
        (2624 / 15482880 : 𝕂) • (b * a * b * a * a * a * b * a) +
        (-1072 / 15482880 : 𝕂) • (b * a * b * a * a * b * a * a) +
        (-112 / 15482880 : 𝕂) • (b * a * b * a * a * b * b * a) +
        (2848 / 15482880 : 𝕂) • (b * a * b * a * b * a * a * a) +
        (6272 / 15482880 : 𝕂) • (b * a * b * a * b * a * b * a) +
        (448 / 15482880 : 𝕂) • (b * a * b * a * b * b * a * a) +
        (2368 / 15482880 : 𝕂) • (b * a * b * a * b * b * b * a) +
        (-708 / 15482880 : 𝕂) • (b * a * b * b * a * a * a * a) +
        (-672 / 15482880 : 𝕂) • (b * a * b * b * a * a * b * a) +
        (-1792 / 15482880 : 𝕂) • (b * a * b * b * a * b * a * a) +
        (-1440 / 15482880 : 𝕂) • (b * a * b * b * a * b * b * a) +
        (896 / 15482880 : 𝕂) • (b * a * b * b * b * a * a * a) +
        (1920 / 15482880 : 𝕂) • (b * a * b * b * b * a * b * a) +
        (-320 / 15482880 : 𝕂) • (b * a * b * b * b * b * a * a) +
        (384 / 15482880 : 𝕂) • (b * a * b * b * b * b * b * a) +
        (-278 / 15482880 : 𝕂) • (b * b * a * a * a * a * a * a) +
        (-736 / 15482880 : 𝕂) • (b * b * a * a * a * a * b * a) +
        (-232 / 15482880 : 𝕂) • (b * b * a * a * a * b * a * a) +
        (-448 / 15482880 : 𝕂) • (b * b * a * a * a * b * b * a) +
        (720 / 15482880 : 𝕂) • (b * b * a * a * b * a * a * a) +
        (-112 / 15482880 : 𝕂) • (b * b * a * a * b * a * b * a) +
        (784 / 15482880 : 𝕂) • (b * b * a * a * b * b * a * a) +
        (352 / 15482880 : 𝕂) • (b * b * a * a * b * b * b * a) +
        (-1492 / 15482880 : 𝕂) • (b * b * a * b * a * a * a * a) +
        (-2352 / 15482880 : 𝕂) • (b * b * a * b * a * a * b * a) +
        (-1792 / 15482880 : 𝕂) • (b * b * a * b * a * b * a * a) +
        (-2112 / 15482880 : 𝕂) • (b * b * a * b * a * b * b * a) +
        (-112 / 15482880 : 𝕂) • (b * b * a * b * b * a * a * a) +
        (-1440 / 15482880 : 𝕂) • (b * b * a * b * b * a * b * a) +
        (-320 / 15482880 : 𝕂) • (b * b * a * b * b * b * a * a) +
        (-960 / 15482880 : 𝕂) • (b * b * a * b * b * b * b * a) +
        (580 / 15482880 : 𝕂) • (b * b * b * a * a * a * a * a) +
        (1120 / 15482880 : 𝕂) • (b * b * b * a * a * a * b * a) +
        (112 / 15482880 : 𝕂) • (b * b * b * a * a * b * a * a) +
        (352 / 15482880 : 𝕂) • (b * b * b * a * a * b * b * a) +
        (1456 / 15482880 : 𝕂) • (b * b * b * a * b * a * a * a) +
        (2368 / 15482880 : 𝕂) • (b * b * b * a * b * a * b * a) +
        (800 / 15482880 : 𝕂) • (b * b * b * a * b * b * a * a) +
        (1280 / 15482880 : 𝕂) • (b * b * b * a * b * b * b * a) +
        (-672 / 15482880 : 𝕂) • (b * b * b * b * a * a * a * a) +
        (-768 / 15482880 : 𝕂) • (b * b * b * b * a * a * b * a) +
        (-992 / 15482880 : 𝕂) • (b * b * b * b * a * b * a * a) +
        (-960 / 15482880 : 𝕂) • (b * b * b * b * a * b * b * a) +
        (352 / 15482880 : 𝕂) • (b * b * b * b * b * a * a * a) +
        (384 / 15482880 : 𝕂) • (b * b * b * b * b * a * b * a) +
        (-64 / 15482880 : 𝕂) • (b * b * b * b * b * b * a * a)) := by
  unfold septic_d8_perturbation_poly
  abel

/-- **Norm bound for `septic_d8_perturbation_poly`**:
`‖septic_d8_perturbation(a, b)‖ ≤ (‖a‖+‖b‖)⁸`.

Uses the **split-half** approach: ‖poly‖ ≤ ‖first‖ + ‖second‖ ≤
2·91·6272/15482880·s⁸ = 1141504/15482880·s⁸ ≈ 0.0737·s⁸ ≤ s⁸.
Actual Σ|num|/15482880 ≈ 0.0126.

Companion to `norm_septic_d7_perturbation_poly_le` at one degree higher.
By `septic_d8_cancellation_poly_form`,
`d8_perturbation = -(C₈(½a,b) + ½·[C₇(½a,b), ½a] + C₈(½a+b, ½a))`. -/
theorem norm_septic_d8_perturbation_poly_le (a b : 𝔸) :
    ‖septic_d8_perturbation_poly 𝕂 a b‖ ≤ (‖a‖ + ‖b‖) ^ 8 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hs8_nn : 0 ≤ s ^ 8 := pow_nonneg hs_nn 8
  rw [septic_d8_perturbation_poly_split,
      septicD8First_explicit_eq_sum,
      septicD8Second_explicit_eq_sum]
  calc ‖(∑ i : Fin 91, septicD8FirstTerm (𝕂 := 𝕂) a b i) + (∑ i : Fin 91, septicD8SecondTerm (𝕂 := 𝕂) a b i)‖
      ≤ ‖∑ i : Fin 91, septicD8FirstTerm (𝕂 := 𝕂) a b i‖ +
          ‖∑ i : Fin 91, septicD8SecondTerm (𝕂 := 𝕂) a b i‖ := norm_add_le _ _
    _ ≤ (91 * 6272 / 15482880 : ℝ) * s^8 +
          (91 * 6272 / 15482880 : ℝ) * s^8 :=
        add_le_add (norm_septicD8FirstSum_le a b) (norm_septicD8SecondSum_le a b)
    _ ≤ 1 * s^8 := by nlinarith [hs8_nn]
    _ = s ^ 8 := one_mul _

/-! ### Phase B-septic: combined deg-7 perturbation polynomial

CAS-derived: from the alt-form `sym_E_7 = bst_inner + bst_outer + correction`
and the expansion `bch(z, ½a)_d7 = bst_inner + bst_outer + ½·[C_6(½a, b), ½a]
+ (deg-7 perturbation)`, we get:

    correction = ½·[C_6(½a, b), ½a] + septic_d7_perturbation_poly.

The perturbation poly has 116 non-zero deg-7 words
(LCM 276480, Σ|num|/LCM ≈ 0.0509). Captures the COMBINED
perturbation of C_k(z, ½a) − C_k(½a+b, ½a) at deg 7 for k = 3..6
(linear-in-V_k for various k, plus quadratic-in-V₂, cubic-in-V₂ at lower k). -/

noncomputable def septic_d7_perturbation_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-9 / 276480 : 𝕂) • (a * a * a * a * a * a * b)
  + (54 / 276480 : 𝕂) • (a * a * a * a * a * b * a)
  + (43 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  + (-135 / 276480 : 𝕂) • (a * a * a * a * b * a * a)
  + (-122 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  + (-93 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  + (-64 / 276480 : 𝕂) • (a * a * a * a * b * b * b)
  + (180 / 276480 : 𝕂) • (a * a * a * b * a * a * a)
  + (120 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  + (248 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  + (108 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  + (62 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  + (144 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  + (4 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  + (52 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  + (-135 / 276480 : 𝕂) • (a * a * b * a * a * a * a)
  + (-120 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  + (76 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  + (-372 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  + (-512 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  + (36 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  + (-88 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  + (62 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  + (32 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  + (16 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  + (-8 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  + (-32 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  + (-128 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  + (68 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  + (-16 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  + (54 / 276480 : 𝕂) • (a * b * a * a * a * a * a)
  + (60 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  + (-68 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  + (232 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  + (-180 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  + (-40 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  + (248 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  + (152 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  + (256 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  + (160 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  + (16 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  + (160 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  + (-64 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  + (32 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  + (-93 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  + (-12 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  + (-180 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  + (-160 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  + (36 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  + (320 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  + (-144 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  + (16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  + (4 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  + (-80 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  + (-64 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  + (-64 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  + (68 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  + (80 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  + (-32 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  + (-9 / 276480 : 𝕂) • (b * a * a * a * a * a * a)
  + (-24 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  + (60 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  + (76 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  + (-120 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  + (-224 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  + (-12 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  + (-80 / 276480 : 𝕂) • (b * a * a * a * b * b * b)
  + (120 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  + (144 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  + (152 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  + (120 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  + (32 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  + (240 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  + (-80 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  + (48 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  + (-122 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  + (-224 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  + (232 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  + (280 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  + (-512 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  + (-1280 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  + (320 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  + (-160 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  + (144 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  + (240 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  + (160 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  + (144 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  + (-128 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  + (-192 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  + (80 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  + (43 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  + (76 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  + (-68 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  + (-80 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  + (76 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  + (280 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  + (-160 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  + (108 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  + (120 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  + (160 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  + (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  + (-8 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  + (144 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  + (-64 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  + (-64 / 276480 : 𝕂) • (b * b * b * a * a * a * a)
  + (-80 / 276480 : 𝕂) • (b * b * b * a * a * a * b)
  + (-40 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  + (-88 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  + (-160 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  + (16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  + (52 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  + (48 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  + (32 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * b * b * b * a * a)

/-- **Phase B-septic deg-7 cancellation identity (polynomial form)**:

  septic_d7_perturbation_poly(a, b) + ½·[bch_sextic_term(½a, b), ½a]
    = symmetric_bch_septic_correction_poly(a, b).

This is a pure polynomial identity in {a, b}. Both sides are deg-7
polynomials with rational scalars; after expansion the equation holds
identically.

CAS-derived: the perturbation poly was DEFINED as
`correction − ½·[C_6(½a, b), ½a]` (in polynomial form), so the identity
holds by construction once the polynomial forms are matched.

Equivalent to the alt-form `sym_E_7 = bst_inner + bst_outer + correction`
combined with the deg-7 expansion of `bch(z, ½a)` (z = bch(½a, b)).

Deg-7 polynomial-form analog of the Phase B-quintic identity
`symmetric_bch_quintic_deg5_cancellation_pure_identity` at one degree
higher. This form does NOT yet decompose the perturbation poly into
commutator/Lie expressions (ΔC_k operators) — that structural form is
needed for the eventual septic_extended_hdecomp and is left for a
future session.
(Section-level `maxHeartbeats 64000000` covers this proof.) -/
theorem septic_d7_cancellation_poly_form
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    septic_d7_perturbation_poly 𝕂 a b +
      (2 : 𝕂)⁻¹ • (bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b * ((2 : 𝕂)⁻¹ • a) -
                    ((2 : 𝕂)⁻¹ • a) * bch_sextic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) =
      symmetric_bch_septic_correction_poly 𝕂 a b := by
  unfold septic_d7_perturbation_poly bch_sextic_term symmetric_bch_septic_correction_poly
  simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
  match_scalars <;> ring

/-! ## 6-piece operator-form decomposition of septic_d7_perturbation_poly

From CAS verification (`scripts/verify_d7_operator_decomp.py`):

    septic_d7_perturbation_poly
      = septic_d7_P2_poly + septic_d7_P3_poly + septic_d7_P4_poly
        + septic_d7_P5_poly + septic_d7_cross_V2_V3_poly + septic_d7_cross_V2_V4_poly

Each piece corresponds to a specific operator-form perturbation:
  • P_j := (bch(x + V_j, ½a) − bch(x, ½a))_deg7  (single-V_j perturbation).
  • Cross(V_j, V_k) := (bch(x+V_j+V_k, ½a) − bch(x+V_j, ½a)
                       − bch(x+V_k, ½a) + bch(x, ½a))_deg7  (mixed cross).

Foundation for the Phase B-septic operator-form identity (eventual O(s⁹)
joint bound replacing the current O(s⁷) per-piece bound on
septic_d7_perturbation_poly via Lipschitz bounds on each operator form).
-/

/-- **septic_d7_P2_poly**: V_2-only deg-7 perturbation piece (P_2). Captures contributions from linear-in-V_2 in C_6, quadratic-in-V_2 in C_5, cubic-in-V_2 in C_4, and quartic-in-V_2 in C_3.

CAS-derived; denominator 92160, 96 terms,
Σ|num|/LCM = 2552/92160 ≈ 0.0277. -/
noncomputable def septic_d7_P2_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-3 / 92160 : 𝕂) • (a * a * a * a * a * a * b)
  + (18 / 92160 : 𝕂) • (a * a * a * a * a * b * a)
  + (12 / 92160 : 𝕂) • (a * a * a * a * a * b * b)
  + (-45 / 92160 : 𝕂) • (a * a * a * a * b * a * a)
  + (-40 / 92160 : 𝕂) • (a * a * a * a * b * a * b)
  + (-20 / 92160 : 𝕂) • (a * a * a * a * b * b * a)
  + (-14 / 92160 : 𝕂) • (a * a * a * a * b * b * b)
  + (60 / 92160 : 𝕂) • (a * a * a * b * a * a * a)
  + (57 / 92160 : 𝕂) • (a * a * a * b * a * a * b)
  + (46 / 92160 : 𝕂) • (a * a * a * b * a * b * a)
  + (40 / 92160 : 𝕂) • (a * a * a * b * a * b * b)
  + (17 / 92160 : 𝕂) • (a * a * a * b * b * a * a)
  + (6 / 92160 : 𝕂) • (a * a * a * b * b * a * b)
  + (10 / 92160 : 𝕂) • (a * a * a * b * b * b * a)
  + (4 / 92160 : 𝕂) • (a * a * a * b * b * b * b)
  + (-45 / 92160 : 𝕂) • (a * a * b * a * a * a * a)
  + (-68 / 92160 : 𝕂) • (a * a * b * a * a * a * b)
  + (33 / 92160 : 𝕂) • (a * a * b * a * a * b * a)
  + (-24 / 92160 : 𝕂) • (a * a * b * a * a * b * b)
  + (-102 / 92160 : 𝕂) • (a * a * b * a * b * a * a)
  + (-56 / 92160 : 𝕂) • (a * a * b * a * b * a * b)
  + (-16 / 92160 : 𝕂) • (a * a * b * a * b * b * a)
  + (-20 / 92160 : 𝕂) • (a * a * b * a * b * b * b)
  + (17 / 92160 : 𝕂) • (a * a * b * b * a * a * a)
  + (2 / 92160 : 𝕂) • (a * a * b * b * a * a * b)
  + (34 / 92160 : 𝕂) • (a * a * b * b * a * b * a)
  + (24 / 92160 : 𝕂) • (a * a * b * b * a * b * b)
  + (-24 / 92160 : 𝕂) • (a * a * b * b * b * a * a)
  + (-16 / 92160 : 𝕂) • (a * a * b * b * b * a * b)
  + (18 / 92160 : 𝕂) • (a * b * a * a * a * a * a)
  + (45 / 92160 : 𝕂) • (a * b * a * a * a * a * b)
  + (-44 / 92160 : 𝕂) • (a * b * a * a * a * b * a)
  + (10 / 92160 : 𝕂) • (a * b * a * a * a * b * b)
  + (33 / 92160 : 𝕂) • (a * b * a * a * b * a * a)
  + (44 / 92160 : 𝕂) • (a * b * a * a * b * a * b)
  + (-26 / 92160 : 𝕂) • (a * b * a * a * b * b * a)
  + (20 / 92160 : 𝕂) • (a * b * a * a * b * b * b)
  + (46 / 92160 : 𝕂) • (a * b * a * b * a * a * a)
  + (4 / 92160 : 𝕂) • (a * b * a * b * a * a * b)
  + (16 / 92160 : 𝕂) • (a * b * a * b * a * b * a)
  + (-28 / 92160 : 𝕂) • (a * b * a * b * a * b * b)
  + (34 / 92160 : 𝕂) • (a * b * a * b * b * a * a)
  + (16 / 92160 : 𝕂) • (a * b * a * b * b * a * b)
  + (12 / 92160 : 𝕂) • (a * b * a * b * b * b * a)
  + (-20 / 92160 : 𝕂) • (a * b * b * a * a * a * a)
  + (6 / 92160 : 𝕂) • (a * b * b * a * a * a * b)
  + (-26 / 92160 : 𝕂) • (a * b * b * a * a * b * a)
  + (4 / 92160 : 𝕂) • (a * b * b * a * a * b * b)
  + (-16 / 92160 : 𝕂) • (a * b * b * a * b * a * a)
  + (-4 / 92160 : 𝕂) • (a * b * b * a * b * a * b)
  + (-24 / 92160 : 𝕂) • (a * b * b * a * b * b * a)
  + (10 / 92160 : 𝕂) • (a * b * b * b * a * a * a)
  + (4 / 92160 : 𝕂) • (a * b * b * b * a * a * b)
  + (12 / 92160 : 𝕂) • (a * b * b * b * a * b * a)
  + (-3 / 92160 : 𝕂) • (b * a * a * a * a * a * a)
  + (-18 / 92160 : 𝕂) • (b * a * a * a * a * a * b)
  + (45 / 92160 : 𝕂) • (b * a * a * a * a * b * a)
  + (16 / 92160 : 𝕂) • (b * a * a * a * a * b * b)
  + (-68 / 92160 : 𝕂) • (b * a * a * a * b * a * a)
  + (-80 / 92160 : 𝕂) • (b * a * a * a * b * a * b)
  + (6 / 92160 : 𝕂) • (b * a * a * a * b * b * a)
  + (-16 / 92160 : 𝕂) • (b * a * a * a * b * b * b)
  + (57 / 92160 : 𝕂) • (b * a * a * b * a * a * a)
  + (96 / 92160 : 𝕂) • (b * a * a * b * a * a * b)
  + (4 / 92160 : 𝕂) • (b * a * a * b * a * b * a)
  + (40 / 92160 : 𝕂) • (b * a * a * b * a * b * b)
  + (2 / 92160 : 𝕂) • (b * a * a * b * b * a * a)
  + (-16 / 92160 : 𝕂) • (b * a * a * b * b * a * b)
  + (4 / 92160 : 𝕂) • (b * a * a * b * b * b * a)
  + (-40 / 92160 : 𝕂) • (b * a * b * a * a * a * a)
  + (-80 / 92160 : 𝕂) • (b * a * b * a * a * a * b)
  + (44 / 92160 : 𝕂) • (b * a * b * a * a * b * a)
  + (-40 / 92160 : 𝕂) • (b * a * b * a * a * b * b)
  + (-56 / 92160 : 𝕂) • (b * a * b * a * b * a * a)
  + (32 / 92160 : 𝕂) • (b * a * b * a * b * a * b)
  + (-4 / 92160 : 𝕂) • (b * a * b * a * b * b * a)
  + (6 / 92160 : 𝕂) • (b * a * b * b * a * a * a)
  + (-16 / 92160 : 𝕂) • (b * a * b * b * a * a * b)
  + (16 / 92160 : 𝕂) • (b * a * b * b * a * b * a)
  + (-16 / 92160 : 𝕂) • (b * a * b * b * b * a * a)
  + (12 / 92160 : 𝕂) • (b * b * a * a * a * a * a)
  + (16 / 92160 : 𝕂) • (b * b * a * a * a * a * b)
  + (10 / 92160 : 𝕂) • (b * b * a * a * a * b * a)
  + (24 / 92160 : 𝕂) • (b * b * a * a * a * b * b)
  + (-24 / 92160 : 𝕂) • (b * b * a * a * b * a * a)
  + (-40 / 92160 : 𝕂) • (b * b * a * a * b * a * b)
  + (4 / 92160 : 𝕂) • (b * b * a * a * b * b * a)
  + (40 / 92160 : 𝕂) • (b * b * a * b * a * a * a)
  + (40 / 92160 : 𝕂) • (b * b * a * b * a * a * b)
  + (-28 / 92160 : 𝕂) • (b * b * a * b * a * b * a)
  + (24 / 92160 : 𝕂) • (b * b * a * b * b * a * a)
  + (-14 / 92160 : 𝕂) • (b * b * b * a * a * a * a)
  + (-16 / 92160 : 𝕂) • (b * b * b * a * a * a * b)
  + (20 / 92160 : 𝕂) • (b * b * b * a * a * b * a)
  + (-20 / 92160 : 𝕂) • (b * b * b * a * b * a * a)
  + (4 / 92160 : 𝕂) • (b * b * b * b * a * a * a)

/-- **septic_d7_P3_poly**: V_3-only deg-7 perturbation piece (P_3). Captures linear-in-V_3 in C_5 and quadratic-in-V_3 in C_3.

CAS-derived; denominator 276480, 108 terms,
Σ|num|/LCM = 7808/276480 ≈ 0.0282. -/
noncomputable def septic_d7_P3_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-7 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  + (37 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  + (-2 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  + (-82 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  + (16 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  + (-30 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  + (-4 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  + (34 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  + (-4 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  + (24 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  + (98 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  + (-48 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  + (70 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  + (24 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  + (-56 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  + (6 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  + (-4 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  + (-4 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  + (14 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  + (-74 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  + (-56 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  + (40 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  + (-64 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  + (52 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  + (-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  + (-65 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  + (64 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  + (-24 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  + (-48 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  + (-80 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  + (12 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  + (-92 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  + (16 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  + (80 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  + (112 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  + (172 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  + (-74 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  + (112 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  + (-92 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  + (8 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  + (-2 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  + (-40 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  + (12 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  + (-124 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  + (6 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  + (212 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  + (-24 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  + (32 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  + (-4 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  + (-52 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  + (-92 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  + (-48 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  + (52 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  + (40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  + (-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  + (26 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  + (-65 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  + (98 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  + (128 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  + (-40 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  + (-82 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  + (-192 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  + (80 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  + (-48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  + (14 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  + (192 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  + (-52 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  + (32 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  + (37 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  + (128 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  + (-80 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  + (352 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  + (-56 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  + (-992 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  + (212 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  + (-96 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  + (34 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  + (192 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  + (112 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  + (48 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  + (-64 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  + (-64 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  + (40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  + (-7 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  + (-16 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  + (-24 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  + (-152 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  + (70 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  + (352 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  + (-124 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  + (-30 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  + (-48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  + (172 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  + (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  + (-56 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  + (48 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  + (-48 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  + (-92 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  + (-4 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  + (-96 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  + (32 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  + (24 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  + (32 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  + (8 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  + (-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)

/-- **septic_d7_P4_poly**: V_4-only deg-7 perturbation piece (P_4). Captures only linear-in-V_4 in C_4 (higher-order V_4 contributions exceed deg 7).

CAS-derived; denominator 18432, 35 terms,
Σ|num|/LCM = 172/18432 ≈ 0.0093. -/
noncomputable def septic_d7_P4_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (1 / 18432 : 𝕂) • (a * a * a * a * a * b * b)
  + (-2 / 18432 : 𝕂) • (a * a * a * a * b * a * b)
  + (-3 / 18432 : 𝕂) • (a * a * a * a * b * b * a)
  + (-2 / 18432 : 𝕂) • (a * a * a * a * b * b * b)
  + (8 / 18432 : 𝕂) • (a * a * a * b * a * b * a)
  + (4 / 18432 : 𝕂) • (a * a * a * b * a * b * b)
  + (2 / 18432 : 𝕂) • (a * a * a * b * b * a * a)
  + (4 / 18432 : 𝕂) • (a * a * a * b * b * a * b)
  + (-2 / 18432 : 𝕂) • (a * a * b * a * a * b * b)
  + (-12 / 18432 : 𝕂) • (a * a * b * a * b * a * a)
  + (-8 / 18432 : 𝕂) • (a * a * b * a * b * a * b)
  + (2 / 18432 : 𝕂) • (a * a * b * b * a * a * a)
  + (2 / 18432 : 𝕂) • (a * a * b * b * a * a * b)
  + (-8 / 18432 : 𝕂) • (a * a * b * b * a * b * a)
  + (4 / 18432 : 𝕂) • (a * a * b * b * b * a * a)
  + (4 / 18432 : 𝕂) • (a * b * a * a * a * b * b)
  + (-8 / 18432 : 𝕂) • (a * b * a * a * b * a * b)
  + (8 / 18432 : 𝕂) • (a * b * a * b * a * a * a)
  + (8 / 18432 : 𝕂) • (a * b * a * b * a * a * b)
  + (16 / 18432 : 𝕂) • (a * b * a * b * a * b * a)
  + (-8 / 18432 : 𝕂) • (a * b * a * b * b * a * a)
  + (-3 / 18432 : 𝕂) • (a * b * b * a * a * a * a)
  + (-4 / 18432 : 𝕂) • (a * b * b * a * a * a * b)
  + (-4 / 18432 : 𝕂) • (b * a * a * a * b * b * a)
  + (8 / 18432 : 𝕂) • (b * a * a * b * a * b * a)
  + (2 / 18432 : 𝕂) • (b * a * a * b * b * a * a)
  + (-2 / 18432 : 𝕂) • (b * a * b * a * a * a * a)
  + (-8 / 18432 : 𝕂) • (b * a * b * a * a * b * a)
  + (-8 / 18432 : 𝕂) • (b * a * b * a * b * a * a)
  + (4 / 18432 : 𝕂) • (b * a * b * b * a * a * a)
  + (1 / 18432 : 𝕂) • (b * b * a * a * a * a * a)
  + (4 / 18432 : 𝕂) • (b * b * a * a * a * b * a)
  + (-2 / 18432 : 𝕂) • (b * b * a * a * b * a * a)
  + (4 / 18432 : 𝕂) • (b * b * a * b * a * a * a)
  + (-2 / 18432 : 𝕂) • (b * b * b * a * a * a * a)

/-- **septic_d7_P5_poly**: V_5-only deg-7 perturbation piece (P_5). Captures only linear-in-V_5 in C_3 (higher-order V_5 contributions exceed deg 7).

CAS-derived; denominator 276480, 100 terms,
Σ|num|/LCM = 3440/276480 ≈ 0.0124. -/
noncomputable def septic_d7_P5_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-1 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  + (6 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  + (-1 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  + (8 / 276480 : 𝕂) • (a * a * a * a * b * b * b)
  + (-14 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  + (4 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  + (-12 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  + (-28 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  + (8 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  + (16 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  + (16 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  + (-6 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  + (-12 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  + (72 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  + (-12 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  + (-24 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  + (12 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  + (-12 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  + (-24 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  + (-16 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  + (16 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  + (-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  + (-10 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  + (8 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  + (16 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  + (-6 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  + (-24 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  + (-8 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  + (4 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  + (-120 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  + (96 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  + (72 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  + (-12 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  + (-8 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  + (24 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  + (-1 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  + (40 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  + (-24 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  + (-48 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  + (-12 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  + (120 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  + (-48 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  + (-16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  + (8 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  + (-40 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  + (-8 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  + (-16 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  + (16 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  + (40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  + (-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  + (4 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  + (-10 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  + (16 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  + (8 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  + (40 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  + (-32 / 276480 : 𝕂) • (b * a * a * a * b * b * b)
  + (-14 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  + (48 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  + (-120 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  + (48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  + (12 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  + (96 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  + (-40 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  + (16 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  + (6 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  + (8 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  + (48 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  + (72 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  + (-384 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  + (120 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  + (-64 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  + (-28 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  + (96 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  + (96 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  + (-16 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  + (-128 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  + (40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  + (-1 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  + (-16 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  + (16 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  + (-12 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  + (48 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  + (-48 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  + (-12 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  + (48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  + (72 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  + (-24 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  + (96 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  + (-16 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  + (8 / 276480 : 𝕂) • (b * b * b * a * a * a * a)
  + (-32 / 276480 : 𝕂) • (b * b * b * a * a * a * b)
  + (-8 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  + (-24 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  + (-64 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  + (-16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  + (16 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  + (16 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  + (24 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  + (-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)

/-- **septic_d7_cross_V2_V3_poly**: V_2·V_3 cross deg-7 perturbation piece. Bilinear V_2·V_3 from C_4 (deg 4+1+2=7) plus trilinear V_2²·V_3 from C_3 (deg 3+1+1+2=7).

CAS-derived; denominator 18432, 41 terms,
Σ|num|/LCM = 164/18432 ≈ 0.0089. -/
noncomputable def septic_d7_cross_V2_V3_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-1 / 18432 : 𝕂) • (a * a * a * a * b * a * b)
  + (1 / 18432 : 𝕂) • (a * a * a * a * b * b * a)
  + (3 / 18432 : 𝕂) • (a * a * a * b * a * a * b)
  + (-2 / 18432 : 𝕂) • (a * a * a * b * a * b * a)
  + (-2 / 18432 : 𝕂) • (a * a * a * b * a * b * b)
  + (-1 / 18432 : 𝕂) • (a * a * a * b * b * a * a)
  + (2 / 18432 : 𝕂) • (a * a * a * b * b * a * b)
  + (-2 / 18432 : 𝕂) • (a * a * b * a * a * a * b)
  + (-3 / 18432 : 𝕂) • (a * a * b * a * a * b * a)
  + (6 / 18432 : 𝕂) • (a * a * b * a * a * b * b)
  + (6 / 18432 : 𝕂) • (a * a * b * a * b * a * a)
  + (-8 / 18432 : 𝕂) • (a * a * b * a * b * a * b)
  + (2 / 18432 : 𝕂) • (a * a * b * a * b * b * a)
  + (-1 / 18432 : 𝕂) • (a * a * b * b * a * a * a)
  + (2 / 18432 : 𝕂) • (a * a * b * b * a * a * b)
  + (-2 / 18432 : 𝕂) • (a * a * b * b * a * b * a)
  + (4 / 18432 : 𝕂) • (a * b * a * a * a * b * a)
  + (-4 / 18432 : 𝕂) • (a * b * a * a * a * b * b)
  + (-3 / 18432 : 𝕂) • (a * b * a * a * b * a * a)
  + (8 / 18432 : 𝕂) • (a * b * a * a * b * a * b)
  + (-8 / 18432 : 𝕂) • (a * b * a * a * b * b * a)
  + (-2 / 18432 : 𝕂) • (a * b * a * b * a * a * a)
  + (-8 / 18432 : 𝕂) • (a * b * a * b * a * a * b)
  + (16 / 18432 : 𝕂) • (a * b * a * b * a * b * a)
  + (-2 / 18432 : 𝕂) • (a * b * a * b * b * a * a)
  + (1 / 18432 : 𝕂) • (a * b * b * a * a * a * a)
  + (4 / 18432 : 𝕂) • (a * b * b * a * a * a * b)
  + (-8 / 18432 : 𝕂) • (a * b * b * a * a * b * a)
  + (2 / 18432 : 𝕂) • (a * b * b * a * b * a * a)
  + (-2 / 18432 : 𝕂) • (b * a * a * a * b * a * a)
  + (4 / 18432 : 𝕂) • (b * a * a * a * b * b * a)
  + (3 / 18432 : 𝕂) • (b * a * a * b * a * a * a)
  + (-8 / 18432 : 𝕂) • (b * a * a * b * a * b * a)
  + (2 / 18432 : 𝕂) • (b * a * a * b * b * a * a)
  + (-1 / 18432 : 𝕂) • (b * a * b * a * a * a * a)
  + (8 / 18432 : 𝕂) • (b * a * b * a * a * b * a)
  + (-8 / 18432 : 𝕂) • (b * a * b * a * b * a * a)
  + (2 / 18432 : 𝕂) • (b * a * b * b * a * a * a)
  + (-4 / 18432 : 𝕂) • (b * b * a * a * a * b * a)
  + (6 / 18432 : 𝕂) • (b * b * a * a * b * a * a)
  + (-2 / 18432 : 𝕂) • (b * b * a * b * a * a * a)

/-- **septic_d7_cross_V2_V4_poly**: V_2·V_4 cross deg-7 perturbation piece. Bilinear V_2·V_4 from C_3 (deg 3+1+3=7); only contribution at deg 7.

CAS-derived; denominator 9216, 30 terms,
Σ|num|/LCM = 96/9216 ≈ 0.0104. -/
noncomputable def septic_d7_cross_V2_V4_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (1 / 9216 : 𝕂) • (a * a * a * b * b * a * b)
  + (-1 / 9216 : 𝕂) • (a * a * a * b * b * b * a)
  + (1 / 9216 : 𝕂) • (a * a * b * a * a * b * b)
  + (-4 / 9216 : 𝕂) • (a * a * b * a * b * a * b)
  + (2 / 9216 : 𝕂) • (a * a * b * a * b * b * a)
  + (-2 / 9216 : 𝕂) • (a * a * b * b * a * a * b)
  + (5 / 9216 : 𝕂) • (a * a * b * b * a * b * a)
  + (-2 / 9216 : 𝕂) • (a * a * b * b * b * a * a)
  + (-3 / 9216 : 𝕂) • (a * b * a * a * a * b * b)
  + (6 / 9216 : 𝕂) • (a * b * a * a * b * a * b)
  + (1 / 9216 : 𝕂) • (a * b * a * a * b * b * a)
  + (6 / 9216 : 𝕂) • (a * b * a * b * a * a * b)
  + (-16 / 9216 : 𝕂) • (a * b * a * b * a * b * a)
  + (5 / 9216 : 𝕂) • (a * b * a * b * b * a * a)
  + (-1 / 9216 : 𝕂) • (a * b * b * a * a * a * b)
  + (1 / 9216 : 𝕂) • (a * b * b * a * a * b * a)
  + (2 / 9216 : 𝕂) • (a * b * b * a * b * a * a)
  + (-1 / 9216 : 𝕂) • (a * b * b * b * a * a * a)
  + (2 / 9216 : 𝕂) • (b * a * a * a * a * b * b)
  + (-4 / 9216 : 𝕂) • (b * a * a * a * b * a * b)
  + (-1 / 9216 : 𝕂) • (b * a * a * a * b * b * a)
  + (6 / 9216 : 𝕂) • (b * a * a * b * a * b * a)
  + (-2 / 9216 : 𝕂) • (b * a * a * b * b * a * a)
  + (-4 / 9216 : 𝕂) • (b * a * b * a * a * a * b)
  + (6 / 9216 : 𝕂) • (b * a * b * a * a * b * a)
  + (-4 / 9216 : 𝕂) • (b * a * b * a * b * a * a)
  + (1 / 9216 : 𝕂) • (b * a * b * b * a * a * a)
  + (2 / 9216 : 𝕂) • (b * b * a * a * a * a * b)
  + (-3 / 9216 : 𝕂) • (b * b * a * a * a * b * a)
  + (1 / 9216 : 𝕂) • (b * b * a * a * b * a * a)

/-- **6-piece decomposition of `septic_d7_perturbation_poly`** (polynomial form).

CAS-verified at `scripts/verify_d7_operator_decomp.py`: the polynomial
`septic_d7_perturbation_poly(a, b)` equals the sum of 6 operator-form
pieces (P_2, P_3, P_4, P_5, Cross(V_2, V_3), Cross(V_2, V_4)) defined above.

This is the polynomial-form Phase B-septic identity foundation. The
operator-form Phase B-septic identity — where each piece equals a specific
BCH-series expression (e.g., `septic_d7_P5_poly = (bch(x+V_5, ½a) − bch(x, ½a))_deg7`)
— will be established by separate `match_scalars` lemmas for each piece
in a follow-up session, then combined with this decomposition to produce
the joint Lipschitz-style bound dropping O(s⁷) to O(s⁹).

(Section-level `maxHeartbeats 64000000` covers this proof.) -/
theorem septic_d7_perturbation_poly_pieces_decomp
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    septic_d7_perturbation_poly 𝕂 a b =
      septic_d7_P2_poly 𝕂 a b + septic_d7_P3_poly 𝕂 a b +
        septic_d7_P4_poly 𝕂 a b + septic_d7_P5_poly 𝕂 a b +
        septic_d7_cross_V2_V3_poly 𝕂 a b + septic_d7_cross_V2_V4_poly 𝕂 a b := by
  unfold septic_d7_perturbation_poly
        septic_d7_P2_poly septic_d7_P3_poly septic_d7_P4_poly septic_d7_P5_poly
        septic_d7_cross_V2_V3_poly septic_d7_cross_V2_V4_poly
  match_scalars <;> ring

/-! ### Operator-form identity for `septic_d7_P5_poly`

The simplest of the 6 pieces: P_5 captures only the linear-in-V_5
perturbation of C_3 at deg 7 (since C_3 has deg 3, replacing one z with
V_5 gives deg 3 + (5-1) = 7; higher-order V_5 exceeds deg 7).

Using the Dynkin formula `C_3(z, y) = (1/12)·([z, [z, y]] + [y, [y, z]])`,
the linear-in-V_5 perturbation when z → x + V_5 gives:

  ΔC_3_lin(V_5, x, a') = (1/12)·([V_5, [x, a']]
                                 + [x, [V_5, a']]
                                 + [a', [a', V_5]])

This is the deg-7 analog of the quintic Phase B piece `deltaC3_lin_V3_eq`
at one higher V_k level (V_3 → V_5, same operator structure).

CAS-verified at `scripts/verify_P5_operator_form.py`: both forms produce
identical 100-term polynomial in {a, b} (LCM 276480, Σ|num|/LCM ≈ 0.0124).
-/

/-- **septic_d7_P5_op_form**: the V_5-only perturbation piece P_5
equals the explicit Lie polynomial form `ΔC_3_lin(V_5, x, a')`. -/
theorem septic_d7_P5_op_form
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let V₅ : 𝔸 := bch_quintic_term 𝕂 a' b
    let x : 𝔸 := a' + b
    septic_d7_P5_poly 𝕂 a b =
      (12 : 𝕂)⁻¹ • (V₅ * (x * a' - a' * x) - (x * a' - a' * x) * V₅) +
      (12 : 𝕂)⁻¹ • (x * (V₅ * a' - a' * V₅) - (V₅ * a' - a' * V₅) * x) +
      (12 : 𝕂)⁻¹ • (a' * (a' * V₅ - V₅ * a') - (a' * V₅ - V₅ * a') * a') := by
  intro a' V₅ x
  show _ = _
  simp only [show a' = ((2 : 𝕂)⁻¹ • a : 𝔸) from rfl,
             show V₅ = bch_quintic_term 𝕂 a' b from rfl,
             show x = ((2 : 𝕂)⁻¹ • a + b : 𝔸) from rfl]
  unfold septic_d7_P5_poly bch_quintic_term
        bch_quintic_group_1 bch_quintic_group_4 bch_quintic_group_6 bch_quintic_group_24
  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,
             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]
  match_scalars <;> ring

/-! ### Operator-form identity for `septic_d7_P4_poly`

The second-simplest piece: P_4 captures only the linear-in-V_4 perturbation
of C_4 at deg 7 (C_4 has deg 4; replacing one z with V_4 gives deg 4+3 = 7;
higher orders in V_4 exceed deg 7).

Using `bch_quartic_term(z, y) = -(1/24)·[y, [z, [z, y]]]`, the linear-in-V_4
perturbation when z → x + V_4 gives:

  ΔC_4_lin(V_4, x, a') = -(1/24)·([a', [V_4, [x, a']]] + [a', [x, [V_4, a']]])

Deg-7 analog of the quintic `deltaC4_lin_V2_eq` (V_2 case) at one higher V_k
level. CAS-verified at `scripts/verify_P4_operator_form.py`: both forms
produce identical 35-term polynomial (LCM 18432, Σ|num|/LCM ≈ 0.0093).
-/

/-- **septic_d7_P4_op_form**: the V_4-only perturbation piece P_4
equals the explicit Lie polynomial form `ΔC_4_lin(V_4, x, a')`. -/
theorem septic_d7_P4_op_form
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let V₄ : 𝔸 := bch_quartic_term 𝕂 a' b
    let x : 𝔸 := a' + b
    septic_d7_P4_poly 𝕂 a b =
      (0 : 𝔸) - (24 : 𝕂)⁻¹ • (a' * (V₄ * (x * a' - a' * x) - (x * a' - a' * x) * V₄) -
                       (V₄ * (x * a' - a' * x) - (x * a' - a' * x) * V₄) * a') -
      (24 : 𝕂)⁻¹ • (a' * (x * (V₄ * a' - a' * V₄) - (V₄ * a' - a' * V₄) * x) -
                       (x * (V₄ * a' - a' * V₄) - (V₄ * a' - a' * V₄) * x) * a') := by
  intro a' V₄ x
  show _ = _
  simp only [show a' = ((2 : 𝕂)⁻¹ • a : 𝔸) from rfl,
             show V₄ = bch_quartic_term 𝕂 a' b from rfl,
             show x = ((2 : 𝕂)⁻¹ • a + b : 𝔸) from rfl]
  unfold septic_d7_P4_poly bch_quartic_term
  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,
             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]
  match_scalars <;> ring

/-! ### Operator-form identity for `septic_d7_cross_V2_V4_poly`

The Cross(V_2, V_4) piece: bilinear V_2·V_4 from C_3 (deg 3+1+3 = 7) is
the only deg-7 contribution; bilinear from C_p ≥ 4 has deg ≥ 8, and
higher-order in V_2 or V_4 separately also exceed deg 7.

Using C_3(z, y) = (1/12)·([z, [z, y]] + [y, [y, z]]), the bilinear V_2·V_4
part comes only from [z, [z, y]] (2 z positions); the second term [y, [y, z]]
has only 1 z position so admits no bilinear substitution.

  ΔC_3_bil(V_2, V_4, a') = (1/12)·([V_2, [V_4, a']] + [V_4, [V_2, a']])

CAS-verified at `scripts/verify_cross_V2_V4_operator_form.py`: both forms
produce identical 30-term polynomial (LCM 9216, Σ|num|/LCM ≈ 0.0104).
-/

/-- **septic_d7_cross_V2_V4_op_form**: the V_2·V_4 cross perturbation piece
equals the explicit bilinear Lie polynomial form `ΔC_3_bil(V_2, V_4, a')`. -/
theorem septic_d7_cross_V2_V4_op_form
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a')
    let V₄ : 𝔸 := bch_quartic_term 𝕂 a' b
    septic_d7_cross_V2_V4_poly 𝕂 a b =
      (12 : 𝕂)⁻¹ • (V₂ * (V₄ * a' - a' * V₄) - (V₄ * a' - a' * V₄) * V₂) +
      (12 : 𝕂)⁻¹ • (V₄ * (V₂ * a' - a' * V₂) - (V₂ * a' - a' * V₂) * V₄) := by
  intro a' V₂ V₄
  show _ = _
  simp only [show a' = ((2 : 𝕂)⁻¹ • a : 𝔸) from rfl,
             show V₂ = ((2 : 𝕂)⁻¹ • (a' * b - b * a') : 𝔸) from rfl,
             show V₄ = bch_quartic_term 𝕂 a' b from rfl]
  unfold septic_d7_cross_V2_V4_poly bch_quartic_term
  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,
             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]
  match_scalars <;> ring

/-! ### Operator-form identity for `septic_d7_cross_V2_V3_poly`

The Cross(V_2, V_3) piece: contrary to the original CAS script docstring
(which mentioned a "trilinear V_2²·V_3 from C_3" contribution), CAS
verification at `scripts/verify_cross_V2_V3_operator_form.py` shows that
the ONLY deg-7 contribution is bilinear V_2·V_3 from C_4 (deg 4+1+2 = 7).

Higher-order terms vanish: trilinear V_2²·V_3 would need a C_p with 3+
z-positions, but C_3 has only 2 z-positions in `[z, [z, y]]` (and 1 in
`[y, [y, z]]`), so trilinear from C_3 is impossible. Higher C_p with 3+
z-positions would give deg ≥ p+4 ≥ 8 > 7.

Using C_4(z, y) = -(1/24)·[y, [z, [z, y]]], the bilinear V_2·V_3 part:

  ΔC_4_bil(V_2, V_3, a') = -(1/24)·{[a', [V_2, [V_3, a']]] + [a', [V_3, [V_2, a']]]}

CAS-verified: both forms produce identical 41-term polynomial (LCM 18432,
Σ|num|/LCM ≈ 0.0089).
-/

/-- **septic_d7_cross_V2_V3_op_form**: the V_2·V_3 cross perturbation piece
equals the explicit bilinear Lie polynomial form `ΔC_4_bil(V_2, V_3, a')`. -/
theorem septic_d7_cross_V2_V3_op_form
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let V₂ : 𝔸 := (2 : 𝕂)⁻¹ • (a' * b - b * a')
    let V₃ : 𝔸 := bch_cubic_term 𝕂 a' b
    septic_d7_cross_V2_V3_poly 𝕂 a b =
      (0 : 𝔸)
        - (24 : 𝕂)⁻¹ • (a' * (V₂ * (V₃ * a' - a' * V₃) - (V₃ * a' - a' * V₃) * V₂) -
                         (V₂ * (V₃ * a' - a' * V₃) - (V₃ * a' - a' * V₃) * V₂) * a')
        - (24 : 𝕂)⁻¹ • (a' * (V₃ * (V₂ * a' - a' * V₂) - (V₂ * a' - a' * V₂) * V₃) -
                         (V₃ * (V₂ * a' - a' * V₂) - (V₂ * a' - a' * V₂) * V₃) * a') := by
  intro a' V₂ V₃
  show _ = _
  simp only [show a' = ((2 : 𝕂)⁻¹ • a : 𝔸) from rfl,
             show V₂ = ((2 : 𝕂)⁻¹ • (a' * b - b * a') : 𝔸) from rfl,
             show V₃ = bch_cubic_term 𝕂 a' b from rfl]
  unfold septic_d7_cross_V2_V3_poly bch_cubic_term
  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,
             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]
  match_scalars <;> ring

/-! ### Sub-piece decomposition of `septic_d7_P3_poly`

P_3 captures the V_3-only deg-7 perturbation, which arises from 2 distinct
operator contributions:
  1. C_3 quadratic-in-V_3: `(1/12)·[V_3, [V_3, a']]` — Dynkin-expressible.
  2. C_5 linear-in-V_3: the perturbation of `bch_quintic_term` linearized
     in V_3, restricted to deg 7. Not directly Dynkin-expressible in Lean
     since `bch_quintic_term` is defined in monomial form, not Lie form.

To enable operator-form analysis, we split P_3 into 2 sub-piece polynomial
DEFs: a Dynkin-expressible piece `septic_d7_P3_C3_quad_poly` and a residual
`septic_d7_P3_C5_lin_poly = P_3 − C3_quad`. Only the C_3 quad piece has
a direct operator-form identity here; the C_5 lin piece's operator
interpretation will be handled via a Lipschitz-style bound on
`bch_quintic_term` differences in a future session.

CAS-verified at `scripts/verify_P3_decomp.py`. -/

/-- **septic_d7_P3_C3_quad_poly**: C_3 quadratic-in-V_3 part of P_3 at deg 7. Equals (1/12)·[V_3, [V_3, a']] where V_3 = bch_cubic_term(½a, b), a' = ½a. The simpler of the 2 sub-pieces of P_3 (Dynkin-expressible).
   CAS-derived; denominator 55296, 67 terms, Σ|num|/LCM ≈ 0.0087. -/
noncomputable def septic_d7_P3_C3_quad_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (1 / 55296 : 𝕂) • (a * a * a * b * a * a * b)
  + (-2 / 55296 : 𝕂) • (a * a * a * b * a * b * a)
  + (2 / 55296 : 𝕂) • (a * a * a * b * a * b * b)
  + (1 / 55296 : 𝕂) • (a * a * a * b * b * a * a)
  + (-4 / 55296 : 𝕂) • (a * a * a * b * b * a * b)
  + (2 / 55296 : 𝕂) • (a * a * a * b * b * b * a)
  + (-4 / 55296 : 𝕂) • (a * a * b * a * a * a * b)
  + (9 / 55296 : 𝕂) • (a * a * b * a * a * b * a)
  + (-8 / 55296 : 𝕂) • (a * a * b * a * a * b * b)
  + (-6 / 55296 : 𝕂) • (a * a * b * a * b * a * a)
  + (16 / 55296 : 𝕂) • (a * a * b * a * b * a * b)
  + (-6 / 55296 : 𝕂) • (a * a * b * a * b * b * a)
  + (1 / 55296 : 𝕂) • (a * a * b * b * a * a * a)
  + (2 / 55296 : 𝕂) • (a * a * b * b * a * a * b)
  + (-8 / 55296 : 𝕂) • (a * a * b * b * a * b * a)
  + (4 / 55296 : 𝕂) • (a * a * b * b * a * b * b)
  + (4 / 55296 : 𝕂) • (a * a * b * b * b * a * a)
  + (-8 / 55296 : 𝕂) • (a * a * b * b * b * a * b)
  + (4 / 55296 : 𝕂) • (a * a * b * b * b * b * a)
  + (5 / 55296 : 𝕂) • (a * b * a * a * a * a * b)
  + (-12 / 55296 : 𝕂) • (a * b * a * a * a * b * a)
  + (10 / 55296 : 𝕂) • (a * b * a * a * a * b * b)
  + (9 / 55296 : 𝕂) • (a * b * a * a * b * a * a)
  + (-20 / 55296 : 𝕂) • (a * b * a * a * b * a * b)
  + (6 / 55296 : 𝕂) • (a * b * a * a * b * b * a)
  + (-2 / 55296 : 𝕂) • (a * b * a * b * a * a * a)
  + (-4 / 55296 : 𝕂) • (a * b * a * b * a * a * b)
  + (16 / 55296 : 𝕂) • (a * b * a * b * a * b * a)
  + (-8 / 55296 : 𝕂) • (a * b * a * b * a * b * b)
  + (-8 / 55296 : 𝕂) • (a * b * a * b * b * a * a)
  + (16 / 55296 : 𝕂) • (a * b * a * b * b * a * b)
  + (-8 / 55296 : 𝕂) • (a * b * a * b * b * b * a)
  + (-2 / 55296 : 𝕂) • (a * b * b * a * a * a * b)
  + (6 / 55296 : 𝕂) • (a * b * b * a * a * b * a)
  + (-4 / 55296 : 𝕂) • (a * b * b * a * a * b * b)
  + (-6 / 55296 : 𝕂) • (a * b * b * a * b * a * a)
  + (8 / 55296 : 𝕂) • (a * b * b * a * b * a * b)
  + (2 / 55296 : 𝕂) • (a * b * b * b * a * a * a)
  + (-8 / 55296 : 𝕂) • (a * b * b * b * a * b * a)
  + (4 / 55296 : 𝕂) • (a * b * b * b * b * a * a)
  + (-2 / 55296 : 𝕂) • (b * a * a * a * a * a * b)
  + (5 / 55296 : 𝕂) • (b * a * a * a * a * b * a)
  + (-4 / 55296 : 𝕂) • (b * a * a * a * a * b * b)
  + (-4 / 55296 : 𝕂) • (b * a * a * a * b * a * a)
  + (8 / 55296 : 𝕂) • (b * a * a * a * b * a * b)
  + (-2 / 55296 : 𝕂) • (b * a * a * a * b * b * a)
  + (1 / 55296 : 𝕂) • (b * a * a * b * a * a * a)
  + (-4 / 55296 : 𝕂) • (b * a * a * b * a * b * a)
  + (2 / 55296 : 𝕂) • (b * a * a * b * b * a * a)
  + (8 / 55296 : 𝕂) • (b * a * b * a * a * a * b)
  + (-20 / 55296 : 𝕂) • (b * a * b * a * a * b * a)
  + (16 / 55296 : 𝕂) • (b * a * b * a * a * b * b)
  + (16 / 55296 : 𝕂) • (b * a * b * a * b * a * a)
  + (-32 / 55296 : 𝕂) • (b * a * b * a * b * a * b)
  + (8 / 55296 : 𝕂) • (b * a * b * a * b * b * a)
  + (-4 / 55296 : 𝕂) • (b * a * b * b * a * a * a)
  + (16 / 55296 : 𝕂) • (b * a * b * b * a * b * a)
  + (-8 / 55296 : 𝕂) • (b * a * b * b * b * a * a)
  + (-4 / 55296 : 𝕂) • (b * b * a * a * a * a * b)
  + (10 / 55296 : 𝕂) • (b * b * a * a * a * b * a)
  + (-8 / 55296 : 𝕂) • (b * b * a * a * a * b * b)
  + (-8 / 55296 : 𝕂) • (b * b * a * a * b * a * a)
  + (16 / 55296 : 𝕂) • (b * b * a * a * b * a * b)
  + (-4 / 55296 : 𝕂) • (b * b * a * a * b * b * a)
  + (2 / 55296 : 𝕂) • (b * b * a * b * a * a * a)
  + (-8 / 55296 : 𝕂) • (b * b * a * b * a * b * a)
  + (4 / 55296 : 𝕂) • (b * b * a * b * b * a * a)

/-- **septic_d7_P3_C5_lin_poly**: C_5 linear-in-V_3 part of P_3 at deg 7. Defined as septic_d7_P3_poly - septic_d7_P3_C3_quad_poly (the residual after extracting the C_3 quadratic piece). Operator-form interpretation: the linear-in-V_3 perturbation of bch_quintic_term restricted to deg 7.
   CAS-derived; denominator 276480, 108 terms, Σ|num|/LCM ≈ 0.0271. -/
noncomputable def septic_d7_P3_C5_lin_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-7 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  + (37 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  + (-2 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  + (-87 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  + (26 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  + (-40 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  + (-9 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  + (54 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  + (-14 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  + (24 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  + (118 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  + (-93 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  + (110 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  + (54 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  + (-136 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  + (36 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  + (-4 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  + (-9 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  + (4 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  + (-34 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  + (-76 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  + (20 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  + (-24 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  + (32 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  + (-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  + (-90 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  + (124 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  + (-74 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  + (-93 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  + (20 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  + (-18 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  + (-92 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  + (26 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  + (100 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  + (32 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  + (212 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  + (-34 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  + (32 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  + (-52 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  + (8 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  + (-2 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  + (-30 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  + (-18 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  + (-104 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  + (36 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  + (172 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  + (-24 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  + (32 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  + (-14 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  + (-52 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  + (-52 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  + (-48 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  + (32 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  + (40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  + (-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  + (36 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  + (-90 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  + (4 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  + (118 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  + (88 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  + (-30 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  + (-87 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  + (-192 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  + (100 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  + (-48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  + (4 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  + (192 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  + (-52 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  + (32 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  + (37 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  + (88 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  + (20 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  + (272 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  + (-136 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  + (-832 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  + (172 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  + (-96 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  + (54 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  + (192 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  + (32 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  + (48 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  + (-24 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  + (-64 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  + (40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  + (-7 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  + (4 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  + (-74 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  + (-112 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  + (110 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  + (272 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  + (-104 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  + (-40 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  + (-48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  + (212 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  + (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  + (-76 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  + (48 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  + (-48 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  + (-92 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  + (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  + (-4 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  + (-96 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  + (32 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  + (24 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  + (32 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  + (8 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  + (-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)

/-- **P_3 sub-piece decomposition**: split septic_d7_P3_poly into its two
operator components (C_3 quad + C_5 lin). -/
theorem septic_d7_P3_pieces_decomp
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    septic_d7_P3_poly 𝕂 a b =
      septic_d7_P3_C3_quad_poly 𝕂 a b + septic_d7_P3_C5_lin_poly 𝕂 a b := by
  unfold septic_d7_P3_poly septic_d7_P3_C3_quad_poly septic_d7_P3_C5_lin_poly
  match_scalars <;> ring

/-- **septic_d7_P3_C3_quad_op_form**: the C_3 quadratic-in-V_3 sub-piece of
P_3 equals the explicit Dynkin Lie polynomial `(1/12)·[V_3, [V_3, a']]`. -/
theorem septic_d7_P3_C3_quad_op_form
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    let a' : 𝔸 := (2 : 𝕂)⁻¹ • a
    let V₃ : 𝔸 := bch_cubic_term 𝕂 a' b
    septic_d7_P3_C3_quad_poly 𝕂 a b =
      (12 : 𝕂)⁻¹ • (V₃ * (V₃ * a' - a' * V₃) - (V₃ * a' - a' * V₃) * V₃) := by
  intro a' V₃
  show _ = _
  simp only [show a' = ((2 : 𝕂)⁻¹ • a : 𝔸) from rfl,
             show V₃ = bch_cubic_term 𝕂 a' b from rfl]
  unfold septic_d7_P3_C3_quad_poly bch_cubic_term
  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,
             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,
             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]
  match_scalars <;> ring

/-! ### Sub-piece decomposition of `septic_d7_P2_poly`

P_2 captures the V_2-only deg-7 perturbation. At deg 7, the contributions are:
  • Linear-in-V_2 from C_6 (deg 6+1 = 7).
  • Quadratic-in-V_2 from C_5 (deg 5+2 = 7).
  • Higher orders (cubic from C_4, quartic from C_3) are IMPOSSIBLE — they
    would need C_p with 3+ or 4+ z-positions, but C_4 has 2 and C_3 has 2.

So P_2 has only 2 sub-pieces, NOT 4 as initially thought. Both use higher-k
bch_term defs (in monomial form in Lean, not Dynkin Lie form), so neither
has a clean Dynkin-expressible operator form. Both remain as polynomial
DEFs; their operator interpretation will be via Lipschitz bounds on
`bch_sextic_term` and `bch_quintic_term` in a future session.

CAS-verified at `scripts/verify_P2_decomp.py` (using forward/backward
symmetry trick: half-sum at deg 7 = even-in-V_2 part = C_5 quad piece;
half-diff at deg 7 = odd-in-V_2 part = C_6 lin piece). -/

/-- **septic_d7_P2_C6_lin_poly**: C_6 linear-in-V_2 part of P_2 at deg 7. Equals the deg-7 part of (bch_sextic_term(x+V_2, ½a) - bch_sextic_term(x, ½a)) where x = ½a+b, V_2 = ½·[½a, b]. Not Dynkin-expressible in Lean (bch_sextic_term is monomial form), but bounded via Lipschitz on bch_sextic_term.
   CAS-derived; denominator 92160, 60 terms, Σ|num|/LCM ≈ 0.0184. -/
noncomputable def septic_d7_P2_C6_lin_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-3 / 92160 : 𝕂) • (a * a * a * a * a * a * b)
  + (18 / 92160 : 𝕂) • (a * a * a * a * a * b * a)
  + (12 / 92160 : 𝕂) • (a * a * a * a * a * b * b)
  + (-45 / 92160 : 𝕂) • (a * a * a * a * b * a * a)
  + (-33 / 92160 : 𝕂) • (a * a * a * a * b * a * b)
  + (-27 / 92160 : 𝕂) • (a * a * a * a * b * b * a)
  + (-14 / 92160 : 𝕂) • (a * a * a * a * b * b * b)
  + (60 / 92160 : 𝕂) • (a * a * a * b * a * a * a)
  + (27 / 92160 : 𝕂) • (a * a * a * b * a * a * b)
  + (78 / 92160 : 𝕂) • (a * a * a * b * a * b * a)
  + (26 / 92160 : 𝕂) • (a * a * a * b * a * b * b)
  + (15 / 92160 : 𝕂) • (a * a * a * b * b * a * a)
  + (6 / 92160 : 𝕂) • (a * a * a * b * b * a * b)
  + (24 / 92160 : 𝕂) • (a * a * a * b * b * b * a)
  + (4 / 92160 : 𝕂) • (a * a * a * b * b * b * b)
  + (-45 / 92160 : 𝕂) • (a * a * b * a * a * a * a)
  + (-18 / 92160 : 𝕂) • (a * a * b * a * a * a * b)
  + (-27 / 92160 : 𝕂) • (a * a * b * a * a * b * a)
  + (16 / 92160 : 𝕂) • (a * a * b * a * a * b * b)
  + (-90 / 92160 : 𝕂) • (a * a * b * a * b * a * a)
  + (-64 / 92160 : 𝕂) • (a * a * b * a * b * a * b)
  + (-46 / 92160 : 𝕂) • (a * a * b * a * b * b * a)
  + (-16 / 92160 : 𝕂) • (a * a * b * a * b * b * b)
  + (15 / 92160 : 𝕂) • (a * a * b * b * a * a * a)
  + (16 / 92160 : 𝕂) • (a * a * b * b * a * a * b)
  + (14 / 92160 : 𝕂) • (a * a * b * b * a * b * a)
  + (24 / 92160 : 𝕂) • (a * a * b * b * a * b * b)
  + (-20 / 92160 : 𝕂) • (a * a * b * b * b * a * a)
  + (-16 / 92160 : 𝕂) • (a * a * b * b * b * a * b)
  + (-4 / 92160 : 𝕂) • (a * a * b * b * b * b * a)
  + (18 / 92160 : 𝕂) • (a * b * a * a * a * a * a)
  + (36 / 92160 : 𝕂) • (a * b * a * a * a * b * a)
  + (-27 / 92160 : 𝕂) • (a * b * a * a * b * a * a)
  + (-32 / 92160 : 𝕂) • (a * b * a * a * b * b * a)
  + (78 / 92160 : 𝕂) • (a * b * a * b * a * a * a)
  + (128 / 92160 : 𝕂) • (a * b * a * b * a * b * a)
  + (14 / 92160 : 𝕂) • (a * b * a * b * b * a * a)
  + (32 / 92160 : 𝕂) • (a * b * a * b * b * b * a)
  + (-27 / 92160 : 𝕂) • (a * b * b * a * a * a * a)
  + (-32 / 92160 : 𝕂) • (a * b * b * a * a * b * a)
  + (-46 / 92160 : 𝕂) • (a * b * b * a * b * a * a)
  + (-48 / 92160 : 𝕂) • (a * b * b * a * b * b * a)
  + (24 / 92160 : 𝕂) • (a * b * b * b * a * a * a)
  + (32 / 92160 : 𝕂) • (a * b * b * b * a * b * a)
  + (-4 / 92160 : 𝕂) • (a * b * b * b * b * a * a)
  + (-3 / 92160 : 𝕂) • (b * a * a * a * a * a * a)
  + (-18 / 92160 : 𝕂) • (b * a * a * a * b * a * a)
  + (27 / 92160 : 𝕂) • (b * a * a * b * a * a * a)
  + (16 / 92160 : 𝕂) • (b * a * a * b * b * a * a)
  + (-33 / 92160 : 𝕂) • (b * a * b * a * a * a * a)
  + (-64 / 92160 : 𝕂) • (b * a * b * a * b * a * a)
  + (6 / 92160 : 𝕂) • (b * a * b * b * a * a * a)
  + (-16 / 92160 : 𝕂) • (b * a * b * b * b * a * a)
  + (12 / 92160 : 𝕂) • (b * b * a * a * a * a * a)
  + (16 / 92160 : 𝕂) • (b * b * a * a * b * a * a)
  + (26 / 92160 : 𝕂) • (b * b * a * b * a * a * a)
  + (24 / 92160 : 𝕂) • (b * b * a * b * b * a * a)
  + (-14 / 92160 : 𝕂) • (b * b * b * a * a * a * a)
  + (-16 / 92160 : 𝕂) • (b * b * b * a * b * a * a)
  + (4 / 92160 : 𝕂) • (b * b * b * b * a * a * a)

/-- **septic_d7_P2_C5_quad_poly**: C_5 quadratic-in-V_2 part of P_2 at deg 7. Equals the deg-7 part of (bch_quintic_term(x+V_2, ½a) - bch_quintic_term(x, ½a)). Not Dynkin-expressible (bch_quintic_term is monomial form). The bch_quintic_term Lipschitz bound gives bound K·s⁴·‖V_2‖ ≤ K·s⁶ on the FULL diff; the deg-7 quadratic piece is a residual after the deg-6 linear piece.
   CAS-derived; denominator 92160, 79 terms, Σ|num|/LCM ≈ 0.0207. -/
noncomputable def septic_d7_P2_C5_quad_poly (𝕂 : Type*) [RCLike 𝕂]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=
    (-7 / 92160 : 𝕂) • (a * a * a * a * b * a * b)
  + (7 / 92160 : 𝕂) • (a * a * a * a * b * b * a)
  + (30 / 92160 : 𝕂) • (a * a * a * b * a * a * b)
  + (-32 / 92160 : 𝕂) • (a * a * a * b * a * b * a)
  + (14 / 92160 : 𝕂) • (a * a * a * b * a * b * b)
  + (2 / 92160 : 𝕂) • (a * a * a * b * b * a * a)
  + (-14 / 92160 : 𝕂) • (a * a * a * b * b * b * a)
  + (-50 / 92160 : 𝕂) • (a * a * b * a * a * a * b)
  + (60 / 92160 : 𝕂) • (a * a * b * a * a * b * a)
  + (-40 / 92160 : 𝕂) • (a * a * b * a * a * b * b)
  + (-12 / 92160 : 𝕂) • (a * a * b * a * b * a * a)
  + (8 / 92160 : 𝕂) • (a * a * b * a * b * a * b)
  + (30 / 92160 : 𝕂) • (a * a * b * a * b * b * a)
  + (-4 / 92160 : 𝕂) • (a * a * b * a * b * b * b)
  + (2 / 92160 : 𝕂) • (a * a * b * b * a * a * a)
  + (-14 / 92160 : 𝕂) • (a * a * b * b * a * a * b)
  + (20 / 92160 : 𝕂) • (a * a * b * b * a * b * a)
  + (-4 / 92160 : 𝕂) • (a * a * b * b * b * a * a)
  + (4 / 92160 : 𝕂) • (a * a * b * b * b * b * a)
  + (45 / 92160 : 𝕂) • (a * b * a * a * a * a * b)
  + (-80 / 92160 : 𝕂) • (a * b * a * a * a * b * a)
  + (10 / 92160 : 𝕂) • (a * b * a * a * a * b * b)
  + (60 / 92160 : 𝕂) • (a * b * a * a * b * a * a)
  + (44 / 92160 : 𝕂) • (a * b * a * a * b * a * b)
  + (6 / 92160 : 𝕂) • (a * b * a * a * b * b * a)
  + (20 / 92160 : 𝕂) • (a * b * a * a * b * b * b)
  + (-32 / 92160 : 𝕂) • (a * b * a * b * a * a * a)
  + (4 / 92160 : 𝕂) • (a * b * a * b * a * a * b)
  + (-112 / 92160 : 𝕂) • (a * b * a * b * a * b * a)
  + (-28 / 92160 : 𝕂) • (a * b * a * b * a * b * b)
  + (20 / 92160 : 𝕂) • (a * b * a * b * b * a * a)
  + (16 / 92160 : 𝕂) • (a * b * a * b * b * a * b)
  + (-20 / 92160 : 𝕂) • (a * b * a * b * b * b * a)
  + (7 / 92160 : 𝕂) • (a * b * b * a * a * a * a)
  + (6 / 92160 : 𝕂) • (a * b * b * a * a * a * b)
  + (6 / 92160 : 𝕂) • (a * b * b * a * a * b * a)
  + (4 / 92160 : 𝕂) • (a * b * b * a * a * b * b)
  + (30 / 92160 : 𝕂) • (a * b * b * a * b * a * a)
  + (-4 / 92160 : 𝕂) • (a * b * b * a * b * a * b)
  + (24 / 92160 : 𝕂) • (a * b * b * a * b * b * a)
  + (-14 / 92160 : 𝕂) • (a * b * b * b * a * a * a)
  + (4 / 92160 : 𝕂) • (a * b * b * b * a * a * b)
  + (-20 / 92160 : 𝕂) • (a * b * b * b * a * b * a)
  + (4 / 92160 : 𝕂) • (a * b * b * b * b * a * a)
  + (-18 / 92160 : 𝕂) • (b * a * a * a * a * a * b)
  + (45 / 92160 : 𝕂) • (b * a * a * a * a * b * a)
  + (16 / 92160 : 𝕂) • (b * a * a * a * a * b * b)
  + (-50 / 92160 : 𝕂) • (b * a * a * a * b * a * a)
  + (-80 / 92160 : 𝕂) • (b * a * a * a * b * a * b)
  + (6 / 92160 : 𝕂) • (b * a * a * a * b * b * a)
  + (-16 / 92160 : 𝕂) • (b * a * a * a * b * b * b)
  + (30 / 92160 : 𝕂) • (b * a * a * b * a * a * a)
  + (96 / 92160 : 𝕂) • (b * a * a * b * a * a * b)
  + (4 / 92160 : 𝕂) • (b * a * a * b * a * b * a)
  + (40 / 92160 : 𝕂) • (b * a * a * b * a * b * b)
  + (-14 / 92160 : 𝕂) • (b * a * a * b * b * a * a)
  + (-16 / 92160 : 𝕂) • (b * a * a * b * b * a * b)
  + (4 / 92160 : 𝕂) • (b * a * a * b * b * b * a)
  + (-7 / 92160 : 𝕂) • (b * a * b * a * a * a * a)
  + (-80 / 92160 : 𝕂) • (b * a * b * a * a * a * b)
  + (44 / 92160 : 𝕂) • (b * a * b * a * a * b * a)
  + (-40 / 92160 : 𝕂) • (b * a * b * a * a * b * b)
  + (8 / 92160 : 𝕂) • (b * a * b * a * b * a * a)
  + (32 / 92160 : 𝕂) • (b * a * b * a * b * a * b)
  + (-4 / 92160 : 𝕂) • (b * a * b * a * b * b * a)
  + (-16 / 92160 : 𝕂) • (b * a * b * b * a * a * b)
  + (16 / 92160 : 𝕂) • (b * a * b * b * a * b * a)
  + (16 / 92160 : 𝕂) • (b * b * a * a * a * a * b)
  + (10 / 92160 : 𝕂) • (b * b * a * a * a * b * a)
  + (24 / 92160 : 𝕂) • (b * b * a * a * a * b * b)
  + (-40 / 92160 : 𝕂) • (b * b * a * a * b * a * a)
  + (-40 / 92160 : 𝕂) • (b * b * a * a * b * a * b)
  + (4 / 92160 : 𝕂) • (b * b * a * a * b * b * a)
  + (14 / 92160 : 𝕂) • (b * b * a * b * a * a * a)
  + (40 / 92160 : 𝕂) • (b * b * a * b * a * a * b)
  + (-28 / 92160 : 𝕂) • (b * b * a * b * a * b * a)
  + (-16 / 92160 : 𝕂) • (b * b * b * a * a * a * b)
  + (20 / 92160 : 𝕂) • (b * b * b * a * a * b * a)
  + (-4 / 92160 : 𝕂) • (b * b * b * a * b * a * a)

/-- **P_2 sub-piece decomposition**: split septic_d7_P2_poly into its two
operator components (C_6 lin + C_5 quad). -/
theorem septic_d7_P2_pieces_decomp
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    septic_d7_P2_poly 𝕂 a b =
      septic_d7_P2_C6_lin_poly 𝕂 a b + septic_d7_P2_C5_quad_poly 𝕂 a b := by
  unfold septic_d7_P2_poly septic_d7_P2_C6_lin_poly septic_d7_P2_C5_quad_poly
  match_scalars <;> ring

/-! ### Fully expanded 8-sub-piece decomposition of `septic_d7_perturbation_poly`

The 6-piece decomposition (P_2..P_5, Cross_V2_V3, Cross_V2_V4) combined
with the further sub-piece splits of P_3 (C_3_quad + C_5_lin) and P_2
(C_6_lin + C_5_quad) gives a fully-expanded 8-piece operator-form
decomposition of `septic_d7_perturbation_poly`:

    septic_d7_perturbation_poly =
      P_2_C6_lin + P_2_C5_quad
      + P_3_C3_quad + P_3_C5_lin
      + P_4 + P_5
      + Cross_V2_V3 + Cross_V2_V4

Each piece corresponds to a specific (C_k, V_{j_1}·...·V_{j_n}) operator
contribution at deg 7. 5 of these 8 pieces have Dynkin Lie-polynomial
operator-form identities (P_4, P_5, Cross_V2_V3, Cross_V2_V4, P_3_C3_quad);
the other 3 (P_2_C6_lin, P_2_C5_quad, P_3_C5_lin) use bch_sextic_term and
bch_quintic_term (monomial form in Lean) and remain as polynomial DEFs.

This convenience identity directly combines the 3 prior decomposition
theorems (`septic_d7_perturbation_poly_pieces_decomp` +
`septic_d7_P3_pieces_decomp` + `septic_d7_P2_pieces_decomp`). It's the
canonical entry point for the future joint analysis combining d7_pert
with matching operator-form pieces in Group F (d8_pert) and Group CD-quintic
for the eventual O(s⁹) joint bound. -/
theorem septic_d7_perturbation_poly_full_pieces_decomp
    {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    (a b : 𝔸) :
    septic_d7_perturbation_poly 𝕂 a b =
      septic_d7_P2_C6_lin_poly 𝕂 a b + septic_d7_P2_C5_quad_poly 𝕂 a b +
        septic_d7_P3_C3_quad_poly 𝕂 a b + septic_d7_P3_C5_lin_poly 𝕂 a b +
        septic_d7_P4_poly 𝕂 a b + septic_d7_P5_poly 𝕂 a b +
        septic_d7_cross_V2_V3_poly 𝕂 a b + septic_d7_cross_V2_V4_poly 𝕂 a b := by
  rw [septic_d7_perturbation_poly_pieces_decomp,
      septic_d7_P3_pieces_decomp, septic_d7_P2_pieces_decomp]
  abel

/-! ## Norm bounds for the d7 P_2 / P_3 non-Dynkin sub-pieces

The 3 sub-pieces of `septic_d7_P2_poly` (C_5 quad, C_6 lin) and
`septic_d7_P3_poly` (C_5 lin) are non-Dynkin (each uses `bch_quintic_term`
or `bch_sextic_term` in monomial form). Direct polynomial norm bounds
`‖.‖ ≤ K · s⁷` for each, useful as building blocks for the eventual
joint analysis. d7 analog of the session-53 d8 work.
-/

-- Per-Nat-index family for `septic_d7_P2_C5_quad_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P2C5QuadTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-7 / 92160 : 𝕂) • (a * a * a * a * b * a * b)
  | 1 => (7 / 92160 : 𝕂) • (a * a * a * a * b * b * a)
  | 2 => (30 / 92160 : 𝕂) • (a * a * a * b * a * a * b)
  | 3 => (-32 / 92160 : 𝕂) • (a * a * a * b * a * b * a)
  | 4 => (14 / 92160 : 𝕂) • (a * a * a * b * a * b * b)
  | 5 => (2 / 92160 : 𝕂) • (a * a * a * b * b * a * a)
  | 6 => (-14 / 92160 : 𝕂) • (a * a * a * b * b * b * a)
  | 7 => (-50 / 92160 : 𝕂) • (a * a * b * a * a * a * b)
  | 8 => (60 / 92160 : 𝕂) • (a * a * b * a * a * b * a)
  | 9 => (-40 / 92160 : 𝕂) • (a * a * b * a * a * b * b)
  | 10 => (-12 / 92160 : 𝕂) • (a * a * b * a * b * a * a)
  | 11 => (8 / 92160 : 𝕂) • (a * a * b * a * b * a * b)
  | 12 => (30 / 92160 : 𝕂) • (a * a * b * a * b * b * a)
  | 13 => (-4 / 92160 : 𝕂) • (a * a * b * a * b * b * b)
  | 14 => (2 / 92160 : 𝕂) • (a * a * b * b * a * a * a)
  | 15 => (-14 / 92160 : 𝕂) • (a * a * b * b * a * a * b)
  | 16 => (20 / 92160 : 𝕂) • (a * a * b * b * a * b * a)
  | 17 => (-4 / 92160 : 𝕂) • (a * a * b * b * b * a * a)
  | 18 => (4 / 92160 : 𝕂) • (a * a * b * b * b * b * a)
  | 19 => (45 / 92160 : 𝕂) • (a * b * a * a * a * a * b)
  | 20 => (-80 / 92160 : 𝕂) • (a * b * a * a * a * b * a)
  | 21 => (10 / 92160 : 𝕂) • (a * b * a * a * a * b * b)
  | 22 => (60 / 92160 : 𝕂) • (a * b * a * a * b * a * a)
  | 23 => (44 / 92160 : 𝕂) • (a * b * a * a * b * a * b)
  | 24 => (6 / 92160 : 𝕂) • (a * b * a * a * b * b * a)
  | 25 => (20 / 92160 : 𝕂) • (a * b * a * a * b * b * b)
  | 26 => (-32 / 92160 : 𝕂) • (a * b * a * b * a * a * a)
  | 27 => (4 / 92160 : 𝕂) • (a * b * a * b * a * a * b)
  | 28 => (-112 / 92160 : 𝕂) • (a * b * a * b * a * b * a)
  | 29 => (-28 / 92160 : 𝕂) • (a * b * a * b * a * b * b)
  | 30 => (20 / 92160 : 𝕂) • (a * b * a * b * b * a * a)
  | 31 => (16 / 92160 : 𝕂) • (a * b * a * b * b * a * b)
  | 32 => (-20 / 92160 : 𝕂) • (a * b * a * b * b * b * a)
  | 33 => (7 / 92160 : 𝕂) • (a * b * b * a * a * a * a)
  | 34 => (6 / 92160 : 𝕂) • (a * b * b * a * a * a * b)
  | 35 => (6 / 92160 : 𝕂) • (a * b * b * a * a * b * a)
  | 36 => (4 / 92160 : 𝕂) • (a * b * b * a * a * b * b)
  | 37 => (30 / 92160 : 𝕂) • (a * b * b * a * b * a * a)
  | 38 => (-4 / 92160 : 𝕂) • (a * b * b * a * b * a * b)
  | 39 => (24 / 92160 : 𝕂) • (a * b * b * a * b * b * a)
  | 40 => (-14 / 92160 : 𝕂) • (a * b * b * b * a * a * a)
  | 41 => (4 / 92160 : 𝕂) • (a * b * b * b * a * a * b)
  | 42 => (-20 / 92160 : 𝕂) • (a * b * b * b * a * b * a)
  | 43 => (4 / 92160 : 𝕂) • (a * b * b * b * b * a * a)
  | 44 => (-18 / 92160 : 𝕂) • (b * a * a * a * a * a * b)
  | 45 => (45 / 92160 : 𝕂) • (b * a * a * a * a * b * a)
  | 46 => (16 / 92160 : 𝕂) • (b * a * a * a * a * b * b)
  | 47 => (-50 / 92160 : 𝕂) • (b * a * a * a * b * a * a)
  | 48 => (-80 / 92160 : 𝕂) • (b * a * a * a * b * a * b)
  | 49 => (6 / 92160 : 𝕂) • (b * a * a * a * b * b * a)
  | 50 => (-16 / 92160 : 𝕂) • (b * a * a * a * b * b * b)
  | 51 => (30 / 92160 : 𝕂) • (b * a * a * b * a * a * a)
  | 52 => (96 / 92160 : 𝕂) • (b * a * a * b * a * a * b)
  | 53 => (4 / 92160 : 𝕂) • (b * a * a * b * a * b * a)
  | 54 => (40 / 92160 : 𝕂) • (b * a * a * b * a * b * b)
  | 55 => (-14 / 92160 : 𝕂) • (b * a * a * b * b * a * a)
  | 56 => (-16 / 92160 : 𝕂) • (b * a * a * b * b * a * b)
  | 57 => (4 / 92160 : 𝕂) • (b * a * a * b * b * b * a)
  | 58 => (-7 / 92160 : 𝕂) • (b * a * b * a * a * a * a)
  | 59 => (-80 / 92160 : 𝕂) • (b * a * b * a * a * a * b)
  | 60 => (44 / 92160 : 𝕂) • (b * a * b * a * a * b * a)
  | 61 => (-40 / 92160 : 𝕂) • (b * a * b * a * a * b * b)
  | 62 => (8 / 92160 : 𝕂) • (b * a * b * a * b * a * a)
  | 63 => (32 / 92160 : 𝕂) • (b * a * b * a * b * a * b)
  | 64 => (-4 / 92160 : 𝕂) • (b * a * b * a * b * b * a)
  | 65 => (-16 / 92160 : 𝕂) • (b * a * b * b * a * a * b)
  | 66 => (16 / 92160 : 𝕂) • (b * a * b * b * a * b * a)
  | 67 => (16 / 92160 : 𝕂) • (b * b * a * a * a * a * b)
  | 68 => (10 / 92160 : 𝕂) • (b * b * a * a * a * b * a)
  | 69 => (24 / 92160 : 𝕂) • (b * b * a * a * a * b * b)
  | 70 => (-40 / 92160 : 𝕂) • (b * b * a * a * b * a * a)
  | 71 => (-40 / 92160 : 𝕂) • (b * b * a * a * b * a * b)
  | 72 => (4 / 92160 : 𝕂) • (b * b * a * a * b * b * a)
  | 73 => (14 / 92160 : 𝕂) • (b * b * a * b * a * a * a)
  | 74 => (40 / 92160 : 𝕂) • (b * b * a * b * a * a * b)
  | 75 => (-28 / 92160 : 𝕂) • (b * b * a * b * a * b * a)
  | 76 => (-16 / 92160 : 𝕂) • (b * b * b * a * a * a * b)
  | 77 => (20 / 92160 : 𝕂) • (b * b * b * a * a * b * a)
  | 78 => (-4 / 92160 : 𝕂) • (b * b * b * a * b * a * a)
  | _ => 0

/-- `Fin 79`-indexed wrapper for `SepticD7P2C5QuadTermN`. -/
noncomputable def SepticD7P2C5QuadTerm (a b : 𝔸) (i : Fin 79) : 𝔸 :=
  SepticD7P2C5QuadTermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P2_C5_quad_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P2_C5_quad_poly_eq_sum (a b : 𝔸) :
    septic_d7_P2_C5_quad_poly 𝕂 a b = ∑ i : Fin 79, SepticD7P2C5QuadTerm (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P2_C5_quad_poly SepticD7P2C5QuadTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P2C5QuadTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P2C5QuadTermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P2C5QuadTerm a b i‖ ≤ (112/92160) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P2C5QuadTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 79, ‖SepticD7P2C5QuadTerm (𝕂 := 𝕂) a b i‖ ≤ (112 / 92160 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-7 / 92160 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-7 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(7 / 92160 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (7 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(30 / 92160 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (30 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-32 / 92160 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(14 / 92160 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (14 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(2 / 92160 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-50 / 92160 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-50 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(60 / 92160 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (60 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-12 / 92160 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(8 / 92160 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(30 / 92160 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (30 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(2 / 92160 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(20 / 92160 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a s ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(45 / 92160 : 𝕂) • (a * b * a * a * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (45 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b s ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-80 / 92160 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(10 / 92160 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(60 / 92160 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (60 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(44 / 92160 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (44 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(20 / 92160 : 𝕂) • (a * b * a * a * b * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b s ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-32 / 92160 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-112 / 92160 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-112 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-28 / 92160 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-28 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(20 / 92160 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (a * b * a * b * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b s ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-20 / 92160 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(7 / 92160 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (7 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(30 / 92160 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (30 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * b * b * b * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b s ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-20 / 92160 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-18 / 92160 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(45 / 92160 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (45 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-50 / 92160 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-50 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-80 / 92160 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * a * a * b * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b s hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(30 / 92160 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (30 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(96 / 92160 : 𝕂) • (b * a * a * b * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b s hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(40 / 92160 : 𝕂) • (b * a * a * b * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b s hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * a * b * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b s hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * a * a * b * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a s hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-7 / 92160 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-7 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-80 / 92160 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(44 / 92160 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (44 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(8 / 92160 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(32 / 92160 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * b * b * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b s hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * a * b * b * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a s hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(10 / 92160 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (b * b * a * a * a * b * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b s hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(14 / 92160 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (14 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(40 / 92160 : 𝕂) • (b * b * a * b * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b s hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-28 / 92160 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-28 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * b * b * a * a * a * b)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b s hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(20 / 92160 : 𝕂) • (b * b * b * a * a * b * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a s hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (112 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (112 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨_ + 79, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P2_C5_quad_poly`**:
`‖septic_d7_P2_C5_quad_poly(a,b)‖ ≤ (8848/92160) · (‖a‖+‖b‖)⁷`.

79 explicit deg-7 terms, max |numerator| = 112, LCM = 92160.
Per-term uniform bound `(112/92160) · s^7` summed over Fin 79. -/
theorem norm_septic_d7_P2_C5_quad_poly_le (a b : 𝔸) :
    ‖septic_d7_P2_C5_quad_poly 𝕂 a b‖ ≤ (8848 / 92160 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P2_C5_quad_poly_eq_sum]
  calc ‖∑ i : Fin 79, SepticD7P2C5QuadTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 79, ‖SepticD7P2C5QuadTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 79, (112 / 92160 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P2C5QuadTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 79 * ((112 / 92160 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (8848 / 92160 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_P2_C6_lin_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P2C6LinTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-3 / 92160 : 𝕂) • (a * a * a * a * a * a * b)
  | 1 => (18 / 92160 : 𝕂) • (a * a * a * a * a * b * a)
  | 2 => (12 / 92160 : 𝕂) • (a * a * a * a * a * b * b)
  | 3 => (-45 / 92160 : 𝕂) • (a * a * a * a * b * a * a)
  | 4 => (-33 / 92160 : 𝕂) • (a * a * a * a * b * a * b)
  | 5 => (-27 / 92160 : 𝕂) • (a * a * a * a * b * b * a)
  | 6 => (-14 / 92160 : 𝕂) • (a * a * a * a * b * b * b)
  | 7 => (60 / 92160 : 𝕂) • (a * a * a * b * a * a * a)
  | 8 => (27 / 92160 : 𝕂) • (a * a * a * b * a * a * b)
  | 9 => (78 / 92160 : 𝕂) • (a * a * a * b * a * b * a)
  | 10 => (26 / 92160 : 𝕂) • (a * a * a * b * a * b * b)
  | 11 => (15 / 92160 : 𝕂) • (a * a * a * b * b * a * a)
  | 12 => (6 / 92160 : 𝕂) • (a * a * a * b * b * a * b)
  | 13 => (24 / 92160 : 𝕂) • (a * a * a * b * b * b * a)
  | 14 => (4 / 92160 : 𝕂) • (a * a * a * b * b * b * b)
  | 15 => (-45 / 92160 : 𝕂) • (a * a * b * a * a * a * a)
  | 16 => (-18 / 92160 : 𝕂) • (a * a * b * a * a * a * b)
  | 17 => (-27 / 92160 : 𝕂) • (a * a * b * a * a * b * a)
  | 18 => (16 / 92160 : 𝕂) • (a * a * b * a * a * b * b)
  | 19 => (-90 / 92160 : 𝕂) • (a * a * b * a * b * a * a)
  | 20 => (-64 / 92160 : 𝕂) • (a * a * b * a * b * a * b)
  | 21 => (-46 / 92160 : 𝕂) • (a * a * b * a * b * b * a)
  | 22 => (-16 / 92160 : 𝕂) • (a * a * b * a * b * b * b)
  | 23 => (15 / 92160 : 𝕂) • (a * a * b * b * a * a * a)
  | 24 => (16 / 92160 : 𝕂) • (a * a * b * b * a * a * b)
  | 25 => (14 / 92160 : 𝕂) • (a * a * b * b * a * b * a)
  | 26 => (24 / 92160 : 𝕂) • (a * a * b * b * a * b * b)
  | 27 => (-20 / 92160 : 𝕂) • (a * a * b * b * b * a * a)
  | 28 => (-16 / 92160 : 𝕂) • (a * a * b * b * b * a * b)
  | 29 => (-4 / 92160 : 𝕂) • (a * a * b * b * b * b * a)
  | 30 => (18 / 92160 : 𝕂) • (a * b * a * a * a * a * a)
  | 31 => (36 / 92160 : 𝕂) • (a * b * a * a * a * b * a)
  | 32 => (-27 / 92160 : 𝕂) • (a * b * a * a * b * a * a)
  | 33 => (-32 / 92160 : 𝕂) • (a * b * a * a * b * b * a)
  | 34 => (78 / 92160 : 𝕂) • (a * b * a * b * a * a * a)
  | 35 => (128 / 92160 : 𝕂) • (a * b * a * b * a * b * a)
  | 36 => (14 / 92160 : 𝕂) • (a * b * a * b * b * a * a)
  | 37 => (32 / 92160 : 𝕂) • (a * b * a * b * b * b * a)
  | 38 => (-27 / 92160 : 𝕂) • (a * b * b * a * a * a * a)
  | 39 => (-32 / 92160 : 𝕂) • (a * b * b * a * a * b * a)
  | 40 => (-46 / 92160 : 𝕂) • (a * b * b * a * b * a * a)
  | 41 => (-48 / 92160 : 𝕂) • (a * b * b * a * b * b * a)
  | 42 => (24 / 92160 : 𝕂) • (a * b * b * b * a * a * a)
  | 43 => (32 / 92160 : 𝕂) • (a * b * b * b * a * b * a)
  | 44 => (-4 / 92160 : 𝕂) • (a * b * b * b * b * a * a)
  | 45 => (-3 / 92160 : 𝕂) • (b * a * a * a * a * a * a)
  | 46 => (-18 / 92160 : 𝕂) • (b * a * a * a * b * a * a)
  | 47 => (27 / 92160 : 𝕂) • (b * a * a * b * a * a * a)
  | 48 => (16 / 92160 : 𝕂) • (b * a * a * b * b * a * a)
  | 49 => (-33 / 92160 : 𝕂) • (b * a * b * a * a * a * a)
  | 50 => (-64 / 92160 : 𝕂) • (b * a * b * a * b * a * a)
  | 51 => (6 / 92160 : 𝕂) • (b * a * b * b * a * a * a)
  | 52 => (-16 / 92160 : 𝕂) • (b * a * b * b * b * a * a)
  | 53 => (12 / 92160 : 𝕂) • (b * b * a * a * a * a * a)
  | 54 => (16 / 92160 : 𝕂) • (b * b * a * a * b * a * a)
  | 55 => (26 / 92160 : 𝕂) • (b * b * a * b * a * a * a)
  | 56 => (24 / 92160 : 𝕂) • (b * b * a * b * b * a * a)
  | 57 => (-14 / 92160 : 𝕂) • (b * b * b * a * a * a * a)
  | 58 => (-16 / 92160 : 𝕂) • (b * b * b * a * b * a * a)
  | 59 => (4 / 92160 : 𝕂) • (b * b * b * b * a * a * a)
  | _ => 0

/-- `Fin 60`-indexed wrapper for `SepticD7P2C6LinTermN`. -/
noncomputable def SepticD7P2C6LinTerm (a b : 𝔸) (i : Fin 60) : 𝔸 :=
  SepticD7P2C6LinTermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P2_C6_lin_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P2_C6_lin_poly_eq_sum (a b : 𝔸) :
    septic_d7_P2_C6_lin_poly 𝕂 a b = ∑ i : Fin 60, SepticD7P2C6LinTerm (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P2_C6_lin_poly SepticD7P2C6LinTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P2C6LinTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P2C6LinTermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P2C6LinTerm a b i‖ ≤ (128/92160) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P2C6LinTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 60, ‖SepticD7P2C6LinTerm (𝕂 := 𝕂) a b i‖ ≤ (128 / 92160 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-3 / 92160 : 𝕂) • (a * a * a * a * a * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b s ha ha ha ha ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(18 / 92160 : 𝕂) • (a * a * a * a * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (18 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a s ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(12 / 92160 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-45 / 92160 : 𝕂) • (a * a * a * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-45 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a s ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-33 / 92160 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-33 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-27 / 92160 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-27 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (a * a * a * a * b * b * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b s ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(60 / 92160 : 𝕂) • (a * a * a * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (60 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a s ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(27 / 92160 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (27 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(78 / 92160 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (78 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(26 / 92160 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (26 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(15 / 92160 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (15 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * a * a * b * b * b * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b s ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-45 / 92160 : 𝕂) • (a * a * b * a * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-45 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a s ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-18 / 92160 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-27 / 92160 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-27 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-90 / 92160 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-90 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-64 / 92160 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-46 / 92160 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-46 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(15 / 92160 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (15 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(14 / 92160 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (14 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-20 / 92160 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a s ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(18 / 92160 : 𝕂) • (a * b * a * a * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (18 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a s ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(36 / 92160 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (36 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-27 / 92160 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-27 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-32 / 92160 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(78 / 92160 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (78 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(128 / 92160 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (128 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(14 / 92160 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (14 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(32 / 92160 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-27 / 92160 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-27 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-32 / 92160 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-46 / 92160 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-46 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-48 / 92160 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(32 / 92160 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-3 / 92160 : 𝕂) • (b * a * a * a * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a a s hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-18 / 92160 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(27 / 92160 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (27 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-33 / 92160 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-33 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-64 / 92160 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(12 / 92160 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(26 / 92160 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (26 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (b * b * b * a * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a s hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * b * b * b * a * a * a)‖ ≤ (128 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (128 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a s hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨_ + 60, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P2_C6_lin_poly`**:
`‖septic_d7_P2_C6_lin_poly(a,b)‖ ≤ (7680/92160) · (‖a‖+‖b‖)⁷`.

60 explicit deg-7 terms, max |numerator| = 128, LCM = 92160.
Per-term uniform bound `(128/92160) · s^7` summed over Fin 60. -/
theorem norm_septic_d7_P2_C6_lin_poly_le (a b : 𝔸) :
    ‖septic_d7_P2_C6_lin_poly 𝕂 a b‖ ≤ (7680 / 92160 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P2_C6_lin_poly_eq_sum]
  calc ‖∑ i : Fin 60, SepticD7P2C6LinTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 60, ‖SepticD7P2C6LinTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 60, (128 / 92160 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P2C6LinTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 60 * ((128 / 92160 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (7680 / 92160 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_P3_C5_lin_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P3C5LinTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-7 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  | 1 => (37 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  | 2 => (-2 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  | 3 => (-87 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  | 4 => (26 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  | 5 => (-40 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  | 6 => (-9 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  | 7 => (54 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  | 8 => (-14 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  | 9 => (24 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  | 10 => (118 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  | 11 => (-93 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  | 12 => (110 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  | 13 => (54 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  | 14 => (-136 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  | 15 => (36 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  | 16 => (-4 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  | 17 => (-9 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  | 18 => (4 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  | 19 => (-34 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  | 20 => (-76 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  | 21 => (20 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  | 22 => (-24 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  | 23 => (32 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  | 24 => (-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  | 25 => (-90 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  | 26 => (124 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  | 27 => (-74 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  | 28 => (-93 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  | 29 => (20 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  | 30 => (-18 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  | 31 => (-92 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  | 32 => (26 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  | 33 => (100 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  | 34 => (32 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  | 35 => (212 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  | 36 => (-34 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  | 37 => (32 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  | 38 => (-52 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  | 39 => (8 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  | 40 => (-2 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  | 41 => (-30 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  | 42 => (-18 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  | 43 => (-104 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  | 44 => (36 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  | 45 => (172 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  | 46 => (-24 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  | 47 => (32 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  | 48 => (-14 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  | 49 => (-52 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  | 50 => (-52 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  | 51 => (-48 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  | 52 => (32 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  | 53 => (40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  | 54 => (-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  | 55 => (36 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  | 56 => (-90 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  | 57 => (4 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  | 58 => (118 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  | 59 => (88 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  | 60 => (-30 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  | 61 => (-87 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  | 62 => (-192 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  | 63 => (100 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  | 64 => (-48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  | 65 => (4 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  | 66 => (192 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  | 67 => (-52 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  | 68 => (32 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  | 69 => (37 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  | 70 => (88 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  | 71 => (20 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  | 72 => (272 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  | 73 => (-136 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  | 74 => (-832 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  | 75 => (172 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  | 76 => (-96 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  | 77 => (54 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  | 78 => (192 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  | 79 => (32 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  | 80 => (48 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  | 81 => (-24 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  | 82 => (-64 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  | 83 => (40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  | 84 => (-7 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  | 85 => (4 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  | 86 => (-74 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  | 87 => (-112 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  | 88 => (110 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  | 89 => (272 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  | 90 => (-104 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  | 91 => (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  | 92 => (-40 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  | 93 => (-48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  | 94 => (212 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  | 95 => (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  | 96 => (-76 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  | 97 => (48 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  | 98 => (-48 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  | 99 => (-92 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  | 100 => (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  | 101 => (-4 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  | 102 => (-96 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  | 103 => (32 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  | 104 => (24 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  | 105 => (32 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  | 106 => (8 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  | 107 => (-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 108`-indexed wrapper for `SepticD7P3C5LinTermN`. -/
noncomputable def SepticD7P3C5LinTerm (a b : 𝔸) (i : Fin 108) : 𝔸 :=
  SepticD7P3C5LinTermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P3_C5_lin_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P3_C5_lin_poly_eq_sum (a b : 𝔸) :
    septic_d7_P3_C5_lin_poly 𝕂 a b = ∑ i : Fin 108, SepticD7P3C5LinTerm (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P3_C5_lin_poly SepticD7P3C5LinTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P3C5LinTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P3C5LinTermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P3C5LinTerm a b i‖ ≤ (832/276480) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P3C5LinTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 108, ‖SepticD7P3C5LinTerm (𝕂 := 𝕂) a b i‖ ≤ (832 / 276480 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-7 / 276480 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-7 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(37 / 276480 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (37 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-2 / 276480 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-87 / 276480 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-87 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(26 / 276480 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (26 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-9 / 276480 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-9 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(54 / 276480 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (54 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-14 / 276480 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(24 / 276480 : 𝕂) • (a * a * a * b * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b s ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(118 / 276480 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (118 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-93 / 276480 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-93 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(110 / 276480 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (110 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(54 / 276480 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (54 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-136 / 276480 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-136 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(36 / 276480 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (36 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-9 / 276480 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-9 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-34 / 276480 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-34 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-76 / 276480 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-76 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(20 / 276480 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a s ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b s ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-90 / 276480 : 𝕂) • (a * b * a * a * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-90 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b s ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(124 / 276480 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (124 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-74 / 276480 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-74 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-93 / 276480 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-93 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(20 / 276480 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(-18 / 276480 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-92 / 276480 : 𝕂) • (a * b * a * a * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-92 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b s ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(26 / 276480 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (26 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(100 / 276480 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (100 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(212 / 276480 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (212 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-34 / 276480 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-34 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * a * b * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b s ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-52 / 276480 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-52 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (a * b * a * b * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b s ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-2 / 276480 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-30 / 276480 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-30 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-18 / 276480 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-104 / 276480 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-104 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(36 / 276480 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (36 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(172 / 276480 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (172 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * b * a * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b s ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-14 / 276480 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-52 / 276480 : 𝕂) • (a * b * b * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-52 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b s ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-52 / 276480 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-52 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (a * b * b * b * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b s ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b s ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a s ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(36 / 276480 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (36 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-90 / 276480 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-90 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(118 / 276480 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (118 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(88 / 276480 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (88 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-30 / 276480 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-30 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-87 / 276480 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-87 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-192 / 276480 : 𝕂) • (b * a * a * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-192 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b s hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(100 / 276480 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (100 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b s hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(192 / 276480 : 𝕂) • (b * a * a * b * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (192 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b s hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-52 / 276480 : 𝕂) • (b * a * a * b * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-52 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a s hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * a * a * b * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b s hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(37 / 276480 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (37 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(88 / 276480 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (88 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(20 / 276480 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(272 / 276480 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (272 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-136 / 276480 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-136 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-832 / 276480 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-832 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(172 / 276480 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (172 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-96 / 276480 : 𝕂) • (b * a * b * a * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-96 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b s hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(54 / 276480 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (54 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(192 / 276480 : 𝕂) • (b * a * b * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (192 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b s hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * a * b * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a s hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * a * b * b * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b s hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * a * b * b * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b s hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a s hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(-7 / 276480 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-7 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(-74 / 276480 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-74 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-112 / 276480 : 𝕂) • (b * b * a * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-112 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b s hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(110 / 276480 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (110 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(272 / 276480 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (272 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(-104 / 276480 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-104 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b s hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨93, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b s hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨94, _⟩ =>
    show ‖(212 / 276480 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (212 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨95, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b s hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨96, _⟩ =>
    show ‖(-76 / 276480 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-76 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨97, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * b * a * b * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b s hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨98, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (b * b * a * b * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a s hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨99, _⟩ =>
    show ‖(-92 / 276480 : 𝕂) • (b * b * b * a * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-92 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a s hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨100, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b s hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨101, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨102, _⟩ =>
    show ‖(-96 / 276480 : 𝕂) • (b * b * b * a * b * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-96 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b s hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨103, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * b * b * a * b * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a s hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨104, _⟩ =>
    show ‖(24 / 276480 : 𝕂) • (b * b * b * b * a * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a s hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨105, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * b * b * b * a * a * b)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b s hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨106, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (b * b * b * b * a * b * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a s hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨107, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)‖ ≤ (832 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (832 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a s hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 108, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P3_C5_lin_poly`**:
`‖septic_d7_P3_C5_lin_poly(a,b)‖ ≤ (89856/276480) · (‖a‖+‖b‖)⁷`.

108 explicit deg-7 terms, max |numerator| = 832, LCM = 276480.
Per-term uniform bound `(832/276480) · s^7` summed over Fin 108. -/
theorem norm_septic_d7_P3_C5_lin_poly_le (a b : 𝔸) :
    ‖septic_d7_P3_C5_lin_poly 𝕂 a b‖ ≤ (89856 / 276480 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P3_C5_lin_poly_eq_sum]
  calc ‖∑ i : Fin 108, SepticD7P3C5LinTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 108, ‖SepticD7P3C5LinTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 108, (832 / 276480 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P3C5LinTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 108 * ((832 / 276480 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (89856 / 276480 : ℝ) * s^7 := by ring

/-! ## d=7 P_3 C_5 residual bound via second-order Taylor (Phase 3)

For the joint cancellation argument, we need a bound on the deg-9+ residual

  residual := (bch_quintic_term(½a+b+V_3, ½a) − bch_quintic_term(½a+b, ½a))
                − septic_d7_P3_C5_lin_poly(a, b)

where V_3 := bch_cubic_term(½a, b). Built via Phase 1 + Phase 2
infrastructure in `BCH.Basic`. -/

set_option maxHeartbeats 1024000000 in
/-- **Specialization identity**: `bch_quintic_term_lin_diff` evaluated at
`(x = ½a+b, V = bch_cubic_term(½a, b), y = ½a)` equals
`septic_d7_P3_C5_lin_poly(a, b)`. CAS-verified polynomial identity in
{a, b}; both sides are 108-term polynomials at degree 7. -/
theorem septic_d7_P3_C5_lin_poly_eq_lin_diff (a b : 𝔸) :
    septic_d7_P3_C5_lin_poly 𝕂 a b =
      bch_quintic_term_lin_diff 𝕂 ((2 : 𝕂)⁻¹ • a + b)
        (bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) := by
  unfold septic_d7_P3_C5_lin_poly bch_quintic_term_lin_diff bch_cubic_term
  simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc,
    neg_mul, mul_neg, neg_neg, sub_neg_eq_add, neg_smul]
  match_scalars <;> ring

set_option maxHeartbeats 16000000 in
/-- **Residual identity** for the d=7 P_3 C_5 case: after subtracting
the leading `septic_d7_P3_C5_lin_poly`, the remaining residual equals the
specialized second-order Taylor remainder. -/
theorem septic_d7_P3_C5_residual_eq_taylor2 (a b : 𝔸) :
    bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b)
                       ((2 : 𝕂)⁻¹ • a) -
    bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) -
    septic_d7_P3_C5_lin_poly 𝕂 a b =
      bch_quintic_term_taylor2_remainder 𝕂 ((2 : 𝕂)⁻¹ • a + b)
        (bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a) := by
  have h_decomp := bch_quintic_term_taylor2_decomp (𝕂 := 𝕂)
    ((2 : 𝕂)⁻¹ • a + b) (bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b) ((2 : 𝕂)⁻¹ • a)
  rw [septic_d7_P3_C5_lin_poly_eq_lin_diff]
  linear_combination (norm := abel) h_decomp

set_option maxHeartbeats 16000000 in
/-- **d=7 P_3 C_5 residual norm bound** via second-order Taylor.

`‖residual‖ ≤ K · s⁹` for `s = ‖a‖+‖b‖ ≤ 1`. Bound chain:

* Phase 2 gives ‖R₂(x, V, y)‖ ≤ (2430/720) · M³ · ‖V‖² with M = ‖x‖+‖V‖+‖y‖.
* At specialization (V = V_3 = bch_cubic_term(½a, b), y = ½a, x = ½a+b):
  - ‖x‖ ≤ 3s/2, ‖V₃‖ ≤ 27s³/8 ≤ 27s/8, ‖y‖ ≤ s/2 → M ≤ 5s.
  - M³ ≤ 125s³; ‖V₃‖² ≤ 729 s⁶ / 64.
  - Combined: ≤ (2430/720) · 125 · (729/64) · s⁹ = 221484375/46080 · s⁹ ≈ 4807·s⁹. -/
theorem norm_septic_d7_P3_C5_residual_le (a b : 𝔸)
    (hab : ‖a‖ + ‖b‖ ≤ 1) :
    ‖bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b + bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b)
                        ((2 : 𝕂)⁻¹ • a) -
     bch_quintic_term 𝕂 ((2 : 𝕂)⁻¹ • a + b) ((2 : 𝕂)⁻¹ • a) -
     septic_d7_P3_C5_lin_poly 𝕂 a b‖ ≤ 10000 * (‖a‖ + ‖b‖) ^ 9 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  have hs1 : s ≤ 1 := hab
  rw [septic_d7_P3_C5_residual_eq_taylor2]
  set x : 𝔸 := (2 : 𝕂)⁻¹ • a + b with hx_def
  set V3 : 𝔸 := bch_cubic_term 𝕂 ((2 : 𝕂)⁻¹ • a) b with hV3_def
  set y : 𝔸 := (2 : 𝕂)⁻¹ • a with hy_def
  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by rw [norm_inv, RCLike.norm_ofNat]
  have hhalf_a : ‖((2 : 𝕂)⁻¹ • a)‖ ≤ s / 2 := by
    calc ‖((2 : 𝕂)⁻¹ • a)‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := norm_smul_le _ _
      _ = (2 : ℝ)⁻¹ * ‖a‖ := by rw [h_half_norm]
      _ ≤ (2 : ℝ)⁻¹ * s := by gcongr
      _ = s / 2 := by ring
  have hy : ‖y‖ ≤ s / 2 := hhalf_a
  have hx : ‖x‖ ≤ 3 * s / 2 := by
    calc ‖x‖ = ‖(2 : 𝕂)⁻¹ • a + b‖ := by rw [hx_def]
      _ ≤ ‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖ := norm_add_le _ _
      _ ≤ s/2 + s := by linarith
      _ = 3 * s / 2 := by ring
  have hV3 : ‖V3‖ ≤ (27 / 8) * s^3 := by
    have h1 : ‖V3‖ ≤ (‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖) ^ 3 := by
      rw [hV3_def]; exact norm_bch_cubic_term_le _ _
    have h2 : ‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖ ≤ 3 * s / 2 := by linarith
    have h2_nn : 0 ≤ ‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖ := by positivity
    calc ‖V3‖ ≤ (‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖) ^ 3 := h1
      _ ≤ (3 * s / 2) ^ 3 := by gcongr
      _ = (27 / 8) * s^3 := by ring
  have h_phase2 := norm_bch_quintic_term_taylor2_remainder_le (𝕂 := 𝕂) x V3 y
  set M := ‖x‖ + ‖V3‖ + ‖y‖ with hM_def
  have hs3_le : s^3 ≤ s := by
    have h1 : s^3 = s * (s * s) := by ring
    rw [h1]; nlinarith [hs_nn, hs1]
  have hVle' : ‖V3‖ ≤ (27 / 8) * s := by
    have hVle : ‖V3‖ ≤ (27 / 8) * s^3 := hV3
    have h_step : (27 / 8 : ℝ) * s^3 ≤ (27 / 8 : ℝ) * s := by
      apply mul_le_mul_of_nonneg_left hs3_le; norm_num
    exact le_trans hVle h_step
  -- M ≤ 3s/2 + 27s/8 + s/2 = 43s/8 ≤ 6s.
  have hM_le : M ≤ 6 * s := by
    rw [hM_def]; linarith [hx, hVle', hy]
  have hM_nn : 0 ≤ M := by rw [hM_def]; positivity
  have hM3 : M^3 ≤ 216 * s^3 := by
    calc M^3 ≤ (6 * s)^3 := pow_le_pow_left₀ hM_nn hM_le _
      _ = 216 * s^3 := by ring
  have hV3sq : ‖V3‖^2 ≤ (729 / 64 : ℝ) * s^6 := by
    have hV3_nn : 0 ≤ ‖V3‖ := norm_nonneg _
    calc ‖V3‖^2 ≤ ((27/8 : ℝ) * s^3)^2 := pow_le_pow_left₀ hV3_nn hV3 _
      _ = (729/64 : ℝ) * s^6 := by ring
  have h_const_nn : (0 : ℝ) ≤ 2430 / 720 := by norm_num
  have hM3_nn : (0 : ℝ) ≤ M^3 := by positivity
  have hV3sq_nn : (0 : ℝ) ≤ ‖V3‖^2 := by positivity
  have hs9_nn : (0 : ℝ) ≤ s^9 := by positivity
  -- 2430/720 · 216 · 729/64 = 382637520/46080 ≈ 8304.
  calc ‖bch_quintic_term_taylor2_remainder 𝕂 x V3 y‖
      ≤ (2430 / 720 : ℝ) * (‖x‖ + ‖V3‖ + ‖y‖)^3 * ‖V3‖^2 := h_phase2
    _ = (2430 / 720 : ℝ) * M^3 * ‖V3‖^2 := by rw [hM_def]
    _ ≤ (2430 / 720 : ℝ) * (216 * s^3) * ((729/64 : ℝ) * s^6) := by gcongr
    _ = (382637520 / 46080 : ℝ) * s^9 := by ring
    _ ≤ 10000 * s^9 := by nlinarith [hs9_nn]


/-! ## Norm bounds for the d7 parent pieces (5 single-V_j + 2 cross + 1 Dynkin)

Direct polynomial norm bounds `‖.‖ ≤ K · s⁷` for each of the 7 d7 pieces
that didn't yet have a direct norm bound (the 3 non-Dynkin sub-pieces of
sessions 53-54 sit at sub-sub-piece level; here we bound parent pieces
P_2..P_5, the 2 V_j·V_k crosses, and the C_3 quad sub-piece of P_3 which
is the only Dynkin d7 sub-piece). All use single-Finset.sum (N ≤ 124).
-/

-- Per-Nat-index family for `septic_d7_P2_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P2TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-3 / 92160 : 𝕂) • (a * a * a * a * a * a * b)
  | 1 => (18 / 92160 : 𝕂) • (a * a * a * a * a * b * a)
  | 2 => (12 / 92160 : 𝕂) • (a * a * a * a * a * b * b)
  | 3 => (-45 / 92160 : 𝕂) • (a * a * a * a * b * a * a)
  | 4 => (-40 / 92160 : 𝕂) • (a * a * a * a * b * a * b)
  | 5 => (-20 / 92160 : 𝕂) • (a * a * a * a * b * b * a)
  | 6 => (-14 / 92160 : 𝕂) • (a * a * a * a * b * b * b)
  | 7 => (60 / 92160 : 𝕂) • (a * a * a * b * a * a * a)
  | 8 => (57 / 92160 : 𝕂) • (a * a * a * b * a * a * b)
  | 9 => (46 / 92160 : 𝕂) • (a * a * a * b * a * b * a)
  | 10 => (40 / 92160 : 𝕂) • (a * a * a * b * a * b * b)
  | 11 => (17 / 92160 : 𝕂) • (a * a * a * b * b * a * a)
  | 12 => (6 / 92160 : 𝕂) • (a * a * a * b * b * a * b)
  | 13 => (10 / 92160 : 𝕂) • (a * a * a * b * b * b * a)
  | 14 => (4 / 92160 : 𝕂) • (a * a * a * b * b * b * b)
  | 15 => (-45 / 92160 : 𝕂) • (a * a * b * a * a * a * a)
  | 16 => (-68 / 92160 : 𝕂) • (a * a * b * a * a * a * b)
  | 17 => (33 / 92160 : 𝕂) • (a * a * b * a * a * b * a)
  | 18 => (-24 / 92160 : 𝕂) • (a * a * b * a * a * b * b)
  | 19 => (-102 / 92160 : 𝕂) • (a * a * b * a * b * a * a)
  | 20 => (-56 / 92160 : 𝕂) • (a * a * b * a * b * a * b)
  | 21 => (-16 / 92160 : 𝕂) • (a * a * b * a * b * b * a)
  | 22 => (-20 / 92160 : 𝕂) • (a * a * b * a * b * b * b)
  | 23 => (17 / 92160 : 𝕂) • (a * a * b * b * a * a * a)
  | 24 => (2 / 92160 : 𝕂) • (a * a * b * b * a * a * b)
  | 25 => (34 / 92160 : 𝕂) • (a * a * b * b * a * b * a)
  | 26 => (24 / 92160 : 𝕂) • (a * a * b * b * a * b * b)
  | 27 => (-24 / 92160 : 𝕂) • (a * a * b * b * b * a * a)
  | 28 => (-16 / 92160 : 𝕂) • (a * a * b * b * b * a * b)
  | 29 => (18 / 92160 : 𝕂) • (a * b * a * a * a * a * a)
  | 30 => (45 / 92160 : 𝕂) • (a * b * a * a * a * a * b)
  | 31 => (-44 / 92160 : 𝕂) • (a * b * a * a * a * b * a)
  | 32 => (10 / 92160 : 𝕂) • (a * b * a * a * a * b * b)
  | 33 => (33 / 92160 : 𝕂) • (a * b * a * a * b * a * a)
  | 34 => (44 / 92160 : 𝕂) • (a * b * a * a * b * a * b)
  | 35 => (-26 / 92160 : 𝕂) • (a * b * a * a * b * b * a)
  | 36 => (20 / 92160 : 𝕂) • (a * b * a * a * b * b * b)
  | 37 => (46 / 92160 : 𝕂) • (a * b * a * b * a * a * a)
  | 38 => (4 / 92160 : 𝕂) • (a * b * a * b * a * a * b)
  | 39 => (16 / 92160 : 𝕂) • (a * b * a * b * a * b * a)
  | 40 => (-28 / 92160 : 𝕂) • (a * b * a * b * a * b * b)
  | 41 => (34 / 92160 : 𝕂) • (a * b * a * b * b * a * a)
  | 42 => (16 / 92160 : 𝕂) • (a * b * a * b * b * a * b)
  | 43 => (12 / 92160 : 𝕂) • (a * b * a * b * b * b * a)
  | 44 => (-20 / 92160 : 𝕂) • (a * b * b * a * a * a * a)
  | 45 => (6 / 92160 : 𝕂) • (a * b * b * a * a * a * b)
  | 46 => (-26 / 92160 : 𝕂) • (a * b * b * a * a * b * a)
  | 47 => (4 / 92160 : 𝕂) • (a * b * b * a * a * b * b)
  | 48 => (-16 / 92160 : 𝕂) • (a * b * b * a * b * a * a)
  | 49 => (-4 / 92160 : 𝕂) • (a * b * b * a * b * a * b)
  | 50 => (-24 / 92160 : 𝕂) • (a * b * b * a * b * b * a)
  | 51 => (10 / 92160 : 𝕂) • (a * b * b * b * a * a * a)
  | 52 => (4 / 92160 : 𝕂) • (a * b * b * b * a * a * b)
  | 53 => (12 / 92160 : 𝕂) • (a * b * b * b * a * b * a)
  | 54 => (-3 / 92160 : 𝕂) • (b * a * a * a * a * a * a)
  | 55 => (-18 / 92160 : 𝕂) • (b * a * a * a * a * a * b)
  | 56 => (45 / 92160 : 𝕂) • (b * a * a * a * a * b * a)
  | 57 => (16 / 92160 : 𝕂) • (b * a * a * a * a * b * b)
  | 58 => (-68 / 92160 : 𝕂) • (b * a * a * a * b * a * a)
  | 59 => (-80 / 92160 : 𝕂) • (b * a * a * a * b * a * b)
  | 60 => (6 / 92160 : 𝕂) • (b * a * a * a * b * b * a)
  | 61 => (-16 / 92160 : 𝕂) • (b * a * a * a * b * b * b)
  | 62 => (57 / 92160 : 𝕂) • (b * a * a * b * a * a * a)
  | 63 => (96 / 92160 : 𝕂) • (b * a * a * b * a * a * b)
  | 64 => (4 / 92160 : 𝕂) • (b * a * a * b * a * b * a)
  | 65 => (40 / 92160 : 𝕂) • (b * a * a * b * a * b * b)
  | 66 => (2 / 92160 : 𝕂) • (b * a * a * b * b * a * a)
  | 67 => (-16 / 92160 : 𝕂) • (b * a * a * b * b * a * b)
  | 68 => (4 / 92160 : 𝕂) • (b * a * a * b * b * b * a)
  | 69 => (-40 / 92160 : 𝕂) • (b * a * b * a * a * a * a)
  | 70 => (-80 / 92160 : 𝕂) • (b * a * b * a * a * a * b)
  | 71 => (44 / 92160 : 𝕂) • (b * a * b * a * a * b * a)
  | 72 => (-40 / 92160 : 𝕂) • (b * a * b * a * a * b * b)
  | 73 => (-56 / 92160 : 𝕂) • (b * a * b * a * b * a * a)
  | 74 => (32 / 92160 : 𝕂) • (b * a * b * a * b * a * b)
  | 75 => (-4 / 92160 : 𝕂) • (b * a * b * a * b * b * a)
  | 76 => (6 / 92160 : 𝕂) • (b * a * b * b * a * a * a)
  | 77 => (-16 / 92160 : 𝕂) • (b * a * b * b * a * a * b)
  | 78 => (16 / 92160 : 𝕂) • (b * a * b * b * a * b * a)
  | 79 => (-16 / 92160 : 𝕂) • (b * a * b * b * b * a * a)
  | 80 => (12 / 92160 : 𝕂) • (b * b * a * a * a * a * a)
  | 81 => (16 / 92160 : 𝕂) • (b * b * a * a * a * a * b)
  | 82 => (10 / 92160 : 𝕂) • (b * b * a * a * a * b * a)
  | 83 => (24 / 92160 : 𝕂) • (b * b * a * a * a * b * b)
  | 84 => (-24 / 92160 : 𝕂) • (b * b * a * a * b * a * a)
  | 85 => (-40 / 92160 : 𝕂) • (b * b * a * a * b * a * b)
  | 86 => (4 / 92160 : 𝕂) • (b * b * a * a * b * b * a)
  | 87 => (40 / 92160 : 𝕂) • (b * b * a * b * a * a * a)
  | 88 => (40 / 92160 : 𝕂) • (b * b * a * b * a * a * b)
  | 89 => (-28 / 92160 : 𝕂) • (b * b * a * b * a * b * a)
  | 90 => (24 / 92160 : 𝕂) • (b * b * a * b * b * a * a)
  | 91 => (-14 / 92160 : 𝕂) • (b * b * b * a * a * a * a)
  | 92 => (-16 / 92160 : 𝕂) • (b * b * b * a * a * a * b)
  | 93 => (20 / 92160 : 𝕂) • (b * b * b * a * a * b * a)
  | 94 => (-20 / 92160 : 𝕂) • (b * b * b * a * b * a * a)
  | 95 => (4 / 92160 : 𝕂) • (b * b * b * b * a * a * a)
  | _ => 0

/-- `Fin 96`-indexed wrapper for `SepticD7P2TermN`. -/
noncomputable def SepticD7P2Term (a b : 𝔸) (i : Fin 96) : 𝔸 :=
  SepticD7P2TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P2_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P2_poly_eq_sum (a b : 𝔸) :
    septic_d7_P2_poly 𝕂 a b = ∑ i : Fin 96, SepticD7P2Term (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P2_poly SepticD7P2Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P2TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P2TermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P2Term a b i‖ ≤ (102/92160) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P2Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 96, ‖SepticD7P2Term (𝕂 := 𝕂) a b i‖ ≤ (102 / 92160 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-3 / 92160 : 𝕂) • (a * a * a * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a a b s ha ha ha ha ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(18 / 92160 : 𝕂) • (a * a * a * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (18 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b a s ha ha ha ha ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(12 / 92160 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-45 / 92160 : 𝕂) • (a * a * a * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-45 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a a s ha ha ha ha hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-20 / 92160 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (a * a * a * a * b * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b s ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(60 / 92160 : 𝕂) • (a * a * a * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (60 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a a s ha ha ha hb ha ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(57 / 92160 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (57 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(46 / 92160 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (46 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(40 / 92160 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(17 / 92160 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (17 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(10 / 92160 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * a * a * b * b * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b s ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-45 / 92160 : 𝕂) • (a * a * b * a * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-45 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a a s ha ha hb ha ha ha ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-68 / 92160 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-68 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(33 / 92160 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (33 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-24 / 92160 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-102 / 92160 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-102 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-56 / 92160 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-56 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-20 / 92160 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(17 / 92160 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (17 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(2 / 92160 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(34 / 92160 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (34 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-24 / 92160 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(18 / 92160 : 𝕂) • (a * b * a * a * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (18 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a a s ha hb ha ha ha ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(45 / 92160 : 𝕂) • (a * b * a * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (45 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b s ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-44 / 92160 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-44 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(10 / 92160 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(33 / 92160 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (33 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(44 / 92160 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (44 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-26 / 92160 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-26 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(20 / 92160 : 𝕂) • (a * b * a * a * b * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b s ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(46 / 92160 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (46 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-28 / 92160 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-28 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(34 / 92160 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (34 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (a * b * a * b * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b s ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(12 / 92160 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-20 / 92160 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-26 / 92160 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-26 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-24 / 92160 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(10 / 92160 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (a * b * b * b * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b s ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(12 / 92160 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-3 / 92160 : 𝕂) • (b * a * a * a * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a a s hb ha ha ha ha ha ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-18 / 92160 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-18 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(45 / 92160 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (45 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-68 / 92160 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-68 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-80 / 92160 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * a * a * b * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b s hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(57 / 92160 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (57 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(96 / 92160 : 𝕂) • (b * a * a * b * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b s hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(40 / 92160 : 𝕂) • (b * a * a * b * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b s hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(2 / 92160 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * a * b * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b s hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * a * a * b * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a s hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(-80 / 92160 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(44 / 92160 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (44 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-56 / 92160 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-56 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(32 / 92160 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-4 / 92160 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(6 / 92160 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * b * b * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b s hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * a * b * b * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a s hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(12 / 92160 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(16 / 92160 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(10 / 92160 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (b * b * a * a * a * b * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b s hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(-24 / 92160 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(-40 / 92160 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(40 / 92160 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(40 / 92160 : 𝕂) • (b * b * a * b * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b s hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(-28 / 92160 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-28 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(24 / 92160 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(-14 / 92160 : 𝕂) • (b * b * b * a * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a s hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(-16 / 92160 : 𝕂) • (b * b * b * a * a * a * b)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b s hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨93, _⟩ =>
    show ‖(20 / 92160 : 𝕂) • (b * b * b * a * a * b * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (20 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a s hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨94, _⟩ =>
    show ‖(-20 / 92160 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨95, _⟩ =>
    show ‖(4 / 92160 : 𝕂) • (b * b * b * b * a * a * a)‖ ≤ (102 / 92160 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 92160 : 𝕂) (102 / 92160 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a s hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨_ + 96, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P2_poly`**:
`‖septic_d7_P2_poly(a,b)‖ ≤ (9792/92160) · (‖a‖+‖b‖)⁷`.

96 explicit deg-7 terms, max |numerator| = 102, LCM = 92160.
Per-term uniform bound `(102/92160) · s^7` summed over Fin 96. -/
theorem norm_septic_d7_P2_poly_le (a b : 𝔸) :
    ‖septic_d7_P2_poly 𝕂 a b‖ ≤ (9792 / 92160 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P2_poly_eq_sum]
  calc ‖∑ i : Fin 96, SepticD7P2Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 96, ‖SepticD7P2Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 96, (102 / 92160 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P2Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 96 * ((102 / 92160 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (9792 / 92160 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_P3_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P3TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-7 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  | 1 => (37 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  | 2 => (-2 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  | 3 => (-82 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  | 4 => (16 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  | 5 => (-30 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  | 6 => (-4 / 276480 : 𝕂) • (a * a * a * b * b * a * a)
  | 7 => (34 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  | 8 => (-4 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  | 9 => (24 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  | 10 => (98 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  | 11 => (-48 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  | 12 => (70 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  | 13 => (24 / 276480 : 𝕂) • (a * a * b * a * b * a * a)
  | 14 => (-56 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  | 15 => (6 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  | 16 => (-4 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  | 17 => (-4 / 276480 : 𝕂) • (a * a * b * b * a * a * a)
  | 18 => (14 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  | 19 => (-74 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  | 20 => (-56 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  | 21 => (40 / 276480 : 𝕂) • (a * a * b * b * b * a * a)
  | 22 => (-64 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  | 23 => (52 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  | 24 => (-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  | 25 => (-65 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  | 26 => (64 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  | 27 => (-24 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  | 28 => (-48 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  | 29 => (-80 / 276480 : 𝕂) • (a * b * a * a * b * a * b)
  | 30 => (12 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  | 31 => (-92 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  | 32 => (16 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  | 33 => (80 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  | 34 => (112 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  | 35 => (172 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  | 36 => (-74 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  | 37 => (112 / 276480 : 𝕂) • (a * b * a * b * b * a * b)
  | 38 => (-92 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  | 39 => (8 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  | 40 => (-2 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  | 41 => (-40 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  | 42 => (12 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  | 43 => (-124 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  | 44 => (6 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  | 45 => (212 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  | 46 => (-24 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  | 47 => (32 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  | 48 => (-4 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  | 49 => (-52 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  | 50 => (-92 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  | 51 => (-48 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  | 52 => (52 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  | 53 => (40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  | 54 => (-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  | 55 => (26 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  | 56 => (-65 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  | 57 => (-16 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  | 58 => (98 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  | 59 => (128 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  | 60 => (-40 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  | 61 => (-82 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  | 62 => (-192 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  | 63 => (80 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  | 64 => (-48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  | 65 => (14 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  | 66 => (192 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  | 67 => (-52 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  | 68 => (32 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  | 69 => (37 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  | 70 => (128 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  | 71 => (-80 / 276480 : 𝕂) • (b * a * b * a * a * b * a)
  | 72 => (352 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  | 73 => (-56 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  | 74 => (-992 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  | 75 => (212 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  | 76 => (-96 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  | 77 => (34 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  | 78 => (192 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  | 79 => (112 / 276480 : 𝕂) • (b * a * b * b * a * b * a)
  | 80 => (48 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  | 81 => (-64 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  | 82 => (-64 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  | 83 => (40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  | 84 => (-7 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  | 85 => (-16 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  | 86 => (-24 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  | 87 => (-152 / 276480 : 𝕂) • (b * b * a * a * a * b * b)
  | 88 => (70 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  | 89 => (352 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  | 90 => (-124 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  | 91 => (-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)
  | 92 => (-30 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  | 93 => (-48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  | 94 => (172 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  | 95 => (96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)
  | 96 => (-56 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  | 97 => (48 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  | 98 => (-48 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  | 99 => (-92 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  | 100 => (-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)
  | 101 => (-4 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  | 102 => (-96 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  | 103 => (32 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  | 104 => (24 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  | 105 => (32 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  | 106 => (8 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  | 107 => (-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 108`-indexed wrapper for `SepticD7P3TermN`. -/
noncomputable def SepticD7P3Term (a b : 𝔸) (i : Fin 108) : 𝔸 :=
  SepticD7P3TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P3_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P3_poly_eq_sum (a b : 𝔸) :
    septic_d7_P3_poly 𝕂 a b = ∑ i : Fin 108, SepticD7P3Term (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P3_poly SepticD7P3Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P3TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P3TermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P3Term a b i‖ ≤ (992/276480) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P3Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 108, ‖SepticD7P3Term (𝕂 := 𝕂) a b i‖ ≤ (992 / 276480 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-7 / 276480 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-7 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(37 / 276480 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (37 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-2 / 276480 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-82 / 276480 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-82 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-30 / 276480 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-30 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(34 / 276480 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (34 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(24 / 276480 : 𝕂) • (a * a * a * b * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b s ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(98 / 276480 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (98 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(70 / 276480 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (70 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(24 / 276480 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-56 / 276480 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-56 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(6 / 276480 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(14 / 276480 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (14 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-74 / 276480 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-74 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-56 / 276480 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-56 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(52 / 276480 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (52 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a s ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b s ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-65 / 276480 : 𝕂) • (a * b * a * a * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-65 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b s ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(64 / 276480 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (64 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(12 / 276480 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-92 / 276480 : 𝕂) • (a * b * a * a * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-92 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b s ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(80 / 276480 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (80 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(112 / 276480 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (112 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(172 / 276480 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (172 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-74 / 276480 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-74 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(112 / 276480 : 𝕂) • (a * b * a * b * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (112 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b s ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-92 / 276480 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-92 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (a * b * a * b * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b s ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-2 / 276480 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(12 / 276480 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-124 / 276480 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-124 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(6 / 276480 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(212 / 276480 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (212 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (a * b * b * a * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b s ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-52 / 276480 : 𝕂) • (a * b * b * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-52 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b s ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-92 / 276480 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-92 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (a * b * b * b * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b s ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(52 / 276480 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (52 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b s ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a s ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(26 / 276480 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (26 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-65 / 276480 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-65 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(98 / 276480 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (98 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(128 / 276480 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (128 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-82 / 276480 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-82 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(-192 / 276480 : 𝕂) • (b * a * a * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-192 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b s hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(80 / 276480 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (80 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b s hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(14 / 276480 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (14 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(192 / 276480 : 𝕂) • (b * a * a * b * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (192 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b s hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(-52 / 276480 : 𝕂) • (b * a * a * b * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-52 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a s hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * a * a * b * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b s hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(37 / 276480 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (37 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(128 / 276480 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (128 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-80 / 276480 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-80 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(352 / 276480 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (352 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(-56 / 276480 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-56 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(-992 / 276480 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-992 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(212 / 276480 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (212 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-96 / 276480 : 𝕂) • (b * a * b * a * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-96 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b s hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(34 / 276480 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (34 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(192 / 276480 : 𝕂) • (b * a * b * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (192 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b s hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(112 / 276480 : 𝕂) • (b * a * b * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (112 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a s hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * a * b * b * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b s hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * a * b * b * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b s hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a s hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(-7 / 276480 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-7 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-152 / 276480 : 𝕂) • (b * b * a * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-152 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b s hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(70 / 276480 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (70 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(352 / 276480 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (352 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(-124 / 276480 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-124 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * a * a * b * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b b s hb hb ha ha hb hb hb (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(-30 / 276480 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-30 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨93, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b s hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨94, _⟩ =>
    show ‖(172 / 276480 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (172 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨95, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * b * a * b * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b b s hb hb ha hb ha hb hb (by norm_num) hs
  | ⟨96, _⟩ =>
    show ‖(-56 / 276480 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-56 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨97, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * b * a * b * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b s hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨98, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (b * b * a * b * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a s hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨99, _⟩ =>
    show ‖(-92 / 276480 : 𝕂) • (b * b * b * a * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-92 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a s hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨100, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * b * a * a * b * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b b s hb hb hb ha ha hb hb (by norm_num) hs
  | ⟨101, _⟩ =>
    show ‖(-4 / 276480 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨102, _⟩ =>
    show ‖(-96 / 276480 : 𝕂) • (b * b * b * a * b * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-96 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b s hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨103, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * b * b * a * b * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a s hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨104, _⟩ =>
    show ‖(24 / 276480 : 𝕂) • (b * b * b * b * a * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a s hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨105, _⟩ =>
    show ‖(32 / 276480 : 𝕂) • (b * b * b * b * a * a * b)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (32 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b s hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨106, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (b * b * b * b * a * b * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a s hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨107, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)‖ ≤ (992 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (992 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a s hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 108, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P3_poly`**:
`‖septic_d7_P3_poly(a,b)‖ ≤ (107136/276480) · (‖a‖+‖b‖)⁷`.

108 explicit deg-7 terms, max |numerator| = 992, LCM = 276480.
Per-term uniform bound `(992/276480) · s^7` summed over Fin 108. -/
theorem norm_septic_d7_P3_poly_le (a b : 𝔸) :
    ‖septic_d7_P3_poly 𝕂 a b‖ ≤ (107136 / 276480 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P3_poly_eq_sum]
  calc ‖∑ i : Fin 108, SepticD7P3Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 108, ‖SepticD7P3Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 108, (992 / 276480 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P3Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 108 * ((992 / 276480 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (107136 / 276480 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_P4_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P4TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (1 / 18432 : 𝕂) • (a * a * a * a * a * b * b)
  | 1 => (-2 / 18432 : 𝕂) • (a * a * a * a * b * a * b)
  | 2 => (-3 / 18432 : 𝕂) • (a * a * a * a * b * b * a)
  | 3 => (-2 / 18432 : 𝕂) • (a * a * a * a * b * b * b)
  | 4 => (8 / 18432 : 𝕂) • (a * a * a * b * a * b * a)
  | 5 => (4 / 18432 : 𝕂) • (a * a * a * b * a * b * b)
  | 6 => (2 / 18432 : 𝕂) • (a * a * a * b * b * a * a)
  | 7 => (4 / 18432 : 𝕂) • (a * a * a * b * b * a * b)
  | 8 => (-2 / 18432 : 𝕂) • (a * a * b * a * a * b * b)
  | 9 => (-12 / 18432 : 𝕂) • (a * a * b * a * b * a * a)
  | 10 => (-8 / 18432 : 𝕂) • (a * a * b * a * b * a * b)
  | 11 => (2 / 18432 : 𝕂) • (a * a * b * b * a * a * a)
  | 12 => (2 / 18432 : 𝕂) • (a * a * b * b * a * a * b)
  | 13 => (-8 / 18432 : 𝕂) • (a * a * b * b * a * b * a)
  | 14 => (4 / 18432 : 𝕂) • (a * a * b * b * b * a * a)
  | 15 => (4 / 18432 : 𝕂) • (a * b * a * a * a * b * b)
  | 16 => (-8 / 18432 : 𝕂) • (a * b * a * a * b * a * b)
  | 17 => (8 / 18432 : 𝕂) • (a * b * a * b * a * a * a)
  | 18 => (8 / 18432 : 𝕂) • (a * b * a * b * a * a * b)
  | 19 => (16 / 18432 : 𝕂) • (a * b * a * b * a * b * a)
  | 20 => (-8 / 18432 : 𝕂) • (a * b * a * b * b * a * a)
  | 21 => (-3 / 18432 : 𝕂) • (a * b * b * a * a * a * a)
  | 22 => (-4 / 18432 : 𝕂) • (a * b * b * a * a * a * b)
  | 23 => (-4 / 18432 : 𝕂) • (b * a * a * a * b * b * a)
  | 24 => (8 / 18432 : 𝕂) • (b * a * a * b * a * b * a)
  | 25 => (2 / 18432 : 𝕂) • (b * a * a * b * b * a * a)
  | 26 => (-2 / 18432 : 𝕂) • (b * a * b * a * a * a * a)
  | 27 => (-8 / 18432 : 𝕂) • (b * a * b * a * a * b * a)
  | 28 => (-8 / 18432 : 𝕂) • (b * a * b * a * b * a * a)
  | 29 => (4 / 18432 : 𝕂) • (b * a * b * b * a * a * a)
  | 30 => (1 / 18432 : 𝕂) • (b * b * a * a * a * a * a)
  | 31 => (4 / 18432 : 𝕂) • (b * b * a * a * a * b * a)
  | 32 => (-2 / 18432 : 𝕂) • (b * b * a * a * b * a * a)
  | 33 => (4 / 18432 : 𝕂) • (b * b * a * b * a * a * a)
  | 34 => (-2 / 18432 : 𝕂) • (b * b * b * a * a * a * a)
  | _ => 0

/-- `Fin 35`-indexed wrapper for `SepticD7P4TermN`. -/
noncomputable def SepticD7P4Term (a b : 𝔸) (i : Fin 35) : 𝔸 :=
  SepticD7P4TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P4_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P4_poly_eq_sum (a b : 𝔸) :
    septic_d7_P4_poly 𝕂 a b = ∑ i : Fin 35, SepticD7P4Term (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P4_poly SepticD7P4Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P4TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P4TermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P4Term a b i‖ ≤ (16/18432) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P4Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 35, ‖SepticD7P4Term (𝕂 := 𝕂) a b i‖ ≤ (16 / 18432 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(1 / 18432 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-3 / 18432 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * a * a * a * b * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b s ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(8 / 18432 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-12 / 18432 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(8 / 18432 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(8 / 18432 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(16 / 18432 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-3 / 18432 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-4 / 18432 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-4 / 18432 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(8 / 18432 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(1 / 18432 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (b * b * b * a * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a s hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨_ + 35, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P4_poly`**:
`‖septic_d7_P4_poly(a,b)‖ ≤ (560/18432) · (‖a‖+‖b‖)⁷`.

35 explicit deg-7 terms, max |numerator| = 16, LCM = 18432.
Per-term uniform bound `(16/18432) · s^7` summed over Fin 35. -/
theorem norm_septic_d7_P4_poly_le (a b : 𝔸) :
    ‖septic_d7_P4_poly 𝕂 a b‖ ≤ (560 / 18432 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P4_poly_eq_sum]
  calc ‖∑ i : Fin 35, SepticD7P4Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 35, ‖SepticD7P4Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 35, (16 / 18432 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P4Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 35 * ((16 / 18432 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (560 / 18432 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_P5_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P5TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-1 / 276480 : 𝕂) • (a * a * a * a * a * b * b)
  | 1 => (6 / 276480 : 𝕂) • (a * a * a * a * b * a * b)
  | 2 => (-1 / 276480 : 𝕂) • (a * a * a * a * b * b * a)
  | 3 => (8 / 276480 : 𝕂) • (a * a * a * a * b * b * b)
  | 4 => (-14 / 276480 : 𝕂) • (a * a * a * b * a * a * b)
  | 5 => (4 / 276480 : 𝕂) • (a * a * a * b * a * b * a)
  | 6 => (-12 / 276480 : 𝕂) • (a * a * a * b * a * b * b)
  | 7 => (-28 / 276480 : 𝕂) • (a * a * a * b * b * a * b)
  | 8 => (8 / 276480 : 𝕂) • (a * a * a * b * b * b * a)
  | 9 => (16 / 276480 : 𝕂) • (a * a * a * b * b * b * b)
  | 10 => (16 / 276480 : 𝕂) • (a * a * b * a * a * a * b)
  | 11 => (-6 / 276480 : 𝕂) • (a * a * b * a * a * b * a)
  | 12 => (-12 / 276480 : 𝕂) • (a * a * b * a * a * b * b)
  | 13 => (72 / 276480 : 𝕂) • (a * a * b * a * b * a * b)
  | 14 => (-12 / 276480 : 𝕂) • (a * a * b * a * b * b * a)
  | 15 => (-24 / 276480 : 𝕂) • (a * a * b * a * b * b * b)
  | 16 => (12 / 276480 : 𝕂) • (a * a * b * b * a * a * b)
  | 17 => (-12 / 276480 : 𝕂) • (a * a * b * b * a * b * a)
  | 18 => (-24 / 276480 : 𝕂) • (a * a * b * b * a * b * b)
  | 19 => (-16 / 276480 : 𝕂) • (a * a * b * b * b * a * b)
  | 20 => (16 / 276480 : 𝕂) • (a * a * b * b * b * b * a)
  | 21 => (-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)
  | 22 => (-10 / 276480 : 𝕂) • (a * b * a * a * a * a * b)
  | 23 => (8 / 276480 : 𝕂) • (a * b * a * a * a * b * a)
  | 24 => (16 / 276480 : 𝕂) • (a * b * a * a * a * b * b)
  | 25 => (-6 / 276480 : 𝕂) • (a * b * a * a * b * a * a)
  | 26 => (-24 / 276480 : 𝕂) • (a * b * a * a * b * b * a)
  | 27 => (-8 / 276480 : 𝕂) • (a * b * a * a * b * b * b)
  | 28 => (4 / 276480 : 𝕂) • (a * b * a * b * a * a * a)
  | 29 => (-120 / 276480 : 𝕂) • (a * b * a * b * a * a * b)
  | 30 => (96 / 276480 : 𝕂) • (a * b * a * b * a * b * a)
  | 31 => (72 / 276480 : 𝕂) • (a * b * a * b * a * b * b)
  | 32 => (-12 / 276480 : 𝕂) • (a * b * a * b * b * a * a)
  | 33 => (-8 / 276480 : 𝕂) • (a * b * a * b * b * b * a)
  | 34 => (24 / 276480 : 𝕂) • (a * b * a * b * b * b * b)
  | 35 => (-1 / 276480 : 𝕂) • (a * b * b * a * a * a * a)
  | 36 => (40 / 276480 : 𝕂) • (a * b * b * a * a * a * b)
  | 37 => (-24 / 276480 : 𝕂) • (a * b * b * a * a * b * a)
  | 38 => (-48 / 276480 : 𝕂) • (a * b * b * a * a * b * b)
  | 39 => (-12 / 276480 : 𝕂) • (a * b * b * a * b * a * a)
  | 40 => (120 / 276480 : 𝕂) • (a * b * b * a * b * a * b)
  | 41 => (-48 / 276480 : 𝕂) • (a * b * b * a * b * b * a)
  | 42 => (-16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)
  | 43 => (8 / 276480 : 𝕂) • (a * b * b * b * a * a * a)
  | 44 => (-40 / 276480 : 𝕂) • (a * b * b * b * a * a * b)
  | 45 => (-8 / 276480 : 𝕂) • (a * b * b * b * a * b * a)
  | 46 => (-16 / 276480 : 𝕂) • (a * b * b * b * a * b * b)
  | 47 => (16 / 276480 : 𝕂) • (a * b * b * b * b * a * a)
  | 48 => (40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)
  | 49 => (-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)
  | 50 => (4 / 276480 : 𝕂) • (b * a * a * a * a * a * b)
  | 51 => (-10 / 276480 : 𝕂) • (b * a * a * a * a * b * a)
  | 52 => (-16 / 276480 : 𝕂) • (b * a * a * a * a * b * b)
  | 53 => (16 / 276480 : 𝕂) • (b * a * a * a * b * a * a)
  | 54 => (8 / 276480 : 𝕂) • (b * a * a * a * b * a * b)
  | 55 => (40 / 276480 : 𝕂) • (b * a * a * a * b * b * a)
  | 56 => (-32 / 276480 : 𝕂) • (b * a * a * a * b * b * b)
  | 57 => (-14 / 276480 : 𝕂) • (b * a * a * b * a * a * a)
  | 58 => (48 / 276480 : 𝕂) • (b * a * a * b * a * a * b)
  | 59 => (-120 / 276480 : 𝕂) • (b * a * a * b * a * b * a)
  | 60 => (48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)
  | 61 => (12 / 276480 : 𝕂) • (b * a * a * b * b * a * a)
  | 62 => (96 / 276480 : 𝕂) • (b * a * a * b * b * a * b)
  | 63 => (-40 / 276480 : 𝕂) • (b * a * a * b * b * b * a)
  | 64 => (16 / 276480 : 𝕂) • (b * a * a * b * b * b * b)
  | 65 => (6 / 276480 : 𝕂) • (b * a * b * a * a * a * a)
  | 66 => (8 / 276480 : 𝕂) • (b * a * b * a * a * a * b)
  | 67 => (48 / 276480 : 𝕂) • (b * a * b * a * a * b * b)
  | 68 => (72 / 276480 : 𝕂) • (b * a * b * a * b * a * a)
  | 69 => (-384 / 276480 : 𝕂) • (b * a * b * a * b * a * b)
  | 70 => (120 / 276480 : 𝕂) • (b * a * b * a * b * b * a)
  | 71 => (-64 / 276480 : 𝕂) • (b * a * b * a * b * b * b)
  | 72 => (-28 / 276480 : 𝕂) • (b * a * b * b * a * a * a)
  | 73 => (96 / 276480 : 𝕂) • (b * a * b * b * a * a * b)
  | 74 => (96 / 276480 : 𝕂) • (b * a * b * b * a * b * b)
  | 75 => (-16 / 276480 : 𝕂) • (b * a * b * b * b * a * a)
  | 76 => (-128 / 276480 : 𝕂) • (b * a * b * b * b * a * b)
  | 77 => (40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)
  | 78 => (-1 / 276480 : 𝕂) • (b * b * a * a * a * a * a)
  | 79 => (-16 / 276480 : 𝕂) • (b * b * a * a * a * a * b)
  | 80 => (16 / 276480 : 𝕂) • (b * b * a * a * a * b * a)
  | 81 => (-12 / 276480 : 𝕂) • (b * b * a * a * b * a * a)
  | 82 => (48 / 276480 : 𝕂) • (b * b * a * a * b * a * b)
  | 83 => (-48 / 276480 : 𝕂) • (b * b * a * a * b * b * a)
  | 84 => (-12 / 276480 : 𝕂) • (b * b * a * b * a * a * a)
  | 85 => (48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)
  | 86 => (72 / 276480 : 𝕂) • (b * b * a * b * a * b * a)
  | 87 => (-24 / 276480 : 𝕂) • (b * b * a * b * b * a * a)
  | 88 => (96 / 276480 : 𝕂) • (b * b * a * b * b * a * b)
  | 89 => (-16 / 276480 : 𝕂) • (b * b * a * b * b * b * a)
  | 90 => (8 / 276480 : 𝕂) • (b * b * b * a * a * a * a)
  | 91 => (-32 / 276480 : 𝕂) • (b * b * b * a * a * a * b)
  | 92 => (-8 / 276480 : 𝕂) • (b * b * b * a * a * b * a)
  | 93 => (-24 / 276480 : 𝕂) • (b * b * b * a * b * a * a)
  | 94 => (-64 / 276480 : 𝕂) • (b * b * b * a * b * a * b)
  | 95 => (-16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)
  | 96 => (16 / 276480 : 𝕂) • (b * b * b * b * a * a * a)
  | 97 => (16 / 276480 : 𝕂) • (b * b * b * b * a * a * b)
  | 98 => (24 / 276480 : 𝕂) • (b * b * b * b * a * b * a)
  | 99 => (-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)
  | _ => 0

/-- `Fin 100`-indexed wrapper for `SepticD7P5TermN`. -/
noncomputable def SepticD7P5Term (a b : 𝔸) (i : Fin 100) : 𝔸 :=
  SepticD7P5TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P5_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P5_poly_eq_sum (a b : 𝔸) :
    septic_d7_P5_poly 𝕂 a b = ∑ i : Fin 100, SepticD7P5Term (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P5_poly SepticD7P5Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P5TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P5TermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P5Term a b i‖ ≤ (384/276480) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P5Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 100, ‖SepticD7P5Term (𝕂 := 𝕂) a b i‖ ≤ (384 / 276480 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-1 / 276480 : 𝕂) • (a * a * a * a * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a a b b s ha ha ha ha ha hb hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(6 / 276480 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(-1 / 276480 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (a * a * a * a * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b b s ha ha ha ha hb hb hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-14 / 276480 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-28 / 276480 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-28 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * a * a * b * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b b s ha ha ha hb hb hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-6 / 276480 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-6 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(72 / 276480 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (72 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * a * b * a * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b b s ha ha hb ha hb hb hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(12 / 276480 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a s ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (a * a * b * b * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b b s ha ha hb hb hb hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-10 / 276480 : 𝕂) • (a * b * a * a * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-10 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b s ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-6 / 276480 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-6 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (a * b * a * a * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b b s ha hb ha ha hb hb hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-120 / 276480 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-120 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(72 / 276480 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (72 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(24 / 276480 : 𝕂) • (a * b * a * b * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b b s ha hb ha hb hb hb hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-1 / 276480 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (a * b * b * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b a s ha hb hb ha hb hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (a * b * b * a * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b b b s ha hb hb ha hb hb hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (a * b * b * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a b s ha hb hb hb ha ha hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (a * b * b * b * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b b s ha hb hb hb ha hb hb (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (a * b * b * b * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a b s ha hb hb hb hb ha hb (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (a * b * b * b * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b b a s ha hb hb hb hb hb ha (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(4 / 276480 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(-10 / 276480 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-10 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(-32 / 276480 : 𝕂) • (b * a * a * a * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b b s hb ha ha ha hb hb hb (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-14 / 276480 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-14 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * a * a * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a b s hb ha ha hb ha ha hb (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(-120 / 276480 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-120 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * a * a * b * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b b s hb ha ha hb ha hb hb (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(12 / 276480 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * a * a * b * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a b s hb ha ha hb hb ha hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-40 / 276480 : 𝕂) • (b * a * a * b * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-40 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b a s hb ha ha hb hb hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (b * a * a * b * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b b b s hb ha ha hb hb hb hb (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(6 / 276480 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨67, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨68, _⟩ =>
    show ‖(72 / 276480 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (72 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨69, _⟩ =>
    show ‖(-384 / 276480 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-384 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨70, _⟩ =>
    show ‖(120 / 276480 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (120 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨71, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * a * b * a * b * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b b s hb ha hb ha hb hb hb (by norm_num) hs
  | ⟨72, _⟩ =>
    show ‖(-28 / 276480 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-28 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨73, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * a * b * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a b s hb ha hb hb ha ha hb (by norm_num) hs
  | ⟨74, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * a * b * b * a * b * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b b s hb ha hb hb ha hb hb (by norm_num) hs
  | ⟨75, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨76, _⟩ =>
    show ‖(-128 / 276480 : 𝕂) • (b * a * b * b * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-128 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a b s hb ha hb hb hb ha hb (by norm_num) hs
  | ⟨77, _⟩ =>
    show ‖(40 / 276480 : 𝕂) • (b * a * b * b * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (40 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b b a s hb ha hb hb hb hb ha (by norm_num) hs
  | ⟨78, _⟩ =>
    show ‖(-1 / 276480 : 𝕂) • (b * b * a * a * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a a s hb hb ha ha ha ha ha (by norm_num) hs
  | ⟨79, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨80, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨81, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨82, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨83, _⟩ =>
    show ‖(-48 / 276480 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨84, _⟩ =>
    show ‖(-12 / 276480 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨85, _⟩ =>
    show ‖(48 / 276480 : 𝕂) • (b * b * a * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (48 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a b s hb hb ha hb ha ha hb (by norm_num) hs
  | ⟨86, _⟩ =>
    show ‖(72 / 276480 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (72 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨87, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨88, _⟩ =>
    show ‖(96 / 276480 : 𝕂) • (b * b * a * b * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (96 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a b s hb hb ha hb hb ha hb (by norm_num) hs
  | ⟨89, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * a * b * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b b a s hb hb ha hb hb hb ha (by norm_num) hs
  | ⟨90, _⟩ =>
    show ‖(8 / 276480 : 𝕂) • (b * b * b * a * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a a s hb hb hb ha ha ha ha (by norm_num) hs
  | ⟨91, _⟩ =>
    show ‖(-32 / 276480 : 𝕂) • (b * b * b * a * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a a b s hb hb hb ha ha ha hb (by norm_num) hs
  | ⟨92, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (b * b * b * a * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a a b a s hb hb hb ha ha hb ha (by norm_num) hs
  | ⟨93, _⟩ =>
    show ‖(-24 / 276480 : 𝕂) • (b * b * b * a * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a a s hb hb hb ha hb ha ha (by norm_num) hs
  | ⟨94, _⟩ =>
    show ‖(-64 / 276480 : 𝕂) • (b * b * b * a * b * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-64 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b a b s hb hb hb ha hb ha hb (by norm_num) hs
  | ⟨95, _⟩ =>
    show ‖(-16 / 276480 : 𝕂) • (b * b * b * a * b * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b a b b a s hb hb hb ha hb hb ha (by norm_num) hs
  | ⟨96, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (b * b * b * b * a * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a a s hb hb hb hb ha ha ha (by norm_num) hs
  | ⟨97, _⟩ =>
    show ‖(16 / 276480 : 𝕂) • (b * b * b * b * a * a * b)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a a b s hb hb hb hb ha ha hb (by norm_num) hs
  | ⟨98, _⟩ =>
    show ‖(24 / 276480 : 𝕂) • (b * b * b * b * a * b * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (24 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b a b a s hb hb hb hb ha hb ha (by norm_num) hs
  | ⟨99, _⟩ =>
    show ‖(-8 / 276480 : 𝕂) • (b * b * b * b * b * a * a)‖ ≤ (384 / 276480 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 276480 : 𝕂) (384 / 276480 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b b b b a a s hb hb hb hb hb ha ha (by norm_num) hs
  | ⟨_ + 100, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P5_poly`**:
`‖septic_d7_P5_poly(a,b)‖ ≤ (38400/276480) · (‖a‖+‖b‖)⁷`.

100 explicit deg-7 terms, max |numerator| = 384, LCM = 276480.
Per-term uniform bound `(384/276480) · s^7` summed over Fin 100. -/
theorem norm_septic_d7_P5_poly_le (a b : 𝔸) :
    ‖septic_d7_P5_poly 𝕂 a b‖ ≤ (38400 / 276480 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P5_poly_eq_sum]
  calc ‖∑ i : Fin 100, SepticD7P5Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 100, ‖SepticD7P5Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 100, (384 / 276480 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P5Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 100 * ((384 / 276480 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (38400 / 276480 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_cross_V2_V3_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7CrossV2V3TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (-1 / 18432 : 𝕂) • (a * a * a * a * b * a * b)
  | 1 => (1 / 18432 : 𝕂) • (a * a * a * a * b * b * a)
  | 2 => (3 / 18432 : 𝕂) • (a * a * a * b * a * a * b)
  | 3 => (-2 / 18432 : 𝕂) • (a * a * a * b * a * b * a)
  | 4 => (-2 / 18432 : 𝕂) • (a * a * a * b * a * b * b)
  | 5 => (-1 / 18432 : 𝕂) • (a * a * a * b * b * a * a)
  | 6 => (2 / 18432 : 𝕂) • (a * a * a * b * b * a * b)
  | 7 => (-2 / 18432 : 𝕂) • (a * a * b * a * a * a * b)
  | 8 => (-3 / 18432 : 𝕂) • (a * a * b * a * a * b * a)
  | 9 => (6 / 18432 : 𝕂) • (a * a * b * a * a * b * b)
  | 10 => (6 / 18432 : 𝕂) • (a * a * b * a * b * a * a)
  | 11 => (-8 / 18432 : 𝕂) • (a * a * b * a * b * a * b)
  | 12 => (2 / 18432 : 𝕂) • (a * a * b * a * b * b * a)
  | 13 => (-1 / 18432 : 𝕂) • (a * a * b * b * a * a * a)
  | 14 => (2 / 18432 : 𝕂) • (a * a * b * b * a * a * b)
  | 15 => (-2 / 18432 : 𝕂) • (a * a * b * b * a * b * a)
  | 16 => (4 / 18432 : 𝕂) • (a * b * a * a * a * b * a)
  | 17 => (-4 / 18432 : 𝕂) • (a * b * a * a * a * b * b)
  | 18 => (-3 / 18432 : 𝕂) • (a * b * a * a * b * a * a)
  | 19 => (8 / 18432 : 𝕂) • (a * b * a * a * b * a * b)
  | 20 => (-8 / 18432 : 𝕂) • (a * b * a * a * b * b * a)
  | 21 => (-2 / 18432 : 𝕂) • (a * b * a * b * a * a * a)
  | 22 => (-8 / 18432 : 𝕂) • (a * b * a * b * a * a * b)
  | 23 => (16 / 18432 : 𝕂) • (a * b * a * b * a * b * a)
  | 24 => (-2 / 18432 : 𝕂) • (a * b * a * b * b * a * a)
  | 25 => (1 / 18432 : 𝕂) • (a * b * b * a * a * a * a)
  | 26 => (4 / 18432 : 𝕂) • (a * b * b * a * a * a * b)
  | 27 => (-8 / 18432 : 𝕂) • (a * b * b * a * a * b * a)
  | 28 => (2 / 18432 : 𝕂) • (a * b * b * a * b * a * a)
  | 29 => (-2 / 18432 : 𝕂) • (b * a * a * a * b * a * a)
  | 30 => (4 / 18432 : 𝕂) • (b * a * a * a * b * b * a)
  | 31 => (3 / 18432 : 𝕂) • (b * a * a * b * a * a * a)
  | 32 => (-8 / 18432 : 𝕂) • (b * a * a * b * a * b * a)
  | 33 => (2 / 18432 : 𝕂) • (b * a * a * b * b * a * a)
  | 34 => (-1 / 18432 : 𝕂) • (b * a * b * a * a * a * a)
  | 35 => (8 / 18432 : 𝕂) • (b * a * b * a * a * b * a)
  | 36 => (-8 / 18432 : 𝕂) • (b * a * b * a * b * a * a)
  | 37 => (2 / 18432 : 𝕂) • (b * a * b * b * a * a * a)
  | 38 => (-4 / 18432 : 𝕂) • (b * b * a * a * a * b * a)
  | 39 => (6 / 18432 : 𝕂) • (b * b * a * a * b * a * a)
  | 40 => (-2 / 18432 : 𝕂) • (b * b * a * b * a * a * a)
  | _ => 0

/-- `Fin 41`-indexed wrapper for `SepticD7CrossV2V3TermN`. -/
noncomputable def SepticD7CrossV2V3Term (a b : 𝔸) (i : Fin 41) : 𝔸 :=
  SepticD7CrossV2V3TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_cross_V2_V3_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_cross_V2_V3_poly_eq_sum (a b : 𝔸) :
    septic_d7_cross_V2_V3_poly 𝕂 a b = ∑ i : Fin 41, SepticD7CrossV2V3Term (𝕂 := 𝕂) a b i := by
  unfold septic_d7_cross_V2_V3_poly SepticD7CrossV2V3Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7CrossV2V3TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7CrossV2V3TermN, zero_add]

-- Per-index uniform bound: `‖SepticD7CrossV2V3Term a b i‖ ≤ (16/18432) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7CrossV2V3Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 41, ‖SepticD7CrossV2V3Term (𝕂 := 𝕂) a b i‖ ≤ (16 / 18432 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(-1 / 18432 : 𝕂) • (a * a * a * a * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b a b s ha ha ha ha hb ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(1 / 18432 : 𝕂) • (a * a * a * a * b * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a a b b a s ha ha ha ha hb hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(3 / 18432 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (3 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-1 / 18432 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-3 / 18432 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(6 / 18432 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(6 / 18432 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(-1 / 18432 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-4 / 18432 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(-3 / 18432 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(8 / 18432 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(16 / 18432 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(1 / 18432 : 𝕂) • (a * b * b * a * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a a s ha hb hb ha ha ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(4 / 18432 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(3 / 18432 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (3 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-1 / 18432 : 𝕂) • (b * a * b * a * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a a s hb ha hb ha ha ha ha (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(8 / 18432 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(-8 / 18432 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(2 / 18432 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-4 / 18432 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(6 / 18432 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-2 / 18432 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (16 / 18432 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 18432 : 𝕂) (16 / 18432 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨_ + 41, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_cross_V2_V3_poly`**:
`‖septic_d7_cross_V2_V3_poly(a,b)‖ ≤ (656/18432) · (‖a‖+‖b‖)⁷`.

41 explicit deg-7 terms, max |numerator| = 16, LCM = 18432.
Per-term uniform bound `(16/18432) · s^7` summed over Fin 41. -/
theorem norm_septic_d7_cross_V2_V3_poly_le (a b : 𝔸) :
    ‖septic_d7_cross_V2_V3_poly 𝕂 a b‖ ≤ (656 / 18432 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_cross_V2_V3_poly_eq_sum]
  calc ‖∑ i : Fin 41, SepticD7CrossV2V3Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 41, ‖SepticD7CrossV2V3Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 41, (16 / 18432 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7CrossV2V3Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 41 * ((16 / 18432 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (656 / 18432 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_cross_V2_V4_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7CrossV2V4TermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (1 / 9216 : 𝕂) • (a * a * a * b * b * a * b)
  | 1 => (-1 / 9216 : 𝕂) • (a * a * a * b * b * b * a)
  | 2 => (1 / 9216 : 𝕂) • (a * a * b * a * a * b * b)
  | 3 => (-4 / 9216 : 𝕂) • (a * a * b * a * b * a * b)
  | 4 => (2 / 9216 : 𝕂) • (a * a * b * a * b * b * a)
  | 5 => (-2 / 9216 : 𝕂) • (a * a * b * b * a * a * b)
  | 6 => (5 / 9216 : 𝕂) • (a * a * b * b * a * b * a)
  | 7 => (-2 / 9216 : 𝕂) • (a * a * b * b * b * a * a)
  | 8 => (-3 / 9216 : 𝕂) • (a * b * a * a * a * b * b)
  | 9 => (6 / 9216 : 𝕂) • (a * b * a * a * b * a * b)
  | 10 => (1 / 9216 : 𝕂) • (a * b * a * a * b * b * a)
  | 11 => (6 / 9216 : 𝕂) • (a * b * a * b * a * a * b)
  | 12 => (-16 / 9216 : 𝕂) • (a * b * a * b * a * b * a)
  | 13 => (5 / 9216 : 𝕂) • (a * b * a * b * b * a * a)
  | 14 => (-1 / 9216 : 𝕂) • (a * b * b * a * a * a * b)
  | 15 => (1 / 9216 : 𝕂) • (a * b * b * a * a * b * a)
  | 16 => (2 / 9216 : 𝕂) • (a * b * b * a * b * a * a)
  | 17 => (-1 / 9216 : 𝕂) • (a * b * b * b * a * a * a)
  | 18 => (2 / 9216 : 𝕂) • (b * a * a * a * a * b * b)
  | 19 => (-4 / 9216 : 𝕂) • (b * a * a * a * b * a * b)
  | 20 => (-1 / 9216 : 𝕂) • (b * a * a * a * b * b * a)
  | 21 => (6 / 9216 : 𝕂) • (b * a * a * b * a * b * a)
  | 22 => (-2 / 9216 : 𝕂) • (b * a * a * b * b * a * a)
  | 23 => (-4 / 9216 : 𝕂) • (b * a * b * a * a * a * b)
  | 24 => (6 / 9216 : 𝕂) • (b * a * b * a * a * b * a)
  | 25 => (-4 / 9216 : 𝕂) • (b * a * b * a * b * a * a)
  | 26 => (1 / 9216 : 𝕂) • (b * a * b * b * a * a * a)
  | 27 => (2 / 9216 : 𝕂) • (b * b * a * a * a * a * b)
  | 28 => (-3 / 9216 : 𝕂) • (b * b * a * a * a * b * a)
  | 29 => (1 / 9216 : 𝕂) • (b * b * a * a * b * a * a)
  | _ => 0

/-- `Fin 30`-indexed wrapper for `SepticD7CrossV2V4TermN`. -/
noncomputable def SepticD7CrossV2V4Term (a b : 𝔸) (i : Fin 30) : 𝔸 :=
  SepticD7CrossV2V4TermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_cross_V2_V4_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_cross_V2_V4_poly_eq_sum (a b : 𝔸) :
    septic_d7_cross_V2_V4_poly 𝕂 a b = ∑ i : Fin 30, SepticD7CrossV2V4Term (𝕂 := 𝕂) a b i := by
  unfold septic_d7_cross_V2_V4_poly SepticD7CrossV2V4Term
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7CrossV2V4TermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7CrossV2V4TermN, zero_add]

-- Per-index uniform bound: `‖SepticD7CrossV2V4Term a b i‖ ≤ (16/9216) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7CrossV2V4Term_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 30, ‖SepticD7CrossV2V4Term (𝕂 := 𝕂) a b i‖ ≤ (16 / 9216 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(1 / 9216 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-1 / 9216 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(1 / 9216 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(-4 / 9216 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(2 / 9216 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(-2 / 9216 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(5 / 9216 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (5 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(-2 / 9216 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-3 / 9216 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(6 / 9216 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(1 / 9216 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(6 / 9216 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(-16 / 9216 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-16 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(5 / 9216 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (5 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-1 / 9216 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(1 / 9216 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(2 / 9216 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-1 / 9216 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(2 / 9216 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(-4 / 9216 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-1 / 9216 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(6 / 9216 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(-2 / 9216 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-4 / 9216 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(6 / 9216 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-4 / 9216 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(1 / 9216 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(2 / 9216 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-3 / 9216 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (-3 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(1 / 9216 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (16 / 9216 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 9216 : 𝕂) (16 / 9216 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨_ + 30, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_cross_V2_V4_poly`**:
`‖septic_d7_cross_V2_V4_poly(a,b)‖ ≤ (480/9216) · (‖a‖+‖b‖)⁷`.

30 explicit deg-7 terms, max |numerator| = 16, LCM = 9216.
Per-term uniform bound `(16/9216) · s^7` summed over Fin 30. -/
theorem norm_septic_d7_cross_V2_V4_poly_le (a b : 𝔸) :
    ‖septic_d7_cross_V2_V4_poly 𝕂 a b‖ ≤ (480 / 9216 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_cross_V2_V4_poly_eq_sum]
  calc ‖∑ i : Fin 30, SepticD7CrossV2V4Term (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 30, ‖SepticD7CrossV2V4Term (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 30, (16 / 9216 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7CrossV2V4Term_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 30 * ((16 / 9216 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (480 / 9216 : ℝ) * s^7 := by ring



-- Per-Nat-index family for `septic_d7_P3_C3_quad_poly`.
set_option maxHeartbeats 1600000 in
noncomputable def SepticD7P3C3QuadTermN (a b : 𝔸) : Nat → 𝔸
  | 0 => (1 / 55296 : 𝕂) • (a * a * a * b * a * a * b)
  | 1 => (-2 / 55296 : 𝕂) • (a * a * a * b * a * b * a)
  | 2 => (2 / 55296 : 𝕂) • (a * a * a * b * a * b * b)
  | 3 => (1 / 55296 : 𝕂) • (a * a * a * b * b * a * a)
  | 4 => (-4 / 55296 : 𝕂) • (a * a * a * b * b * a * b)
  | 5 => (2 / 55296 : 𝕂) • (a * a * a * b * b * b * a)
  | 6 => (-4 / 55296 : 𝕂) • (a * a * b * a * a * a * b)
  | 7 => (9 / 55296 : 𝕂) • (a * a * b * a * a * b * a)
  | 8 => (-8 / 55296 : 𝕂) • (a * a * b * a * a * b * b)
  | 9 => (-6 / 55296 : 𝕂) • (a * a * b * a * b * a * a)
  | 10 => (16 / 55296 : 𝕂) • (a * a * b * a * b * a * b)
  | 11 => (-6 / 55296 : 𝕂) • (a * a * b * a * b * b * a)
  | 12 => (1 / 55296 : 𝕂) • (a * a * b * b * a * a * a)
  | 13 => (2 / 55296 : 𝕂) • (a * a * b * b * a * a * b)
  | 14 => (-8 / 55296 : 𝕂) • (a * a * b * b * a * b * a)
  | 15 => (4 / 55296 : 𝕂) • (a * a * b * b * a * b * b)
  | 16 => (4 / 55296 : 𝕂) • (a * a * b * b * b * a * a)
  | 17 => (-8 / 55296 : 𝕂) • (a * a * b * b * b * a * b)
  | 18 => (4 / 55296 : 𝕂) • (a * a * b * b * b * b * a)
  | 19 => (5 / 55296 : 𝕂) • (a * b * a * a * a * a * b)
  | 20 => (-12 / 55296 : 𝕂) • (a * b * a * a * a * b * a)
  | 21 => (10 / 55296 : 𝕂) • (a * b * a * a * a * b * b)
  | 22 => (9 / 55296 : 𝕂) • (a * b * a * a * b * a * a)
  | 23 => (-20 / 55296 : 𝕂) • (a * b * a * a * b * a * b)
  | 24 => (6 / 55296 : 𝕂) • (a * b * a * a * b * b * a)
  | 25 => (-2 / 55296 : 𝕂) • (a * b * a * b * a * a * a)
  | 26 => (-4 / 55296 : 𝕂) • (a * b * a * b * a * a * b)
  | 27 => (16 / 55296 : 𝕂) • (a * b * a * b * a * b * a)
  | 28 => (-8 / 55296 : 𝕂) • (a * b * a * b * a * b * b)
  | 29 => (-8 / 55296 : 𝕂) • (a * b * a * b * b * a * a)
  | 30 => (16 / 55296 : 𝕂) • (a * b * a * b * b * a * b)
  | 31 => (-8 / 55296 : 𝕂) • (a * b * a * b * b * b * a)
  | 32 => (-2 / 55296 : 𝕂) • (a * b * b * a * a * a * b)
  | 33 => (6 / 55296 : 𝕂) • (a * b * b * a * a * b * a)
  | 34 => (-4 / 55296 : 𝕂) • (a * b * b * a * a * b * b)
  | 35 => (-6 / 55296 : 𝕂) • (a * b * b * a * b * a * a)
  | 36 => (8 / 55296 : 𝕂) • (a * b * b * a * b * a * b)
  | 37 => (2 / 55296 : 𝕂) • (a * b * b * b * a * a * a)
  | 38 => (-8 / 55296 : 𝕂) • (a * b * b * b * a * b * a)
  | 39 => (4 / 55296 : 𝕂) • (a * b * b * b * b * a * a)
  | 40 => (-2 / 55296 : 𝕂) • (b * a * a * a * a * a * b)
  | 41 => (5 / 55296 : 𝕂) • (b * a * a * a * a * b * a)
  | 42 => (-4 / 55296 : 𝕂) • (b * a * a * a * a * b * b)
  | 43 => (-4 / 55296 : 𝕂) • (b * a * a * a * b * a * a)
  | 44 => (8 / 55296 : 𝕂) • (b * a * a * a * b * a * b)
  | 45 => (-2 / 55296 : 𝕂) • (b * a * a * a * b * b * a)
  | 46 => (1 / 55296 : 𝕂) • (b * a * a * b * a * a * a)
  | 47 => (-4 / 55296 : 𝕂) • (b * a * a * b * a * b * a)
  | 48 => (2 / 55296 : 𝕂) • (b * a * a * b * b * a * a)
  | 49 => (8 / 55296 : 𝕂) • (b * a * b * a * a * a * b)
  | 50 => (-20 / 55296 : 𝕂) • (b * a * b * a * a * b * a)
  | 51 => (16 / 55296 : 𝕂) • (b * a * b * a * a * b * b)
  | 52 => (16 / 55296 : 𝕂) • (b * a * b * a * b * a * a)
  | 53 => (-32 / 55296 : 𝕂) • (b * a * b * a * b * a * b)
  | 54 => (8 / 55296 : 𝕂) • (b * a * b * a * b * b * a)
  | 55 => (-4 / 55296 : 𝕂) • (b * a * b * b * a * a * a)
  | 56 => (16 / 55296 : 𝕂) • (b * a * b * b * a * b * a)
  | 57 => (-8 / 55296 : 𝕂) • (b * a * b * b * b * a * a)
  | 58 => (-4 / 55296 : 𝕂) • (b * b * a * a * a * a * b)
  | 59 => (10 / 55296 : 𝕂) • (b * b * a * a * a * b * a)
  | 60 => (-8 / 55296 : 𝕂) • (b * b * a * a * a * b * b)
  | 61 => (-8 / 55296 : 𝕂) • (b * b * a * a * b * a * a)
  | 62 => (16 / 55296 : 𝕂) • (b * b * a * a * b * a * b)
  | 63 => (-4 / 55296 : 𝕂) • (b * b * a * a * b * b * a)
  | 64 => (2 / 55296 : 𝕂) • (b * b * a * b * a * a * a)
  | 65 => (-8 / 55296 : 𝕂) • (b * b * a * b * a * b * a)
  | 66 => (4 / 55296 : 𝕂) • (b * b * a * b * b * a * a)
  | _ => 0

/-- `Fin 67`-indexed wrapper for `SepticD7P3C3QuadTermN`. -/
noncomputable def SepticD7P3C3QuadTerm (a b : 𝔸) (i : Fin 67) : 𝔸 :=
  SepticD7P3C3QuadTermN (𝕂 := 𝕂) a b i.val

-- The explicit `septic_d7_P3_C3_quad_poly` def equals the `Finset.sum` form.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 2000 in
theorem septic_d7_P3_C3_quad_poly_eq_sum (a b : 𝔸) :
    septic_d7_P3_C3_quad_poly 𝕂 a b = ∑ i : Fin 67, SepticD7P3C3QuadTerm (𝕂 := 𝕂) a b i := by
  unfold septic_d7_P3_C3_quad_poly SepticD7P3C3QuadTerm
  rw [Fin.sum_univ_eq_sum_range (fun k => SepticD7P3C3QuadTermN (𝕂 := 𝕂) a b k)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    SepticD7P3C3QuadTermN, zero_add]

-- Per-index uniform bound: `‖SepticD7P3C3QuadTerm a b i‖ ≤ (32/55296) · s^7`.
set_option maxHeartbeats 8000000 in
lemma SepticD7P3C3QuadTerm_norm_le (a b : 𝔸) (s : ℝ)
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : 0 ≤ s) :
    ∀ i : Fin 67, ‖SepticD7P3C3QuadTerm (𝕂 := 𝕂) a b i‖ ≤ (32 / 55296 : ℝ) * s^7 := fun i =>
  match i with
  | ⟨0, _⟩ =>
    show ‖(1 / 55296 : 𝕂) • (a * a * a * b * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a a b s ha ha ha hb ha ha hb (by norm_num) hs
  | ⟨1, _⟩ =>
    show ‖(-2 / 55296 : 𝕂) • (a * a * a * b * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b a s ha ha ha hb ha hb ha (by norm_num) hs
  | ⟨2, _⟩ =>
    show ‖(2 / 55296 : 𝕂) • (a * a * a * b * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b a b b s ha ha ha hb ha hb hb (by norm_num) hs
  | ⟨3, _⟩ =>
    show ‖(1 / 55296 : 𝕂) • (a * a * a * b * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a a s ha ha ha hb hb ha ha (by norm_num) hs
  | ⟨4, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (a * a * a * b * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b a b s ha ha ha hb hb ha hb (by norm_num) hs
  | ⟨5, _⟩ =>
    show ‖(2 / 55296 : 𝕂) • (a * a * a * b * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a a b b b a s ha ha ha hb hb hb ha (by norm_num) hs
  | ⟨6, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (a * a * b * a * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a a b s ha ha hb ha ha ha hb (by norm_num) hs
  | ⟨7, _⟩ =>
    show ‖(9 / 55296 : 𝕂) • (a * a * b * a * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (9 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b a s ha ha hb ha ha hb ha (by norm_num) hs
  | ⟨8, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (a * a * b * a * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a a b b s ha ha hb ha ha hb hb (by norm_num) hs
  | ⟨9, _⟩ =>
    show ‖(-6 / 55296 : 𝕂) • (a * a * b * a * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-6 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a a s ha ha hb ha hb ha ha (by norm_num) hs
  | ⟨10, _⟩ =>
    show ‖(16 / 55296 : 𝕂) • (a * a * b * a * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b a b s ha ha hb ha hb ha hb (by norm_num) hs
  | ⟨11, _⟩ =>
    show ‖(-6 / 55296 : 𝕂) • (a * a * b * a * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-6 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b a b b a s ha ha hb ha hb hb ha (by norm_num) hs
  | ⟨12, _⟩ =>
    show ‖(1 / 55296 : 𝕂) • (a * a * b * b * a * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a a s ha ha hb hb ha ha ha (by norm_num) hs
  | ⟨13, _⟩ =>
    show ‖(2 / 55296 : 𝕂) • (a * a * b * b * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a a b s ha ha hb hb ha ha hb (by norm_num) hs
  | ⟨14, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (a * a * b * b * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b a s ha ha hb hb ha hb ha (by norm_num) hs
  | ⟨15, _⟩ =>
    show ‖(4 / 55296 : 𝕂) • (a * a * b * b * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b a b b s ha ha hb hb ha hb hb (by norm_num) hs
  | ⟨16, _⟩ =>
    show ‖(4 / 55296 : 𝕂) • (a * a * b * b * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a a s ha ha hb hb hb ha ha (by norm_num) hs
  | ⟨17, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (a * a * b * b * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b a b s ha ha hb hb hb ha hb (by norm_num) hs
  | ⟨18, _⟩ =>
    show ‖(4 / 55296 : 𝕂) • (a * a * b * b * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a a b b b b a s ha ha hb hb hb hb ha (by norm_num) hs
  | ⟨19, _⟩ =>
    show ‖(5 / 55296 : 𝕂) • (a * b * a * a * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (5 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a a b s ha hb ha ha ha ha hb (by norm_num) hs
  | ⟨20, _⟩ =>
    show ‖(-12 / 55296 : 𝕂) • (a * b * a * a * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-12 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b a s ha hb ha ha ha hb ha (by norm_num) hs
  | ⟨21, _⟩ =>
    show ‖(10 / 55296 : 𝕂) • (a * b * a * a * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a a b b s ha hb ha ha ha hb hb (by norm_num) hs
  | ⟨22, _⟩ =>
    show ‖(9 / 55296 : 𝕂) • (a * b * a * a * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (9 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a a s ha hb ha ha hb ha ha (by norm_num) hs
  | ⟨23, _⟩ =>
    show ‖(-20 / 55296 : 𝕂) • (a * b * a * a * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b a b s ha hb ha ha hb ha hb (by norm_num) hs
  | ⟨24, _⟩ =>
    show ‖(6 / 55296 : 𝕂) • (a * b * a * a * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a a b b a s ha hb ha ha hb hb ha (by norm_num) hs
  | ⟨25, _⟩ =>
    show ‖(-2 / 55296 : 𝕂) • (a * b * a * b * a * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a a s ha hb ha hb ha ha ha (by norm_num) hs
  | ⟨26, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (a * b * a * b * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a a b s ha hb ha hb ha ha hb (by norm_num) hs
  | ⟨27, _⟩ =>
    show ‖(16 / 55296 : 𝕂) • (a * b * a * b * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b a s ha hb ha hb ha hb ha (by norm_num) hs
  | ⟨28, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (a * b * a * b * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b a b b s ha hb ha hb ha hb hb (by norm_num) hs
  | ⟨29, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (a * b * a * b * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a a s ha hb ha hb hb ha ha (by norm_num) hs
  | ⟨30, _⟩ =>
    show ‖(16 / 55296 : 𝕂) • (a * b * a * b * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b a b s ha hb ha hb hb ha hb (by norm_num) hs
  | ⟨31, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (a * b * a * b * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b a b b b a s ha hb ha hb hb hb ha (by norm_num) hs
  | ⟨32, _⟩ =>
    show ‖(-2 / 55296 : 𝕂) • (a * b * b * a * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a a b s ha hb hb ha ha ha hb (by norm_num) hs
  | ⟨33, _⟩ =>
    show ‖(6 / 55296 : 𝕂) • (a * b * b * a * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (6 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b a s ha hb hb ha ha hb ha (by norm_num) hs
  | ⟨34, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (a * b * b * a * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a a b b s ha hb hb ha ha hb hb (by norm_num) hs
  | ⟨35, _⟩ =>
    show ‖(-6 / 55296 : 𝕂) • (a * b * b * a * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-6 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a a s ha hb hb ha hb ha ha (by norm_num) hs
  | ⟨36, _⟩ =>
    show ‖(8 / 55296 : 𝕂) • (a * b * b * a * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b a b a b s ha hb hb ha hb ha hb (by norm_num) hs
  | ⟨37, _⟩ =>
    show ‖(2 / 55296 : 𝕂) • (a * b * b * b * a * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a a a s ha hb hb hb ha ha ha (by norm_num) hs
  | ⟨38, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (a * b * b * b * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b a b a s ha hb hb hb ha hb ha (by norm_num) hs
  | ⟨39, _⟩ =>
    show ‖(4 / 55296 : 𝕂) • (a * b * b * b * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        a b b b b a a s ha hb hb hb hb ha ha (by norm_num) hs
  | ⟨40, _⟩ =>
    show ‖(-2 / 55296 : 𝕂) • (b * a * a * a * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a a b s hb ha ha ha ha ha hb (by norm_num) hs
  | ⟨41, _⟩ =>
    show ‖(5 / 55296 : 𝕂) • (b * a * a * a * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (5 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b a s hb ha ha ha ha hb ha (by norm_num) hs
  | ⟨42, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (b * a * a * a * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a a b b s hb ha ha ha ha hb hb (by norm_num) hs
  | ⟨43, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (b * a * a * a * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a a s hb ha ha ha hb ha ha (by norm_num) hs
  | ⟨44, _⟩ =>
    show ‖(8 / 55296 : 𝕂) • (b * a * a * a * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b a b s hb ha ha ha hb ha hb (by norm_num) hs
  | ⟨45, _⟩ =>
    show ‖(-2 / 55296 : 𝕂) • (b * a * a * a * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a a b b a s hb ha ha ha hb hb ha (by norm_num) hs
  | ⟨46, _⟩ =>
    show ‖(1 / 55296 : 𝕂) • (b * a * a * b * a * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (1 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a a a s hb ha ha hb ha ha ha (by norm_num) hs
  | ⟨47, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (b * a * a * b * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b a b a s hb ha ha hb ha hb ha (by norm_num) hs
  | ⟨48, _⟩ =>
    show ‖(2 / 55296 : 𝕂) • (b * a * a * b * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a a b b a a s hb ha ha hb hb ha ha (by norm_num) hs
  | ⟨49, _⟩ =>
    show ‖(8 / 55296 : 𝕂) • (b * a * b * a * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a a b s hb ha hb ha ha ha hb (by norm_num) hs
  | ⟨50, _⟩ =>
    show ‖(-20 / 55296 : 𝕂) • (b * a * b * a * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-20 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b a s hb ha hb ha ha hb ha (by norm_num) hs
  | ⟨51, _⟩ =>
    show ‖(16 / 55296 : 𝕂) • (b * a * b * a * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a a b b s hb ha hb ha ha hb hb (by norm_num) hs
  | ⟨52, _⟩ =>
    show ‖(16 / 55296 : 𝕂) • (b * a * b * a * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a a s hb ha hb ha hb ha ha (by norm_num) hs
  | ⟨53, _⟩ =>
    show ‖(-32 / 55296 : 𝕂) • (b * a * b * a * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-32 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b a b s hb ha hb ha hb ha hb (by norm_num) hs
  | ⟨54, _⟩ =>
    show ‖(8 / 55296 : 𝕂) • (b * a * b * a * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b a b b a s hb ha hb ha hb hb ha (by norm_num) hs
  | ⟨55, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (b * a * b * b * a * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a a a s hb ha hb hb ha ha ha (by norm_num) hs
  | ⟨56, _⟩ =>
    show ‖(16 / 55296 : 𝕂) • (b * a * b * b * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b a b a s hb ha hb hb ha hb ha (by norm_num) hs
  | ⟨57, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (b * a * b * b * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b a b b b a a s hb ha hb hb hb ha ha (by norm_num) hs
  | ⟨58, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (b * b * a * a * a * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a a b s hb hb ha ha ha ha hb (by norm_num) hs
  | ⟨59, _⟩ =>
    show ‖(10 / 55296 : 𝕂) • (b * b * a * a * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (10 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b a s hb hb ha ha ha hb ha (by norm_num) hs
  | ⟨60, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (b * b * a * a * a * b * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a a b b s hb hb ha ha ha hb hb (by norm_num) hs
  | ⟨61, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (b * b * a * a * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a a s hb hb ha ha hb ha ha (by norm_num) hs
  | ⟨62, _⟩ =>
    show ‖(16 / 55296 : 𝕂) • (b * b * a * a * b * a * b)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (16 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b a b s hb hb ha ha hb ha hb (by norm_num) hs
  | ⟨63, _⟩ =>
    show ‖(-4 / 55296 : 𝕂) • (b * b * a * a * b * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a a b b a s hb hb ha ha hb hb ha (by norm_num) hs
  | ⟨64, _⟩ =>
    show ‖(2 / 55296 : 𝕂) • (b * b * a * b * a * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (2 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a a a s hb hb ha hb ha ha ha (by norm_num) hs
  | ⟨65, _⟩ =>
    show ‖(-8 / 55296 : 𝕂) • (b * b * a * b * a * b * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (-8 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b a b a s hb hb ha hb ha hb ha (by norm_num) hs
  | ⟨66, _⟩ =>
    show ‖(4 / 55296 : 𝕂) • (b * b * a * b * b * a * a)‖ ≤ (32 / 55296 : ℝ) * s^7 from
      deg7_smul_word_le (4 / 55296 : 𝕂) (32 / 55296 : ℝ)
        (by rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num)
        b b a b b a a s hb hb ha hb hb ha ha (by norm_num) hs
  | ⟨_ + 67, h⟩ => absurd h (by omega)

set_option maxHeartbeats 800000 in
/-- **Norm bound for `septic_d7_P3_C3_quad_poly`**:
`‖septic_d7_P3_C3_quad_poly(a,b)‖ ≤ (2144/55296) · (‖a‖+‖b‖)⁷`.

67 explicit deg-7 terms, max |numerator| = 32, LCM = 55296.
Per-term uniform bound `(32/55296) · s^7` summed over Fin 67. -/
theorem norm_septic_d7_P3_C3_quad_poly_le (a b : 𝔸) :
    ‖septic_d7_P3_C3_quad_poly 𝕂 a b‖ ≤ (2144 / 55296 : ℝ) * (‖a‖ + ‖b‖) ^ 7 := by
  set s := ‖a‖ + ‖b‖ with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have ha_le : ‖a‖ ≤ s := by linarith [norm_nonneg b]
  have hb_le : ‖b‖ ≤ s := by linarith [norm_nonneg a]
  rw [septic_d7_P3_C3_quad_poly_eq_sum]
  calc ‖∑ i : Fin 67, SepticD7P3C3QuadTerm (𝕂 := 𝕂) a b i‖
      ≤ ∑ i : Fin 67, ‖SepticD7P3C3QuadTerm (𝕂 := 𝕂) a b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 67, (32 / 55296 : ℝ) * s^7 :=
        Finset.sum_le_sum (fun i _ => SepticD7P3C3QuadTerm_norm_le (𝕂 := 𝕂) a b s ha_le hb_le hs_nn i)
    _ = 67 * ((32 / 55296 : ℝ) * s^7) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ = (2144 / 55296 : ℝ) * s^7 := by ring




end SymmetricSepticAltForm
end BCH
