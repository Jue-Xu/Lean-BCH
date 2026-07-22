import BCH.SymmetricSepticAssembly

/-! # Symmetric BCH — umbrella module

The original `SymmetricQuintic.lean` held the entire ~42k-line
`SymmetricSepticAltForm` section together with the symmetric
quintic/septic infrastructure. To bound peak per-`lean`-process memory
during recompilation, the content has been split into four files:

  * `BCH.SymmetricQuinticCore`     — symmetric quintic polys + alt-form
                                      + Taylor bridge (orig L1-9793)
  * `BCH.SymmetricSepticPhaseBC`   — Phase B/C-septic setup + deg-7 work
                                      (orig L9794-19412)
  * `BCH.SymmetricSepticPieces`    — d=8 perturbation polys + matching
                                      identities + single-V τ⁷ piece
                                      bounds + 4 piece specializations
                                      (orig L19413-30693)
  * `BCH.SymmetricSepticAssembly`  — d=8 cross/big norm bounds + final
                                      assembly + `SepticTaylorBridge`
                                      (axiom-free B1.c-septic discharge)
                                      (orig L30694-41951)

This umbrella stays so downstream consumers (`Palindromic`,
`Suzuki5Quintic`) keep their `import BCH.SymmetricQuintic`. -/
