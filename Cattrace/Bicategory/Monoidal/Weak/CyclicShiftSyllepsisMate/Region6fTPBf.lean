import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT12
import Cattrace.Bicategory.Monoidal.NecklaceMoves

/-!
# Region 6fTPBf: the frame cell of brick PB'Θ

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D''Θ pair 4, brick PB'Θ). `cyclicShiftThetaPBpFrame` is
the frame cell that `cyclicShiftThetaPBpLHS` (CR's Region6fT12) equals (`thetaPBpLHS_eq_frame`, Region6fTPB): the counit `R ⊗ ε_{S',S,R'}` on the first two
letters, R2 (the unit constraint and the naturality of `a•` at `(b_{R,R'}, U_{S'}, U_S)`), the pentagon variation `(pentRevShift R R' S' S)⁻¹` under
`R ⊗ hexSTgt S' S R'` — the (V1) variation of `pentRev R R' S' S`, as in brick PB — and R5 (the naturality of `a•` at `(U_R, b_{S',R'}, U_S)`). The twin of
`cyclicShiftPBFrame` with the kill's unit in place of `μ_W`'s.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **PB'Θ's frame**: `(whiskerLeftEquivCounit R (assocCounit S' S R')) ▷ …` (kills `R ⊗ a•_{S',S,R'} ⊙ R ⊗ a_{S',S,R'}`), R2 of `blockStrandNestedRest R S' S R'`,
`(pentRevShift R R' S' S)⁻¹` on `(R ⊗ a_{R',S',S}) ⊙ a•_{R,R',V} ⊙ a•_{R⊗R',S',S}`, R5. -/
def cyclicShiftThetaPBpFrame (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≫ (assocInv R R' (S' ⊗ S)) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (assocInv (R' ⊗ R) S' S) ≅ blockStrandWord R S' S R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R' ⊗ R) S' S) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S))
      (whiskerRightIso (tensorIdRight (braid R R') S' S).symm (assocInv (R' ⊗ R) S' S) ≪≫ assocInvNat (braid R R') (𝟙 S') (𝟙 S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) (whiskerRightIso (pentRevShift R R' S' S).symm ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S))
      (whiskerRightIso (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
