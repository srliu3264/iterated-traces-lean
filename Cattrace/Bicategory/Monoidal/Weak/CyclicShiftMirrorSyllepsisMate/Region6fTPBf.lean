import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT12
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.PentRevShiftMirror

/-!
# Region 6fTPBfᵐ: the frame of brick PB'Θᵐ (pair 4 of the Θᵐ-half)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBf` (md5 1349724f), letter for letter, with the
generic `pentRevShiftMirror` (module PentRevShiftMirror) in place of NecklaceMoves' `pentRevShift`. The brick `thetaPBpLHSMirror_eq_frame` (Region6fTPBᵐ) says
`cyclicShiftMirrorThetaPBpLHS` (Region6fT12ᵐ) is this frame cell.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **PB'Θᵐ's frame** (the letterwise mirror of RB's `cyclicShiftThetaPBpFrame`, Region6fTPBf): the cancellation of `(a_{R',S,S'} ⊗ R) ⊙ (a•_{R',S,S'} ⊗ R)`, the unit
constraint `tensorIdLeft S S' (braid R' R)` with the naturality of `a` at `(S, S', b_{R',R})`, `(pentRevShiftMirror S S' R' R)⁻¹` (the mirror of RB's `(pentRevShift R R' S' S)⁻¹`),
the naturality of `a` at `(S, b_{R',S'}, R)`. Stated 16:5xZ, GO 18:1xZ (CS: fits). -/
def cyclicShiftMirrorThetaPBpFrame (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ (assoc (S ⊗ S') R' R) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (assoc S S' (R ⊗ R')) ≅ strandBlockWord R' S S' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocUnit R' S S').symm R)
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R)
      (whiskerRightIso (tensorIdLeft S S' (braid R' R)).symm (assoc S S' (R ⊗ R')) ≪≫ assocNat (𝟙 S) (𝟙 S') (braid R' R)) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (pentRevShiftMirror S S' R' R).symm (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocNat (𝟙 S) (braid R' S') (𝟙 R)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
