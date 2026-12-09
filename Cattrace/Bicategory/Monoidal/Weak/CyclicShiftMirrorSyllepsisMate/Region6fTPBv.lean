import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.PentRevShiftMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6fTPBvᵐ: the pentagonator's inverse through `pentRevShiftMirror` (brick PB'Θᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBv` (md5 1bee0a29). `pentRev_inv_eq` ↦ `pentagonator_inv_eq_shiftMirror`: the inverse of the pentagonator
as the counit insertion, the associator and `(pentRevShiftMirror)⁻¹` under `a_{X,Y,Z} ⊗ W` (`pentRevShiftMirror_whiskerLeft_cancel` read backwards). The pair
`(a ⊗ W) ⊙ (a• ⊗ W)` is written in the unit form `whiskerRightEquivUnit (assocUnit X Y Z) W`, the form of the landed `cyclicShiftMirrorKillThetaROpenCore`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem pentagonator_inv_eq_shiftMirror (X Y Z W : B) :
    (pentagonator X Y Z W).inv =
      (λ_ _).inv ≫ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (α_ _ _ _).hom ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (pentRevShiftMirror X Y Z W).inv := by
  rw [← cancel_epi (pentagonator X Y Z W).hom, Iso.hom_inv_id, ← pentRevShiftMirror_whiskerLeft_cancel X Y Z W,
    whiskerRightEquivCounit_symm_eq, Iso.symm_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv]

end BraidedMonoidalBicategory
end Cattrace
