import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# The mirror of `pentRevShift` (generic cell for the mirror frame bricks PBᵐ and PB'Θᵐ)

Generic module for the Stage-2 frame bricks of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18). NecklaceMoves'
`pentRevShift X Y Z W : a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ≅ (U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}` is `π•` with its first factor carried to the
other side by the unit of `U_X ⊗ a_{Y,Z,W}`; RB's frames `cyclicShiftPBFrame` and `cyclicShiftThetaPBpFrame` use it. Under the mirror dictionary
(`a ↔ a•` with the letters reversed, `U_X ⊗ − ↔ − ⊗ U_X`) it becomes the pentagonator `π` with its first factor `a_{X,Y,Z} ⊗ U_W` carried to the other
side by the counit of `a_{X,Y,Z} ⊗ U_W ⊣ a•_{X,Y,Z} ⊗ U_W` ((V1), `varSrcFirst`): no cell of this type exists in the library (pentVar₁–₄,
pentShiftLeft/Right, pentagonCell*, pentagonInv* have other letters), so it is defined here, with the (V1) round trip that the mirror of RB's
`pentRevShift_whiskerLeft_cancel` needs (Jump's `varSrcFirst_whiskerLeft_cancel` on the left triangle `whiskerRightEquiv_assocUnit_assocCounit_left`).

* `pentRevShiftMirror X Y Z W : a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W}) ≅ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}`;
* `pentRevShiftMirror_whiskerLeft_cancel`: `(a ⊗ W) ◁ pentRevShiftMirror`, the pair `(a ⊗ W) ⊙ (a• ⊗ W)` cancelled by `whiskerRightEquivCounit (η^a)⁻¹ W` (the counit form, as in RB's frames), is `π`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The mirror of NecklaceMoves' `pentRevShift`: `a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W}) ≅ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` — the pentagonator with
its first factor carried to the other side by the counit of `a_{X,Y,Z} ⊗ U_W ⊣ a•_{X,Y,Z} ⊗ U_W` ((V1), `whiskerRightEquivCounit`). -/
def pentRevShiftMirror (X Y Z W : B) :
    assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≅
      (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) :=
  varSrcFirst (whiskerRightEquivCounit (assocCounit X Y Z) W) (pentagonator X Y Z W)

/-- **(V1) round trip**: `(a_{X,Y,Z} ⊗ W) ◁ pentRevShiftMirror`, the pair `(a ⊗ W) ⊙ (a• ⊗ W)` cancelled by `whiskerRightEquivCounit (η^a)⁻¹ W`, is the
pentagonator (Jump's `varSrcFirst_whiskerLeft_cancel` on the left triangle `whiskerRightEquiv_assocUnit_assocCounit_left`); the mirror of
PentRevVariationRoundTrips' `pentRevShift_whiskerLeft_cancel`. -/
theorem pentRevShiftMirror_whiskerLeft_cancel (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (pentRevShiftMirror X Y Z W).hom ≫ (α_ _ _ _).inv ≫
        (whiskerRightEquivCounit (assocUnit X Y Z).symm W).hom ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫ (λ_ _).hom =
      (pentagonator X Y Z W).hom := by
  have h := varSrcFirst_whiskerLeft_cancel (whiskerRightEquivUnit (assocUnit X Y Z) W) (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (whiskerRightEquiv_assocUnit_assocCounit_left X Y Z W) (pentagonator X Y Z W)
  rw [whiskerRightEquivCounit_symm_eq, Iso.symm_hom]
  simpa only [pentRevShiftMirror] using h

end MonoidalBicategory
end Cattrace
