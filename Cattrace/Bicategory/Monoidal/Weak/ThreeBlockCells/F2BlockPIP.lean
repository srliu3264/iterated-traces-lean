import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocK2bBotA
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.F2BlockKit

/-!
# `pentagonInvPair` with both borrows closed is the pentagonator (lemma PIPCLOSE of the brick `f2block_right = f2block_left`; G3 hand UE2)

`pentagonInvPair X Y Z W : U_X ⊗ a_{Y,Z,W} ≅ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` (ShadowRearrangement) is `π_{X,Y,Z,W}`
with its two source letters `a_{X,Y⊗Z,W}` and `a_{X,Y,Z} ⊗ U_W` borrowed by inverted counits. Whiskered on the left by the two real letters
and closed by their units inverted (`a_{X,Y⊗Z,W}` first, then `a_{X,Y,Z} ⊗ U_W`), it is `π` itself: two applications of the borrow lemma
`borrow_counit_inv_unit_inv` (F2BlockKit) with the left triangles `assocUnit_assocCounit_left`, `whiskerRightEquiv_assocUnit_assocCounit_left`
(AssocEquivTriangles), on `pentagonInvPair` written letter by letter by MS's `Cattrace.ShadowDatum.pentagonInvPair_hom_wrec` (EvalLinkAssocK2bBotA). The f2 face of the brick is this identity under `U_P ⊗ −` (F2BlockF2).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **PIPCLOSE**: `(a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}` whiskering `pentagonInvPair X Y Z W`, then `a_{X,Y⊗Z,W} ⊙ a•_{X,Y⊗Z,W}` closed by the unit
inverted and `(a ⊗ U_W) ⊙ (a• ⊗ U_W)` closed by the whiskered unit inverted, is `(pentagonator X Y Z W).hom`. -/
theorem pentagonInvPair_closed_eq_pentagonator (X Y Z W : B) :
    𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (pentagonInvPair X Y Z W).hom ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y ⊗ Z) W).inv ▷
          ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))) ⊗≫
        (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) =
      (pentagonator X Y Z W).hom := by
  have hA := borrow_counit_inv_unit_inv (assocUnit X (Y ⊗ Z) W) (assocCounit X (Y ⊗ Z) W)
    (assocUnit_assocCounit_left X (Y ⊗ Z) W)
    ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫
      (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
      (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫
      (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom)
  have hB := borrow_counit_inv_unit_inv (whiskerRightEquivUnit (assocUnit X Y Z) W)
    (whiskerRightEquivCounit (assocCounit X Y Z) W) (whiskerRightEquiv_assocUnit_assocCounit_left X Y Z W)
    (pentagonator X Y Z W).hom
  rw [Cattrace.ShadowDatum.pentagonInvPair_hom_wrec]
  calc _ = 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁
          (assoc X (Y ⊗ Z) W ◁
              ((λ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫ (assocCounit X (Y ⊗ Z) W).inv ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫
                (α_ (assocInv X (Y ⊗ Z) W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫
                assocInv X (Y ⊗ Z) W ◁
                  ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫
                    (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
                    (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫
                    (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom)) ≫
            (α_ (assoc X (Y ⊗ Z) W) (assocInv X (Y ⊗ Z) W)
              ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))).inv ≫
            (assocUnit X (Y ⊗ Z) W).inv ▷ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
            (λ_ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))).hom) ⊗≫
        (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
        bicategory
    _ = 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁
          ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫
            (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) ⊗≫
        (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ⊗≫
        𝟙 (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) := by
        rw [hA]
    _ = (assoc X Y Z ⊗ₘ 𝟙 W) ◁
          ((λ_ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ≫
            (whiskerRightEquivCounit (assocCounit X Y Z) W).inv ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
            (α_ (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (pentagonator X Y Z W).hom) ≫
        (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))).inv ≫
        (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (λ_ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))).hom := by
        bicategory
    _ = (pentagonator X Y Z W).hom := hB

end Cattrace.MonoidalBicategory
