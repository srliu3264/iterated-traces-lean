import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# `pentRev` as a chain of its six letters (Lemma T of the brick `f2block_right = f2block_left`; G3 hand UE2, 2026-11-18)

`(pentRev X Y Z W).hom` (Weak/Basic l.215: `α⁻¹ ≪≫ fullMate (compCounit₂ …) (compUnit₂ …) (pentagonator X Y Z W)`) written as the
`⊗≫`-chain of whiskered atoms the residue chains carry (R24–R29 of `f2block_right`, in the spelling of G1 hand LA's emitter): the two
units of the target pair `a_{X⊗Y,Z,W}`, `a_{X,Y,Z⊗W}` inserted behind the source triple, `π⁻¹`, then the three counits of the source triple
(`a_{X,Y,Z} ⊗ U_W` first, then `a_{X,Y⊗Z,W}`, then `U_X ⊗ a_{Y,Z,W}`). Coherence alone (cf. `pentRev_hom_eq_pentagonCell`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`pentRev` letter by letter**: `(pentRev X Y Z W).hom` is the six-atom chain η₂, η₁ (target units behind the source triple), `π⁻¹`,
and the counits of `a ⊗ U_W`, `a`, `U_X ⊗ a` of the source triple. -/
theorem pentRev_hom_eq_chain (X Y Z W : B) :
    (pentRev X Y Z W).hom =
      (𝟙 _ ⊗≫
        (((𝟙 X) ⊗ₘ (assocInv Y Z W)) ≫ (assocInv X (Y ⊗ Z) W) ≫ ((assocInv X Y Z) ⊗ₘ (𝟙 W))) ◁ (assocUnit (X ⊗ Y) Z W).hom ⊗≫
        (((𝟙 X) ⊗ₘ (assocInv Y Z W)) ≫ (assocInv X (Y ⊗ Z) W) ≫ ((assocInv X Y Z) ⊗ₘ (𝟙 W)) ≫ (assoc (X ⊗ Y) Z W)) ◁ ((assocUnit X Y (Z ⊗ W)).hom ▷ ((assocInv (X ⊗ Y) Z W))) ⊗≫
        (((𝟙 X) ⊗ₘ (assocInv Y Z W)) ≫ (assocInv X (Y ⊗ Z) W) ≫ ((assocInv X Y Z) ⊗ₘ (𝟙 W))) ◁ ((pentagonator X Y Z W).inv ▷ ((assocInv X Y (Z ⊗ W)) ≫ (assocInv (X ⊗ Y) Z W))) ⊗≫
        (((𝟙 X) ⊗ₘ (assocInv Y Z W)) ≫ (assocInv X (Y ⊗ Z) W)) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ ((assoc X (Y ⊗ Z) W) ≫ ((𝟙 X) ⊗ₘ (assoc Y Z W)) ≫ (assocInv X Y (Z ⊗ W)) ≫ (assocInv (X ⊗ Y) Z W))) ⊗≫
        (((𝟙 X) ⊗ₘ (assocInv Y Z W))) ◁ ((assocCounit X (Y ⊗ Z) W).hom ▷ (((𝟙 X) ⊗ₘ (assoc Y Z W)) ≫ (assocInv X Y (Z ⊗ W)) ≫ (assocInv (X ⊗ Y) Z W))) ⊗≫
        (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom ▷ ((assocInv X Y (Z ⊗ W)) ≫ (assocInv (X ⊗ Y) Z W)) ⊗≫
        𝟙 _ :
        ((𝟙 X) ⊗ₘ (assocInv Y Z W)) ≫ (assocInv X (Y ⊗ Z) W) ≫ ((assocInv X Y Z) ⊗ₘ (𝟙 W)) ⟶
          (assocInv X Y (Z ⊗ W)) ≫ (assocInv (X ⊗ Y) Z W)) := by
  simp only [pentRev, fullMate, compUnit₂, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Cattrace.MonoidalBicategory
