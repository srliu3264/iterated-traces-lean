import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarPentagonInvPair
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# `pentShiftRight` closed by the counit of `a_{X⊗Y,Z,W}` is `pentVar₂⁻¹` (G1 hand RB, 2026-11-17; the row of step (6) of R4b)

`chiSimp` (ShadowThreeBlockRebracket) uses `pentShiftRight X Y Z W` under `a•_{X⊗Y,Z,W} ◁` and closes `a• ⊙ a` by the counit
`ε^a_{X⊗Y,Z,W}`. `pentShiftRight` is `pentVar₂⁻¹` with the unit `η^a_{X⊗Y,Z,W}` opened in front (its definition), so the two zigzag cells
cancel by the right triangle identity `a• ◁ η ≫ α⁻¹ ≫ ε ▷ a• = ρ ≫ λ⁻¹` (`assocUnit_assocCounit_right`) once `pentVar₂⁻¹` is moved out
by `whisker_exchange`: the cell is `(pentVar₂ X Y Z W).inv` (the (V2)/(V3) mate of `π_{X,Y,Z,W}`, row `pentVar₂_inv_normal`). No cast, no `sorry`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`a• ◁ pentShiftRight` closed by `ε^a_{X⊗Y,Z,W}` is `pentVar₂⁻¹`**: the mate of the mate. -/
theorem pentShiftRight_counit_eq_pentVar₂_inv (X Y Z W : B) :
    (assocInv (X ⊗ Y) Z W) ◁ (pentShiftRight X Y Z W).hom ≫ (α_ (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).inv ≫ (assocCounit (X ⊗ Y) Z W).hom ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫ (λ_ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom = (pentVar₂ X Y Z W).inv := by
  have hdef : (pentShiftRight X Y Z W).hom =
      (λ_ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (α_ (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫ (assoc (X ⊗ Y) Z W) ◁ (pentVar₂ X Y Z W).inv := by
    simp only [pentShiftRight, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hx : ((assocInv (X ⊗ Y) Z W) ≫ (assoc (X ⊗ Y) Z W)) ◁ (pentVar₂ X Y Z W).inv ≫ (assocCounit (X ⊗ Y) Z W).hom ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) = (assocCounit (X ⊗ Y) Z W).hom ▷ (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W)) ◁ (pentVar₂ X Y Z W).inv :=
    whisker_exchange _ _
  have h1 := congrArg (fun θ => θ ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) (assocUnit_assocCounit_right (X ⊗ Y) Z W)
  simp only [comp_whiskerRight, whisker_assoc, Category.assoc] at h1
  rw [hdef]
  calc (assocInv (X ⊗ Y) Z W) ◁ ((λ_ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫ (assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (α_ (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫ (assoc (X ⊗ Y) Z W) ◁ (pentVar₂ X Y Z W).inv) ≫
        (α_ (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).inv ≫ (assocCounit (X ⊗ Y) Z W).hom ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫ (λ_ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom
      = ((assocInv (X ⊗ Y) Z W) ◁ (λ_ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫ (assocInv (X ⊗ Y) Z W) ◁ ((assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) ≫ (assocInv (X ⊗ Y) Z W) ◁ (α_ (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫ (α_ (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv) ≫
          (((assocInv (X ⊗ Y) Z W) ≫ (assoc (X ⊗ Y) Z W)) ◁ (pentVar₂ X Y Z W).inv ≫ (assocCounit (X ⊗ Y) Z W).hom ▷ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))) ≫ (λ_ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom := by
        bicategory
    _ = ((assocInv (X ⊗ Y) Z W) ◁ (λ_ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫ (assocInv (X ⊗ Y) Z W) ◁ ((assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) ≫ (assocInv (X ⊗ Y) Z W) ◁ (α_ (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫ (α_ (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv) ≫
          ((assocCounit (X ⊗ Y) Z W).hom ▷ (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W)) ◁ (pentVar₂ X Y Z W).inv) ≫ (λ_ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom := by
        rw [hx]
    _ = ((assocInv (X ⊗ Y) Z W) ◁ (λ_ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫ (α_ (assocInv (X ⊗ Y) Z W) (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv) ≫
          ((α_ (assocInv (X ⊗ Y) Z W) (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫ (assocInv (X ⊗ Y) Z W) ◁ ((assocUnit (X ⊗ Y) Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) ≫ (α_ (assocInv (X ⊗ Y) Z W) ((assoc (X ⊗ Y) Z W) ≫ (assocInv (X ⊗ Y) Z W)) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫
            (α_ (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W)).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ ((assocCounit (X ⊗ Y) Z W).hom ▷ (assocInv (X ⊗ Y) Z W)) ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) ≫
          ((α_ (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W)) (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫ (λ_ (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom) ≫ (pentVar₂ X Y Z W).inv := by
        rw [whiskerRight_comp (assocCounit (X ⊗ Y) Z W).hom]; bicategory
    _ = ((assocInv (X ⊗ Y) Z W) ◁ (λ_ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫ (α_ (assocInv (X ⊗ Y) Z W) (𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W)) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv) ≫ ((ρ_ (assocInv (X ⊗ Y) Z W)).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (λ_ (assocInv (X ⊗ Y) Z W)).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)) ≫
          ((α_ (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W)) (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫ (λ_ (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom) ≫ (pentVar₂ X Y Z W).inv := by
        rw [h1]
    _ = (pentVar₂ X Y Z W).inv := by
        bicategory

end Cattrace.MonoidalBicategory
