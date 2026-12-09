import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarPentagonInvPairMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# `a ◁ pentShiftLeft` closed by the unit is `pentVar₂Mirror⁻¹` (upper mirror of PentShiftRightCounit; G1 hand RB, 2026-11-18)

The token mirror (su's `mirror.py` dictionary) of `pentShiftRight_counit_eq_pentVar₂_inv` (PentShiftRightCounit): `pentShiftLeft W Z Y X`
under `a_{W,Z,Y⊗X} ◁`, closed by `(assocUnit W Z (Y ⊗ X)).inv`, is `(pentVar₂Mirror W Z Y X).inv`. Same proof: `pentShiftLeft` unfolded,
one `whisker_exchange`, the triangle `assocUnit_assocCounit_right_mirror` whiskered, `bicategory`. For su's (O°) mirror of R4 (BRICKS.md l. 473).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **Upper mirror of `pentShiftRight_counit_eq_pentVar₂_inv`**: `a_{W,Z,Y⊗X} ◁ (pentShiftLeft W Z Y X).hom`, then the unit
`(assocUnit W Z (Y ⊗ X)).inv` closing `a ⊙ a•`, is `(pentVar₂Mirror W Z Y X).inv`. -/
theorem pentShiftRight_counit_eq_pentVar₂_inv_mirror (X Y Z W : B) :
    (assoc W Z (Y ⊗ X)) ◁ (pentShiftLeft W Z Y X).hom ≫ (α_ (assoc W Z (Y ⊗ X)) (assocInv W Z (Y ⊗ X)) (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).inv ≫ (assocUnit W Z (Y ⊗ X)).inv ▷ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫ (λ_ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).hom = (pentVar₂Mirror W Z Y X).inv := by
  have hdef : (pentShiftLeft W Z Y X).hom = (λ_ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫ (assocCounit W Z (Y ⊗ X)).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫ (α_ (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫ (assocInv W Z (Y ⊗ X)) ◁ (pentVar₂Mirror W Z Y X).inv := by
    simp only [pentShiftLeft, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hx : ((assoc W Z (Y ⊗ X)) ≫ (assocInv W Z (Y ⊗ X))) ◁ (pentVar₂Mirror W Z Y X).inv ≫ (assocUnit W Z (Y ⊗ X)).inv ▷ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) = (assocUnit W Z (Y ⊗ X)).inv ▷ (assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫ (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X))) ◁ (pentVar₂Mirror W Z Y X).inv :=
    whisker_exchange _ _
  have h1 := congrArg (fun θ => θ ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)) (assocUnit_assocCounit_right_mirror (Y ⊗ X) Z W)
  simp only [comp_whiskerRight, whisker_assoc, Category.assoc] at h1
  rw [hdef]
  calc (assoc W Z (Y ⊗ X)) ◁ ((λ_ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫ (assocCounit W Z (Y ⊗ X)).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫ (α_ (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫ (assocInv W Z (Y ⊗ X)) ◁ (pentVar₂Mirror W Z Y X).inv) ≫ (α_ (assoc W Z (Y ⊗ X)) (assocInv W Z (Y ⊗ X)) (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).inv ≫ (assocUnit W Z (Y ⊗ X)).inv ▷ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫ (λ_ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).hom
      = ((assoc W Z (Y ⊗ X)) ◁ (λ_ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫ (assoc W Z (Y ⊗ X)) ◁ ((assocCounit W Z (Y ⊗ X)).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)) ≫ (assoc W Z (Y ⊗ X)) ◁ (α_ (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫ (α_ (assoc W Z (Y ⊗ X)) (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv) ≫ (((assoc W Z (Y ⊗ X)) ≫ (assocInv W Z (Y ⊗ X))) ◁ (pentVar₂Mirror W Z Y X).inv ≫ (assocUnit W Z (Y ⊗ X)).inv ▷ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))) ≫ (λ_ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).hom := by
        bicategory
    _ = ((assoc W Z (Y ⊗ X)) ◁ (λ_ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫ (assoc W Z (Y ⊗ X)) ◁ ((assocCounit W Z (Y ⊗ X)).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)) ≫ (assoc W Z (Y ⊗ X)) ◁ (α_ (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫ (α_ (assoc W Z (Y ⊗ X)) (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv) ≫ ((assocUnit W Z (Y ⊗ X)).inv ▷ (assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫ (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X))) ◁ (pentVar₂Mirror W Z Y X).inv) ≫ (λ_ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).hom := by
        rw [hx]
    _ = ((assoc W Z (Y ⊗ X)) ◁ (λ_ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫ (α_ (assoc W Z (Y ⊗ X)) (𝟙 (W ⊗ (Z ⊗ (Y ⊗ X)))) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv) ≫ ((α_ (assoc W Z (Y ⊗ X)) (𝟙 (W ⊗ (Z ⊗ (Y ⊗ X)))) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫ (assoc W Z (Y ⊗ X)) ◁ ((assocCounit W Z (Y ⊗ X)).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)) ≫ (α_ (assoc W Z (Y ⊗ X)) ((assocInv W Z (Y ⊗ X)) ≫ (assoc W Z (Y ⊗ X))) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫ (α_ (assoc W Z (Y ⊗ X)) (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X))).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫ ((assocUnit W Z (Y ⊗ X)).inv ▷ (assoc W Z (Y ⊗ X))) ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)) ≫ ((α_ (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X))) (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫ (λ_ (assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom) ≫ (pentVar₂Mirror W Z Y X).inv := by
        rw [whiskerRight_comp (assocUnit W Z (Y ⊗ X)).inv]; bicategory
    _ = ((assoc W Z (Y ⊗ X)) ◁ (λ_ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫ (α_ (assoc W Z (Y ⊗ X)) (𝟙 (W ⊗ (Z ⊗ (Y ⊗ X)))) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv) ≫ ((ρ_ (assoc W Z (Y ⊗ X))).hom ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫ (λ_ (assoc W Z (Y ⊗ X))).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)) ≫ ((α_ (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X))) (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫ (λ_ (assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom) ≫ (pentVar₂Mirror W Z Y X).inv := by
        rw [h1]
    _ = (pentVar₂Mirror W Z Y X).inv := by
        bicategory

end Cattrace.MonoidalBicategory
