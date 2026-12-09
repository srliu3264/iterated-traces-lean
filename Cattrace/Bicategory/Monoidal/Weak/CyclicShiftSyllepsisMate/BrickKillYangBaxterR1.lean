import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.AdjunctionTransport

/-!
# BRK-K, region 1: the two frame-variants of `hexS` closed back to `hexS`

Helpers for the brick BRK-K (`BrickKillYangBaxter`; G1 hand LA, 2026-11-18). `breenFramedIsoMirror X Y Z` opens `b_{X⊗Y,Z}` by `hexSVarLast X Y Z`
(the frame `a_{Z,X,Y}` produced on the right by the counit of `a_{Z,X,Y}`), the mirror cell `breenFramedIsoMirror Y X Z` inverted opens it by
`hexSVarFirst X Y Z` (the frame `a_{X,Y,Z}` produced on the left by the unit of `a_{X,Y,Z}`). Each, followed by the cancellation of its frame
against the neighbouring `a•` of the brick's word, is the plain hexagon `hexS X Y Z : hexSSrc ≅ hexSTgt`: the left triangle identity of
`a• ⊣ a` at `(Z, X, Y)` (`assocInvAdj`), the right triangle identity of `a ⊣ a•` at `(X, Y, Z)` (`assocAdj`). Binder
`[BraidedMonoidalBicategoryHexStructWeak B]` (the hexagon cells only).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `hexSVarLast X Y Z` whiskered by `a•_{Z,X,Y}` and its frame `a_{Z,X,Y} ⊙ a•_{Z,X,Y}` cancelled by `(assocUnit Z X Y)⁻¹` is `hexS X Y Z`. -/
theorem hexSVarLast_assocUnit_inv_eq_hexS (X Y Z : B) :
    (𝟙 _ ⊗≫ (hexSVarLast X Y Z).hom ▷ assocInv Z X Y ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ assocInv Z X Y ⟶ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) =
      (hexS X Y Z).hom := by
  have tri := (assocInvAdj Z X Y).left_triangle_explicit
  simp only [assocInvAdj_unit, assocInvAdj_counit] at tri
  have ex := whisker_exchange (hexS X Y Z).hom (assocUnit Z X Y).inv
  simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ ((assocCounit Z X Y).inv ▷ assocInv Z X Y) ⊗≫
          ((hexS X Y Z).hom ▷ (assoc Z X Y ≫ assocInv Z X Y) ≫ hexSTgt X Y Z ◁ (assocUnit Z X Y).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ ((assocCounit Z X Y).inv ▷ assocInv Z X Y) ⊗≫
          (hexSSrc X Y Z ◁ (assocUnit Z X Y).inv ≫ (hexS X Y Z).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [ex]
    _ = 𝟙 _ ⊗≫ (assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁
            ((assocCounit Z X Y).inv ▷ assocInv Z X Y ≫ (α_ _ _ _).hom ≫ assocInv Z X Y ◁ (assocUnit Z X Y).inv) ⊗≫
          (hexS X Y Z).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

/-- `hexSVarFirst X Y Z` whiskered by `a•_{X,Y,Z}` and its frame `a•_{X,Y,Z} ⊙ a_{X,Y,Z}` cancelled by `assocCounit X Y Z` is `hexS X Y Z`. -/
theorem hexSVarFirst_assocCounit_eq_hexS (X Y Z : B) :
    (𝟙 _ ⊗≫ assocInv X Y Z ◁ (hexSVarFirst X Y Z).hom ⊗≫
        (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ assocInv Z X Y ⟶ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) =
      (hexS X Y Z).hom := by
  have tri := (assocAdj X Y Z).right_triangle_explicit
  simp only [assocAdj_unit, assocAdj_counit] at tri
  have ex := whisker_exchange (assocCounit X Y Z).hom (hexS X Y Z).hom
  simp only [hexSVarFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ ((assocUnit X Y Z).hom ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y)) ⊗≫
          ((assocInv X Y Z ≫ assoc X Y Z) ◁ (hexS X Y Z).hom ≫ (assocCounit X Y Z).hom ▷ hexSTgt X Y Z) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ ((assocUnit X Y Z).hom ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y)) ⊗≫
          ((assocCounit X Y Z).hom ▷ hexSSrc X Y Z ≫ 𝟙 _ ◁ (hexS X Y Z).hom) ⊗≫ 𝟙 _ := by
        rw [ex]
    _ = 𝟙 _ ⊗≫ (assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z) ▷
            (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ⊗≫
          (hexS X Y Z).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

end BraidedMonoidalBicategory
end Cattrace
