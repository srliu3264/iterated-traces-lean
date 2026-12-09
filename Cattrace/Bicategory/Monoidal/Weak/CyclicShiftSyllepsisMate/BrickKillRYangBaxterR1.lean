import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.AdjunctionTransport

/-!
# BRK-Kᵐ, region 1: the variations `hexRVarLast`, `hexRVarFirst` against the frame of `a ⊣ a•`

Proof region of the brick `braid_killR_through_yangBaxter_eq` (BrickKillRYangBaxter.lean; G1 hand BB, 2026-12-02; Stage 3 of the mirror node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; CS's fit of 2026-12-02: twins at the lower argument lists). It is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of LA's region BrickKillYangBaxterR1 (md5 31515c68), statements and proofs, at the same argument lists: `hexRVarLast Z Y X` whiskered by `a_{Y,X,Z}` with its frame
cancelled by `assocCounit Y X Z` is `hexR Z Y X`, and `hexRVarFirst Z Y X` whiskered by `a_{Z,Y,X}` with its frame cancelled by `(assocUnit Z Y X)⁻¹` is
`hexR Z Y X` (LA's two lemmas for `hexSVarLast`, `hexSVarFirst`; the triangles are `(assocAdj Y X Z).left_triangle_explicit` and
`(assocInvAdj Z Y X).right_triangle_explicit`). `hexRVarFirst`, `hexRVarLast` are SU2's (mirror Region6f1a).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The letterwise mirror of `hexSVarLast_assocUnit_inv_eq_hexS` (BrickKillYangBaxterR1), at the same arguments. -/
theorem hexRVarLast_assocCounit_eq_hexR (X Y Z : B) :
    (𝟙 _ ⊗≫ (hexRVarLast Z Y X).hom ▷ assoc Y X Z ⊗≫
      ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
      𝟙 _ : assoc Z Y X ≫ braid Z (Y ⊗ X) ≫ assoc Y X Z ⟶
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) =
      (hexR Z Y X).hom := by
  have tri := (assocAdj Y X Z).left_triangle_explicit
  simp only [assocAdj_unit, assocAdj_counit] at tri
  have ex := whisker_exchange (hexR Z Y X).hom (assocCounit Y X Z).hom
  simp only [hexRVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ braid Z (Y ⊗ X)) ◁ ((assocUnit Y X Z).hom ▷ assoc Y X Z) ⊗≫
        ((hexR Z Y X).hom ▷ (assocInv Y X Z ≫ assoc Y X Z) ≫ hexRTgt Z Y X ◁ (assocCounit Y X Z).hom) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ braid Z (Y ⊗ X)) ◁ ((assocUnit Y X Z).hom ▷ assoc Y X Z) ⊗≫
          (hexRSrc Z Y X ◁ (assocCounit Y X Z).hom ≫ (hexR Z Y X).hom ▷ 𝟙 _) ⊗≫
          𝟙 _ := by
        rw [ex]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ braid Z (Y ⊗ X)) ◁ ((assocUnit Y X Z).hom ▷ assoc Y X Z ≫ (α_ _ _ _).hom ≫ assoc Y X Z ◁ (assocCounit Y X Z).hom) ⊗≫
          (hexR Z Y X).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

/-- The letterwise mirror of `hexSVarFirst_assocCounit_eq_hexS` (BrickKillYangBaxterR1), at the same arguments. -/
theorem hexRVarFirst_assocUnit_inv_eq_hexR (X Y Z : B) :
    (𝟙 _ ⊗≫ assoc Z Y X ◁ (hexRVarFirst Z Y X).hom ⊗≫
      (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
      𝟙 _ : assoc Z Y X ≫ braid Z (Y ⊗ X) ≫ assoc Y X Z ⟶
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) =
      (hexR Z Y X).hom := by
  have tri := (assocInvAdj Z Y X).right_triangle_explicit
  simp only [assocInvAdj_unit, assocInvAdj_counit] at tri
  have ex := whisker_exchange (assocUnit Z Y X).inv (hexR Z Y X).hom
  simp only [hexRVarFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ assoc Z Y X ◁ ((assocCounit Z Y X).inv ▷ (braid Z (Y ⊗ X) ≫ assoc Y X Z)) ⊗≫
        ((assoc Z Y X ≫ assocInv Z Y X) ◁ (hexR Z Y X).hom ≫ (assocUnit Z Y X).inv ▷ hexRTgt Z Y X) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc Z Y X ◁ ((assocCounit Z Y X).inv ▷ (braid Z (Y ⊗ X) ≫ assoc Y X Z)) ⊗≫
          ((assocUnit Z Y X).inv ▷ hexRSrc Z Y X ≫ 𝟙 _ ◁ (hexR Z Y X).hom) ⊗≫
          𝟙 _ := by
        rw [ex]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ◁ (assocCounit Z Y X).inv ≫ (α_ _ _ _).inv ≫ (assocUnit Z Y X).inv ▷ assoc Z Y X) ▷ (braid Z (Y ⊗ X) ≫ assoc Y X Z) ⊗≫
          (hexR Z Y X).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

end BraidedMonoidalBicategory
end Cattrace

