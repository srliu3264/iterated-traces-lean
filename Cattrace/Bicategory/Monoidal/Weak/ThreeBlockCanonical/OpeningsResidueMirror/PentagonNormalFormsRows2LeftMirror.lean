import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarPentagonInvPairMirror

/-!
# The (O°) rows of Rows2Left: the mirror cells under `(−) ⊗ U_V` (G1 hand RB, 2026-11-18)

The mirror of lv's `OpeningsResidue.PentagonNormalFormsRows2Left` (the lower cells `pentagonator`, `pentVar₁`, `pentShiftRight` under
`U_V ⊗ (−)`): the mirror cells `pentRev W Z Y X`, `pentVar₁Mirror W Z Y X`, `pentShiftLeft W Z Y X` under `(−) ⊗ U_V`, in the normal form
lv's pipeline prints (su's dictionary; token mirror of Rows2Left's statements and def bodies; the proofs are Rows2's tensorRight pipeline with the
landed mirror rows `pentVar₁_hom_mirror`, `pentShiftRight_hom_mirror` (PentVarPentagonInvPairMirror) and the new `pentRev_tensorRight_hom/_inv`).
Sibling of lv's landed `OpeningsResidueMirror.PentagonNormalFormsRows2Mirror` (the mirror cells under `U_V ⊗ (−)`). Needed by su's R4°
transcription where R4 cites Rows2Left (TailPentagonPairZ's `pentagonator_tensorLeft_hom`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section PushedRowsMirror

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`π• ⊗ U_V`, hom form** (mirror of `pentagonator_tensorLeft_hom`): the reversed pentagonator `pentRev W Z Y X` under `(−) ⊗ U_V` is
`tensorRightIso₃₂ (pentRev W Z Y X) V` between the tensorators `tensorRightComp₃` and `tensorRightComp`: the definition of `tensorRightIso₃₂`
read backwards. -/
theorem pentRev_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentRev W Z Y X).hom ×ₘ 𝟙 (𝟙 V) : ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ×ₘ 𝟙 V ⟶ (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ×ₘ 𝟙 V) = (tensorRightComp₃ (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X) V).inv ≫ (tensorRightIso₃₂ (pentRev W Z Y X) V).hom ≫ (tensorRightComp (assocInv W Z (Y ⊗ X)) (assocInv (W ⊗ Z) Y X) V).hom := by
  simp only [tensorRightIso₃₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`π•⁻¹ ⊗ U_V`, inverse form** (mirror of `pentagonator_tensorLeft_inv`). -/
theorem pentRev_tensorRight_inv (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentRev W Z Y X).inv ×ₘ 𝟙 (𝟙 V) : (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ×ₘ 𝟙 V ⟶ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ×ₘ 𝟙 V) = (tensorRightComp (assocInv W Z (Y ⊗ X)) (assocInv (W ⊗ Z) Y X) V).inv ≫ (tensorRightIso₃₂ (pentRev W Z Y X) V).inv ≫ (tensorRightComp₃ (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X) V).hom := by
  simp only [tensorRightIso₃₂, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`pentVar₁Mirror W Z Y X` under `(−) ⊗ U_V`, as a 2-cell** (mirror of `pentVar₁TensorLeft`; the value of `pentVar₁Mirror_tensorRight_hom`):
the token mirror of `pentVar₁TensorLeft`'s body. `unfold pentVar₁MirrorTensorRight` opens it. -/
def pentVar₁MirrorTensorRight (X Y Z W V : B) :
    ((𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⊗ₘ 𝟙 V ⟶ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ⊗ₘ 𝟙 V :=
    (tensorRightComp (𝟙 W ⊗ₘ assoc Z Y X) (assocInv W Z (Y ⊗ X)) V).inv ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (ρ_ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V)).inv ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId ((W ⊗ Z) ⊗ (Y ⊗ X), V)).inv ≫ (α_ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X)) ⊗ₘ 𝟙 V)).inv ≫ (tensorRightComp (𝟙 W ⊗ₘ assoc Z Y X) (assocInv W Z (Y ⊗ X)) V).hom ▷ (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X)) ⊗ₘ 𝟙 V) ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorFun B).map₂ ((assocCounit (W ⊗ Z) Y X).inv ×ₘ 𝟙 (𝟙 V)) ≫ (tensorRightComp (𝟙 W ⊗ₘ assoc Z Y X) (assocInv W Z (Y ⊗ X)) V).inv ▷ (assocInv (W ⊗ Z) Y X ≫ assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ (α_ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (assocInv (W ⊗ Z) Y X ≫ assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).hom ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv (W ⊗ Z) Y X) (assoc (W ⊗ Z) Y X) V).inv ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (α_ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (assocInv (W ⊗ Z) Y X ⊗ₘ 𝟙 V) (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).inv ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (tensorRightIso₃₂ (pentRev W Z Y X) V).inv ▷ (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp₃ (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X) V).hom ▷ (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) V).inv ▷ (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ (α_ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).hom ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ◁ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) (assoc (W ⊗ Z) Y X) V).hom ≫ (α_ ((𝟙 W ⊗ₘ assoc Z Y X) ⊗ₘ 𝟙 V) ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ((assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).inv ≫ (tensorRightComp (𝟙 W ⊗ₘ assoc Z Y X) (𝟙 W ⊗ₘ assocInv Z Y X) V).hom ▷ ((assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) (assoc (W ⊗ Z) Y X) V).inv ≫ (α_ ((𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).inv ≫ (tensorFun B).map₂ ((whiskerLeftEquivCounit W (assocUnit Z Y X).symm).hom ×ₘ 𝟙 (𝟙 V)) ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ▷ (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ (α_ (𝟙 (W ⊗ ((Z ⊗ Y) ⊗ X)) ⊗ₘ 𝟙 V) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).hom ≫ (𝟙 (W ⊗ ((Z ⊗ Y) ⊗ X)) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) (assoc (W ⊗ Z) Y X) V).hom ≫ ((tensorFun B).mapId (W ⊗ ((Z ⊗ Y) ⊗ X), V)).hom ▷ ((assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ (λ_ ((assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).hom ≫ (tensorRightComp (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) (assoc (W ⊗ Z) Y X) V).inv ≫ (tensorRightComp (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X) V).inv ▷ (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ≫ (α_ (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ((assocInv W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) (assoc (W ⊗ Z) Y X ⊗ₘ 𝟙 V)).hom ≫ (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv W Z Y ⊗ₘ 𝟙 X) (assoc (W ⊗ Z) Y X) V).hom ≫ (tensorRightComp (assocInv W (Z ⊗ Y) X) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) V).hom

/-- **`pentVar₁Mirror W Z Y X` under `(−) ⊗ U_V`** is `pentVar₁MirrorTensorRight X Y Z W V` (mirror of `pentVar₁_tensorLeft_hom`; Rows2's
tensorRight pipeline with `pentVar₁_hom_mirror` and `pentRev_tensorRight_inv`). -/
theorem pentVar₁Mirror_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentVar₁Mirror W Z Y X).hom ×ₘ 𝟙 (𝟙 V) : ((𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ×ₘ 𝟙 V ⟶ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ×ₘ 𝟙 V) = pentVar₁MirrorTensorRight X Y Z W V := by
  unfold pentVar₁MirrorTensorRight
  rw [pentVar₁_hom_mirror]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat (first
    | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_whiskerRight_weak]
    | rw [tensorRight_map₂_associator] | rw [tensorRight_map₂_associator_inv]
    | rw [tensorRight_map₂_leftUnitor] | rw [tensorRight_map₂_leftUnitor_inv]
    | rw [tensorRight_map₂_rightUnitor] | rw [tensorRight_map₂_rightUnitor_inv])
  repeat rw [pentRev_tensorRight_inv]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`pentShiftLeft W Z Y X` under `(−) ⊗ U_V`, as a 2-cell** (mirror of `pentShiftRightTensorLeft`; the value of `pentShiftLeft_tensorRight_hom`):
the token mirror of `pentShiftRightTensorLeft`'s body. -/
def pentShiftLeftTensorRight (X Y Z W V : B) :
    ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ⊗ₘ 𝟙 V ⟶ (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) ⊗ₘ 𝟙 V :=
    (λ_ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V)).inv ≫ ((tensorFun B).mapId (W ⊗ (Z ⊗ (Y ⊗ X)), V)).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ≫ (tensorFun B).map₂ ((assocCounit W Z (Y ⊗ X)).inv ×ₘ 𝟙 (𝟙 V)) ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ≫ (tensorRightComp (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X)) V).inv ▷ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ≫ (α_ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V)).hom ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) V).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ◁ (ρ_ (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ◁ (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId ((W ⊗ (Z ⊗ Y)) ⊗ X, V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) (𝟙 ((W ⊗ (Z ⊗ Y)) ⊗ X) ⊗ₘ 𝟙 V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) V).hom ▷ (𝟙 ((W ⊗ (Z ⊗ Y)) ⊗ X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) (𝟙 ((W ⊗ (Z ⊗ Y)) ⊗ X) ⊗ₘ 𝟙 V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) V).hom ▷ (𝟙 ((W ⊗ (Z ⊗ Y)) ⊗ X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ◁ (tensorFun B).map₂ ((whiskerRightEquivUnit (assocCounit W Z Y).symm X).hom ×ₘ 𝟙 (𝟙 V)) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc W Z (Y ⊗ X)) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) V).inv ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).hom ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) V).inv ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).hom ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ◁ (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv W Z Y ⊗ₘ 𝟙 X) (assoc W Z Y ⊗ₘ 𝟙 X) V).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ◁ (α_ (assocInv W (Z ⊗ Y) X ⊗ₘ 𝟙 V) ((assocInv W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X) V).hom ▷ ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ ((𝟙 W ⊗ₘ assocInv Z Y X) ⊗ₘ 𝟙 V) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) V).hom ▷ ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp₃ (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X) V).inv ▷ ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightIso₃₂ (pentRev W Z Y X) V).hom ▷ ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (assocInv (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).hom ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv (W ⊗ Z) Y X) (assoc W Z Y ⊗ₘ 𝟙 X) V).hom ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ (assoc W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc W Z (Y ⊗ X)) (assocInv W Z (Y ⊗ X)) V).hom ▷ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (assoc W Z (Y ⊗ X) ≫ assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv (W ⊗ Z) Y X) (assoc W Z Y ⊗ₘ 𝟙 X) V).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ (assoc W Z (Y ⊗ X) ≫ assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) (assocInv (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).inv ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (tensorFun B).map₂ ((assocUnit W Z (Y ⊗ X)).inv ×ₘ 𝟙 (𝟙 V)) ▷ (assocInv (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ▷ ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (α_ (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X)) ⊗ₘ 𝟙 V) (assocInv (W ⊗ Z) Y X ⊗ₘ 𝟙 V) ((assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).hom ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (𝟙 ((W ⊗ Z) ⊗ (Y ⊗ X)) ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assocInv (W ⊗ Z) Y X) (assoc W Z Y ⊗ₘ 𝟙 X) V).hom ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId ((W ⊗ Z) ⊗ (Y ⊗ X), V)).hom ▷ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assocInv W Z (Y ⊗ X) ⊗ₘ 𝟙 V) ◁ (λ_ (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)).hom ≫ (tensorRightComp (assocInv W Z (Y ⊗ X)) (assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) V).hom

/-- **`pentShiftLeft W Z Y X` under `(−) ⊗ U_V`** is `pentShiftLeftTensorRight X Y Z W V` (mirror of `pentShiftRight_tensorLeft_hom`; same pipeline
with `pentShiftRight_hom_mirror` and `pentRev_tensorRight_hom`). -/
theorem pentShiftLeft_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentShiftLeft W Z Y X).hom ×ₘ 𝟙 (𝟙 V) : ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ×ₘ 𝟙 V ⟶ (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) ×ₘ 𝟙 V) = pentShiftLeftTensorRight X Y Z W V := by
  unfold pentShiftLeftTensorRight
  rw [pentShiftRight_hom_mirror]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat (first
    | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_whiskerRight_weak]
    | rw [tensorRight_map₂_associator] | rw [tensorRight_map₂_associator_inv]
    | rw [tensorRight_map₂_leftUnitor] | rw [tensorRight_map₂_leftUnitor_inv]
    | rw [tensorRight_map₂_rightUnitor] | rw [tensorRight_map₂_rightUnitor_inv])
  repeat rw [pentRev_tensorRight_hom]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end PushedRowsMirror

end Cattrace.MonoidalBicategory
