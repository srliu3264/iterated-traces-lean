import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2

/-!
# `a• ◁ pentShiftRight ≫ ε ▷ …` under `− ⊗ U_V`, pushed (brick for R4a, the left side's bottom)

G1 hand LA, 2026-11-18. The left side L⁵ (TailPentagonPairY4K) carries the slot `(whiskerLeftIso a•_{X⊗Y,Z,W} (pentShiftRight X Y Z W) ≪⊗≫
whiskerRightIso ε_{X⊗Y,Z,W} (…) ≪⊗≫ Iso.refl _).hom ⊗ U_V` as one `(tensorFun B).map₂ (− ×ₘ 𝟙 (𝟙 V))` atom; the right side carries the same cells
pushed letter by letter (lv's `chiSimp_tensorRight_hom`). This lemma is the slot pushed by lv's pipeline (`tensorRight_map₂_comp_slot`, the
`tensorRight_map₂_*` whisker/associator/unitor lemmas, `pentShiftRight_tensorRight_hom`; Lean's normal form, computed in
scratch/PushPSR.lean): the tensorator splitting `a• ⊗ U_V` off, `pentShiftRightTensorRight X Y Z W V` under `a• ⊗ U_V ◁ −`, the tensorator
splitting its first letter `a_{X⊗Y,Z,W} ⊗ U_V` off, the tensorator grouping `a• ⊗ U_V ≫ a ⊗ U_V`, the counit as the slot atom
`(tensorFun B).map₂ ((assocCounit (X ⊗ Y) Z W).hom ×ₘ 𝟙 (𝟙 V))`, the unit constraint `mapId`. Generic in `X Y Z W V`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`a•_{X⊗Y,Z,W} ◁ pentShiftRight X Y Z W ≫ ε_{X⊗Y,Z,W} ▷ …` in the slot `− ⊗ U_V`**, in lv's normal form (the right side's atoms). -/
theorem pentShiftRight_counit_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((whiskerLeftIso (assocInv (X ⊗ Y) Z W) (pentShiftRight X Y Z W) ≪⊗≫
        whiskerRightIso (assocCounit (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≪⊗≫ Iso.refl _).hom ×ₘ 𝟙 (𝟙 V) :
        (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ×ₘ 𝟙 V ⟶
        (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ×ₘ 𝟙 V) =
      (tensorRightComp (assocInv ((X) ⊗ Y) Z W) ((assoc (X) Y Z ⊗ₘ 𝟙 W) ≫ assoc (X) (Y ⊗ Z) W) V).inv ≫
      (assocInv ((X) ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ pentShiftRightTensorRight (X) Y Z W V ≫
      (assocInv ((X) ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
      (tensorRightComp (assoc ((X) ⊗ Y) Z W)
      (assoc (X) Y (Z ⊗ W) ≫ (𝟙 (X) ⊗ₘ assocInv Y Z W)) V).inv ≫
      (α_ (assocInv ((X) ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc ((X) ⊗ Y) Z W ⊗ₘ 𝟙 V)
      (assoc (X) Y (Z ⊗ W) ≫ (𝟙 (X) ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫
      (tensorRightComp (assocInv ((X) ⊗ Y) Z W) (assoc ((X) ⊗ Y) Z W) V).hom ▷
      (assoc (X) Y (Z ⊗ W) ≫ (𝟙 (X) ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
      (tensorFun B).map₂ ((assocCounit ((X) ⊗ Y) Z W).hom ×ₘ 𝟙 (𝟙 V)) ▷
      (assoc (X) Y (Z ⊗ W) ≫ (𝟙 (X) ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
      ((tensorFun B).mapId (((X) ⊗ Y) ⊗ Z ⊗ W, V)).hom ▷
      (assoc (X) Y (Z ⊗ W) ≫ (𝟙 (X) ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
      (λ_ (assoc (X) Y (Z ⊗ W) ≫ (𝟙 (X) ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).hom := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat (first
    | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_whiskerRight_weak]
    | rw [tensorRight_map₂_associator_inv] | rw [tensorRight_map₂_leftUnitor])
  repeat rw [pentShiftRight_tensorRight_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Cattrace.MonoidalBicategory
