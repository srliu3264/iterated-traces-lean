import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRightMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevRHS

/-!
# Residue (O), region R3, part 2 LEFT: the `U_V ⊗ (−)` slot opened — the tensorLeft twins of lv's Rows2

Node `lem_three_block_openings_residue_pentagon_normal_forms` (a part; G2 hand rightB, 2026-11-17). The rows of
`PentagonNormalFormsRows2` (lv, fb356909) read in the slot `U_V ⊗ (−)` instead of `(−) ⊗ U_V`: for the (O°) mirror R4° (su's dictionary
maps `tensorRightIso₃₂ e V ↔ tensorLeftIso₃₂ V e`) and for R4b's X-slot face (G1 RB). The slot-row inputs already landed are used by name:
`tensorLeft_map₂_id_comp` (the twin of `tensorRight_map₂_comp_slot`, SortBotLevelsCoevRHS), `tensorLeft_map₂_whiskerLeft_weak`/`_whiskerRight_weak`
(TensorSlotLift), `tensorLeft_map₂_associator`/`_inv` (TensorSlotPastingLeft), `tensorLeft_map₂_leftUnitor`, `tensorLeft_map₂_rightUnitor`,
`tensorLeft_map₂_rightUnitor_inv` (TensorMapUnitorSlots), `tensorRight_map₂_leftUnitor_inv_mirror` (= the `λ⁻¹` row of this slot,
PentagonInvPairTensorRightMirror), `tensorLeft_mapId`, `tensorLeft_mapComp_eq` (TensorWith), `tensorLeftIso₃₂` (Struct).
* `pentagonator_tensorLeft_hom` / `_inv`: `U_V ⊗ π` = `tensorLeftIso₃₂ V π` between `tensorLeftComp₃` and `tensorLeftComp`.
* `pentVar₁TensorLeft`, `pentVar₁_tensorLeft_hom`; `pentShiftRightTensorLeft`, `pentShiftRight_tensorLeft_hom`: `π_1` and `pentShiftRight`
  under `U_V ⊗ (−)` in normal form (the Lean-printed result of lv's pipeline, stated as defs so that cells built on them stay readable).
Method = lv's Rows2 pipeline (BRICKS.md "Rows2 pipeline"): ascribed `(tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ c)` form, `rw` with the slot lemmas
(`simp only` does not fire them on this form), defs as atoms, never `rw [tensorLeft_map₂]`. Binders as in Rows2.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section PushedRows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`U_V ⊗ π`, hom form** (tensorLeft twin of `pentagonator_tensorRight_hom`, Rows2 fb356909, for the (O°) mirror R4° and R4b's X-slot face):
the pentagonator under `U_V ⊗ (−)` is `tensorLeftIso₃₂ V (pentagonator X Y Z W)` between the tensorators `tensorLeftComp₃` (its three
source letters) and `tensorLeftComp` (its two target letters): the definition of `tensorLeftIso₃₂` read backwards. -/
theorem pentagonator_tensorLeft_hom (V X Y Z W : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentagonator X Y Z W).hom : 𝟙 V ×ₘ pentSrc X Y Z W ⟶ 𝟙 V ×ₘ pentTgt X Y Z W) =
      (tensorLeftComp₃ V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).inv ≫
        (tensorLeftIso₃₂ V (pentagonator X Y Z W)).hom ≫ (tensorLeftComp V (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W))).hom := by
  simp only [tensorLeftIso₃₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`U_V ⊗ π⁻¹`, inverse form** (tensorLeft twin of `pentagonator_tensorRight_inv`, Rows2 fb356909, for the (O°) mirror R4° and R4b's X-slot
face): `tensorLeftIso₃₂ V (pentagonator X Y Z W)` inverted, between `tensorLeftComp` (the two target letters, split) and `tensorLeftComp₃`
(the three source letters, merged). -/
theorem pentagonator_tensorLeft_inv (V X Y Z W : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentagonator X Y Z W).inv : 𝟙 V ×ₘ pentTgt X Y Z W ⟶ 𝟙 V ×ₘ pentSrc X Y Z W) =
      (tensorLeftComp V (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W))).inv ≫ (tensorLeftIso₃₂ V (pentagonator X Y Z W)).inv ≫
        (tensorLeftComp₃ V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom := by
  simp only [tensorLeftIso₃₂, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`pentVar₁ X Y Z W` under `U_V ⊗ (−)`, as a 2-cell** (tensorLeft twin of `pentVar₁TensorRight`, Rows2 fb356909, for the (O°) mirror R4° and
R4b's X-slot face): `pentVar₁_hom` pushed through the pseudofunctor `tensorLeft V` letter by letter (`tensorLeft_map₂_whiskerLeft_weak`,
`tensorLeft_map₂_whiskerRight_weak`, `tensorLeft_map₂_associator(_inv)`, the unitor slots), the pentagonator as
`(tensorLeftIso₃₂ V (pentagonator X Y Z W)).inv` between `tensorLeftComp` and `tensorLeftComp₃` (`pentagonator_tensorLeft_inv`), the unit
`η^a_{X,Y,Z⊗W}` and the counit `whiskerRightEquivCounit (assocCounit X Y Z) W` as `(tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ c)` atoms, every tensorator
pair that meets its inverse cancelled; the remaining `tensorLeftComp` / `mapId` cells are the glue of the slot. The body is what the pipeline
prints (the value of `pentVar₁_tensorLeft_hom`); `unfold pentVar₁TensorLeft` / `simp only [pentVar₁TensorLeft]` opens it. -/
def pentVar₁TensorLeft (V X Y Z W : B) :
    𝟙 V ⊗ₘ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⟶ 𝟙 V ⊗ₘ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) :=
    (tensorLeftComp V (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W)).inv ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (ρ_ (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W)).inv ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ ((tensorFun B).mapId (V, (X ⊗ Y) ⊗ Z ⊗ W)).inv ≫
    (α_ (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) (𝟙 V ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z ⊗ W))).inv ≫
    (tensorLeftComp V (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W)).hom ▷ (𝟙 V ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z ⊗ W)) ≫
    (𝟙 V ⊗ₘ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ◁ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (assocUnit X Y (Z ⊗ W)).hom) ≫
    (tensorLeftComp V (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W)).inv ▷ (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W) ≫ assocInv X Y (Z ⊗ W)) ≫
    (α_ (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W) ≫ assocInv X Y (Z ⊗ W))).hom ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assoc X Y (Z ⊗ W)) (assocInv X Y (Z ⊗ W))).inv ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (α_ (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W)) (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W))).inv ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (tensorLeftIso₃₂ V (pentagonator X Y Z W)).inv ▷ (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W)) ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (tensorLeftComp₃ V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ▷ (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W)) ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (tensorLeftComp V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).inv ▷ (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W)) ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (α_ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W))).hom ≫
    (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) ◁ (tensorLeftComp V (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (assocInv X Y (Z ⊗ W))).hom ≫
    (α_ (𝟙 V ⊗ₘ assocInv X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ assocInv X Y (Z ⊗ W))).inv ≫
    (tensorLeftComp V (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).hom ▷ (𝟙 V ⊗ₘ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ assocInv X Y (Z ⊗ W)) ≫
    (𝟙 V ⊗ₘ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ◁ (tensorLeftComp V (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (assocInv X Y (Z ⊗ W))).inv ≫
    (α_ (𝟙 V ⊗ₘ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W))).inv ≫
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom) ▷ (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ▷ (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W)) ≫
    (α_ (𝟙 V ⊗ₘ 𝟙 ((X ⊗ Y ⊗ Z) ⊗ W)) (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W))).hom ≫
    (𝟙 V ⊗ₘ 𝟙 ((X ⊗ Y ⊗ Z) ⊗ W)) ◁ (tensorLeftComp V (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (assocInv X Y (Z ⊗ W))).hom ≫
    ((tensorFun B).mapId (V, (X ⊗ Y ⊗ Z) ⊗ W)).hom ▷ (𝟙 V ⊗ₘ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ assocInv X Y (Z ⊗ W)) ≫
    (λ_ (𝟙 V ⊗ₘ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ assocInv X Y (Z ⊗ W))).hom ≫
    (tensorLeftComp V (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (assocInv X Y (Z ⊗ W))).inv ≫
    (tensorLeftComp V (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).inv ▷ (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W)) ≫
    (α_ (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W) (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assoc Y Z W) (𝟙 V ⊗ₘ assocInv X Y (Z ⊗ W))).hom ≫
    (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W) ◁ (tensorLeftComp V (𝟙 X ⊗ₘ assoc Y Z W) (assocInv X Y (Z ⊗ W))).hom ≫
    (tensorLeftComp V (assoc X (Y ⊗ Z) W) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))).hom

/-- **`pentVar₁ X Y Z W` under `U_V ⊗ (−)`** is `pentVar₁TensorLeft V X Y Z W` (tensorLeft twin of `pentVar₁_tensorRight_hom`, Rows2 fb356909;
lv's pipeline with the `U_V ⊗ (−)` slot lemmas). -/
theorem pentVar₁_tensorLeft_hom (V X Y Z W : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentVar₁ X Y Z W).hom :
      𝟙 V ×ₘ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⟶ 𝟙 V ×ₘ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W))) =
      pentVar₁TensorLeft V X Y Z W := by
  unfold pentVar₁TensorLeft
  rw [pentVar₁_hom]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorLeft_map₂_id_comp]
  repeat (first
    | rw [tensorLeft_map₂_whiskerLeft_weak] | rw [tensorLeft_map₂_whiskerRight_weak]
    | rw [tensorLeft_map₂_associator] | rw [tensorLeft_map₂_associator_inv]
    | rw [tensorLeft_map₂_leftUnitor] | rw [tensorRight_map₂_leftUnitor_inv_mirror]
    | rw [tensorLeft_map₂_rightUnitor] | rw [tensorLeft_map₂_rightUnitor_inv])
  repeat rw [pentagonator_tensorLeft_inv]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`pentShiftRight X Y Z W` under `U_V ⊗ (−)`, as a 2-cell** (tensorLeft twin of `pentShiftRightTensorRight`, Rows2 fb356909, for the (O°) mirror
R4° and R4b's X-slot face; normal form as `pentVar₁TensorLeft`, from `pentShiftRight_hom`): the pentagonator as
`(tensorLeftIso₃₂ V (pentagonator X Y Z W)).hom`, the units `η^a_{X⊗Y,Z,W}`, `whiskerLeftEquivUnit X (assocUnit Y Z W)` and the counit
`ε^a_{X⊗Y,Z,W}` as `(tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ c)` atoms, the tensorators and unit constraints of the slot as glue. -/
def pentShiftRightTensorLeft (V X Y Z W : B) :
    𝟙 V ⊗ₘ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⟶ 𝟙 V ⊗ₘ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) :=
    (λ_ (𝟙 V ⊗ₘ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ≫
    ((tensorFun B).mapId (V, ((X ⊗ Y) ⊗ Z) ⊗ W)).inv ▷ (𝟙 V ⊗ₘ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (assocUnit (X ⊗ Y) Z W).hom) ▷ (𝟙 V ⊗ₘ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫
    (tensorLeftComp V (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W)).inv ▷ (𝟙 V ⊗ₘ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫
    (α_ (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) (𝟙 V ⊗ₘ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) ◁ (ρ_ (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) ◁ (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W) ◁ ((tensorFun B).mapId (V, X ⊗ (Y ⊗ Z) ⊗ W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W) (𝟙 V ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z) ⊗ W))).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W)).hom ▷ (𝟙 V ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z) ⊗ W)) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) (𝟙 V ⊗ₘ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) (𝟙 V ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z) ⊗ W))).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).hom ▷ (𝟙 V ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z) ⊗ W)) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ◁ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)).inv ▷ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) (𝟙 V ⊗ₘ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W)).inv ▷ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W) (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) ◁ (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W) ◁ (tensorLeftComp V (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) ◁ (α_ (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W) (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assoc Y Z W) (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) ◁ (tensorLeftComp V (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).hom ▷ (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assoc X Y Z ⊗ₘ 𝟙 W) (𝟙 V ⊗ₘ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))).hom ▷ (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (tensorLeftComp₃ V (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W)).inv ▷ (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (tensorLeftIso₃₂ V (pentagonator X Y Z W)).hom ▷ (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W)) (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assoc X Y (Z ⊗ W)) (𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W) (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assocInv (X ⊗ Y) Z W) (assoc (X ⊗ Y) Z W)).hom ▷ (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W ≫ assoc (X ⊗ Y) Z W) ◁ (tensorLeftComp V (assoc X Y (Z ⊗ W)) (𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ assocInv (X ⊗ Y) Z W ≫ assoc (X ⊗ Y) Z W) (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W)) (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W)).inv ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (assocCounit (X ⊗ Y) Z W).hom) ▷ (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W)) ▷ (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (α_ (𝟙 V ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z ⊗ W)) (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W)) (𝟙 V ⊗ₘ 𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (𝟙 V ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z ⊗ W)) ◁ (tensorLeftComp V (assoc X Y (Z ⊗ W)) (𝟙 X ⊗ₘ assocInv Y Z W)).hom ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ ((tensorFun B).mapId (V, (X ⊗ Y) ⊗ Z ⊗ W)).hom ▷ (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≫
    (𝟙 V ⊗ₘ assoc (X ⊗ Y) Z W) ◁ (λ_ (𝟙 V ⊗ₘ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom ≫
    (tensorLeftComp V (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))).hom

/-- **`pentShiftRight X Y Z W` under `U_V ⊗ (−)`** is `pentShiftRightTensorLeft V X Y Z W` (tensorLeft twin of `pentShiftRight_tensorRight_hom`,
Rows2 fb356909; same pipeline as `pentVar₁_tensorLeft_hom`). -/
theorem pentShiftRight_tensorLeft_hom (V X Y Z W : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentShiftRight X Y Z W).hom :
      𝟙 V ×ₘ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⟶ 𝟙 V ×ₘ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W))) =
      pentShiftRightTensorLeft V X Y Z W := by
  unfold pentShiftRightTensorLeft
  rw [pentShiftRight_hom]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorLeft_map₂_id_comp]
  repeat (first
    | rw [tensorLeft_map₂_whiskerLeft_weak] | rw [tensorLeft_map₂_whiskerRight_weak]
    | rw [tensorLeft_map₂_associator] | rw [tensorLeft_map₂_associator_inv]
    | rw [tensorLeft_map₂_leftUnitor] | rw [tensorRight_map₂_leftUnitor_inv_mirror]
    | rw [tensorLeft_map₂_rightUnitor] | rw [tensorLeft_map₂_rightUnitor_inv])
  repeat rw [pentagonator_tensorLeft_hom]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end PushedRows

end Cattrace.MonoidalBicategory
