import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidueMirror.PentagonNormalFormsRows
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRightMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevRHS

/-!
# Residue (O°), region R3°, part 2: the `U_V ⊗ (−)` slot opened — the mirrors of lv's Rows2

Node `lem_three_block_openings_residue_mirror_transcription` (G2 hand lv, 2026-11-17). The MIRRORS of the rows of
`Weak/ThreeBlockCanonical/OpeningsResidue/PentagonNormalFormsRows2` (lv, fb356909) under su's dictionary (CANONICAL_FORMS.md §5, gen/mirror.py):
tensor factors reversed, `a ↔ a•`, `pentagonator X Y Z W ↔ pentRev W Z Y X`, `pentVar₁ X Y Z W ↔ pentVar₁Mirror W Z Y X`,
`pentShiftRight X Y Z W ↔ pentShiftLeft W Z Y X`, `tensorRightComp(₃) f g V ↔ tensorLeftComp(₃) V f g`, `tensorRightIso₃₂ e V ↔ tensorLeftIso₃₂ V e`,
`whiskerRightEquivCounit ε W ↔ whiskerLeftEquivCounit W ε`, `cancelInner/rebracketPostB ↔ …Mirror`; the hom-category level (`≫`, `◁`, `▷`, `α_ λ_ ρ_`)
untouched. So the slot `(−) ⊗ U_V` = `(tensorFun B).map₂ (c ×ₘ 𝟙 (𝟙 V))` becomes `U_V ⊗ (−)` = `(tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ c)`, and the
pentagon atom becomes `tensorLeftIso₃₂ V (pentRev W Z Y X)`. NOT to be confused with `PentagonNormalFormsRows2Left` (rightB), which has the LOWER
cells `pentagonator`, `pentVar₁`, `pentShiftRight` in this same slot; its proofs are the templates of the proofs below.

* `pentRev_tensorLeft_hom` / `pentRev_tensorLeft_inv`: `U_V ⊗ π•` is `tensorLeftIso₃₂ V π•` between `tensorLeftComp₃` and `tensorLeftComp`
  (mirrors of `pentagonator_tensorRight_hom/_inv`);
* `pentVar₁MirrorTensorLeft` / `pentVar₁Mirror_tensorLeft_hom`, `pentShiftLeftTensorLeft` / `pentShiftLeft_tensorLeft_hom`: the mirror cells
  `pentVar₁Mirror W Z Y X`, `pentShiftLeft W Z Y X` under `U_V ⊗ (−)` in normal form (the Lean-printed result of lv's pipeline from the landed
  bricks `pentVar₁_hom_mirror`, `pentShiftRight_hom_mirror`, stated as defs so that the cells built on them stay readable — mirrors of
  `pentVar₁TensorRight`, `pentShiftRightTensorRight` and their equations; the bodies are the token mirrors of the lower bodies);
* `cancelInnerMirror_eq_whiskerLeftEquivCounit`, `cancelInnerMirror_hom_outer`: `cancelInnerMirror` IS the unit-inverse of `a_{t,p,x}` whiskered
  twice (`whiskerRightEquivCounit`, then `whiskerLeftEquivCounit`), definitionally;
* `rebracketPostBMirror_hom_normal_outer`: su's landed row with that letter in place of the unfolded chunk.
The slot-row inputs are landed and used by name: `tensorLeft_map₂_id_comp` (SortBotLevelsCoevRHS; the mirror of `tensorRight_map₂_comp_slot`),
`tensorLeft_map₂_whiskerLeft_weak`/`_whiskerRight_weak` (TensorSlotLift), `tensorLeft_map₂_associator`/`_inv` (TensorSlotPastingLeft),
`tensorLeft_map₂_leftUnitor`, `tensorLeft_map₂_rightUnitor_inv` (TensorMapUnitorSlots; `tensorLeft_map₂_rightUnitor` is the mirror of
`tensorRight_map₂_rightUnitor`), `tensorRight_map₂_leftUnitor_inv_mirror` (the `λ⁻¹` row of this slot, PentagonInvPairTensorRightMirror).
Method = lv's Rows2 pipeline (BRICKS.md "Rows2 pipeline"): ascribed form, `rw` with the slot lemmas, defs as atoms, never `rw [tensorLeft_map₂]`.
The chiSimp mirror (`chiSimpMirror_tensorLeft_hom`) and `rebracketPostAMirror_hom_normal_outer` are in the part module
PentagonNormalFormsRows2BMirror. Source: Campbell–Ponto, Figure 6.14, line 1111, read for the upper side.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section PushedRows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`U_V ⊗ π•`, hom form** (mirror of `pentagonator_tensorRight_hom`): the reversed pentagonator `pentRev W Z Y X` under `U_V ⊗ (−)` is
`tensorLeftIso₃₂ V (pentRev W Z Y X)` between the tensorators `tensorLeftComp₃` (its three source letters) and `tensorLeftComp` (its two target
letters): the definition of `tensorLeftIso₃₂` read backwards. -/
theorem pentRev_tensorLeft_hom (X Y Z W V : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentRev W Z Y X).hom :
      𝟙 V ×ₘ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ⟶
        𝟙 V ×ₘ (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X)) =
      (tensorLeftComp₃ V (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X)).inv ≫
        (tensorLeftIso₃₂ V (pentRev W Z Y X)).hom ≫ (tensorLeftComp V (assocInv W Z (Y ⊗ X)) (assocInv (W ⊗ Z) Y X)).hom := by
  simp only [tensorLeftIso₃₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`U_V ⊗ π•⁻¹`, inverse form** (mirror of `pentagonator_tensorRight_inv`): `tensorLeftIso₃₂ V (pentRev W Z Y X)` inverted, between
`tensorLeftComp` (the two target letters, split) and `tensorLeftComp₃` (the three source letters, merged). -/
theorem pentRev_tensorLeft_inv (X Y Z W V : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentRev W Z Y X).inv :
      𝟙 V ×ₘ (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ⟶
        𝟙 V ×ₘ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) =
      (tensorLeftComp V (assocInv W Z (Y ⊗ X)) (assocInv (W ⊗ Z) Y X)).inv ≫ (tensorLeftIso₃₂ V (pentRev W Z Y X)).inv ≫
        (tensorLeftComp₃ V (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X) (assocInv W Z Y ⊗ₘ 𝟙 X)).hom := by
  simp only [tensorLeftIso₃₂, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`pentVar₁Mirror W Z Y X` under `U_V ⊗ (−)`, as a 2-cell** (mirror of `pentVar₁TensorRight`; the value of `pentVar₁Mirror_tensorLeft_hom`):
`pentVar₁_hom_mirror` pushed through the pseudofunctor `tensorLeft V` letter by letter (`tensorLeft_map₂_whiskerLeft_weak`,
`tensorLeft_map₂_whiskerRight_weak`, `tensorLeft_map₂_associator(_inv)`, the unitor slots), the reversed pentagonator as
`(tensorLeftIso₃₂ V (pentRev W Z Y X)).inv` between `tensorLeftComp` and `tensorLeftComp₃` (`pentRev_tensorLeft_inv`), the counit
`ε^a_{W⊗Z,Y,X}` inverted and the whiskered unit `whiskerLeftEquivCounit W (assocUnit Z Y X).symm` as `(tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ c)` atoms,
every tensorator pair that meets its inverse cancelled; the remaining `tensorLeftComp` / `mapId` cells are the glue of the slot. The body is the
token mirror of `pentVar₁TensorRight`'s (13 `tensorLeftComp`, 1 `tensorLeftComp₃`, 2 `mapId`, 2 atoms). `unfold pentVar₁MirrorTensorLeft` opens it. -/
def pentVar₁MirrorTensorLeft (X Y Z W V : B) :
    𝟙 V ⊗ₘ ((𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⟶ 𝟙 V ⊗ₘ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) :=
    (tensorLeftComp V (𝟙 W ⊗ₘ assoc Z Y X) (assocInv W Z (Y ⊗ X))).inv ≫
          (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁ (ρ_ (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X))).inv ≫
            (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁ (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁ ((tensorFun B).mapId (V, (W ⊗ Z) ⊗ Y ⊗ X)).inv ≫
              (α_ (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z) ⊗ Y ⊗ X))).inv ≫
                (tensorLeftComp V (𝟙 W ⊗ₘ assoc Z Y X) (assocInv W Z (Y ⊗ X))).hom ▷ (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z) ⊗ Y ⊗ X)) ≫
                  (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ◁
                      (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (assocCounit (W ⊗ Z) Y X).inv) ≫
                    (tensorLeftComp V (𝟙 W ⊗ₘ assoc Z Y X) (assocInv W Z (Y ⊗ X))).inv ▷
                        (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X ≫ assoc (W ⊗ Z) Y X) ≫
                      (α_ (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X))
                            (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X ≫ assoc (W ⊗ Z) Y X)).hom ≫
                        (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁
                            (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                              (tensorLeftComp V (assocInv (W ⊗ Z) Y X) (assoc (W ⊗ Z) Y X)).inv ≫
                          (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁
                              (α_ (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X)
                                  (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X)).inv ≫
                            (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁
                                (tensorLeftIso₃₂ V (pentRev W Z Y X)).inv ▷ (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X) ≫
                              (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁
                                  (tensorLeftComp₃ V (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X)
                                        (assocInv W Z Y ⊗ₘ 𝟙 X)).hom ▷
                                    (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X) ≫
                                (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁
                                    (tensorLeftComp V (𝟙 W ⊗ₘ assocInv Z Y X)
                                          (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))).inv ▷
                                      (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X) ≫
                                  (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁
                                      (α_ (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X)
                                          (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                          (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X)).hom ≫
                                    (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) ◁
                                        (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) ◁
                                          (tensorLeftComp V (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                              (assoc (W ⊗ Z) Y X)).hom ≫
                                      (α_ (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assoc Z Y X) (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X)
                                            (𝟙 V ⊗ₘ
                                              (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assoc (W ⊗ Z) Y X)).inv ≫
                                        (tensorLeftComp V (𝟙 W ⊗ₘ assoc Z Y X) (𝟙 W ⊗ₘ assocInv Z Y X)).hom ▷
                                            (𝟙 V ⊗ₘ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assoc (W ⊗ Z) Y X) ≫
                                          (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁
                                              (tensorLeftComp V (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                                  (assoc (W ⊗ Z) Y X)).inv ≫
                                            (α_ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X))
                                                  (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                                  (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X)).inv ≫
                                              (tensorFun B).map₂
                                                      (𝟙 (𝟙 V) ×ₘ (whiskerLeftEquivCounit W (assocUnit Z Y X).symm).hom) ▷
                                                    (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ▷
                                                  (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X) ≫
                                                (α_ (𝟙 V ⊗ₘ 𝟙 (W ⊗ (Z ⊗ Y) ⊗ X))
                                                      (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                                      (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X)).hom ≫
                                                  (𝟙 V ⊗ₘ 𝟙 (W ⊗ (Z ⊗ Y) ⊗ X)) ◁
                                                      (tensorLeftComp V (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                                          (assoc (W ⊗ Z) Y X)).hom ≫
                                                    ((tensorFun B).mapId (V, W ⊗ (Z ⊗ Y) ⊗ X)).hom ▷
                                                        (𝟙 V ⊗ₘ
                                                          (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫
                                                            assoc (W ⊗ Z) Y X) ≫
                                                      (λ_
                                                            (𝟙 V ⊗ₘ
                                                              (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫
                                                                assoc (W ⊗ Z) Y X)).hom ≫
                                                        (tensorLeftComp V (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                                              (assoc (W ⊗ Z) Y X)).inv ≫
                                                          (tensorLeftComp V (assocInv W (Z ⊗ Y) X)
                                                                  (assocInv W Z Y ⊗ₘ 𝟙 X)).inv ▷
                                                              (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X) ≫
                                                            (α_ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) (𝟙 V ⊗ₘ assocInv W Z Y ⊗ₘ 𝟙 X)
                                                                  (𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X)).hom ≫
                                                              (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ◁
                                                                  (tensorLeftComp V (assocInv W Z Y ⊗ₘ 𝟙 X)
                                                                      (assoc (W ⊗ Z) Y X)).hom ≫
                                                                (tensorLeftComp V (assocInv W (Z ⊗ Y) X)
                                                                    ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X)).hom

/-- **`U_V ⊗ pentVar₁Mirror`** (mirror of `pentVar₁_tensorRight_hom`): `pentVar₁Mirror W Z Y X` under `U_V ⊗ (−)` is `pentVar₁MirrorTensorLeft X Y Z W V`.
Proof: lv's pipeline with the `tensorLeft` slot lemmas (Rows2Left's text, atoms mirrored). -/
theorem pentVar₁Mirror_tensorLeft_hom (X Y Z W V : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentVar₁Mirror W Z Y X).hom :
      𝟙 V ×ₘ ((𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⟶
        𝟙 V ×ₘ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X)) =
      pentVar₁MirrorTensorLeft X Y Z W V := by
  unfold pentVar₁MirrorTensorLeft
  rw [pentVar₁_hom_mirror]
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
    | rw [tensorLeft_map₂_leftUnitor] | rw [tensorLeft_map₂_rightUnitor_inv])
  repeat rw [pentRev_tensorLeft_inv]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`pentShiftLeft W Z Y X` under `U_V ⊗ (−)`, as a 2-cell** (mirror of `pentShiftRightTensorRight`; normal form as `pentVar₁MirrorTensorLeft`,
from `pentShiftRight_hom_mirror`): the reversed pentagonator as `(tensorLeftIso₃₂ V (pentRev W Z Y X)).hom`, the letters `(assocCounit W Z (Y ⊗ X)).inv`,
`(whiskerRightEquivUnit (assocCounit W Z Y).symm X).hom`, `(assocUnit W Z (Y ⊗ X)).inv` as `(tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ c)` atoms, the tensorators
and unit constraints of the slot as glue (14 `tensorLeftComp`, 1 `tensorLeftComp₃`, 3 `mapId`, 3 atoms — the token mirror of the lower body). -/
def pentShiftLeftTensorLeft (X Y Z W V : B) :
    𝟙 V ⊗ₘ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ⟶ 𝟙 V ⊗ₘ (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) :=
    (λ_ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ≫
          ((tensorFun B).mapId (V, W ⊗ Z ⊗ Y ⊗ X)).inv ▷ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (assocCounit W Z (Y ⊗ X)).inv) ▷
                (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫
              (tensorLeftComp V (assocInv W Z (Y ⊗ X)) (assoc W Z (Y ⊗ X))).inv ▷
                  (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ≫
                (α_ (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))
                      (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ≫
                  (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                      (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁ (tensorLeftComp V (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X)).inv ≫
                    (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                        (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                          (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) ◁ (ρ_ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X)).inv ≫
                      (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                          (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                            (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) ◁
                              (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ◁ ((tensorFun B).mapId (V, (W ⊗ Z ⊗ Y) ⊗ X)).inv ≫
                        (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                            (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                              (α_ (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X)
                                  (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z ⊗ Y) ⊗ X))).inv ≫
                          (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                              (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                (tensorLeftComp V (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X)).hom ▷
                                  (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z ⊗ Y) ⊗ X)) ≫
                            (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                (α_ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)
                                    (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z ⊗ Y) ⊗ X))).inv ≫
                              (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                  (tensorLeftComp V (assoc W Z (Y ⊗ X))
                                        ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).hom ▷
                                    (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z ⊗ Y) ⊗ X)) ≫
                                (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                    (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁
                                      (tensorFun B).map₂
                                        (𝟙 (𝟙 V) ×ₘ (whiskerRightEquivUnit (assocCounit W Z Y).symm X).hom) ≫
                                  (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                      (tensorLeftComp V (assoc W Z (Y ⊗ X))
                                            ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)).inv ▷
                                        (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫
                                    (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                        (α_ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))
                                            (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X)
                                            (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).hom ≫
                                      (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                          (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                            (tensorLeftComp V (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X)).inv ▷
                                              (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫
                                        (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                            (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                              (α_ (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X)
                                                  (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).hom ≫
                                          (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                              (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) ◁
                                                  (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ◁
                                                    (tensorLeftComp V (assocInv W Z Y ⊗ₘ 𝟙 X) (assoc W Z Y ⊗ₘ 𝟙 X)).inv ≫
                                            (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                  (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) ◁
                                                    (α_ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) (𝟙 V ⊗ₘ assocInv W Z Y ⊗ₘ 𝟙 X)
                                                        (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X)).inv ≫
                                              (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                  (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                    (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X) ◁
                                                      (tensorLeftComp V (assocInv W (Z ⊗ Y) X)
                                                            (assocInv W Z Y ⊗ₘ 𝟙 X)).hom ▷
                                                        (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X) ≫
                                                (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                    (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                      (α_ (𝟙 V ⊗ₘ 𝟙 W ⊗ₘ assocInv Z Y X)
                                                          (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))
                                                          (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X)).inv ≫
                                                  (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                      (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                        (tensorLeftComp V (𝟙 W ⊗ₘ assocInv Z Y X)
                                                              (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))).hom ▷
                                                          (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X) ≫
                                                    (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                        (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                          (tensorLeftComp₃ V (𝟙 W ⊗ₘ assocInv Z Y X) (assocInv W (Z ⊗ Y) X)
                                                                (assocInv W Z Y ⊗ₘ 𝟙 X)).inv ▷
                                                            (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X) ≫
                                                      (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                          (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                            (tensorLeftIso₃₂ V (pentRev W Z Y X)).hom ▷
                                                              (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X) ≫
                                                        (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                            (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                              (α_ (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X))
                                                                  (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X)
                                                                  (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X)).hom ≫
                                                          (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                              (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) ◁
                                                                (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                  (tensorLeftComp V (assocInv (W ⊗ Z) Y X)
                                                                      (assoc W Z Y ⊗ₘ 𝟙 X)).hom ≫
                                                            (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                (α_ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)) (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X))
                                                                    (𝟙 V ⊗ₘ
                                                                      assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))).inv ≫
                                                              (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                  (tensorLeftComp V (assoc W Z (Y ⊗ X))
                                                                        (assocInv W Z (Y ⊗ X))).hom ▷
                                                                    (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫
                                                                (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                    (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X) ≫ assocInv W Z (Y ⊗ X)) ◁
                                                                      (tensorLeftComp V (assocInv (W ⊗ Z) Y X)
                                                                          (assoc W Z Y ⊗ₘ 𝟙 X)).inv ≫
                                                                  (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                      (α_ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X) ≫ assocInv W Z (Y ⊗ X))
                                                                          (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X)
                                                                          (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X)).inv ≫
                                                                    (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                        (tensorFun B).map₂
                                                                              (𝟙 (𝟙 V) ×ₘ (assocUnit W Z (Y ⊗ X)).inv) ▷
                                                                            (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X) ▷
                                                                          (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X) ≫
                                                                      (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                          (α_ (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z) ⊗ Y ⊗ X))
                                                                              (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X)
                                                                              (𝟙 V ⊗ₘ assoc W Z Y ⊗ₘ 𝟙 X)).hom ≫
                                                                        (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                            (𝟙 V ⊗ₘ 𝟙 ((W ⊗ Z) ⊗ Y ⊗ X)) ◁
                                                                              (tensorLeftComp V (assocInv (W ⊗ Z) Y X)
                                                                                  (assoc W Z Y ⊗ₘ 𝟙 X)).hom ≫
                                                                          (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                              ((tensorFun B).mapId
                                                                                    (V, (W ⊗ Z) ⊗ Y ⊗ X)).hom ▷
                                                                                (𝟙 V ⊗ₘ
                                                                                  assocInv (W ⊗ Z) Y X ≫
                                                                                    (assoc W Z Y ⊗ₘ 𝟙 X)) ≫
                                                                            (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁
                                                                                (λ_
                                                                                    (𝟙 V ⊗ₘ
                                                                                      assocInv (W ⊗ Z) Y X ≫
                                                                                        (assoc W Z Y ⊗ₘ 𝟙 X))).hom ≫
                                                                              (tensorLeftComp V (assocInv W Z (Y ⊗ X))
                                                                                  (assocInv (W ⊗ Z) Y X ≫
                                                                                    (assoc W Z Y ⊗ₘ 𝟙 X))).hom

/-- **`U_V ⊗ pentShiftLeft`** (mirror of `pentShiftRight_tensorRight_hom`): `pentShiftLeft W Z Y X` under `U_V ⊗ (−)` is
`pentShiftLeftTensorLeft X Y Z W V`. Proof: the pipeline of `pentVar₁Mirror_tensorLeft_hom`. -/
theorem pentShiftLeft_tensorLeft_hom (X Y Z W V : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (pentShiftLeft W Z Y X).hom :
      𝟙 V ×ₘ ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ⟶
        𝟙 V ×ₘ (assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X ≫ (assoc W Z Y ⊗ₘ 𝟙 X))) =
      pentShiftLeftTensorLeft X Y Z W V := by
  unfold pentShiftLeftTensorLeft
  rw [pentShiftRight_hom_mirror]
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
    | rw [tensorLeft_map₂_rightUnitor_inv])
  repeat rw [pentRev_tensorLeft_hom]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`cancelInnerMirror` is the whiskered unit-inverse** (mirror of `cancelInner_eq_whiskerRightEquivCounit`): `(assocUnit t p x).symm` under
`(−) ⊗ U_v`, then under `U_s ⊗ (−)` — the library's whiskered-counit letters; definitional (ShadowThreeBlockRebracketUpper, Struct). -/
theorem cancelInnerMirror_eq_whiskerLeftEquivCounit (v x p t s : B) :
    cancelInnerMirror v x p t s = whiskerLeftEquivCounit s (whiskerRightEquivCounit (assocUnit t p x).symm v) := rfl

/-- **`cancelInnerMirror`, outer form** (hom; mirror of `cancelInner_hom_outer`): nothing left inside a `(tensorFun B).map₂ (𝟙 (𝟙 s) ×ₘ …)` slot. -/
theorem cancelInnerMirror_hom_outer (v x p t s : B) :
    (cancelInnerMirror v x p t s).hom = (whiskerLeftEquivCounit s (whiskerRightEquivCounit (assocUnit t p x).symm v)).hom := rfl

/-- **`rebracketPostBMirror` in normal form, outer** (mirror of `rebracketPostB_hom_normal_outer`: su's `rebracketPostBMirror_hom_normal` with
`cancelInnerMirror_hom_outer`): the unit-inverse of `a_{t,p,q⊗r}` under `(−) ⊗ U_v`, `U_s ⊗ (−)` as the whiskered letter
`whiskerLeftEquivCounit s (whiskerRightEquivCounit (assocUnit t p (q ⊗ r)).symm v)`, nothing left inside a `(tensorFun B).map₂ (𝟙 (𝟙 s) ×ₘ …)` slot. -/
theorem rebracketPostBMirror_hom_normal_outer (v r q p t s : B) :
    (rebracketPostBMirror v r q p t s).hom =
      𝟙 ((assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ≫ ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v) ≫ assoc s (t ⊗ (p ⊗ (q ⊗ r))) v ≫ (𝟙 s ⊗ₘ (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)) ≫ (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫ (𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫ assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ⊗≫
      (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ◁ (assocNat (𝟙 s) (assoc t p (q ⊗ r)) (𝟙 v)).hom ▷ ((𝟙 s ⊗ₘ (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)) ≫ (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫ (𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫ assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ⊗≫
      (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ◁ assoc s ((t ⊗ p) ⊗ (q ⊗ r)) v ◁ ((whiskerLeftEquivCounit s (whiskerRightEquivCounit (assocUnit t p (q ⊗ r)).symm v)).hom) ▷ ((𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫ (𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫ assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ⊗≫
      (pentagonator s (t ⊗ p) (q ⊗ r) v).hom ▷ ((𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫ assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ⊗≫
      assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v ◁ ((assocNat (𝟙 s) (𝟙 (t ⊗ p)) (assoc q r v)).inv ≫ (tensorIdLeft s (t ⊗ p) (assoc q r v)).hom ▷ assoc s (t ⊗ p) (q ⊗ (r ⊗ v))) ▷ ((𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫ assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ⊗≫
      assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v ◁ (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v) ◁ assoc s (t ⊗ p) (q ⊗ (r ⊗ v)) ◁ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ◁ (assocInvNat (𝟙 s) (assoc t p q) (𝟙 (r ⊗ v))).hom ▷ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v)) ⊗≫
      assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v ◁ (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v) ◁ (𝟙 (assoc s (t ⊗ p) (q ⊗ (r ⊗ v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ assocInv s ((t ⊗ p) ⊗ q) (r ⊗ v)) ⊗≫ (assoc s (t ⊗ p) (q ⊗ (r ⊗ v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ assocInv s ((t ⊗ p) ⊗ q) (r ⊗ v)) ◁ (whiskerRightEquivCounit (assocCounit s (t ⊗ p) q) (r ⊗ v)).inv ⊗≫ (assoc s (t ⊗ p) (q ⊗ (r ⊗ v)) ◁ (pentRev s (t ⊗ p) q (r ⊗ v)).hom) ▷ (assoc s (t ⊗ p) q ⊗ₘ 𝟙 (r ⊗ v)) ⊗≫ (assocUnit s (t ⊗ p) (q ⊗ (r ⊗ v))).inv ▷ assocInv (s ⊗ (t ⊗ p)) q (r ⊗ v) ▷ (assoc s (t ⊗ p) q ⊗ₘ 𝟙 (r ⊗ v)) ⊗≫ 𝟙 (assocInv (s ⊗ (t ⊗ p)) q (r ⊗ v) ≫ (assoc s (t ⊗ p) q ⊗ₘ 𝟙 (r ⊗ v)))) ▷ (((𝟙 s ⊗ₘ assoc t p q) ⊗ₘ 𝟙 (r ⊗ v)) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ⊗≫
      assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v ◁ (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v) ◁ assocInv (s ⊗ (t ⊗ p)) q (r ⊗ v) ◁ (tensorRightComp₃ (assoc s (t ⊗ p) q) (𝟙 s ⊗ₘ assoc t p q) (assocInv s t (p ⊗ q)) (r ⊗ v)).hom ⊗≫
      𝟙 (assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v ≫ (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v) ≫ assocInv (s ⊗ (t ⊗ p)) q (r ⊗ v) ≫ (assoc s (t ⊗ p) q ≫ (𝟙 s ⊗ₘ assoc t p q) ≫ assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) := by
  rw [rebracketPostBMirror_hom_normal]
  simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

end PushedRows

end Cattrace.MonoidalBicategory
