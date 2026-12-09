import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# The splits of two- and three-letter words in the slot `((−) ⊗ U_V) ⊗ U_W`, in tensorator letters

The mirror of G2 hand rightB's `SplitLLCell` (`Weak/ThreeBlockCells/SplitLLCell.lean`, md5 70964913) under the dictionary of
`def_shadow_functor_either_side` (`CANONICAL_FORMS.md` §5; rightB's notes on the upper eval_link, note 4): the slot
`U_W ⊗ (U_V ⊗ (−)) ↔ ((−) ⊗ U_V) ⊗ U_W`, `tensorLeft ↔ tensorRight`, `tensorLeftComp ↔ tensorRightComp`, `tensorLeftComp₃ ↔ tensorRightComp₃`,
`splitLL ↔ splitRR` (G4 hand SB's, `BoxMoveGenericCellsFlat`), the slot lift `𝟙 (𝟙 W) ×ₘ θ ↔ θ ×ₘ 𝟙 (𝟙 W)`, `map₂_fst_id_comp ↔ map₂_snd_id_comp`
(`SlotCellsComp3`); `wordSplitIso_two`/`wordSplitIso_three_hom` (`WordCell`) and the oplax `mapComp_naturality_right` are side-free (the
whiskering is `≫`-whiskering, not a tensor). For the upper evaluation link (`lem_three_block_openings_eval_link_upper`, the mirror of
`EVAL_LINK_PLAN.md` §5e (f), step (2)): the merges of `((a1 ⊗ U_R) ⊗ U_{R'}) ⊙ ((e₂ ⊗ U_R) ⊗ U_{R'})` and the splits of
`((l1 ⊙ l2 ⊙ E_ev) ⊗ U_R) ⊗ U_{R'}` are `splitRR R R' w` (`wordSplitIso` of the composite `(tensorRight R).comp (tensorRight R')`) at the two-
and three-letter words, written in `tensorRightComp` letters; with them the mirrored N3's inner part reads as `wordCell` of that composite
pseudofunctor. `compRR_map₂` is the composite's action on 2-cells. (The two-letter split in `strandMergeRR` letters is
`SortBotLevelsBoxesClosing.splitRR_comp_of_hom`, the twin of `splitLL_comp_of_hom`; here it is in `tensorRightComp` letters, as the lower.)
Binder `MonoidalBicategoryWeak` (for `map₂_snd_id_comp`). G1 hand EE (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (V W : B)

/-- The composite `((−) ⊗ U_V) ⊗ U_W` on 2-cells. Mirror of `compLL_map₂` (`SplitLLCell` l. 27). -/
theorem compRR_map₂ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    ((tensorRight V).comp (tensorRight W)).map₂ θ =
      (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 V)) ×ₘ 𝟙 (𝟙 W)) := rfl

/-- The composite's tensorator at `f, g`: the outer `tensorRightComp _ _ W`, then `(tensorRightComp f g V) ⊗ U_W`. Mirror of
`compLL_mapComp_inv` (`SplitLLCell` l. 32). -/
theorem compRR_mapComp_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((tensorRight V).comp (tensorRight W)).mapComp f g).inv =
      (tensorRightComp (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) W).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 W)) := by
  rw [Pseudofunctor.comp_mapComp]
  erw [Iso.trans_inv]
  simp only [tensorRight_mapComp_eq, Iso.symm_inv]
  rfl

/-- Mirror of `compLL_mapComp_hom` (`SplitLLCell` l. 41). -/
theorem compRR_mapComp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((tensorRight V).comp (tensorRight W)).mapComp f g).hom =
      (tensorFun B).map₂ ((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) W).inv := by
  rw [Pseudofunctor.comp_mapComp]
  erw [Iso.trans_hom]
  simp only [tensorRight_mapComp_eq, Iso.symm_hom]
  rfl

/-- The merge of a two-letter word in the slot `((−) ⊗ U_V) ⊗ U_W`: the mirror of N3's J1a then J1b. Mirror of `splitLL_two_inv`
(`SplitLLCell` l. 50). -/
theorem splitRR_two_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (splitRR V W (.comp (.of f) (.of g))).inv =
      (tensorRightComp (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) W).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g V).hom ×ₘ 𝟙 (𝟙 W)) := by
  show (wordSplitIso ((tensorRight V).comp (tensorRight W)) (.comp (.of f) (.of g))).inv = _
  rw [wordSplitIso_two, compRR_mapComp_inv]

/-- Mirror of `splitLL_two_hom` (`SplitLLCell` l. 56). -/
theorem splitRR_two_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (splitRR V W (.comp (.of f) (.of g))).hom =
      (tensorFun B).map₂ ((tensorRightComp f g V).inv ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) W).inv := by
  show (wordSplitIso ((tensorRight V).comp (tensorRight W)) (.comp (.of f) (.of g))).hom = _
  rw [wordSplitIso_two, compRR_mapComp_hom]

/-- The split of a right-nested three-letter word in the slot `((−) ⊗ U_V) ⊗ U_W`: the mirror of N3's J3a (`tensorRightComp₃ _ _ _ V⁻¹ ⊗ U_W`)
then J3b (`tensorRightComp₃ _ _ _ W⁻¹`); the inner constraint passes the outer by the tensorator's naturality (`mapComp_naturality_right`).
Mirror of `splitLL_three_hom` (`SplitLLCell` l. 64). -/
theorem splitRR_three_hom {X Y Z T : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    (splitRR V W (.comp (.of f) (.comp (.of g) (.of h)))).hom =
      (tensorFun B).map₂ ((tensorRightComp₃ f g h V).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp₃ (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) (h ⊗ₘ 𝟙 V) W).inv := by
  show (wordSplitIso ((tensorRight V).comp (tensorRight W)) (.comp (.of f) (.comp (.of g) (.of h)))).hom = _
  rw [wordSplitIso_three_hom, compRR_mapComp_hom, compRR_mapComp_hom]
  have nat : (tensorFun B).map₂ (((f ⊗ₘ 𝟙 V) ◁ (tensorRightComp g h V).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (f ⊗ₘ 𝟙 V) ((g ⊗ₘ 𝟙 V) ≫ (h ⊗ₘ 𝟙 V)) W).inv =
    (tensorRightComp (f ⊗ₘ 𝟙 V) ((g ≫ h) ⊗ₘ 𝟙 V) W).inv ≫
      ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorRightComp g h V).inv ×ₘ 𝟙 (𝟙 W)) := by
    have h0 := (tensorRight W).toOplax.mapComp_naturality_right (f ⊗ₘ 𝟙 V) (tensorRightComp g h V).inv
    dsimp only [Pseudofunctor.toOplax] at h0
    rw [tensorRight_mapComp_eq, tensorRight_mapComp_eq] at h0
    simp only [Iso.symm_hom, tensorRight_map₂, tensorRight_map] at h0
    exact h0
  simp only [tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv]
  change ((tensorFun B).map₂ ((tensorRightComp f (g ≫ h) V).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (f ⊗ₘ 𝟙 V) ((g ≫ h) ⊗ₘ 𝟙 V) W).inv) ≫
      ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((tensorRightComp g h V).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (g ⊗ₘ 𝟙 V) (h ⊗ₘ 𝟙 V) W).inv) =
    (tensorFun B).map₂ (((tensorRightComp f (g ≫ h) V).inv ≫ (f ⊗ₘ 𝟙 V) ◁ (tensorRightComp g h V).inv) ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (f ⊗ₘ 𝟙 V) ((g ⊗ₘ 𝟙 V) ≫ (h ⊗ₘ 𝟙 V)) W).inv ≫
        ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (tensorRightComp (g ⊗ₘ 𝟙 V) (h ⊗ₘ 𝟙 V) W).inv
  rw [map₂_snd_id_comp]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [reassoc_of% nat]

end Cattrace.MonoidalBicategory
