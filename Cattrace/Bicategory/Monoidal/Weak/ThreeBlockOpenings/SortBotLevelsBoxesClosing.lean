import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesWords
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural

/-!
# The Boxes identity (H-C), part 3: the carried closing passing a letter

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj; BOXES_WORDS.md §2, the sub-identity "closing vs tail").
`closePass3 e g W`: the three cells `R`, `U ⊗ E`, `a` of the carried closing at `X` pass the letter `g : X ⟶ Y` at the strand `W`
(`k9Gen g W`, `k10Gen e g W`, `k11Gen S' S g W`; `boxPastCloseGen` is the instance at `f'`, `boxQGen`'s `Q`-cells the instance for the
`P`-closing at `Q`); `closingPass e g W` adds the fourth cell `k12Gen S' S g W` (`a•` passes `g`): `carriedCloseGen X ⊙ (g ⊗ 1) ≅
((g ⊗ 1_{S'}) ⊗ 1_{S⊗W}) ⊙ carriedCloseGen Y`. `closingPass_flat`: at a bracketed word `w`, the four rows of letter cells (hb's (α),
row-major) are `closingPass e w.eval W` conjugated by the kit's splits (`k9Gen_eval_hom`, …, the `splitRR` glue cancelling between rows).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Pass

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) {X Y : B} (g : X ⟶ Y) (W : B)

/-- The three cells `R_X`, `U_X ⊗ E`, `a_{X,S',S}` of the carried closing pass the letter `g` at the strand `W`
(`k9Gen`, `k10Gen E`, `k11Gen S' S` at `g`; `LowerLevels.boxPastClose` is the instance at `f'`). -/
def closePass3 :
    (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W) ≅
      (((g ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc X S' S ⊗ₘ 𝟙 W) (whiskerLeftIso ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) (k9Gen g W)) ≪⊗≫
    whiskerLeftIso (assoc X S' S ⊗ₘ 𝟙 W) (whiskerRightIso (k10Gen eS g W) (runit Y ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerRightIso (k11Gen S' S g W) (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ≪⊗≫
    Iso.refl _

/-- The carried closing at `X` passes the letter `g` at the strand `W`: `closePass3`, then `a•_{X⊗S',S,W}` passes `(g ⊗ 1_{S'}) ⊗ 1_S`
(`k12Gen S' S g W`). -/
def closingPass : carriedCloseGen eS X W ≫ (g ⊗ₘ 𝟙 W) ≅ ((g ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Y W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ S') S W) (closePass3 eS g W) ≪⊗≫
    whiskerRightIso (k12Gen S' S g W) ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ≪⊗≫
    Iso.refl _

end Pass

section Bridges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `boxPastCloseGen` is `closePass3` at `f' = blockCloseGen eP R`. -/
theorem boxPastCloseGen_eq_closePass3 {S S' P P' R R' : B} (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) :
    boxPastCloseGen eS eP R R' = closePass3 eS (blockCloseGen eP R) R' := rfl

end Bridges

section Flat

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) {X Y : B} (w : Word X Y) (W : B)

set_option maxHeartbeats 1600000 in
/-- **The closing passes a bracketed word, row by row.** The four rows of letter cells at the factors of `w` — `k9Gen` at each factor
(`k9FlatB`), then `k10Gen eS`, `k11Gen S' S`, `k12Gen S' S` — equal `closingPass eS w.eval W` conjugated by the kit's splits: the split
of `w.eval ⊗ 1_W` into its letters in front, the split of `(w.eval ⊗ 1_{S'}) ⊗ 1_{S⊗W}` behind (`k9Gen_eval_hom` … `k12Gen_eval_hom`;
the intermediate `splitRR` cancel between the rows). -/
theorem closingPass_flat :
    𝟙 _ ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9FlatB W w).inv)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10FlatB eS w W).inv ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11FlatB S' S w W).inv ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
      (k12FlatB S' S w W).inv ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫
      𝟙 (wordRR S' (S ⊗ W) w ≫ carriedCloseGen eS Y W) =
    𝟙 (carriedCloseGen eS X W ≫ wordR W w) ⊗≫
      carriedCloseGen eS X W ◁ (splitRight W w).inv ⊗≫
      (closingPass eS w.eval W).hom ⊗≫
      (splitRR S' (S ⊗ W) w).hom ▷ carriedCloseGen eS Y W ⊗≫
      𝟙 _ := by
  simp only [closingPass, closePass3, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id]
  rw [k9Gen_eval_hom, k10Gen_eval_hom, k11Gen_eval_hom, k12Gen_eval_hom]
  symm
  calc _ = 𝟙 (carriedCloseGen eS X W ≫ wordR W w) ⊗≫
        carriedCloseGen eS X W ◁ ((splitRight W w).inv ≫ (splitRight W w).hom) ⊗≫
        assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9FlatB W w).inv)) ⊗≫
        (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W)) ◁ (((splitRR (unitObj B) W w).inv ≫ (splitRR (unitObj B) W w).hom) ▷ (runit Y ⊗ₘ 𝟙 W)) ⊗≫
        assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10FlatB eS w W).inv ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
        (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W)) ◁ (((splitRR (S' ⊗ S) W w).inv ≫ (splitRR (S' ⊗ S) W w).hom) ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
        assocInv (X ⊗ S') S W ◁ ((k11FlatB S' S w W).inv ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
        assocInv (X ⊗ S') S W ◁ (((splitRRR S' S W w).inv ≫ (splitRRR S' S W w).hom) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
        (k12FlatB S' S w W).inv ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫
        ((splitRR S' (S ⊗ W) w).inv ≫ (splitRR S' (S ⊗ W) w).hom) ▷ carriedCloseGen eS Y W ⊗≫
        𝟙 (wordRR S' (S ⊗ W) w ≫ carriedCloseGen eS Y W) := by
          bicategory
    _ = _ := by
          simp only [Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]
          bicategory

end Flat

section Natural

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) {X Y : B} {g g' : X ⟶ Y} (θ : g ⟶ g') (W : B)

/-- **The closing's passage is natural in the letter** (the cube): a 2-cell `θ : g ⟶ g'` whiskered before `closingPass eS g' W` equals
`closingPass eS g W` followed by `θ` at the level `(− ⊗ 1_{S'}) ⊗ 1_{S⊗W}` — `k9Gen_natural`, `k10Gen_natural`, `k11Gen_natural`, `k12Gen_natural`
pasted. -/
theorem closingPass_natural :
    carriedCloseGen eS X W ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (closingPass eS g' W).hom =
      (closingPass eS g W).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 S') : (g ×ₘ 𝟙 S') ⟶ (g' ×ₘ 𝟙 S'))) ×ₘ 𝟙 (𝟙 (S ⊗ W))) ▷ carriedCloseGen eS Y W := by
  simp only [closingPass, closePass3, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((runit X ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (k9Gen g' W).hom))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g' W).hom ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g' W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          (k12Gen S' S g' W).hom ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g W).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ×ₘ 𝟙 (𝟙 W)) ▷ (runit Y ⊗ₘ 𝟙 W)))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g' W).hom ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g' W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          (k12Gen S' S g' W).hom ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            rw [k9Gen_natural]
    _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9Gen g W).hom)) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ×ₘ 𝟙 (𝟙 W)) ≫ (k10Gen eS g' W).hom) ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g' W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          (k12Gen S' S g' W).hom ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9Gen g W).hom)) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((k10Gen eS g W).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (S' ⊗ S))) ×ₘ 𝟙 (𝟙 W)) ▷ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W)) ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g' W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          (k12Gen S' S g' W).hom ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            rw [k10Gen_natural]
    _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9Gen g W).hom)) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g W).hom ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ (((assoc X S' S ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (S' ⊗ S))) ×ₘ 𝟙 (𝟙 W)) ≫ (k11Gen S' S g' W).hom) ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          (k12Gen S' S g' W).hom ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9Gen g W).hom)) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g W).hom ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ (((k11Gen S' S g W).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 S') : (g ×ₘ 𝟙 S') ⟶ (g' ×ₘ 𝟙 S'))) ×ₘ 𝟙 (𝟙 S)) ×ₘ 𝟙 (𝟙 W)) ▷ (assoc Y S' S ⊗ₘ 𝟙 W)) ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          (k12Gen S' S g' W).hom ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            rw [k11Gen_natural]
    _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9Gen g W).hom)) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g W).hom ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          (assocInv (X ⊗ S') S W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 S') : (g ×ₘ 𝟙 S') ⟶ (g' ×ₘ 𝟙 S'))) ×ₘ 𝟙 (𝟙 S)) ×ₘ 𝟙 (𝟙 W)) ≫ (k12Gen S' S g' W).hom) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫ assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9Gen g W).hom)) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g W).hom ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
          ((k12Gen S' S g W).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 S') : (g ×ₘ 𝟙 S') ⟶ (g' ×ₘ 𝟙 S'))) ×ₘ 𝟙 (𝟙 (S ⊗ W))) ▷ assocInv (Y ⊗ S') S W) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
            rw [k12Gen_natural]
    _ = _ := by
            bicategory

end Natural

section Two

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B)

/-- The eight letter cells at the two letters `g₁`, `g₂`, row-major (`R` past both, then `U ⊗ E`, `a`, `a•`), regrouped letter by
letter: `closingPass eS g₁ W` then `closingPass eS g₂ W` (six exchanges of cells on disjoint factors). -/
theorem closingPass_two :
    𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (((g₁ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ (((g₂ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((g₂ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      (k12Gen S' S g₁ W).hom ▷ ((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) =
    𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      (closingPass eS g₁ W).hom ▷ (g₂ ⊗ₘ 𝟙 W) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g₂ W).hom ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
  calc _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ ((g₁ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W))) ◁ ((k9Gen g₂ W).hom) ≫ (assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom))) ▷ (((g₂ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((g₂ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      (k12Gen S' S g₁ W).hom ▷ ((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          bicategory
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      ((assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom))) ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ≫ (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ (((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W))) ◁ ((k9Gen g₂ W).hom)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((g₂ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      (k12Gen S' S g₁ W).hom ▷ ((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ ((assoc X S' S ⊗ₘ 𝟙 W) ≫ ((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W))) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))) ≫ (assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom)) ▷ ((((g₂ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W)) ≫ ((runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      (k12Gen S' S g₁ W).hom ▷ ((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          bicategory
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      ((assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom)) ▷ ((((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ ((g₂ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ≫ ((runit Z ⊗ₘ 𝟙 W))) ≫ (assocInv (X ⊗ S') S W ≫ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Y S' S ⊗ₘ 𝟙 W))) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      (k12Gen S' S g₁ W).hom ▷ ((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ ((assoc X S' S ⊗ₘ 𝟙 W) ≫ ((g₁ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W))) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)) ≫ (assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom)) ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (((g₂ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      (k12Gen S' S g₁ W).hom ▷ ((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          bicategory
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      ((assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom)) ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ≫ (assocInv (X ⊗ S') S W ≫ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Y S' S ⊗ₘ 𝟙 W))) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      (k12Gen S' S g₁ W).hom ▷ ((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ≫ ((k12Gen S' S g₁ W).hom) ▷ (((((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ≫ (assoc Z S' S ⊗ₘ 𝟙 W)) ≫ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          bicategory
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      (((k12Gen S' S g₁ W).hom) ▷ (((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((g₂ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W)) ≫ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ≫ (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Y ⊗ S') S W) ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W)))) ≫ ((k12Gen S' S g₁ W).hom) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((((g₂ ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W)) ≫ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (assocInv (Y ⊗ S') S W ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          bicategory
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      (((k12Gen S' S g₁ W).hom) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ ((g₂ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W)) ≫ ((runit Z ⊗ₘ 𝟙 W)))) ≫ (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Y ⊗ S') S W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (assocInv (Y ⊗ S') S W ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 W)) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom))) ≫ ((k12Gen S' S g₁ W).hom) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (((g₂ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (assocInv (Y ⊗ S') S W ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (assocInv (Y ⊗ S') S W ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          bicategory
    _ = 𝟙 (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit X ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₁ W).hom ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((k11Gen S' S g₁ W).hom ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ⊗≫
      (((k12Gen S' S g₁ W).hom) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ ((runit Y ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W))) ≫ (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Y ⊗ S') S W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ((k9Gen g₂ W).hom)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (assocInv (Y ⊗ S') S W ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ ((k10Gen eS g₂ W).hom ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (assocInv (Y ⊗ S') S W ◁ ((k11Gen S' S g₂ W).hom ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ ((k12Gen S' S g₂ W).hom ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ assocInv (Z ⊗ S') S W ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) := by
          rw [whisker_exchange]
    _ = _ := by
          simp only [closingPass, closePass3, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
            Category.id_comp, Category.comp_id]
          bicategory

end Two

section TwoBlocks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) {X Y Z W : B}
variable {l₀ : X ⊗ W ⟶ Y ⊗ W} {l₁ : (X ⊗ unitObj B) ⊗ W ⟶ (Y ⊗ unitObj B) ⊗ W} {l₂ : (X ⊗ (S' ⊗ S)) ⊗ W ⟶ (Y ⊗ (S' ⊗ S)) ⊗ W}
  {l₃ : ((X ⊗ S') ⊗ S) ⊗ W ⟶ ((Y ⊗ S') ⊗ S) ⊗ W} {l₄ : (X ⊗ S') ⊗ (S ⊗ W) ⟶ (Y ⊗ S') ⊗ (S ⊗ W)}
variable {m₀ : Y ⊗ W ⟶ Z ⊗ W} {m₁ : (Y ⊗ unitObj B) ⊗ W ⟶ (Z ⊗ unitObj B) ⊗ W} {m₂ : (Y ⊗ (S' ⊗ S)) ⊗ W ⟶ (Z ⊗ (S' ⊗ S)) ⊗ W}
  {m₃ : ((Y ⊗ S') ⊗ S) ⊗ W ⟶ ((Z ⊗ S') ⊗ S) ⊗ W} {m₄ : (Y ⊗ S') ⊗ (S ⊗ W) ⟶ (Z ⊗ S') ⊗ (S ⊗ W)}
variable (ρ₁ : (runit X ⊗ₘ 𝟙 W) ≫ l₀ ⟶ l₁ ≫ (runit Y ⊗ₘ 𝟙 W)) (ρ₂ : ((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ l₁ ⟶ l₂ ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W))
  (ρ₃ : (assoc X S' S ⊗ₘ 𝟙 W) ≫ l₂ ⟶ l₃ ≫ (assoc Y S' S ⊗ₘ 𝟙 W)) (ρ₄ : assocInv (X ⊗ S') S W ≫ l₃ ⟶ l₄ ≫ assocInv (Y ⊗ S') S W)
variable (σ₁ : (runit Y ⊗ₘ 𝟙 W) ≫ m₀ ⟶ m₁ ≫ (runit Z ⊗ₘ 𝟙 W)) (σ₂ : ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ m₁ ⟶ m₂ ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W))
  (σ₃ : (assoc Y S' S ⊗ₘ 𝟙 W) ≫ m₂ ⟶ m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W)) (σ₄ : assocInv (Y ⊗ S') S W ≫ m₃ ⟶ m₄ ≫ assocInv (Z ⊗ S') S W)

/-- **Two blocks, row-major = block-major**: the four closing rows (`R`, `U ⊗ E`, `a`, `a•`) each passing two consecutive blocks
`l` (`X → Y`) and `m` (`Y → Z`) by generic row cells `ρᵢ`, `σᵢ`, pasted row by row, equal the four rows at `l` followed by the four rows
at `m` (six exchanges of cells on disjoint factors; `closingPass_two` is the instance at two letters). -/
theorem closingRows_two_blocks :
    𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (l₁ ◁ (σ₁)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ (m₁ ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (l₂ ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (m₂ ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ρ₄ ▷ (m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) =
    𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      (𝟙 (carriedCloseGen eS X W ≫ l₀) ⊗≫
        assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ ρ₁)) ⊗≫
        assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
        assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
        ρ₄ ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫
        𝟙 (l₄ ≫ carriedCloseGen eS Y W)) ▷ m₀ ⊗≫
      l₄ ◁ (𝟙 (carriedCloseGen eS Y W ≫ m₀) ⊗≫
        assocInv (Y ⊗ S') S W ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ σ₁)) ⊗≫
        assocInv (Y ⊗ S') S W ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
        assocInv (Y ⊗ S') S W ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
        σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
        𝟙 (m₄ ≫ carriedCloseGen eS Z W)) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
  calc _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ l₁)) ◁ (σ₁) ≫ (assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂))) ▷ (m₁ ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (l₂ ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (m₂ ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ρ₄ ▷ (m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      ((assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂))) ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀) ≫ (assocInv (X ⊗ S') S W ≫ (assoc X S' S ⊗ₘ 𝟙 W) ≫ (l₂ ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W))) ◁ (σ₁)) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (l₂ ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (m₂ ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ρ₄ ▷ (m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (l₂ ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ ((assoc X S' S ⊗ₘ 𝟙 W) ≫ l₂)) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))) ≫ (assocInv (X ⊗ S') S W ◁ (ρ₃)) ▷ ((m₂ ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W)) ≫ ((runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ρ₄ ▷ (m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (l₂ ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)))) ⊗≫
      ((assocInv (X ⊗ S') S W ◁ (ρ₃)) ▷ ((((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ m₁) ≫ ((runit Z ⊗ₘ 𝟙 W))) ≫ (assocInv (X ⊗ S') S W ≫ (l₃ ≫ (assoc Y S' S ⊗ₘ 𝟙 W))) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ρ₄ ▷ (m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ ((assoc X S' S ⊗ₘ 𝟙 W) ≫ l₂)) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)) ≫ (assocInv (X ⊗ S') S W ◁ (ρ₃)) ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (m₁ ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ρ₄ ▷ (m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      ((assocInv (X ⊗ S') S W ◁ (ρ₃)) ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ≫ (assocInv (X ⊗ S') S W ≫ (l₃ ≫ (assoc Y S' S ⊗ₘ 𝟙 W))) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      ρ₄ ▷ (m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ l₃) ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ≫ (ρ₄) ▷ ((m₃ ≫ (assoc Z S' S ⊗ₘ 𝟙 W)) ≫ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      ((ρ₄) ▷ (((assoc Y S' S ⊗ₘ 𝟙 W) ≫ m₂) ≫ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ≫ (l₄ ≫ assocInv (Y ⊗ S') S W) ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)))) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ l₃) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W)))) ≫ (ρ₄) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((m₂ ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W)) ≫ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      l₄ ◁ (assocInv (Y ⊗ S') S W ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ⊗≫
      assocInv (X ⊗ S') S W ◁ (l₃ ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)))) ⊗≫
      ((ρ₄) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ m₁) ≫ ((runit Z ⊗ₘ 𝟙 W)))) ≫ (l₄ ≫ assocInv (Y ⊗ S') S W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      l₄ ◁ (assocInv (Y ⊗ S') S W ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ⊗≫
      ((assocInv (X ⊗ S') S W ≫ l₃) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁))) ≫ (ρ₄) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (m₁ ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      l₄ ◁ (assocInv (Y ⊗ S') S W ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      l₄ ◁ (assocInv (Y ⊗ S') S W ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ l₀ ≫ m₀) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (ρ₁ ▷ (m₀)))) ⊗≫
      assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (ρ₂ ▷ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀))) ⊗≫
      assocInv (X ⊗ S') S W ◁ (ρ₃ ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ⊗≫
      ((ρ₄) ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ ((runit Y ⊗ₘ 𝟙 W) ≫ m₀)) ≫ (l₄ ≫ assocInv (Y ⊗ S') S W) ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (σ₁)))) ⊗≫
      l₄ ◁ (assocInv (Y ⊗ S') S W ◁ ((assoc Y S' S ⊗ₘ 𝟙 W) ◁ (σ₂ ▷ ((runit Z ⊗ₘ 𝟙 W))))) ⊗≫
      l₄ ◁ (assocInv (Y ⊗ S') S W ◁ (σ₃ ▷ (((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W)))) ⊗≫
      l₄ ◁ (σ₄ ▷ ((assoc Z S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Z ⊗ₘ 𝟙 W))) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGen eS Z W) := by
          rw [whisker_exchange]
    _ = _ := by
          bicategory

end TwoBlocks

section WordCells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

@[simp] theorem wordRR_of (V W : B) {X Y : B} (f : X ⟶ Y) : wordRR V W (.of f) = (f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W := rfl
@[simp] theorem wordRR_comp (V W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    wordRR V W (.comp w₁ w₂) = wordRR V W w₁ ≫ wordRR V W w₂ := rfl
@[simp] theorem wordRRR_of (A' A W : B) {X Y : B} (f : X ⟶ Y) : wordRRR A' A W (.of f) = ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W := rfl
@[simp] theorem wordRRR_comp (A' A W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    wordRRR A' A W (.comp w₁ w₂) = wordRRR A' A W w₁ ≫ wordRRR A' A W w₂ := rfl

/-- The merge of two consecutive boxes at the level `(− ⊗ 𝟙 V) ⊗ 𝟙 W`: the tensorator at `W`, then the slot lift of the tensorator at
`V` (the inverse of `((tensorRight V).comp (tensorRight W)).mapComp g₁ g₂`, `splitRR_comp_of_hom`). -/
def strandMergeRR {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (V W : B) :
    ((g₁ ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((g₂ ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≅ ((g₁ ≫ g₂) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W :=
  tensorRightComp (g₁ ⊗ₘ 𝟙 V) (g₂ ⊗ₘ 𝟙 V) W ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp g₁ g₂ V) (Iso.refl (𝟙 W)))

/-- The split of a two-letter word along `− ⊗ 𝟙 W`, inverted, is the tensorator. -/
theorem splitRight_comp_of_inv {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (splitRight W (.comp (.of g₁) (.of g₂))).inv = (tensorRightComp g₁ g₂ W).hom := by
  simp only [splitRight, wordSplitIso_comp, wordSplitIso_of, Word.eval_of, wordSplit_of, Iso.trans_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.refl_inv, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  rw [tensorRight_mapComp_eq]
  rfl

/-- The split of a two-letter word along `(− ⊗ 𝟙 V) ⊗ 𝟙 W` is the inverse of `strandMergeRR`. -/
theorem splitRR_comp_of_hom {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (V W : B) :
    (splitRR V W (.comp (.of g₁) (.of g₂))).hom = (strandMergeRR g₁ g₂ V W).inv := by
  simp only [splitRR, wordSplitIso_comp, wordSplitIso_of, Word.eval_of, wordSplit_of, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.comp_id]
  rfl

variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) (W : B)

theorem k9FlatB_of_inv {X Y : B} (f : X ⟶ Y) : (k9FlatB W (.of f)).inv = (k9Gen f W).hom := rfl
theorem k10FlatB_of_inv {X Y : B} (f : X ⟶ Y) : (k10FlatB eS (.of f) W).inv = (k10Gen eS f W).hom := rfl
theorem k11FlatB_of_inv {X Y : B} (f : X ⟶ Y) : (k11FlatB S' S (.of f) W).inv = (k11Gen S' S f W).hom := rfl
theorem k12FlatB_of_inv {X Y : B} (f : X ⟶ Y) : (k12FlatB S' S (.of f) W).inv = (k12Gen S' S f W).hom := rfl

/-- A flattened row at a node, inverted: the row at the first half, then the row at the second half (`CompCells.flatIso_comp`). -/
theorem k9FlatB_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k9FlatB W (.comp w₁ w₂)).inv =
      (α_ _ _ _).inv ≫ (k9FlatB W w₁).inv ▷ wordR W w₂ ≫ (α_ _ _ _).hom ≫ wordRR (unitObj B) W w₁ ◁ (k9FlatB W w₂).inv ≫
        (α_ _ _ _).inv := by
  simp only [k9FlatB, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

theorem k10FlatB_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k10FlatB eS (.comp w₁ w₂) W).inv =
      (α_ _ _ _).inv ≫ (k10FlatB eS w₁ W).inv ▷ wordRR (unitObj B) W w₂ ≫ (α_ _ _ _).hom ≫
        wordRR (S' ⊗ S) W w₁ ◁ (k10FlatB eS w₂ W).inv ≫ (α_ _ _ _).inv := by
  simp only [k10FlatB, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

theorem k11FlatB_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k11FlatB S' S (.comp w₁ w₂) W).inv =
      (α_ _ _ _).inv ≫ (k11FlatB S' S w₁ W).inv ▷ wordRR (S' ⊗ S) W w₂ ≫ (α_ _ _ _).hom ≫
        wordRRR S' S W w₁ ◁ (k11FlatB S' S w₂ W).inv ≫ (α_ _ _ _).inv := by
  simp only [k11FlatB, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

theorem k12FlatB_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k12FlatB S' S (.comp w₁ w₂) W).inv =
      (α_ _ _ _).inv ≫ (k12FlatB S' S w₁ W).inv ▷ wordRRR S' S W w₂ ≫ (α_ _ _ _).hom ≫
        wordRR S' (S ⊗ W) w₁ ◁ (k12FlatB S' S w₂ W).inv ≫ (α_ _ _ _).inv := by
  simp only [k12FlatB, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

end WordCells

section Rows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) (W : B)

/-- The four closing rows at a bracketed word `w` (the left-hand side of `closingPass_flat`): `R` passes every factor, then `U ⊗ E`,
then `a`, then `a•`. -/
def closingRows {X Y : B} (w : Word X Y) :
    carriedCloseGen eS X W ≫ wordR W w ⟶ wordRR S' (S ⊗ W) w ≫ carriedCloseGen eS Y W :=
  𝟙 _ ⊗≫
    assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ (((𝟙 X ⊗ₘ eS) ⊗ₘ 𝟙 W) ◁ (k9FlatB W w).inv)) ⊗≫
    assocInv (X ⊗ S') S W ◁ ((assoc X S' S ⊗ₘ 𝟙 W) ◁ ((k10FlatB eS w W).inv ▷ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
    assocInv (X ⊗ S') S W ◁ ((k11FlatB S' S w W).inv ▷ (((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))) ⊗≫
    (k12FlatB S' S w W).inv ▷ ((assoc Y S' S ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ eS) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) ⊗≫
    𝟙 (wordRR S' (S ⊗ W) w ≫ carriedCloseGen eS Y W)

/-- `closingPass_flat` for `closingRows`. -/
theorem closingRows_eq_flat {X Y : B} (w : Word X Y) :
    closingRows eS W w =
      𝟙 (carriedCloseGen eS X W ≫ wordR W w) ⊗≫
        carriedCloseGen eS X W ◁ (splitRight W w).inv ⊗≫
        (closingPass eS w.eval W).hom ⊗≫
        (splitRR S' (S ⊗ W) w).hom ▷ carriedCloseGen eS Y W ⊗≫
        𝟙 _ :=
  closingPass_flat eS w W

/-- The rows at one letter are `closingPass`. -/
theorem closingRows_of {X Y : B} (f : X ⟶ Y) : closingRows eS W (.of f) = (closingPass eS f W).hom := by
  simp only [closingRows, k9FlatB_of_inv, k10FlatB_of_inv, k11FlatB_of_inv, k12FlatB_of_inv, closingPass, closePass3,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  dsimp only [wordR, wordRR, wordRRR, wordSplit_of, tensorRight_map, Pseudofunctor.comp_map]
  bicategory

/-- The rows at a node: the rows at the first half, then the rows at the second half (`closingRows_two_blocks`). -/
theorem closingRows_comp {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    closingRows eS W (.comp w₁ w₂) =
      (α_ (carriedCloseGen eS X W) (wordR W w₁) (wordR W w₂)).inv ≫ closingRows eS W w₁ ▷ wordR W w₂ ≫ (α_ _ _ _).hom ≫
        wordRR S' (S ⊗ W) w₁ ◁ closingRows eS W w₂ ≫ (α_ _ _ _).inv := by
  have h := closingRows_two_blocks eS (k9FlatB W w₁).inv (k10FlatB eS w₁ W).inv (k11FlatB S' S w₁ W).inv (k12FlatB S' S w₁ W).inv
    (k9FlatB W w₂).inv (k10FlatB eS w₂ W).inv (k11FlatB S' S w₂ W).inv (k12FlatB S' S w₂ W).inv
  simp only [closingRows, k9FlatB_comp_inv, k10FlatB_comp_inv, k11FlatB_comp_inv, k12FlatB_comp_inv]
  dsimp only [wordR, wordRR, wordRRR, wordSplit_comp] at h ⊢
  refine Eq.trans ?_ (Eq.trans h ?_)
  · bicategory
  · bicategory

/-- `closingPass` letter by letter along a bracketed word: `closingPass` at a letter, and at a node the two halves pasted. -/
def cpWord : ∀ {X Y : B} (w : Word X Y),
    carriedCloseGen eS X W ≫ wordR W w ⟶ wordRR S' (S ⊗ W) w ≫ carriedCloseGen eS Y W
  | _, _, .of f => (closingPass eS f W).hom
  | _, _, .comp w₁ w₂ =>
      (α_ (carriedCloseGen eS _ W) (wordR W w₁) (wordR W w₂)).inv ≫ cpWord w₁ ▷ wordR W w₂ ≫ (α_ _ _ _).hom ≫
        wordRR S' (S ⊗ W) w₁ ◁ cpWord w₂ ≫ (α_ _ _ _).inv

/-- **The closing rows are letterwise `closingPass`**: the row-major pasting of the four rows at `w` equals the letter-major one. -/
theorem closingRows_eq_cpWord : ∀ {X Y : B} (w : Word X Y), closingRows eS W w = cpWord eS W w
  | _, _, .of f => closingRows_of eS W f
  | _, _, .comp w₁ w₂ => by
      rw [closingRows_comp, closingRows_eq_cpWord w₁, closingRows_eq_cpWord w₂]
      rfl

/-- **`closingPass` at a composite letter**: the box split by the tensorator in front, `closingPass` at each letter, the boxes merged
behind (`strandMergeRR`). From `closingPass_flat` at the two-letter word and `closingRows_eq_cpWord`. -/
theorem closingPass_comp {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) :
    (closingPass eS (g₁ ≫ g₂) W).hom =
      𝟙 _ ⊗≫ carriedCloseGen eS X W ◁ (tensorRightComp g₁ g₂ W).inv ⊗≫
        (closingPass eS g₁ W).hom ▷ (g₂ ⊗ₘ 𝟙 W) ⊗≫
        ((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g₂ W).hom ⊗≫
        (strandMergeRR g₁ g₂ S' (S ⊗ W)).hom ▷ carriedCloseGen eS Z W ⊗≫ 𝟙 _ := by
  have h := closingRows_eq_flat eS W (.comp (.of g₁) (.of g₂))
  rw [closingRows_eq_cpWord, splitRight_comp_of_inv, splitRR_comp_of_hom] at h
  simp only [cpWord] at h
  dsimp only [Word.eval_comp, Word.eval_of, wordR_of, wordR_comp, wordRR_of, wordRR_comp] at h
  have h2 := congrArg (fun (t : carriedCloseGen eS X W ≫ (g₁ ⊗ₘ 𝟙 W) ≫ (g₂ ⊗ₘ 𝟙 W) ⟶
      (((g₁ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g₂ ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W))) ≫ carriedCloseGen eS Z W) =>
    𝟙 (carriedCloseGen eS X W ≫ ((g₁ ≫ g₂) ⊗ₘ 𝟙 W)) ⊗≫
    carriedCloseGen eS X W ◁ (tensorRightComp g₁ g₂ W).inv ⊗≫ t ⊗≫
    (strandMergeRR g₁ g₂ S' (S ⊗ W)).hom ▷ carriedCloseGen eS Z W ⊗≫
    𝟙 ((((g₁ ≫ g₂) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W)) h
  refine Eq.trans ?_ (Eq.trans h2.symm ?_)
  · calc _ = 𝟙 _ ⊗≫ carriedCloseGen eS X W ◁ ((tensorRightComp g₁ g₂ W).inv ≫ (tensorRightComp g₁ g₂ W).hom) ⊗≫
          (closingPass eS (g₁ ≫ g₂) W).hom ⊗≫
          ((strandMergeRR g₁ g₂ S' (S ⊗ W)).inv ≫ (strandMergeRR g₁ g₂ S' (S ⊗ W)).hom) ▷ carriedCloseGen eS Z W ⊗≫ 𝟙 _ := by
            simp only [Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]
            bicategory
      _ = _ := by bicategory
  · bicategory

end Rows

section Cube

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A 2-isomorphism `n : f ⊙ g ≅ f' ⊙ g'` lifted into the strand `(−) ⊗ 𝟙 W`: the tensorator, `⊗` applied to `(n, 1)`, the inverse
tensorator. `k9Gen`, `k10Gen`, `k11Gen` and hb's (γ) cells are instances (`k9Gen_eq_lift`, …). -/
def rightStrandLift {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W) ≅ (f' ⊗ₘ 𝟙 W) ≫ (g' ⊗ₘ 𝟙 W) :=
  tensorRightComp f g W ≪≫ (tensorFun B).map₂Iso (Iso.prod n (Iso.refl (𝟙 W))) ≪≫ (tensorRightComp f' g' W).symm

theorem k9Gen_eq_lift {X Y : B} (f : X ⟶ Y) (W : B) : k9Gen f W = rightStrandLift (runitNat f).symm W := rfl

theorem k10Gen_eq_lift {V V' : B} (E : V ⟶ V') {X Y : B} (f : X ⟶ Y) (W : B) :
    k10Gen E f W = rightStrandLift (blockInterchange f E) W := rfl

theorem k11Gen_eq_lift (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    k11Gen A' A f W =
      rightStrandLift (whiskerLeftIso (assoc X A' A) (tensorIdRight f A' A).symm ≪≫ (assocNat f (𝟙 A') (𝟙 A)).symm) W := rfl

theorem rightStrandLift_hom {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    (rightStrandLift n W).hom =
      (tensorRightComp f g W).hom ≫ (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp f' g' W).inv := by
  simp only [rightStrandLift, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- `⊗.map₂ ((c₁ ≫ c₂) ×ₘ 𝟙)` splits (the second component is `𝟙 ≫ 𝟙 = 𝟙`). -/
theorem map₂_prod_comp_id {Y Y' : B} {x y z : Y ⟶ Y'} (c₁ : x ⟶ y) (c₂ : y ⟶ z) (U : B) :
    (tensorFun B).map₂ (((c₁ ≫ c₂) ×ₘ 𝟙 (𝟙 U) : (x ×ₘ 𝟙 U) ⟶ (z ×ₘ 𝟙 U))) =
      (tensorFun B).map₂ ((c₁ ×ₘ 𝟙 (𝟙 U) : (x ×ₘ 𝟙 U) ⟶ (y ×ₘ 𝟙 U))) ≫
        (tensorFun B).map₂ ((c₂ ×ₘ 𝟙 (𝟙 U) : (y ×ₘ 𝟙 U) ⟶ (z ×ₘ 𝟙 U))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- The lift of a lift, through the merges `strandMergeRR`: `(n ⊗ 1_{S'}) ⊗ 1_{W}` read on the split boxes. -/
theorem rightStrandLift_two_hom {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g')
    (V W : B) :
    (rightStrandLift (rightStrandLift n V) W).hom =
      (strandMergeRR f g V W).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 V)) ×ₘ 𝟙 (𝟙 W)) ≫ (strandMergeRR f' g' V W).inv := by
  simp only [rightStrandLift, strandMergeRR, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [map₂_prod_comp_id, map₂_prod_comp_id]
  simp only [Category.assoc]

variable {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
  (n : f ≫ g ≅ f' ≫ g') (W : B)

/-- **The cube**: the closing passes two consecutive letters `f`, `g` and then a 2-isomorphism `n : f ⊙ g ≅ f' ⊙ g'` is applied at the
level `((−) ⊗ 1_{S'}) ⊗ 1_{S⊗W}`, equals `n` applied at the level `(−) ⊗ 1_W` first and the closing passing `f'`, `g'`
(`closingPass_natural` at `n`, `closingPass_comp` at both composites, the lifts read through the tensorators). -/
theorem closingPass_cube :
    𝟙 (carriedCloseGen eS X W ≫ (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W)) ⊗≫
      (closingPass eS f W).hom ▷ (g ⊗ₘ 𝟙 W) ⊗≫
      ((f ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g W).hom ⊗≫
      (rightStrandLift (rightStrandLift n S') (S ⊗ W)).hom ▷ carriedCloseGen eS Z W ⊗≫
      𝟙 (((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W) =
    𝟙 (carriedCloseGen eS X W ≫ (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W)) ⊗≫
      carriedCloseGen eS X W ◁ (rightStrandLift n W).hom ⊗≫
      (closingPass eS f' W).hom ▷ (g' ⊗ₘ 𝟙 W) ⊗≫
      ((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g' W).hom ⊗≫
      𝟙 (((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W) := by
  have hn := closingPass_natural eS n.hom W
  rw [closingPass_comp, closingPass_comp] at hn
  calc _ = 𝟙 (carriedCloseGen eS X W ≫ (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W)) ⊗≫
          carriedCloseGen eS X W ◁ ((tensorRightComp f g W).hom ≫ (tensorRightComp f g W).inv) ⊗≫
          (closingPass eS f W).hom ▷ (g ⊗ₘ 𝟙 W) ⊗≫
          ((f ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g W).hom ⊗≫
          ((strandMergeRR f g S' (S ⊗ W)).hom ≫
            (tensorFun B).map₂ ((tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 S')) ×ₘ 𝟙 (𝟙 (S ⊗ W))) ≫
            (strandMergeRR f' g' S' (S ⊗ W)).inv) ▷ carriedCloseGen eS Z W ⊗≫
          𝟙 (((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W) := by
          rw [rightStrandLift_two_hom, Iso.hom_inv_id, whiskerLeft_id]
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W)) ⊗≫
          carriedCloseGen eS X W ◁ (tensorRightComp f g W).hom ⊗≫
          ((𝟙 (carriedCloseGen eS X W ≫ ((f ≫ g) ⊗ₘ 𝟙 W)) ⊗≫ carriedCloseGen eS X W ◁ (tensorRightComp f g W).inv ⊗≫
            (closingPass eS f W).hom ▷ (g ⊗ₘ 𝟙 W) ⊗≫
            ((f ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g W).hom ⊗≫
            (strandMergeRR f g S' (S ⊗ W)).hom ▷ carriedCloseGen eS Z W ⊗≫
            𝟙 ((((f ≫ g) ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W)) ≫
            (tensorFun B).map₂ ((tensorFun B).map₂ ((n.hom ×ₘ 𝟙 (𝟙 S') : ((f ≫ g) ×ₘ 𝟙 S') ⟶ ((f' ≫ g') ×ₘ 𝟙 S'))) ×ₘ 𝟙 (𝟙 (S ⊗ W))) ▷
              carriedCloseGen eS Z W) ⊗≫
          (strandMergeRR f' g' S' (S ⊗ W)).inv ▷ carriedCloseGen eS Z W ⊗≫
          𝟙 (((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGen eS X W ≫ (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W)) ⊗≫
          carriedCloseGen eS X W ◁ (tensorRightComp f g W).hom ⊗≫
          (carriedCloseGen eS X W ◁ (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 W)) ≫
            (𝟙 (carriedCloseGen eS X W ≫ ((f' ≫ g') ⊗ₘ 𝟙 W)) ⊗≫ carriedCloseGen eS X W ◁ (tensorRightComp f' g' W).inv ⊗≫
            (closingPass eS f' W).hom ▷ (g' ⊗ₘ 𝟙 W) ⊗≫
            ((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g' W).hom ⊗≫
            (strandMergeRR f' g' S' (S ⊗ W)).hom ▷ carriedCloseGen eS Z W ⊗≫
            𝟙 ((((f' ≫ g') ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W))) ⊗≫
          (strandMergeRR f' g' S' (S ⊗ W)).inv ▷ carriedCloseGen eS Z W ⊗≫
          𝟙 (((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W) := by
          exact congrArg (fun (t : carriedCloseGen eS X W ≫ ((f ≫ g) ⊗ₘ 𝟙 W) ⟶
              (((f' ≫ g') ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W) =>
            𝟙 (carriedCloseGen eS X W ≫ (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W)) ⊗≫
              carriedCloseGen eS X W ◁ (tensorRightComp f g W).hom ⊗≫ t ⊗≫
              (strandMergeRR f' g' S' (S ⊗ W)).inv ▷ carriedCloseGen eS Z W ⊗≫
              𝟙 (((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W)) hn.symm
    _ = 𝟙 (carriedCloseGen eS X W ≫ (f ⊗ₘ 𝟙 W) ≫ (g ⊗ₘ 𝟙 W)) ⊗≫
          carriedCloseGen eS X W ◁
            ((tensorRightComp f g W).hom ≫ (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp f' g' W).inv) ⊗≫
          (closingPass eS f' W).hom ▷ (g' ⊗ₘ 𝟙 W) ⊗≫
          ((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ◁ (closingPass eS g' W).hom ⊗≫
          ((strandMergeRR f' g' S' (S ⊗ W)).hom ≫ (strandMergeRR f' g' S' (S ⊗ W)).inv) ▷ carriedCloseGen eS Z W ⊗≫
          𝟙 (((f' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ ((g' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 (S ⊗ W)) ≫ carriedCloseGen eS Z W) := by
          bicategory
    _ = _ := by
          rw [← rightStrandLift_hom, Iso.hom_inv_id, id_whiskerRight]
          bicategory

end Cube

end Cattrace.MonoidalBicategory
