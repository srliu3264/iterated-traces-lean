import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesWordsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# MIRROR — The Boxes identity (H-C), part 3: the carried closing passing a letter

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of rj's
`SortBotLevelsBoxesClosing` (3d73b91d), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `k9Gen f W ↦ k9MirrorGen W f` and the flattened families `k*FlatB ↦ k*FlatBMirror`, `wordRR/RRR ↦ wordLL/LLL`, `rightStrandLift n W ↦ leftStrandLift n W` (the lift into the strand `U_W ⊗ (−)`, here DEFINED as the mirror of rj's)).
The Lean text is authoritative; the paragraph below is rj's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj; BOXES_WORDS.md §2, the sub-identity "closing vs tail").
`closePass3 e g W`: the three cells `R`, `U ⊗ E`, `a` of the carried closing at `X` pass the letter `g : X ⟶ Y` at the strand `W`
(`k9MirrorGen g W`, `k10MirrorGen e g W`, `k11MirrorGen S' S g W`; `boxPastCloseGen` is the instance at `f'`, `boxQGenMirror`'s `Q`-cells the instance for the
`P`-closing at `Q`); `closingPass e g W` adds the fourth cell `k12MirrorGen S' S g W` (`a` passes `g`): `carriedCloseGen X ⊙ (g ⊗ 1) ≅
((g ⊗ 1_{S'}) ⊗ 1_{S⊗W}) ⊙ carriedCloseGen Y`. `closingPass_flat`: at a bracketed word `w`, the four rows of letter cells (hb's (α),
row-major) are `closingPass e w.eval W` conjugated by the kit's splits (`k9MirrorGen_eval_hom`, …, the `splitLL` glue cancelling between rows).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

section Pass

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) {X Y : B} (g : X ⟶ Y) (W : B)

/-- Mirror of `closePass3` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The three cells `L_X`, `U_X ⊗ E`, `a_{X,S',S}` of the carried closing pass the letter `g` at the strand `W`
(`k9MirrorGen`, `k10MirrorGen E`, `k11MirrorGen S' S` at `g`; `LowerLevels.boxPastClose` is the instance at `f'`). -/
def closePass3Mirror :
    (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g) ≅
      (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g))) ≫ (𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv S S' X) (whiskerLeftIso (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) (k9MirrorGen W g)) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv S S' X) (whiskerRightIso (k10MirrorGen W eS g) (𝟙 W ⊗ₘ lunit Y)) ≪⊗≫
    whiskerRightIso (k11MirrorGen W S S' g) ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ≪⊗≫
    Iso.refl _

/-- Mirror of `closingPass` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The carried closing at `X` passes the letter `g` at the strand `W`: `closePass3Mirror`, then `a_{X⊗S',S,W}` passes `(g ⊗ 1_{S'}) ⊗ 1_S`
(`k12MirrorGen S' S g W`). -/
def closingPassMirror :
    carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ g) ≅
      (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g)) ≫ carriedCloseGenMirror eS Y W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc W S (S' ⊗ X)) (closePass3Mirror eS g W) ≪⊗≫
    whiskerRightIso (k12MirrorGen W S S' g) ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ≪⊗≫
    Iso.refl _

end Pass

section Bridges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `boxPastCloseGen_eq_closePass3` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `boxPastCloseGenMirror` is `closePass3Mirror` at `f' = blockCloseMirrorGen eP R`. -/
theorem boxPastCloseGenMirror_eq_closePass3 {S S' P P' R R' : B} (eS : S ⊗ S' ⟶ unitObj B) (eP : P ⊗ P' ⟶ unitObj B) :
    boxPastCloseGenMirror eS eP R R' =
      closePass3Mirror eS (blockCloseMirrorGen eP R) R' :=
  rfl

end Bridges

section Flat

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) {X Y : B} (w : Word X Y) (W : B)

set_option maxHeartbeats 1600000 in
/-- Mirror of `closingPass_flat` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The closing passes a bracketed word, row by row.** The four rows of letter cells at the factors of `w` — `k9MirrorGen` at each factor
(`k9FlatBMirror`), then `k10MirrorGen eS`, `k11MirrorGen S' S`, `k12MirrorGen S' S` — equal `closingPassMirror eS w.eval W` conjugated by the kit's splits: the split
of `w.eval ⊗ 1_W` into its letters in front, the split of `(w.eval ⊗ 1_{S'}) ⊗ 1_{S⊗W}` behind (`k9MirrorGen_eval_hom` … `k12MirrorGen_eval_hom`;
the intermediate `splitLL` cancel between the rows). -/
theorem closingPassMirror_flat :
    𝟙 _ ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9FlatBMirror W w).inv)) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10FlatBMirror W eS w).inv ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((k11FlatBMirror W S S' w).inv ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫ (k12FlatBMirror W S S' w).inv ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫ 𝟙 (wordLL S' (W ⊗ S) w ≫ carriedCloseGenMirror eS Y W) =
      𝟙 (carriedCloseGenMirror eS X W ≫ wordL W w) ⊗≫
      carriedCloseGenMirror eS X W ◁ (splitLeft W w).inv ⊗≫
      (closingPassMirror eS w.eval W).hom ⊗≫
      (splitLL S' (W ⊗ S) w).hom ▷ carriedCloseGenMirror eS Y W ⊗≫
      𝟙 _ := by
  simp only [closingPassMirror, closePass3Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  rw [k9MirrorGen_eval_hom, k10MirrorGen_eval_hom, k11MirrorGen_eval_hom, k12MirrorGen_eval_hom]
  symm
  calc _ = 𝟙 (carriedCloseGenMirror eS X W ≫ wordL W w) ⊗≫
        carriedCloseGenMirror eS X W ◁ ((splitLeft W w).inv ≫ (splitLeft W w).hom) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9FlatBMirror W w).inv)) ⊗≫
        (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X))) ◁ (((splitLL (unitObj B) W w).inv ≫ (splitLL (unitObj B) W w).hom) ▷ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10FlatBMirror W eS w).inv ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
        (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X)) ◁ (((splitLL (S ⊗ S') W w).inv ≫ (splitLL (S ⊗ S') W w).hom) ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((k11FlatBMirror W S S' w).inv ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
        assoc W S (S' ⊗ X) ◁ (((splitLLL S' S W w).inv ≫ (splitLLL S' S W w).hom) ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
        (k12FlatBMirror W S S' w).inv ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
        ((splitLL S' (W ⊗ S) w).inv ≫ (splitLL S' (W ⊗ S) w).hom) ▷ carriedCloseGenMirror eS Y W ⊗≫
        𝟙 (wordLL S' (W ⊗ S) w ≫ carriedCloseGenMirror eS Y W) := by
          bicategory
    _ = _ := by
          simp only [Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]
          bicategory

end Flat

section Natural

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) {X Y : B} {g g' : X ⟶ Y} (θ : g ⟶ g') (W : B)

/-- Mirror of `closingPass_natural` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The closing's passage is natural in the letter** (the cube): a 2-cell `θ : g ⟶ g'` whiskered before `closingPassMirror eS g' W` equals
`closingPassMirror eS g W` followed by `θ` at the level `(− ⊗ 1_{S'}) ⊗ 1_{S⊗W}` — `k9MirrorGen_natural`, `k10MirrorGen_natural`, `k11MirrorGen_natural`, `k12MirrorGen_natural`
pasted. -/
theorem closingPassMirror_natural :
    carriedCloseGenMirror eS X W ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (closingPassMirror eS g' W).hom =
      (closingPassMirror eS g W).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ S)) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S') ×ₘ θ : (𝟙 S' ×ₘ g) ⟶ (𝟙 S' ×ₘ g')))) ▷ carriedCloseGenMirror eS Y W := by
  simp only [closingPassMirror, closePass3Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
  calc _ = 𝟙 _ ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((𝟙 W ⊗ₘ lunit X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (k9MirrorGen W g').hom))) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g').hom ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
        (k12MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
        𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ)) ▷ (𝟙 W ⊗ₘ lunit Y)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g').hom ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          (k12MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
          𝟙 _ := by
            rw [k9MirrorGen_natural]
    _ = 𝟙 _ ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9MirrorGen W g).hom)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ)) ≫ (k10MirrorGen W eS g').hom) ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          (k12MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
          𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9MirrorGen W g).hom)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (((k10MirrorGen W eS g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ S')) ×ₘ θ)) ▷ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y))) ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          (k12MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
          𝟙 _ := by
            rw [k10MirrorGen_natural]
    _ = 𝟙 _ ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9MirrorGen W g).hom)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g).hom ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (((𝟙 W ⊗ₘ assocInv S S' X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ S')) ×ₘ θ)) ≫ (k11MirrorGen W S S' g').hom) ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          (k12MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
          𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9MirrorGen W g).hom)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g).hom ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (((k11MirrorGen W S S' g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S') ×ₘ θ : (𝟙 S' ×ₘ g) ⟶ (𝟙 S' ×ₘ g'))))) ▷ (𝟙 W ⊗ₘ assocInv S S' Y)) ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          (k12MirrorGen W S S' g').hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
          𝟙 _ := by
            rw [k11MirrorGen_natural]
    _ = 𝟙 _ ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9MirrorGen W g).hom)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g).hom ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          (assoc W S (S' ⊗ X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S') ×ₘ θ : (𝟙 S' ×ₘ g) ⟶ (𝟙 S' ×ₘ g'))))) ≫ (k12MirrorGen W S S' g').hom) ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
          𝟙 _ := by
            bicategory
    _ = 𝟙 _ ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9MirrorGen W g).hom)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g).hom ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫
          ((k12MirrorGen W S S' g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ S)) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S') ×ₘ θ : (𝟙 S' ×ₘ g) ⟶ (𝟙 S' ×ₘ g')))) ▷ assoc W S (S' ⊗ Y)) ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫
          𝟙 _ := by
            rw [k12MirrorGen_natural]
    _ = _ := by
            bicategory

end Natural

section Two

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B)

/-- Mirror of `closingPass_two` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The eight letter cells at the two letters `g₁`, `g₂`, row-major (`R` past both, then `U ⊗ E`, `a`, `a`), regrouped letter by
letter: `closingPassMirror eS g₁ W` then `closingPassMirror eS g₂ W` (six exchanges of cells on disjoint factors). -/
theorem closingPassMirror_two :
    𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₁)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫ (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫ 𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) =
      𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
      (closingPassMirror eS g₁ W).hom ▷ (𝟙 W ⊗ₘ g₂) ⊗≫
      (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (closingPassMirror eS g₂ W).hom ⊗≫
      𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
  calc _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
        ((assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₁)))) ◁ (k9MirrorGen W g₂).hom ≫ (assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (k10MirrorGen W eS g₁).hom)) ▷ ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
        (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
        (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
        𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          bicategory
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          ((assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (k10MirrorGen W eS g₁).hom)) ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)) ≫ (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)))) ◁ (k9MirrorGen W g₂).hom) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ ((𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)))) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)) ≫ (assoc W S (S' ⊗ X) ◁ (k11MirrorGen W S S' g₁).hom) ▷ (((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z))) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          bicategory
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫
          ((assoc W S (S' ⊗ X) ◁ (k11MirrorGen W S S' g₁).hom) ▷ (((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ lunit Z)) ≫ (assoc W S (S' ⊗ X) ≫ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ≫ (𝟙 W ⊗ₘ assocInv S S' Y))) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ ((𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₁)))) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom) ≫ (assoc W S (S' ⊗ X) ◁ (k11MirrorGen W S S' g₁).hom) ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          bicategory
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          ((assoc W S (S' ⊗ X) ◁ (k11MirrorGen W S S' g₁).hom) ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ≫ (assoc W S (S' ⊗ X) ≫ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ≫ (𝟙 W ⊗ₘ assocInv S S' Y))) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁)))) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ≫ (k12MirrorGen W S S' g₁).hom ▷ (((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ assocInv S S' Z)) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          bicategory
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ((k12MirrorGen W S S' g₁).hom ▷ (((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₂))) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ≫ ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ assoc W S (S' ⊗ Y)) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁)))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z))) ≫ (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (((𝟙 W ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z))) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (assoc W S (S' ⊗ Y) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          bicategory
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫
          ((k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₂))) ≫ (𝟙 W ⊗ₘ lunit Z))) ≫ ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ assoc W S (S' ⊗ Y)) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (assoc W S (S' ⊗ Y) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          rw [whisker_exchange]
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ g₁)))) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom)) ≫ (k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ ((𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g₂)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (assoc W S (S' ⊗ Y) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (assoc W S (S' ⊗ Y) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          bicategory
    _ = 𝟙 (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂)) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ((k9MirrorGen W g₁).hom ▷ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10MirrorGen W eS g₁).hom ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((k11MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ⊗≫
          ((k12MirrorGen W S S' g₁).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ ((𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ g₂))) ≫ ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ assoc W S (S' ⊗ Y)) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W g₂).hom))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (assoc W S (S' ⊗ Y) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((k10MirrorGen W eS g₂).hom ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (assoc W S (S' ⊗ Y) ◁ ((k11MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ ((k12MirrorGen W S S' g₂).hom ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂)) ≫ assoc W S (S' ⊗ Z) ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) := by
          rw [whisker_exchange]
    _ = _ := by
          simp only [closingPassMirror, closePass3Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
          bicategory

end Two

section TwoBlocks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) {X Y Z W : B}
variable {l₀ : W ⊗ X ⟶ W ⊗ Y} {l₁ : W ⊗ (unitObj B ⊗ X) ⟶ W ⊗ (unitObj B ⊗ Y)} {l₂ : W ⊗ ((S ⊗ S') ⊗ X) ⟶ W ⊗ ((S ⊗ S') ⊗ Y)}
  {l₃ : W ⊗ (S ⊗ (S' ⊗ X)) ⟶ W ⊗ (S ⊗ (S' ⊗ Y))} {l₄ : (W ⊗ S) ⊗ (S' ⊗ X) ⟶ (W ⊗ S) ⊗ (S' ⊗ Y)}
variable {m₀ : W ⊗ Y ⟶ W ⊗ Z} {m₁ : W ⊗ (unitObj B ⊗ Y) ⟶ W ⊗ (unitObj B ⊗ Z)} {m₂ : W ⊗ ((S ⊗ S') ⊗ Y) ⟶ W ⊗ ((S ⊗ S') ⊗ Z)}
  {m₃ : W ⊗ (S ⊗ (S' ⊗ Y)) ⟶ W ⊗ (S ⊗ (S' ⊗ Z))} {m₄ : (W ⊗ S) ⊗ (S' ⊗ Y) ⟶ (W ⊗ S) ⊗ (S' ⊗ Z)}
variable (ρ₁ : (𝟙 W ⊗ₘ lunit X) ≫ l₀ ⟶ l₁ ≫ (𝟙 W ⊗ₘ lunit Y)) (ρ₂ : (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ l₁ ⟶ l₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)))
  (ρ₃ : (𝟙 W ⊗ₘ assocInv S S' X) ≫ l₂ ⟶ l₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Y)) (ρ₄ : assoc W S (S' ⊗ X) ≫ l₃ ⟶ l₄ ≫ assoc W S (S' ⊗ Y))
variable (σ₁ : (𝟙 W ⊗ₘ lunit Y) ≫ m₀ ⟶ m₁ ≫ (𝟙 W ⊗ₘ lunit Z)) (σ₂ : (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ m₁ ⟶ m₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)))
  (σ₃ : (𝟙 W ⊗ₘ assocInv S S' Y) ≫ m₂ ⟶ m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z)) (σ₄ : assoc W S (S' ⊗ Y) ≫ m₃ ⟶ m₄ ≫ assoc W S (S' ⊗ Z))

/-- Mirror of `closingRows_two_blocks` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **Two blocks, row-major = block-major**: the four closing rows (`R`, `U ⊗ E`, `a`, `a`) each passing two consecutive blocks
`l` (`X → Y`) and `m` (`Y → Z`) by generic row cells `ρᵢ`, `σᵢ`, pasted row by row, equal the four rows at `l` followed by the four rows
at `m` (six exchanges of cells on disjoint factors; `closingPassMirror_two` is the instance at two letters). -/
theorem closingRowsMirror_two_blocks :
    𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (l₁ ◁ σ₁))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ (m₁ ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (l₂ ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫ assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ (m₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫ assoc W S (S' ⊗ X) ◁ (l₃ ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫ ρ₄ ▷ (m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫ l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫ 𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) =
      𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
      (𝟙 (carriedCloseGenMirror eS X W ≫ l₀) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ ρ₁)) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫ assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫ ρ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫ 𝟙 (l₄ ≫ carriedCloseGenMirror eS Y W)) ▷ m₀ ⊗≫
      l₄ ◁ (𝟙 (carriedCloseGenMirror eS Y W ≫ m₀) ⊗≫ assoc W S (S' ⊗ Y) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁)) ⊗≫ assoc W S (S' ⊗ Y) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z))) ⊗≫ assoc W S (S' ⊗ Y) ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫ σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫ 𝟙 (m₄ ≫ carriedCloseGenMirror eS Z W)) ⊗≫
      𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
  calc _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
        ((assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ≫ l₁)) ◁ σ₁ ≫ (assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ρ₂)) ▷ (m₁ ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
        assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (l₂ ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
        assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ (m₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
        assoc W S (S' ⊗ X) ◁ (l₃ ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
        ρ₄ ▷ (m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
        l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
        𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          ((assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ρ₂)) ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀) ≫ (assoc W S (S' ⊗ X) ≫ (𝟙 W ⊗ₘ assocInv S S' X) ≫ (l₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)))) ◁ σ₁) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (l₂ ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ (m₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ρ₄ ▷ (m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (l₂ ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ ((𝟙 W ⊗ₘ assocInv S S' X) ≫ l₂)) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)) ≫ (assoc W S (S' ⊗ X) ◁ ρ₃) ▷ ((m₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z))) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ρ₄ ▷ (m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (l₂ ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁))) ⊗≫
          ((assoc W S (S' ⊗ X) ◁ ρ₃) ▷ (((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ m₁) ≫ (𝟙 W ⊗ₘ lunit Z)) ≫ (assoc W S (S' ⊗ X) ≫ (l₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Y))) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ρ₄ ▷ (m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ ((𝟙 W ⊗ₘ assocInv S S' X) ≫ l₂)) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁) ≫ (assoc W S (S' ⊗ X) ◁ ρ₃) ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (m₁ ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ρ₄ ▷ (m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          ((assoc W S (S' ⊗ X) ◁ ρ₃) ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ≫ (assoc W S (S' ⊗ X) ≫ (l₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Y))) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁)) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ρ₄ ▷ (m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ l₃) ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ≫ ρ₄ ▷ ((m₃ ≫ (𝟙 W ⊗ₘ assocInv S S' Z)) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          (ρ₄ ▷ (((𝟙 W ⊗ₘ assocInv S S' Y) ≫ m₂) ≫ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ≫ (l₄ ≫ assoc W S (S' ⊗ Y)) ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁))) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ l₃) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z))) ≫ ρ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ ((m₂ ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z))) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (assoc W S (S' ⊗ Y) ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ⊗≫
          assoc W S (S' ⊗ X) ◁ (l₃ ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁))) ⊗≫
          (ρ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ m₁) ≫ (𝟙 W ⊗ₘ lunit Z))) ≫ (l₄ ≫ assoc W S (S' ⊗ Y)) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (assoc W S (S' ⊗ Y) ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          rw [whisker_exchange]
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ⊗≫
          ((assoc W S (S' ⊗ X) ≫ l₃) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁)) ≫ ρ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (m₁ ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (assoc W S (S' ⊗ Y) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (assoc W S (S' ⊗ Y) ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ l₀ ≫ m₀) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (ρ₁ ▷ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ (ρ₂ ▷ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀))) ⊗≫
          assoc W S (S' ⊗ X) ◁ (ρ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ⊗≫
          (ρ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ ((𝟙 W ⊗ₘ lunit Y) ≫ m₀)) ≫ (l₄ ≫ assoc W S (S' ⊗ Y)) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ◁ σ₁))) ⊗≫
          l₄ ◁ (assoc W S (S' ⊗ Y) ◁ ((𝟙 W ⊗ₘ assocInv S S' Y) ◁ (σ₂ ▷ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (assoc W S (S' ⊗ Y) ◁ (σ₃ ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z)))) ⊗≫
          l₄ ◁ (σ₄ ▷ ((𝟙 W ⊗ₘ assocInv S S' Z) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ lunit Z))) ⊗≫
          𝟙 ((l₄ ≫ m₄) ≫ carriedCloseGenMirror eS Z W) := by
          rw [whisker_exchange]
    _ = _ := by
          bicategory

end TwoBlocks

section WordCells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

@[simp]
theorem wordLL_of (V W : B) {X Y : B} (f : X ⟶ Y) :
    wordLL V W (.of f) =
      𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f) :=
  rfl
@[simp]
theorem wordLL_comp (V W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    wordLL V W (.comp w₁ w₂) =
      wordLL V W w₁ ≫ wordLL V W w₂ :=
  rfl
@[simp]
theorem wordLLL_of (A' A W : B) {X Y : B} (f : X ⟶ Y) :
    wordLLL A' A W (.of f) =
      𝟙 W ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) :=
  rfl
@[simp]
theorem wordLLL_comp (A' A W : B) {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    wordLLL A' A W (.comp w₁ w₂) =
      wordLLL A' A W w₁ ≫ wordLLL A' A W w₂ :=
  rfl

/-- Mirror of `strandMergeRR` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The merge of two consecutive boxes at the level `(− ⊗ 𝟙 V) ⊗ 𝟙 W`: the tensorator at `W`, then the slot lift of the tensorator at
`V` (the inverse of `((tensorLeft V).comp (tensorLeft W)).mapComp g₁ g₂`, `splitLL_comp_of_hom`). -/
def strandMergeLL {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (V W : B) :
    (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ g₁)) ≫ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ g₂)) ≅
      𝟙 W ⊗ₘ (𝟙 V ⊗ₘ (g₁ ≫ g₂)) :=
  tensorLeftComp W (𝟙 V ⊗ₘ g₁) (𝟙 V ⊗ₘ g₂) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorLeftComp V g₁ g₂))

/-- Mirror of `splitRight_comp_of_inv` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The split of a two-letter word along `− ⊗ 𝟙 W`, inverted, is the tensorator. -/
theorem splitLeft_comp_of_inv {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (splitLeft W (.comp (.of g₁) (.of g₂))).inv =
      (tensorLeftComp W g₁ g₂).hom := by
  simp only [splitLeft, wordSplitIso_comp, wordSplitIso_of, Word.eval_of, wordSplit_of, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_inv, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  rw [tensorLeft_mapComp_eq]
  rfl

/-- Mirror of `splitRR_comp_of_hom` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The split of a two-letter word along `(− ⊗ 𝟙 V) ⊗ 𝟙 W` is the inverse of `strandMergeLL`. -/
theorem splitLL_comp_of_hom {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (V W : B) :
    (splitLL V W (.comp (.of g₁) (.of g₂))).hom =
      (strandMergeLL g₁ g₂ V W).inv := by
  simp only [splitLL, wordSplitIso_comp, wordSplitIso_of, Word.eval_of, wordSplit_of, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.comp_id]
  rw [Pseudofunctor.comp_mapComp]
  simp only [strandMergeLL, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    tensorLeft_mapComp_eq]
  rfl

variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) (W : B)

theorem k9FlatBMirror_of_inv {X Y : B} (f : X ⟶ Y) :
    (k9FlatBMirror W (.of f)).inv =
      (k9MirrorGen W f).hom :=
  rfl
theorem k10FlatBMirror_of_inv {X Y : B} (f : X ⟶ Y) :
    (k10FlatBMirror W eS (.of f)).inv =
      (k10MirrorGen W eS f).hom :=
  rfl
theorem k11FlatBMirror_of_inv {X Y : B} (f : X ⟶ Y) :
    (k11FlatBMirror W S S' (.of f)).inv =
      (k11MirrorGen W S S' f).hom :=
  rfl
theorem k12FlatBMirror_of_inv {X Y : B} (f : X ⟶ Y) :
    (k12FlatBMirror W S S' (.of f)).inv =
      (k12MirrorGen W S S' f).hom :=
  rfl

/-- Mirror of `k9FlatB_comp_inv` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). A flattened row at a node, inverted: the row at the first half, then the row at the second half (`CompCells.flatIso_comp`). -/
theorem k9FlatBMirror_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k9FlatBMirror W (.comp w₁ w₂)).inv =
      (α_ _ _ _).inv ≫ (k9FlatBMirror W w₁).inv ▷ wordL W w₂ ≫ (α_ _ _ _).hom ≫ wordLL (unitObj B) W w₁ ◁ (k9FlatBMirror W w₂).inv ≫ (α_ _ _ _).inv := by
  simp only [k9FlatBMirror, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

theorem k10FlatBMirror_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k10FlatBMirror W eS (.comp w₁ w₂)).inv =
      (α_ _ _ _).inv ≫ (k10FlatBMirror W eS w₁).inv ▷ wordLL (unitObj B) W w₂ ≫ (α_ _ _ _).hom ≫ wordLL (S ⊗ S') W w₁ ◁ (k10FlatBMirror W eS w₂).inv ≫ (α_ _ _ _).inv := by
  simp only [k10FlatBMirror, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

theorem k11FlatBMirror_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k11FlatBMirror W S S' (.comp w₁ w₂)).inv =
      (α_ _ _ _).inv ≫ (k11FlatBMirror W S S' w₁).inv ▷ wordLL (S ⊗ S') W w₂ ≫ (α_ _ _ _).hom ≫ wordLLL S' S W w₁ ◁ (k11FlatBMirror W S S' w₂).inv ≫ (α_ _ _ _).inv := by
  simp only [k11FlatBMirror, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

theorem k12FlatBMirror_comp_inv {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    (k12FlatBMirror W S S' (.comp w₁ w₂)).inv =
      (α_ _ _ _).inv ≫ (k12FlatBMirror W S S' w₁).inv ▷ wordLLL S' S W w₂ ≫ (α_ _ _ _).hom ≫ wordLL S' (W ⊗ S) w₁ ◁ (k12FlatBMirror W S S' w₂).inv ≫ (α_ _ _ _).inv := by
  simp only [k12FlatBMirror, CompCells.flatIso_comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rfl

end WordCells

section Rows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) (W : B)

/-- Mirror of `closingRows` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The four closing rows at a bracketed word `w` (the left-hand side of `closingPassMirror_flat`): `R` passes every factor, then `U ⊗ E`,
then `a`, then `a`. -/
def closingRowsMirror {X Y : B} (w : Word X Y) :
    carriedCloseGenMirror eS X W ≫ wordL W w ⟶
      wordLL S' (W ⊗ S) w ≫ carriedCloseGenMirror eS Y W :=
  𝟙 _ ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 X)) ◁ (k9FlatBMirror W w).inv)) ⊗≫ assoc W S (S' ⊗ X) ◁ ((𝟙 W ⊗ₘ assocInv S S' X) ◁ ((k10FlatBMirror W eS w).inv ▷ (𝟙 W ⊗ₘ lunit Y))) ⊗≫ assoc W S (S' ⊗ X) ◁ ((k11FlatBMirror W S S' w).inv ▷ ((𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))) ⊗≫ (k12FlatBMirror W S S' w).inv ▷ ((𝟙 W ⊗ₘ assocInv S S' Y) ≫ (𝟙 W ⊗ₘ (eS ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗≫ 𝟙 (wordLL S' (W ⊗ S) w ≫ carriedCloseGenMirror eS Y W)

/-- Mirror of `closingRows_eq_flat` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `closingPassMirror_flat` for `closingRowsMirror`. -/
theorem closingRowsMirror_eq_flat {X Y : B} (w : Word X Y) :
    closingRowsMirror eS W w =
      𝟙 (carriedCloseGenMirror eS X W ≫ wordL W w) ⊗≫
      carriedCloseGenMirror eS X W ◁ (splitLeft W w).inv ⊗≫
      (closingPassMirror eS w.eval W).hom ⊗≫
      (splitLL S' (W ⊗ S) w).hom ▷ carriedCloseGenMirror eS Y W ⊗≫
      𝟙 _ :=
  closingPassMirror_flat eS w W

/-- Mirror of `closingRows_of` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The rows at one letter are `closingPassMirror`. -/
theorem closingRowsMirror_of {X Y : B} (f : X ⟶ Y) :
    closingRowsMirror eS W (.of f) =
      (closingPassMirror eS f W).hom := by
  simp only [closingRowsMirror, k9FlatBMirror_of_inv, k10FlatBMirror_of_inv, k11FlatBMirror_of_inv, k12FlatBMirror_of_inv, closingPassMirror, closePass3Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  dsimp only [wordL, wordLL, wordLLL, wordSplit_of, tensorLeft_map, Pseudofunctor.comp_map]
  bicategory

/-- Mirror of `closingRows_comp` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The rows at a node: the rows at the first half, then the rows at the second half (`closingRowsMirror_two_blocks`). -/
theorem closingRowsMirror_comp {X Y Z : B} (w₁ : Word X Y) (w₂ : Word Y Z) :
    closingRowsMirror eS W (.comp w₁ w₂) =
      (α_ (carriedCloseGenMirror eS X W) (wordL W w₁) (wordL W w₂)).inv ≫ closingRowsMirror eS W w₁ ▷ wordL W w₂ ≫ (α_ _ _ _).hom ≫ wordLL S' (W ⊗ S) w₁ ◁ closingRowsMirror eS W w₂ ≫ (α_ _ _ _).inv := by
  have h :=
      closingRowsMirror_two_blocks eS (k9FlatBMirror W w₁).inv (k10FlatBMirror W eS w₁).inv (k11FlatBMirror W S S' w₁).inv (k12FlatBMirror W S S' w₁).inv (k9FlatBMirror W w₂).inv (k10FlatBMirror W eS w₂).inv (k11FlatBMirror W S S' w₂).inv (k12FlatBMirror W S S' w₂).inv
  simp only [closingRowsMirror, k9FlatBMirror_comp_inv, k10FlatBMirror_comp_inv, k11FlatBMirror_comp_inv, k12FlatBMirror_comp_inv]
  dsimp only [wordL, wordLL, wordLLL, wordSplit_comp] at h ⊢
  refine Eq.trans ?_ (Eq.trans h ?_)
  ·  bicategory
  ·  bicategory

/-- Mirror of `cpWord` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `closingPassMirror` letter by letter along a bracketed word: `closingPassMirror` at a letter, and at a node the two halves pasted. -/
def cpWordMirror :
    ∀ {X Y : B} (w : Word X Y), carriedCloseGenMirror eS X W ≫ wordL W w ⟶ wordLL S' (W ⊗ S) w ≫ carriedCloseGenMirror eS Y W
  | _, _, .of f => (closingPassMirror eS f W).hom
  | _, _, .comp w₁ w₂ => (α_ (carriedCloseGenMirror eS _ W) (wordL W w₁) (wordL W w₂)).inv ≫ cpWordMirror w₁ ▷ wordL W w₂ ≫ (α_ _ _ _).hom ≫ wordLL S' (W ⊗ S) w₁ ◁ cpWordMirror w₂ ≫ (α_ _ _ _).inv

/-- Mirror of `closingRows_eq_cpWord` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The closing rows are letterwise `closingPassMirror`**: the row-major pasting of the four rows at `w` equals the letter-major one. -/
theorem closingRowsMirror_eq_cpWord :
    ∀ {X Y : B} (w : Word X Y), closingRowsMirror eS W w = cpWordMirror eS W w
  | _, _, .of f => closingRowsMirror_of eS W f
  | _, _, .comp w₁ w₂ => by
          rw [closingRowsMirror_comp, closingRowsMirror_eq_cpWord w₁, closingRowsMirror_eq_cpWord w₂]
          rfl

/-- Mirror of `closingPass_comp` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`closingPassMirror` at a composite letter**: the box split by the tensorator in front, `closingPassMirror` at each letter, the boxes merged
behind (`strandMergeLL`). From `closingPassMirror_flat` at the two-letter word and `closingRowsMirror_eq_cpWord`. -/
theorem closingPassMirror_comp {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) :
    (closingPassMirror eS (g₁ ≫ g₂) W).hom =
      𝟙 _ ⊗≫
      carriedCloseGenMirror eS X W ◁ (tensorLeftComp W g₁ g₂).inv ⊗≫
      (closingPassMirror eS g₁ W).hom ▷ (𝟙 W ⊗ₘ g₂) ⊗≫
      (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ◁ (closingPassMirror eS g₂ W).hom ⊗≫
      (strandMergeLL g₁ g₂ S' (W ⊗ S)).hom ▷ carriedCloseGenMirror eS Z W ⊗≫
      𝟙 _ := by
  have h := closingRowsMirror_eq_flat eS W (.comp (.of g₁) (.of g₂))
  rw [closingRowsMirror_eq_cpWord, splitLeft_comp_of_inv, splitLL_comp_of_hom] at h
  simp only [cpWordMirror] at h
  dsimp only [Word.eval_comp, Word.eval_of, wordL_of, wordL_comp, wordLL_of, wordLL_comp] at h
  have h2 :=
      congrArg (fun (t : carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ g₁) ≫ (𝟙 W ⊗ₘ g₂) ⟶ ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₁)) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g₂))) ≫ carriedCloseGenMirror eS Z W) => 𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ (g₁ ≫ g₂))) ⊗≫ carriedCloseGenMirror eS X W ◁ (tensorLeftComp W g₁ g₂).inv ⊗≫ t ⊗≫ (strandMergeLL g₁ g₂ S' (W ⊗ S)).hom ▷ carriedCloseGenMirror eS Z W ⊗≫ 𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (g₁ ≫ g₂))) ≫ carriedCloseGenMirror eS Z W)) h
  refine Eq.trans ?_ (Eq.trans h2.symm ?_)
  · calc _ = 𝟙 _ ⊗≫
          carriedCloseGenMirror eS X W ◁ ((tensorLeftComp W g₁ g₂).inv ≫ (tensorLeftComp W g₁ g₂).hom) ⊗≫
          (closingPassMirror eS (g₁ ≫ g₂) W).hom ⊗≫
          ((strandMergeLL g₁ g₂ S' (W ⊗ S)).inv ≫ (strandMergeLL g₁ g₂ S' (W ⊗ S)).hom) ▷ carriedCloseGenMirror eS Z W ⊗≫
          𝟙 _ := by
            simp only [Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]
            bicategory
      _ = _ := by bicategory
  ·  bicategory

end Rows

section Cube

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `rightStrandLift` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). A 2-isomorphism `n : f ⊙ g ≅ f' ⊙ g'` lifted into the strand `(−) ⊗ 𝟙 W`: the tensorator, `⊗` applied to `(n, 1)`, the inverse
tensorator. `k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen` and hb's (γ) cells are instances (`k9MirrorGen_eq_lift`, …). -/
def leftStrandLift {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g) ≅
      (𝟙 W ⊗ₘ f') ≫ (𝟙 W ⊗ₘ g') :=
  tensorLeftComp W f g ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) n) ≪≫ (tensorLeftComp W f' g').symm

/-- The lift into the strand `U_W ⊗ (−)` is the pasting `postNat (tensorLeft W) n` of the slot pseudofunctor's composition constraints with
`⊗.map₂ (𝟙, n)`: the constraint `(tensorLeft W).mapComp` is the tensorator `tensorLeftComp W` only up to `unitors_equal`
(`tensorLeft_mapComp_eq`), which is why the mirror's `k9MirrorGen_eq_lift`/`k10MirrorGen_eq_lift` are not `rfl` as rj's lower ones are
(they use this and `SlotUnitForms.Modif.postNat_symm'`). -/
theorem leftStrandLift_eq_postNat {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    leftStrandLift n W = postNat (tensorLeft W) n := by
  ext
  rw [postNat_hom, tensorLeft_mapComp_eq, tensorLeft_mapComp_eq]
  simp only [leftStrandLift, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rfl

theorem k9MirrorGen_eq_lift {X Y : B} (f : X ⟶ Y) (W : B) :
    k9MirrorGen W f =
      leftStrandLift (lunitNat f).symm W := by
  rw [leftStrandLift_eq_postNat, ← postNat_symm']; rfl

theorem k10MirrorGen_eq_lift {V V' : B} (E : V ⟶ V') {X Y : B} (f : X ⟶ Y) (W : B) :
    k10MirrorGen W E f =
      leftStrandLift (blockInterchange E f).symm W := by
  rw [leftStrandLift_eq_postNat, ← postNat_symm']; rfl

theorem k11MirrorGen_eq_lift (A' A : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    k11MirrorGen W A A' f =
      leftStrandLift (whiskerLeftIso (assocInv A A' X) (tensorIdLeft A A' f).symm ≪≫ (assocInvNat (𝟙 A) (𝟙 A') f).symm) W :=
  rfl

theorem leftStrandLift_hom {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    (leftStrandLift n W).hom =
      (tensorLeftComp W f g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n.hom) ≫ (tensorLeftComp W f' g').inv := by
  simp only [leftStrandLift, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- Mirror of `map₂_prod_comp_id` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂ ((c₁ ≫ c₂) ×ₘ 𝟙)` splits (the second component is `𝟙 ≫ 𝟙 = 𝟙`). -/
theorem map₂_prod_id_comp_mirror {Y Y' : B} {x y z : Y ⟶ Y'} (c₁ : x ⟶ y) (c₂ : y ⟶ z) (U : B) :
    (tensorFun B).map₂ ((𝟙 (𝟙 U) ×ₘ (c₁ ≫ c₂) : (𝟙 U ×ₘ x) ⟶ (𝟙 U ×ₘ z))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 U) ×ₘ c₁ : (𝟙 U ×ₘ x) ⟶ (𝟙 U ×ₘ y))) ≫ (tensorFun B).map₂ ((𝟙 (𝟙 U) ×ₘ c₂ : (𝟙 U ×ₘ y) ⟶ (𝟙 U ×ₘ z))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- Mirror of `rightStrandLift_two_hom` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The lift of a lift, through the merges `strandMergeLL`: `(n ⊗ 1_{S'}) ⊗ 1_{W}` read on the split boxes. -/
theorem leftStrandLift_two_hom {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (V W : B) :
    (leftStrandLift (leftStrandLift n V) W).hom =
      (strandMergeLL f g V W).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ n.hom)) ≫ (strandMergeLL f' g' V W).inv := by
  simp only [leftStrandLift, strandMergeLL, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror]
  simp only [Category.assoc]

variable {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B)

/-- Mirror of `closingPass_cube` (`SortBotLevelsBoxesClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The cube**: the closing passes two consecutive letters `f`, `g` and then a 2-isomorphism `n : f ⊙ g ≅ f' ⊙ g'` is applied at the
level `((−) ⊗ 1_{S'}) ⊗ 1_{S⊗W}`, equals `n` applied at the level `(−) ⊗ 1_W` first and the closing passing `f'`, `g'`
(`closingPassMirror_natural` at `n`, `closingPassMirror_comp` at both composites, the lifts read through the tensorators). -/
theorem closingPassMirror_cube :
    𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g)) ⊗≫ (closingPassMirror eS f W).hom ▷ (𝟙 W ⊗ₘ g) ⊗≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f)) ◁ (closingPassMirror eS g W).hom ⊗≫ (leftStrandLift (leftStrandLift n S') (W ⊗ S)).hom ▷ carriedCloseGenMirror eS Z W ⊗≫ 𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g')) ≫ carriedCloseGenMirror eS Z W) =
      𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g)) ⊗≫
      carriedCloseGenMirror eS X W ◁ (leftStrandLift n W).hom ⊗≫
      (closingPassMirror eS f' W).hom ▷ (𝟙 W ⊗ₘ g') ⊗≫
      (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ◁ (closingPassMirror eS g' W).hom ⊗≫
      𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g')) ≫ carriedCloseGenMirror eS Z W) := by
  have hn := closingPassMirror_natural eS n.hom W
  rw [closingPassMirror_comp, closingPassMirror_comp] at hn
  calc _ = 𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g)) ⊗≫
        carriedCloseGenMirror eS X W ◁ ((tensorLeftComp W f g).hom ≫ (tensorLeftComp W f g).inv) ⊗≫
        (closingPassMirror eS f W).hom ▷ (𝟙 W ⊗ₘ g) ⊗≫
        (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f)) ◁ (closingPassMirror eS g W).hom ⊗≫
        ((strandMergeLL f g S' (W ⊗ S)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ S)) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 S') ×ₘ n.hom)) ≫ (strandMergeLL f' g' S' (W ⊗ S)).inv) ▷ carriedCloseGenMirror eS Z W ⊗≫
        𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g')) ≫ carriedCloseGenMirror eS Z W) := by
          rw [leftStrandLift_two_hom, Iso.hom_inv_id, whiskerLeft_id]
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g)) ⊗≫
          carriedCloseGenMirror eS X W ◁ (tensorLeftComp W f g).hom ⊗≫
          ((𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ (f ≫ g))) ⊗≫ carriedCloseGenMirror eS X W ◁ (tensorLeftComp W f g).inv ⊗≫ (closingPassMirror eS f W).hom ▷ (𝟙 W ⊗ₘ g) ⊗≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f)) ◁ (closingPassMirror eS g W).hom ⊗≫ (strandMergeLL f g S' (W ⊗ S)).hom ▷ carriedCloseGenMirror eS Z W ⊗≫ 𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (f ≫ g))) ≫ carriedCloseGenMirror eS Z W)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ S)) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S') ×ₘ n.hom : (𝟙 S' ×ₘ (f ≫ g)) ⟶ (𝟙 S' ×ₘ (f' ≫ g'))))) ▷ carriedCloseGenMirror eS Z W) ⊗≫
          (strandMergeLL f' g' S' (W ⊗ S)).inv ▷ carriedCloseGenMirror eS Z W ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g')) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g)) ⊗≫
          carriedCloseGenMirror eS X W ◁ (tensorLeftComp W f g).hom ⊗≫
          (carriedCloseGenMirror eS X W ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n.hom) ≫ (𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ (f' ≫ g'))) ⊗≫ carriedCloseGenMirror eS X W ◁ (tensorLeftComp W f' g').inv ⊗≫ (closingPassMirror eS f' W).hom ▷ (𝟙 W ⊗ₘ g') ⊗≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ◁ (closingPassMirror eS g' W).hom ⊗≫ (strandMergeLL f' g' S' (W ⊗ S)).hom ▷ carriedCloseGenMirror eS Z W ⊗≫ 𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (f' ≫ g'))) ≫ carriedCloseGenMirror eS Z W))) ⊗≫
          (strandMergeLL f' g' S' (W ⊗ S)).inv ▷ carriedCloseGenMirror eS Z W ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g')) ≫ carriedCloseGenMirror eS Z W) := by
          exact congrArg (fun (t : carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ (f ≫ g)) ⟶ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (f' ≫ g'))) ≫ carriedCloseGenMirror eS Z W) => 𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g)) ⊗≫ carriedCloseGenMirror eS X W ◁ (tensorLeftComp W f g).hom ⊗≫ t ⊗≫ (strandMergeLL f' g' S' (W ⊗ S)).inv ▷ carriedCloseGenMirror eS Z W ⊗≫ 𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g')) ≫ carriedCloseGenMirror eS Z W)) hn.symm
    _ = 𝟙 (carriedCloseGenMirror eS X W ≫ (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ g)) ⊗≫
          carriedCloseGenMirror eS X W ◁ ((tensorLeftComp W f g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n.hom) ≫ (tensorLeftComp W f' g').inv) ⊗≫
          (closingPassMirror eS f' W).hom ▷ (𝟙 W ⊗ₘ g') ⊗≫
          (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ◁ (closingPassMirror eS g' W).hom ⊗≫
          ((strandMergeLL f' g' S' (W ⊗ S)).hom ≫ (strandMergeLL f' g' S' (W ⊗ S)).inv) ▷ carriedCloseGenMirror eS Z W ⊗≫
          𝟙 ((𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ f')) ≫ (𝟙 (W ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ g')) ≫ carriedCloseGenMirror eS Z W) := by
          bicategory
    _ = _ := by
          rw [← leftStrandLift_hom, Iso.hom_inv_id, id_whiskerRight]
          bicategory

end Cube

end Cattrace.MonoidalBicategory
