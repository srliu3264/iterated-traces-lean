import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutTailMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosingMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutJoin
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# MIRROR — `bottom_eq_cut_qhalf_mirror`, part E (the join): the pass ladder lifted letter by letter, and the join of `Q` past the block `1 ⊗ M`

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`SortBotLevelsBottomCutJoin` (9472a194), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `blockUnitMerge_comp_left ↦ unitBlockMerge_comp_right` (the brick `UnitBlockMergeCompRight`, mirror of hb's `BlockUnitMergeCompLeft`), lv's `blockInterchange_comp_left_inv u v G ↦ blockInterchange_comp_right G u v`, rj's `rightStrandLift ↦ leftStrandLift`).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's steps (4)–(5), BOXES_WORDS §4). Generic lemmas on
the tensorator cells of `MonoidalBicategoryWeak`:
* `tailPass`: the ladder cell (the last letter passes four letters backwards, the three left behind merged) — `QhalfMirror`'s (γ) at the strand `S'`;
* `liftLadder`: its lift to the strand `(−) ⊗ 1_W` read letter by letter — rj's `leftStrandLift` at each rung (`SortBotLevelsBoxesClosing`),
  through the kit's `h`-form (`splitLeft_lift_h`, `splitLeft_lift₃_h`, `splitLeft_whiskerRight`);
* `tailJoinPastBlock`: the lift of `η : a ⊙ t ⟶ q ⊙ r₁ ⊙ r₂` and the join `j : x ⊙ q ⟶ x'` at the strand before the interchange with the block `g`
  equal the interchange first and the lift and the join after it (lv's `blockInterchange_comp_right` solved in three forms,
  `blockInterchange_natural_right`, `unitBlockMerge_comp_right_interchange`, `unitBlockMerge_natural_right`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Kit

variable (W : B) {X Y Z : B}

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitRight_whiskerRight` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeft` against a 2-cell under `− ▷ w₂` in the box (`wordSplitIso_whiskerRight` at `tensorLeft W`; the mirror of su's
`splitLeft_whiskerLeft`). -/
theorem splitLeft_whiskerRight {w₁ w₁' : Word X Y} (θ : w₁.eval ⟶ w₁'.eval) (θ' : wordL W w₁ ⟶ wordL W w₁') (h : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (splitLeft W w₁').hom = (splitLeft W w₁).hom ≫ θ') (w₂ : Word Y Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (θ ▷ w₂.eval)) ≫ (splitLeft W (.comp w₁' w₂)).hom =
      (splitLeft W (.comp w₁ w₂)).hom ≫ θ' ▷ wordL W w₂ :=
  wordSplitIso_whiskerRight (tensorLeft W) θ θ' h w₂

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitRight_two_hom` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The split of a two-letter word is the inverse tensorator (rj's `splitLeft_comp_of_inv`, read on `hom`). -/
theorem splitLeft_two_hom_mirror {f : X ⟶ Y} {g : Y ⟶ Z} :
    (splitLeft W (.comp (.of f) (.of g))).hom =
      (tensorLeftComp W f g).inv := by
  simp only [splitLeft_comp_hom, splitLeft_of, wordL_of, Word.eval_of, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitRight_lift_h` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `h`-form of a 2-isomorphism of two letters: its lift is rj's `leftStrandLift`. -/
theorem splitLeft_lift_h {Y' : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n.hom) ≫ (splitLeft W (.comp (.of f') (.of g'))).hom =
      (splitLeft W (.comp (.of f) (.of g))).hom ≫ (leftStrandLift n W).hom := by
  rw [splitLeft_two_hom_mirror, splitLeft_two_hom_mirror, leftStrandLift_hom, Iso.inv_hom_id_assoc]

/-- Mirror of `splitRight_lift₃_h` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `h`-form of a 2-isomorphism merging three letters into one: its lift is `tensorLeftComp₃` followed by `⊗(n, 1)`. -/
theorem splitLeft_lift₃_h {V : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ V} {r : X ⟶ V} (n : s₁ ≫ s₂ ≫ s₃ ≅ r) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n.hom) ≫ (splitLeft W (.of r)).hom =
      (splitLeft W (.comp (.of s₁) (.comp (.of s₂) (.of s₃)))).hom ≫ ((tensorLeftComp₃ W s₁ s₂ s₃).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n.hom)) := by
  simp only [splitLeft_comp_hom, splitLeft_of, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]

end Kit

section Ladder

variable {A₀ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ : B} (a : A₀ ⟶ A₁) (t₁ : A₁ ⟶ A₂) (t₂ : A₂ ⟶ A₃) (t₃ : A₃ ⟶ A₄) (t₄ : A₄ ⟶ A₅) {u₁ : A₃ ⟶ B₁} {v₁ : B₁ ⟶ A₅}
  {u₂ : A₂ ⟶ B₂} {v₂ : B₂ ⟶ B₁} {u₃ : A₁ ⟶ B₃} {v₃ : B₃ ⟶ B₂} {u₄ : A₀ ⟶ B₄} {v₄ : B₄ ⟶ B₃} {r₂ : B₃ ⟶ A₅} (κ₁ : t₃ ≫ t₄ ≅ u₁ ≫ v₁)
  (κ₂ : t₂ ≫ u₁ ≅ u₂ ≫ v₂) (κ₃ : t₁ ≫ u₂ ≅ u₃ ≫ v₃) (κ₄ : a ≫ u₃ ≅ u₄ ≫ v₄) (κ₅ : v₃ ≫ v₂ ≫ v₁ ≅ r₂) (W : B)

-- `tailPass` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBottomCutJoin`, not re-stated.

/-- Mirror of `splitLadder0` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeft` along the ladder's first word, boundary written out. -/
abbrev splitLadder0Mirror :
    (𝟙 W ⊗ₘ (a ≫ t₁ ≫ t₂ ≫ t₃ ≫ t₄)) ≅
      ((𝟙 W ⊗ₘ a) ≫ ((𝟙 W ⊗ₘ t₁) ≫ ((𝟙 W ⊗ₘ t₂) ≫ ((𝟙 W ⊗ₘ t₃) ≫ (𝟙 W ⊗ₘ t₄))))) :=
  splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))))

/-- Mirror of `splitLadderEnd` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeft` along the ladder's last word, boundary written out. -/
abbrev splitLadderEndMirror :
    (𝟙 W ⊗ₘ (u₄ ≫ v₄ ≫ r₂)) ≅
      ((𝟙 W ⊗ₘ u₄) ≫ ((𝟙 W ⊗ₘ v₄) ≫ (𝟙 W ⊗ₘ r₂))) :=
  splitLeft W (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))

theorem splitLadder0Mirror_eq :
    splitLadder0Mirror a t₁ t₂ t₃ t₄ W =
      (tensorLeftComp W a (t₁ ≫ t₂ ≫ t₃ ≫ t₄)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ a) ((tensorLeftComp W t₁ (t₂ ≫ t₃ ≫ t₄)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ t₁) ((tensorLeftComp W t₂ (t₃ ≫ t₄)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ t₂) (tensorLeftComp W t₃ t₄).symm)) := by
  ext
  simp only [splitLadder0Mirror, splitLeft_comp_hom, splitLeft_of, wordL_of, wordL_comp, Word.eval_comp, Word.eval_of, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem splitLadderEndMirror_eq :
    splitLadderEndMirror (u₄ := u₄) (v₄ := v₄) (r₂ := r₂) W =
      (tensorLeftComp W u₄ (v₄ ≫ r₂)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ u₄) (tensorLeftComp W v₄ r₂).symm := by
  ext
  simp only [splitLadderEndMirror, splitLeft_comp_hom, splitLeft_of, wordL_of, wordL_comp, Word.eval_comp, Word.eval_of, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `liftLadder` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The ladder lifted to the strand `(−) ⊗ 1_W`, letter by letter.** The merged lift of `tailPass` (the letters merged into the block
`a ⊙ t₁ ⊙ … ⊙ t₄`, `⊗(tailPass, 1)`, the block split into `u₄ ⊙ v₄ ⊙ r₂`) equals the tail split into its four letters and the rungs lifted one by one:
rj's `leftStrandLift κᵢ W` at each pair of letters, `tensorLeftComp₃` and `⊗(κ₅, 1)` at the merge. The kit's `h`-form composed along the eleven
rungs (`splitLeft_lift_h`, `splitLeft_whiskerLeft`, `splitLeft_whiskerRight`, `splitLeft_assoc`, `splitLeft_rot_comp`). -/
theorem liftLadderMirror :
    (tensorLeftComp W a (t₁ ≫ t₂ ≫ t₃ ≫ t₄)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ tailPass a t₁ t₂ t₃ t₄ κ₁ κ₂ κ₃ κ₄ κ₅) ≫ (tensorLeftComp W u₄ (v₄ ≫ r₂)).inv ≫ (𝟙 W ⊗ₘ u₄) ◁ (tensorLeftComp W v₄ r₂).inv =
      𝟙 ((𝟙 W ⊗ₘ a) ≫ (𝟙 W ⊗ₘ (t₁ ≫ t₂ ≫ t₃ ≫ t₄))) ⊗≫
      (𝟙 W ⊗ₘ a) ◁ ((tensorLeftComp W t₁ (t₂ ≫ t₃ ≫ t₄)).inv ≫ (𝟙 W ⊗ₘ t₁) ◁ ((tensorLeftComp W t₂ (t₃ ≫ t₄)).inv ≫ (𝟙 W ⊗ₘ t₂) ◁ (tensorLeftComp W t₃ t₄).inv)) ⊗≫
      (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom)) ⊗≫
      (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁))) ⊗≫
      (𝟙 W ⊗ₘ a) ◁ ((leftStrandLift κ₃ W).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))) ⊗≫
      (leftStrandLift κ₄ W).hom ▷ ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁)) ⊗≫
      (𝟙 W ⊗ₘ u₄) ◁ ((𝟙 W ⊗ₘ v₄) ◁ ((tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom))) ⊗≫
      𝟙 ((𝟙 W ⊗ₘ u₄) ≫ (𝟙 W ⊗ₘ v₄) ≫ (𝟙 W ⊗ₘ r₂)) := by
  have b0 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₁.hom) ≫ (splitLeft W (.comp (.of u₁) (.of v₁))).hom = (splitLeft W (.comp (.of t₃) (.of t₄))).hom ≫ (leftStrandLift κ₁ W).hom :=
      splitLeft_lift_h W κ₁
  have c0 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ t₂ ◁ κ₁.hom) ≫ (splitLeft W (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))).hom = (splitLeft W (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))).hom ≫ (𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom :=
      splitLeft_whiskerLeft W (.of t₂) (w₂ := (.comp (.of t₃) (.of t₄))) (w₂' := (.comp (.of u₁) (.of v₁))) κ₁.hom (leftStrandLift κ₁ W).hom b0
  have d0 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ t₁ ◁ (t₂ ◁ κ₁.hom)) ≫ (splitLeft W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))).hom = (splitLeft W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄))))).hom ≫ (𝟙 W ⊗ₘ t₁) ◁ ((𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom) :=
      splitLeft_whiskerLeft W (.of t₁) (w₂ := (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))) (w₂' := (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))) (t₂ ◁ κ₁.hom) ((𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom) c0
  have h0 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (t₁ ◁ (t₂ ◁ κ₁.hom))) ≫ (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))).hom = (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))))).hom ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom)) :=
      splitLeft_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄))))) (w₂' := (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))) (t₁ ◁ (t₂ ◁ κ₁.hom)) ((𝟙 W ⊗ₘ t₁) ◁ ((𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom)) d0
  have b1 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ t₂ u₁ v₁).inv) ≫ (splitLeft W (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))).hom = (splitLeft W (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))).hom ≫ (α_ (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ v₁)).inv :=
      splitLeft_assoc_inv W (.of t₂) (.of u₁) (.of v₁)
  have d1 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ t₁ ◁ (α_ t₂ u₁ v₁).inv) ≫ (splitLeft W (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))).hom = (splitLeft W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))).hom ≫ (𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ v₁)).inv :=
      splitLeft_whiskerLeft W (.of t₁) (w₂ := (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))) (w₂' := (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))) (α_ t₂ u₁ v₁).inv (α_ (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ v₁)).inv b1
  have h1 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (t₁ ◁ (α_ t₂ u₁ v₁).inv)) ≫ (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))).hom = (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))).hom ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ v₁)).inv) :=
      splitLeft_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))) (w₂' := (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))) (t₁ ◁ (α_ t₂ u₁ v₁).inv) ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ v₁)).inv) d1
  have b2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₂.hom) ≫ (splitLeft W (.comp (.of u₂) (.of v₂))).hom = (splitLeft W (.comp (.of t₂) (.of u₁))).hom ≫ (leftStrandLift κ₂ W).hom :=
      splitLeft_lift_h W κ₂
  have c2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₂.hom ▷ v₁) ≫ (splitLeft W (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))).hom = (splitLeft W (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))).hom ≫ (leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁) :=
      splitLeft_whiskerRight W (w₁ := (.comp (.of t₂) (.of u₁))) (w₁' := (.comp (.of u₂) (.of v₂))) κ₂.hom (leftStrandLift κ₂ W).hom b2 (.of v₁)
  have d2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ t₁ ◁ (κ₂.hom ▷ v₁)) ≫ (splitLeft W (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))).hom = (splitLeft W (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))).hom ≫ (𝟙 W ⊗ₘ t₁) ◁ ((leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁)) :=
      splitLeft_whiskerLeft W (.of t₁) (w₂ := (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))) (w₂' := (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))) (κ₂.hom ▷ v₁) ((leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁)) c2
  have h2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (t₁ ◁ (κ₂.hom ▷ v₁))) ≫ (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))).hom = (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))).hom ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁))) :=
      splitLeft_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))) (w₂' := (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))) (t₁ ◁ (κ₂.hom ▷ v₁)) ((𝟙 W ⊗ₘ t₁) ◁ ((leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁))) d2
  have b3 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ u₂ v₂ v₁).hom) ≫ (splitLeft W (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))).hom = (splitLeft W (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))).hom ≫ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₁)).hom :=
      splitLeft_assoc W (.of u₂) (.of v₂) (.of v₁)
  have d3 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ t₁ ◁ (α_ u₂ v₂ v₁).hom) ≫ (splitLeft W (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))).hom = (splitLeft W (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))).hom ≫ (𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₁)).hom :=
      splitLeft_whiskerLeft W (.of t₁) (w₂ := (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))) (w₂' := (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))) (α_ u₂ v₂ v₁).hom (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₁)).hom b3
  have h3 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (t₁ ◁ (α_ u₂ v₂ v₁).hom)) ≫ (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))).hom = (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))).hom ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₁)).hom) :=
      splitLeft_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))) (w₂' := (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))) (t₁ ◁ (α_ u₂ v₂ v₁).hom) ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₁)).hom) d3
  have b4 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ t₁ u₂ (v₂ ≫ v₁)).inv) ≫ (splitLeft W (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))).hom = (splitLeft W (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))).hom ≫ (α_ (𝟙 W ⊗ₘ t₁) (𝟙 W ⊗ₘ u₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv :=
      splitLeft_assoc_inv W (.of t₁) (.of u₂) (.comp (.of v₂) (.of v₁))
  have h4 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (α_ t₁ u₂ (v₂ ≫ v₁)).inv) ≫ (splitLeft W (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))).hom = (splitLeft W (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))).hom ≫ (𝟙 W ⊗ₘ a) ◁ (α_ (𝟙 W ⊗ₘ t₁) (𝟙 W ⊗ₘ u₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv :=
      splitLeft_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))) (w₂' := (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))) (α_ t₁ u₂ (v₂ ≫ v₁)).inv (α_ (𝟙 W ⊗ₘ t₁) (𝟙 W ⊗ₘ u₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv b4
  have b5 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₃.hom) ≫ (splitLeft W (.comp (.of u₃) (.of v₃))).hom = (splitLeft W (.comp (.of t₁) (.of u₂))).hom ≫ (leftStrandLift κ₃ W).hom :=
      splitLeft_lift_h W κ₃
  have c5 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₃.hom ▷ (v₂ ≫ v₁)) ≫ (splitLeft W (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))).hom = (splitLeft W (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))).hom ≫ (leftStrandLift κ₃ W).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁)) :=
      splitLeft_whiskerRight W (w₁ := (.comp (.of t₁) (.of u₂))) (w₁' := (.comp (.of u₃) (.of v₃))) κ₃.hom (leftStrandLift κ₃ W).hom b5 (.comp (.of v₂) (.of v₁))
  have h5 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (κ₃.hom ▷ (v₂ ≫ v₁))) ≫ (splitLeft W (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))).hom = (splitLeft W (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))).hom ≫ (𝟙 W ⊗ₘ a) ◁ ((leftStrandLift κ₃ W).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))) :=
      splitLeft_whiskerLeft W (.of a) (w₂ := (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))) (w₂' := (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))) (κ₃.hom ▷ (v₂ ≫ v₁)) ((leftStrandLift κ₃ W).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))) c5
  have b6 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ u₃ v₃ (v₂ ≫ v₁)).hom) ≫ (splitLeft W (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom = (splitLeft W (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))).hom ≫ (α_ (𝟙 W ⊗ₘ u₃) (𝟙 W ⊗ₘ v₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom :=
      splitLeft_assoc W (.of u₃) (.of v₃) (.comp (.of v₂) (.of v₁))
  have h6 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (α_ u₃ v₃ (v₂ ≫ v₁)).hom) ≫ (splitLeft W (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom = (splitLeft W (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))).hom ≫ (𝟙 W ⊗ₘ a) ◁ (α_ (𝟙 W ⊗ₘ u₃) (𝟙 W ⊗ₘ v₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom :=
      splitLeft_whiskerLeft W (.of a) (w₂ := (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))) (w₂' := (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (α_ u₃ v₃ (v₂ ≫ v₁)).hom (α_ (𝟙 W ⊗ₘ u₃) (𝟙 W ⊗ₘ v₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom b6
  have h7 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ a u₃ (v₃ ≫ v₂ ≫ v₁)).inv) ≫ (splitLeft W (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom = (splitLeft W (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom ≫ (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ u₃) ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv :=
      splitLeft_assoc_inv W (.of a) (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))
  have b8 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₄.hom) ≫ (splitLeft W (.comp (.of u₄) (.of v₄))).hom = (splitLeft W (.comp (.of a) (.of u₃))).hom ≫ (leftStrandLift κ₄ W).hom :=
      splitLeft_lift_h W κ₄
  have h8 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₄.hom ▷ (v₃ ≫ (v₂ ≫ v₁))) ≫ (splitLeft W (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom = (splitLeft W (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom ≫ (leftStrandLift κ₄ W).hom ▷ ((𝟙 W ⊗ₘ v₃) ≫ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))) :=
      splitLeft_whiskerRight W (w₁ := (.comp (.of a) (.of u₃))) (w₁' := (.comp (.of u₄) (.of v₄))) κ₄.hom (leftStrandLift κ₄ W).hom b8 (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))
  have h9 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ u₄ v₄ (v₃ ≫ v₂ ≫ v₁)).hom) ≫ (splitLeft W (.comp (.of u₄) (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom = (splitLeft W (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom ≫ (α_ (𝟙 W ⊗ₘ u₄) (𝟙 W ⊗ₘ v₄) ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom :=
      splitLeft_assoc W (.of u₄) (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))
  have b10 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom) ≫ (splitLeft W (.of r₂)).hom = (splitLeft W (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))).hom ≫ (tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom) :=
      splitLeft_lift₃_h W κ₅
  have d10 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ v₄ ◁ κ₅.hom) ≫ (splitLeft W (.comp (.of v₄) (.of r₂))).hom = (splitLeft W (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom ≫ (𝟙 W ⊗ₘ v₄) ◁ ((tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom)) :=
      splitLeft_whiskerLeft W (.of v₄) (w₂ := (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))) (w₂' := (.of r₂)) κ₅.hom ((tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom)) b10
  have h10 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ u₄ ◁ (v₄ ◁ κ₅.hom)) ≫ (splitLeft W (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))).hom = (splitLeft W (.comp (.of u₄) (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom ≫ (𝟙 W ⊗ₘ u₄) ◁ ((𝟙 W ⊗ₘ v₄) ◁ ((tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom))) :=
      splitLeft_whiskerLeft W (.of u₄) (w₂ := (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₂' := (.comp (.of v₄) (.of r₂))) (v₄ ◁ κ₅.hom) ((𝟙 W ⊗ₘ v₄) ◁ ((tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom))) d10
  have H : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ a ◁ (t₁ ◁ (t₂ ◁ κ₁.hom)) ≫ a ◁ (t₁ ◁ (α_ t₂ u₁ v₁).inv) ≫ a ◁ (t₁ ◁ (κ₂.hom ▷ v₁)) ≫ a ◁ (t₁ ◁ (α_ u₂ v₂ v₁).hom) ≫ a ◁ (α_ t₁ u₂ (v₂ ≫ v₁)).inv ≫ a ◁ (κ₃.hom ▷ (v₂ ≫ v₁)) ≫ a ◁ (α_ u₃ v₃ (v₂ ≫ v₁)).hom ≫ (α_ a u₃ (v₃ ≫ v₂ ≫ v₁)).inv ≫ κ₄.hom ▷ (v₃ ≫ v₂ ≫ v₁) ≫ (α_ u₄ v₄ (v₃ ≫ v₂ ≫ v₁)).hom ≫ u₄ ◁ (v₄ ◁ κ₅.hom)) ≫ (splitLadderEndMirror (u₄ := u₄) (v₄ := v₄) (r₂ := r₂) W).hom = (splitLadder0Mirror a t₁ t₂ t₃ t₄ W).hom ≫ ((𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom)) ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ v₁)).inv) ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁))) ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₁)).hom) ≫ (𝟙 W ⊗ₘ a) ◁ (α_ (𝟙 W ⊗ₘ t₁) (𝟙 W ⊗ₘ u₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv ≫ (𝟙 W ⊗ₘ a) ◁ ((leftStrandLift κ₃ W).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))) ≫ (𝟙 W ⊗ₘ a) ◁ (α_ (𝟙 W ⊗ₘ u₃) (𝟙 W ⊗ₘ v₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom ≫ (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ u₃) ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv ≫ (leftStrandLift κ₄ W).hom ▷ ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁)) ≫ (α_ (𝟙 W ⊗ₘ u₄) (𝟙 W ⊗ₘ v₄) ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom ≫ (𝟙 W ⊗ₘ u₄) ◁ ((𝟙 W ⊗ₘ v₄) ◁ ((tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom)))) :=
      (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h0 (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h1 (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h2 (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h3 (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))) (w₁ := (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h4 (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h5 (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h6 (splitLeft_rot_comp W (w₀ := (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))) (w₁ := (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h7 (splitLeft_rot_comp W (w₀ := (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h8 (splitLeft_rot_comp W (w₀ := (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.of u₄) (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h9 h10))))))))))
  have hT : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ tailPass a t₁ t₂ t₃ t₄ κ₁ κ₂ κ₃ κ₄ κ₅) = (splitLadder0Mirror a t₁ t₂ t₃ t₄ W).hom ≫ ((𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((𝟙 W ⊗ₘ t₂) ◁ (leftStrandLift κ₁ W).hom)) ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ u₁) (𝟙 W ⊗ₘ v₁)).inv) ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ ((leftStrandLift κ₂ W).hom ▷ (𝟙 W ⊗ₘ v₁))) ≫ (𝟙 W ⊗ₘ a) ◁ ((𝟙 W ⊗ₘ t₁) ◁ (α_ (𝟙 W ⊗ₘ u₂) (𝟙 W ⊗ₘ v₂) (𝟙 W ⊗ₘ v₁)).hom) ≫ (𝟙 W ⊗ₘ a) ◁ (α_ (𝟙 W ⊗ₘ t₁) (𝟙 W ⊗ₘ u₂) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv ≫ (𝟙 W ⊗ₘ a) ◁ ((leftStrandLift κ₃ W).hom ▷ ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))) ≫ (𝟙 W ⊗ₘ a) ◁ (α_ (𝟙 W ⊗ₘ u₃) (𝟙 W ⊗ₘ v₃) ((𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom ≫ (α_ (𝟙 W ⊗ₘ a) (𝟙 W ⊗ₘ u₃) ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).inv ≫ (leftStrandLift κ₄ W).hom ▷ ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁)) ≫ (α_ (𝟙 W ⊗ₘ u₄) (𝟙 W ⊗ₘ v₄) ((𝟙 W ⊗ₘ v₃) ≫ (𝟙 W ⊗ₘ v₂) ≫ (𝟙 W ⊗ₘ v₁))).hom ≫ (𝟙 W ⊗ₘ u₄) ◁ ((𝟙 W ⊗ₘ v₄) ◁ ((tensorLeftComp₃ W v₃ v₂ v₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ κ₅.hom)))) ≫ (splitLadderEndMirror (u₄ := u₄) (v₄ := v₄) (r₂ := r₂) W).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact H
  rw [hT, splitLadder0Mirror_eq, splitLadderEndMirror_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  bicategory

end Ladder

section Interchange

variable {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')

/-- Mirror of `blockInterchange_inv_tailSplit` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse interchange at a composite block, the second block's tensorator after it moved to the other side. -/
theorem blockInterchange_inv_tailSplit_mirror :
    (blockInterchange G (u ≫ v)).hom ≫ (G ⊗ₘ 𝟙 X) ◁ (tensorLeftComp Y' u v).inv =
      (tensorLeftComp Y u v).inv ▷ (G ⊗ₘ 𝟙 X'') ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ u) ◁ (blockInterchange G v).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange G u).hom ▷ (𝟙 Y' ⊗ₘ v) ≫ (α_ _ _ _).hom := by
  rw [blockInterchange_comp_right]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- Mirror of `blockInterchange_inv_frontSplit` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse interchange at a composite block, solved for the second block's passage alone. -/
theorem blockInterchange_inv_frontSplit_mirror :
    (tensorLeftComp Y u v).inv ▷ (G ⊗ₘ 𝟙 X'') ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ u) ◁ (blockInterchange G v).hom =
      (blockInterchange G (u ≫ v)).hom ≫ (G ⊗ₘ 𝟙 X) ◁ (tensorLeftComp Y' u v).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange G u).inv ▷ (𝟙 Y' ⊗ₘ v) ≫ (α_ _ _ _).hom := by
  rw [blockInterchange_comp_right]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id, hom_inv_whiskerRight_assoc]

/-- Mirror of `blockInterchange_inv_merge` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse interchange at a composite block, the block merged in front. -/
theorem blockInterchange_inv_merge_mirror :
    (tensorLeftComp Y u v).hom ▷ (G ⊗ₘ 𝟙 X'') ≫ (blockInterchange G (u ≫ v)).hom =
      (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ u) ◁ (blockInterchange G v).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange G u).hom ▷ (𝟙 Y' ⊗ₘ v) ≫ (α_ _ _ _).hom ≫ (G ⊗ₘ 𝟙 X) ◁ (tensorLeftComp Y' u v).hom := by
  rw [blockInterchange_comp_right, hom_inv_whiskerRight_assoc]

end Interchange

section Join

variable {I₀ I₁ I₂ A A₁ A₂ A₃ A₁' A₂' Y Y' : B} (p₁ : I₀ ⟶ I₁) (p₂ : I₁ ⟶ I₂) (p₃ : I₂ ⟶ Y ⊗ A) (x : A ⟶ A₁) (a : A₁ ⟶ A₂) (t : A₂ ⟶ A₃) {q : A₁ ⟶ A₁'}
  {r₁ : A₁' ⟶ A₂'} {r₂ : A₂' ⟶ A₃} (η : a ≫ t ⟶ q ≫ r₁ ≫ r₂) {x' : A ⟶ A₁'} (j : x ≫ q ⟶ x') (g : Y ⟶ Y')

set_option maxHeartbeats 3200000 in
/-- Mirror of `tailJoinPastBlock` (`SortBotLevelsBottomCutJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The join past the block.** At the strand `(−) ⊗ 1_Y` before the block `U ⊗ g`: the lift of `η : a ⊙ t ⟶ q ⊙ r₁ ⊙ r₂` on the factors `a ⊗ 1`,
`t ⊗ 1`, the join `j : x ⊙ q ⟶ x'` of `x ⊗ 1` with `q ⊗ 1`, the split of `r₁ ⊙ r₂`, the two interchanges of `r₂ ⊗ 1`, `r₁ ⊗ 1` with the block and
`blockUnitMerge x' g`; equals: the two interchanges of `t ⊗ 1`, `a ⊗ 1` with the block, `blockUnitMerge x g`, then at the strand `(−) ⊗ 1_{Y'}`
after the block the lift of `η`, the split of `r₁ ⊙ r₂`, and the join of `x ⊗ g` with `q ⊗ 1` (`compTensorLeftId g x q`, `⊗(j, 1)`).
Step (5) of `bottom_eq_cut_qhalf_mirror`: `QhalfMirror`'s (γ)(δ) against `omegaBotOpenMirrorMirror`'s tail. Through `blockInterchange_comp_right` (the interchange at the
composite blocks `r₁ ⊙ r₂`, `q ⊙ r₁ ⊙ r₂`, `a ⊙ t`), `blockInterchange_natural_right` (at `η`), `blockUnitMerge_natural_right` (at `j`) and
`blockUnitMerge_comp_right_interchange` (the merge at `x ⊙ q`); three `whisker_exchange`s. The inverse interchange at a composite block is lv's landed
`blockInterchange_comp_right` (`SortBotLevelsCoevExtractEqMirror`), solved here in the three forms the join needs. -/
theorem tailJoinPastBlockMirror :
    𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫ p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((tensorLeftComp Y a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ≫ (tensorLeftComp Y q (r₁ ≫ r₂)).inv) ▷ (g ⊗ₘ 𝟙 A₃))))) ⊗≫ p₁ ◁ (p₂ ◁ (p₃ ◁ ((((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ (𝟙 Y ⊗ₘ (r₁ ≫ r₂))) ▷ (g ⊗ₘ 𝟙 A₃)))) ⊗≫ p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x') ◁ ((tensorLeftComp Y r₁ r₂).inv ▷ (g ⊗ₘ 𝟙 A₃))))) ⊗≫ p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x') ◁ ((𝟙 Y ⊗ₘ r₁) ◁ (blockInterchange g r₂).hom)))) ⊗≫ p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x') ◁ ((blockInterchange g r₁).hom ▷ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫ p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫ 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) =
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x).hom ▷ ((𝟙 Y' ⊗ₘ a) ≫ (𝟙 Y' ⊗ₘ t))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((g ⊗ₘ x) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((g ⊗ₘ x) ◁ ((𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorLeftId g x q).hom ≫ (tensorFun B).map₂ (𝟙 g ×ₘ j)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
  calc _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
        p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((tensorLeftComp Y a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ≫ (tensorLeftComp Y q (r₁ ≫ r₂)).inv) ▷ (g ⊗ₘ 𝟙 A₃))))) ⊗≫
        p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((𝟙 Y ⊗ₘ (r₁ ≫ r₂)) ≫ (g ⊗ₘ 𝟙 A₃)) ≫ (𝟙 Y ⊗ₘ x') ◁ ((tensorLeftComp Y r₁ r₂).inv ▷ (g ⊗ₘ 𝟙 A₃) ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ r₁) ◁ (blockInterchange g r₂).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange g r₁).hom ▷ (𝟙 Y' ⊗ₘ r₂) ≫ (α_ _ _ _).hom)))) ⊗≫
        p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
        𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((tensorLeftComp Y a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ≫ (tensorLeftComp Y q (r₁ ≫ r₂)).inv) ▷ (g ⊗ₘ 𝟙 A₃))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ q)) ◁ ((tensorLeftComp Y r₁ r₂).inv ▷ (g ⊗ₘ 𝟙 A₃) ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ r₁) ◁ (blockInterchange g r₂).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange g r₁).hom ▷ (𝟙 Y' ⊗ₘ r₂) ≫ (α_ _ _ _).hom) ≫ ((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [← whisker_exchange ((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ((tensorLeftComp Y r₁ r₂).inv ▷ (g ⊗ₘ 𝟙 A₃) ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ r₁) ◁ (blockInterchange g r₂).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange g r₁).hom ▷ (𝟙 Y' ⊗ₘ r₂) ≫ (α_ _ _ _).hom)]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((tensorLeftComp Y a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ≫ (tensorLeftComp Y q (r₁ ≫ r₂)).inv) ▷ (g ⊗ₘ 𝟙 A₃))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ q)) ◁ ((blockInterchange g (r₁ ≫ r₂)).hom ≫ (g ⊗ₘ 𝟙 A₁') ◁ (tensorLeftComp Y' r₁ r₂).inv)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [blockInterchange_inv_tailSplit_mirror]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((tensorLeftComp Y a t).hom ▷ (g ⊗ₘ 𝟙 A₃) ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ▷ (g ⊗ₘ 𝟙 A₃) ≫ ((tensorLeftComp Y q (r₁ ≫ r₂)).inv ▷ (g ⊗ₘ 𝟙 A₃) ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ q) ◁ (blockInterchange g (r₁ ≫ r₂)).hom))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ q) ◁ ((g ⊗ₘ 𝟙 A₁') ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((tensorLeftComp Y a t).hom ▷ (g ⊗ₘ 𝟙 A₃) ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ▷ (g ⊗ₘ 𝟙 A₃) ≫ ((blockInterchange g (q ≫ r₁ ≫ r₂)).hom ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange g q).inv ▷ (𝟙 Y' ⊗ₘ (r₁ ≫ r₂)) ≫ (α_ _ _ _).hom))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ q) ◁ ((g ⊗ₘ 𝟙 A₁') ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [blockInterchange_inv_frontSplit_mirror]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((tensorLeftComp Y a t).hom ▷ (g ⊗ₘ 𝟙 A₃) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ▷ (g ⊗ₘ 𝟙 A₃) ≫ (blockInterchange g (q ≫ r₁ ≫ r₂)).hom) ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange g q).inv ▷ (𝟙 Y' ⊗ₘ (r₁ ≫ r₂)) ≫ (α_ _ _ _).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ q) ◁ ((g ⊗ₘ 𝟙 A₁') ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((tensorLeftComp Y a t).hom ▷ (g ⊗ₘ 𝟙 A₃) ≫ ((blockInterchange g (a ≫ t)).hom ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η)) ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange g q).inv ▷ (𝟙 Y' ⊗ₘ (r₁ ≫ r₂)) ≫ (α_ _ _ _).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ q) ◁ ((g ⊗ₘ 𝟙 A₁') ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [blockInterchange_natural_right]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((tensorLeftComp Y a t).hom ▷ (g ⊗ₘ 𝟙 A₃) ≫ (blockInterchange g (a ≫ t)).hom) ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange g q).inv ▷ (𝟙 Y' ⊗ₘ (r₁ ≫ r₂)) ≫ (α_ _ _ _).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ q) ◁ ((g ⊗ₘ 𝟙 A₁') ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t) ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorLeftComp Y' a t).hom) ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (g ⊗ₘ 𝟙 A₁) ◁ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange g q).inv ▷ (𝟙 Y' ⊗ₘ (r₁ ≫ r₂)) ≫ (α_ _ _ _).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ q) ◁ ((g ⊗ₘ 𝟙 A₁') ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [blockInterchange_inv_merge_mirror]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g q).inv ▷ (𝟙 Y' ⊗ₘ (r₁ ≫ r₂)) ≫ ((𝟙 Y ⊗ₘ q) ≫ (g ⊗ₘ 𝟙 A₁')) ◁ (tensorLeftComp Y' r₁ r₂).inv)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((g ⊗ₘ 𝟙 A₁) ≫ (𝟙 Y' ⊗ₘ q)) ◁ (tensorLeftComp Y' r₁ r₂).inv ≫ (blockInterchange g q).inv ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ ((g ⊗ₘ 𝟙 A₁') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x').hom ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [← whisker_exchange (blockInterchange g q).inv (tensorLeftComp Y' r₁ r₂).inv]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g q).inv ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ▷ (g ⊗ₘ 𝟙 A₁') ≫ ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j) ▷ (g ⊗ₘ 𝟙 A₁') ≫ (unitBlockMerge g x').hom)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g q).inv ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorLeftComp Y x q).hom ▷ (g ⊗ₘ 𝟙 A₁') ≫ (((tensorLeftComp Y x q).inv ▷ (g ⊗ₘ 𝟙 A₁') ≫ (α_ _ _ _).hom ≫ (𝟙 Y ⊗ₘ x) ◁ (blockInterchange g q).hom ≫ (α_ _ _ _).inv ≫ (unitBlockMerge g x).hom ▷ (𝟙 Y' ⊗ₘ q) ≫ (compTensorLeftId g x q).hom) ≫ (tensorFun B).map₂ (𝟙 g ×ₘ j))) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [unitBlockMerge_natural_right, unitBlockMerge_comp_right_interchange]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ (((blockInterchange g q).inv ≫ (blockInterchange g q).hom) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((unitBlockMerge g x).hom ▷ (𝟙 Y' ⊗ₘ q)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorLeftId g x q).hom ≫ (tensorFun B).map₂ (𝟙 g ×ₘ j)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        simp only [Category.assoc, hom_inv_whiskerRight_assoc]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((g ⊗ₘ 𝟙 A₁) ◁ ((𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 ((g ⊗ₘ 𝟙 A₁) ≫ (𝟙 Y' ⊗ₘ q))) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((unitBlockMerge g x).hom ▷ (𝟙 Y' ⊗ₘ q)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorLeftId g x q).hom ≫ (tensorFun B).map₂ (𝟙 g ×ₘ j)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [Iso.inv_hom_id]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((𝟙 Y ⊗ₘ x) ≫ (g ⊗ₘ 𝟙 A₁)) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv) ≫ (unitBlockMerge g x).hom ▷ ((𝟙 Y' ⊗ₘ q) ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorLeftId g x q).hom ≫ (tensorFun B).map₂ (𝟙 g ×ₘ j)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (𝟙 Y ⊗ₘ x) ≫ (𝟙 Y ⊗ₘ a) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((𝟙 Y ⊗ₘ a) ◁ (blockInterchange g t).hom)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((𝟙 Y ⊗ₘ x) ◁ ((blockInterchange g a).hom ▷ (𝟙 Y' ⊗ₘ t))))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ ((unitBlockMerge g x).hom ▷ ((𝟙 Y' ⊗ₘ a) ≫ (𝟙 Y' ⊗ₘ t)) ≫ (g ⊗ₘ x) ◁ ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv)))) ⊗≫
          p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorLeftId g x q).hom ≫ (tensorFun B).map₂ (𝟙 g ×ₘ j)) ▷ ((𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂))))) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (g ⊗ₘ x') ≫ (𝟙 Y' ⊗ₘ r₁) ≫ (𝟙 Y' ⊗ₘ r₂)) := by
        rw [whisker_exchange (unitBlockMerge g x).hom ((tensorLeftComp Y' a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ η) ≫ (tensorLeftComp Y' q (r₁ ≫ r₂)).inv ≫ (𝟙 Y' ⊗ₘ q) ◁ (tensorLeftComp Y' r₁ r₂).inv)]
    _ = _ := by
        bicategory

end Join

end Cattrace.MonoidalBicategory
