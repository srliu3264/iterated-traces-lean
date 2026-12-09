import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeCompLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitRightCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCells

/-!
# `bottom_eq_cut_qhalf`, part E (the join): the pass ladder lifted letter by letter, and the join of `Q` past the block `M ⊗ 1`

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's steps (4)–(5), BOXES_WORDS §4). Generic lemmas on
the tensorator cells of `MonoidalBicategoryWeak`:
* `tailPass`: the ladder cell (the last letter passes four letters backwards, the three left behind merged) — `Qhalf`'s (γ) at the strand `S'`;
* `liftLadder`: its lift to the strand `(−) ⊗ 1_W` read letter by letter — rj's `rightStrandLift` at each rung (`SortBotLevelsBoxesClosing`),
  through the kit's `h`-form (`splitRight_lift_h`, `splitRight_lift₃_h`; SB's `splitRight_whiskerLeft`, et's `splitRight_whiskerRight`, `splitRight_two_hom`);
* `tailJoinPastBlock`: the lift of `η : a ⊙ t ⟶ q ⊙ r₁ ⊙ r₂` and the join `j : x ⊙ q ⟶ x'` at the strand before the interchange with the block `g`
  equal the interchange first and the lift and the join after it (lv's `blockInterchange_comp_left_inv` solved in three forms,
  `blockInterchange_inv_natural_left_weak`, `blockUnitMerge_comp_left`, `blockUnitMerge_natural_left`).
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
/-- The `h`-form of a 2-isomorphism of two letters: its lift is rj's `rightStrandLift`. -/
theorem splitRight_lift_h {Y' : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') :
    (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of f') (.of g'))).hom =
      (splitRight W (.comp (.of f) (.of g))).hom ≫ (rightStrandLift n W).hom := by
  rw [splitRight_two_hom, splitRight_two_hom, rightStrandLift_hom, Iso.inv_hom_id_assoc]

/-- The `h`-form of a 2-isomorphism merging three letters into one: its lift is `tensorRightComp₃` followed by `⊗(n, 1)`. -/
theorem splitRight_lift₃_h {V : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ V} {r : X ⟶ V} (n : s₁ ≫ s₂ ≫ s₃ ≅ r) :
    (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.of r)).hom =
      (splitRight W (.comp (.of s₁) (.comp (.of s₂) (.of s₃)))).hom ≫
        ((tensorRightComp₃ s₁ s₂ s₃ W).hom ≫ (tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 W))) := by
  simp only [splitRight_comp_hom, splitRight_of, wordR_of, wordR_comp, Word.eval_of, Word.eval_comp, Iso.refl_hom, id_whiskerRight,
    whiskerLeft_id, Category.id_comp, Category.comp_id, tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]

end Kit

section Ladder

variable {A₀ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ : B} (a : A₀ ⟶ A₁) (t₁ : A₁ ⟶ A₂) (t₂ : A₂ ⟶ A₃) (t₃ : A₃ ⟶ A₄) (t₄ : A₄ ⟶ A₅)
  {u₁ : A₃ ⟶ B₁} {v₁ : B₁ ⟶ A₅} {u₂ : A₂ ⟶ B₂} {v₂ : B₂ ⟶ B₁} {u₃ : A₁ ⟶ B₃} {v₃ : B₃ ⟶ B₂} {u₄ : A₀ ⟶ B₄} {v₄ : B₄ ⟶ B₃}
  {r₂ : B₃ ⟶ A₅}
  (κ₁ : t₃ ≫ t₄ ≅ u₁ ≫ v₁) (κ₂ : t₂ ≫ u₁ ≅ u₂ ≫ v₂) (κ₃ : t₁ ≫ u₂ ≅ u₃ ≫ v₃) (κ₄ : a ≫ u₃ ≅ u₄ ≫ v₄) (κ₅ : v₃ ≫ v₂ ≫ v₁ ≅ r₂) (W : B)

/-- **The pass ladder**: the last letter `t₄` passes the four letters `t₃`, `t₂`, `t₁`, `a` backwards (`κ₁ … κ₄`, each a 2-isomorphism of two
consecutive letters), and the three letters it left behind are merged (`κ₅`); the re-associations between the rungs written out. At the instance
(`qPassTail`: `a = a•_{PP',P,S'}`, `t₁ … t₄` the closing letters `a_P`, `U ⊗ eP`, `R_P` and `Q` at `S'`, `κ₁ … κ₄ = k9Gen … k12Gen`, `κ₅ = tensorRightComp₃`)
this is the Q-pass of `Qhalf`'s (γ) on the factors before the closing. -/
abbrev tailPass : a ≫ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ⟶ u₄ ≫ v₄ ≫ r₂ :=
  a ◁ (t₁ ◁ (t₂ ◁ κ₁.hom)) ≫ a ◁ (t₁ ◁ (α_ t₂ u₁ v₁).inv) ≫ a ◁ (t₁ ◁ (κ₂.hom ▷ v₁)) ≫ a ◁ (t₁ ◁ (α_ u₂ v₂ v₁).hom) ≫ a ◁ (α_ t₁ u₂ (v₂ ≫ v₁)).inv ≫ a ◁ (κ₃.hom ▷ (v₂ ≫ v₁)) ≫ a ◁ (α_ u₃ v₃ (v₂ ≫ v₁)).hom ≫ (α_ a u₃ (v₃ ≫ v₂ ≫ v₁)).inv ≫ κ₄.hom ▷ (v₃ ≫ v₂ ≫ v₁) ≫ (α_ u₄ v₄ (v₃ ≫ v₂ ≫ v₁)).hom ≫ u₄ ◁ (v₄ ◁ κ₅.hom)

/-- `splitRight` along the ladder's first word, boundary written out. -/
abbrev splitLadder0 : ((a ≫ t₁ ≫ t₂ ≫ t₃ ≫ t₄) ⊗ₘ 𝟙 W) ≅ ((a ⊗ₘ 𝟙 W) ≫ ((t₁ ⊗ₘ 𝟙 W) ≫ ((t₂ ⊗ₘ 𝟙 W) ≫ ((t₃ ⊗ₘ 𝟙 W) ≫ (t₄ ⊗ₘ 𝟙 W))))) :=
  splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))))

/-- `splitRight` along the ladder's last word, boundary written out. -/
abbrev splitLadderEnd : ((u₄ ≫ v₄ ≫ r₂) ⊗ₘ 𝟙 W) ≅ ((u₄ ⊗ₘ 𝟙 W) ≫ ((v₄ ⊗ₘ 𝟙 W) ≫ (r₂ ⊗ₘ 𝟙 W))) :=
  splitRight W (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))

theorem splitLadder0_eq :
    splitLadder0 a t₁ t₂ t₃ t₄ W =
      (tensorRightComp a (t₁ ≫ t₂ ≫ t₃ ≫ t₄) W).symm ≪≫
        whiskerLeftIso (a ⊗ₘ 𝟙 W) ((tensorRightComp t₁ (t₂ ≫ t₃ ≫ t₄) W).symm ≪≫
          whiskerLeftIso (t₁ ⊗ₘ 𝟙 W) ((tensorRightComp t₂ (t₃ ≫ t₄) W).symm ≪≫ whiskerLeftIso (t₂ ⊗ₘ 𝟙 W) (tensorRightComp t₃ t₄ W).symm)) := by
  ext
  simp only [splitLadder0, splitRight_comp_hom, splitRight_of, wordR_of, wordR_comp, Word.eval_comp, Word.eval_of, Iso.refl_hom,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem splitLadderEnd_eq :
    splitLadderEnd (u₄ := u₄) (v₄ := v₄) (r₂ := r₂) W =
      (tensorRightComp u₄ (v₄ ≫ r₂) W).symm ≪≫ whiskerLeftIso (u₄ ⊗ₘ 𝟙 W) (tensorRightComp v₄ r₂ W).symm := by
  ext
  simp only [splitLadderEnd, splitRight_comp_hom, splitRight_of, wordR_of, wordR_comp, Word.eval_comp, Word.eval_of, Iso.refl_hom,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The ladder lifted to the strand `(−) ⊗ 1_W`, letter by letter.** The merged lift of `tailPass` (the letters merged into the block
`a ⊙ t₁ ⊙ … ⊙ t₄`, `⊗(tailPass, 1)`, the block split into `u₄ ⊙ v₄ ⊙ r₂`) equals the tail split into its four letters and the rungs lifted one by one:
rj's `rightStrandLift κᵢ W` at each pair of letters, `tensorRightComp₃` and `⊗(κ₅, 1)` at the merge. The kit's `h`-form composed along the eleven
rungs (`splitRight_lift_h`, `splitRight_whiskerLeft`, et's `splitRight_whiskerRight`, `splitRight_assoc`, `splitRight_rot_comp`). -/
theorem liftLadder :
    (tensorRightComp a (t₁ ≫ t₂ ≫ t₃ ≫ t₄) W).hom ≫ (tensorFun B).map₂ (tailPass a t₁ t₂ t₃ t₄ κ₁ κ₂ κ₃ κ₄ κ₅ ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp u₄ (v₄ ≫ r₂) W).inv ≫ (u₄ ⊗ₘ 𝟙 W) ◁ (tensorRightComp v₄ r₂ W).inv =
    𝟙 ((a ⊗ₘ 𝟙 W) ≫ ((t₁ ≫ t₂ ≫ t₃ ≫ t₄) ⊗ₘ 𝟙 W)) ⊗≫
      (a ⊗ₘ 𝟙 W) ◁ ((tensorRightComp t₁ (t₂ ≫ t₃ ≫ t₄) W).inv ≫ (t₁ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp t₂ (t₃ ≫ t₄) W).inv ≫ (t₂ ⊗ₘ 𝟙 W) ◁ (tensorRightComp t₃ t₄ W).inv)) ⊗≫
      (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((t₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift κ₁ W).hom)) ⊗≫
      (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W))) ⊗≫
      (a ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₃ W).hom ▷ ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))) ⊗≫
      (rightStrandLift κ₄ W).hom ▷ ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W)) ⊗≫
      (u₄ ⊗ₘ 𝟙 W) ◁ ((v₄ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W)))) ⊗≫
      𝟙 ((u₄ ⊗ₘ 𝟙 W) ≫ (v₄ ⊗ₘ 𝟙 W) ≫ (r₂ ⊗ₘ 𝟙 W)) := by
  have b0 : (tensorFun B).map₂ (κ₁.hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₁) (.of v₁))).hom = (splitRight W (.comp (.of t₃) (.of t₄))).hom ≫ (rightStrandLift κ₁ W).hom :=
    splitRight_lift_h W κ₁
  have c0 : (tensorFun B).map₂ (t₂ ◁ (κ₁.hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))).hom = (splitRight W (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))).hom ≫ (t₂ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₁ W).hom) :=
    splitRight_whiskerLeft W (.of t₂) (w₂ := (.comp (.of t₃) (.of t₄))) (w₂' := (.comp (.of u₁) (.of v₁))) (κ₁.hom) ((rightStrandLift κ₁ W).hom) b0
  have d0 : (tensorFun B).map₂ (t₁ ◁ (t₂ ◁ κ₁.hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))).hom = (splitRight W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄))))).hom ≫ (t₁ ⊗ₘ 𝟙 W) ◁ ((t₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift κ₁ W).hom) :=
    splitRight_whiskerLeft W (.of t₁) (w₂ := (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))) (w₂' := (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))) (t₂ ◁ κ₁.hom) ((t₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift κ₁ W).hom) c0
  have h0 : (tensorFun B).map₂ (a ◁ (t₁ ◁ (t₂ ◁ κ₁.hom)) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))).hom = (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))))).hom ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((t₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift κ₁ W).hom)) :=
    splitRight_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄))))) (w₂' := (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))) (t₁ ◁ (t₂ ◁ κ₁.hom)) ((t₁ ⊗ₘ 𝟙 W) ◁ ((t₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift κ₁ W).hom)) d0
  have b1 : (tensorFun B).map₂ ((α_ t₂ u₁ v₁).inv ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))).hom = (splitRight W (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))).hom ≫ (α_ (t₂ ⊗ₘ 𝟙 W) (u₁ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).inv :=
    splitRight_assoc_inv W (.of t₂) (.of u₁) (.of v₁)
  have d1 : (tensorFun B).map₂ (t₁ ◁ ((α_ t₂ u₁ v₁).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))).hom = (splitRight W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))).hom ≫ (t₁ ⊗ₘ 𝟙 W) ◁ ((α_ (t₂ ⊗ₘ 𝟙 W) (u₁ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).inv) :=
    splitRight_whiskerLeft W (.of t₁) (w₂ := (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))) (w₂' := (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))) ((α_ t₂ u₁ v₁).inv) ((α_ (t₂ ⊗ₘ 𝟙 W) (u₁ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).inv) b1
  have h1 : (tensorFun B).map₂ (a ◁ (t₁ ◁ (α_ t₂ u₁ v₁).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))).hom = (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))).hom ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (t₂ ⊗ₘ 𝟙 W) (u₁ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).inv) :=
    splitRight_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁))))) (w₂' := (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))) (t₁ ◁ (α_ t₂ u₁ v₁).inv) ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (t₂ ⊗ₘ 𝟙 W) (u₁ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).inv) d1
  have b2 : (tensorFun B).map₂ (κ₂.hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₂) (.of v₂))).hom = (splitRight W (.comp (.of t₂) (.of u₁))).hom ≫ (rightStrandLift κ₂ W).hom :=
    splitRight_lift_h W κ₂
  have c2 : (tensorFun B).map₂ (κ₂.hom ▷ v₁ ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))).hom = (splitRight W (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))).hom ≫ (rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W) :=
    splitRight_whiskerRight W (w₁ := (.comp (.of t₂) (.of u₁))) (w₁' := (.comp (.of u₂) (.of v₂))) (.of v₁) (κ₂.hom) ((rightStrandLift κ₂ W).hom) b2
  have d2 : (tensorFun B).map₂ (t₁ ◁ (κ₂.hom ▷ v₁) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))).hom = (splitRight W (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))).hom ≫ (t₁ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W)) :=
    splitRight_whiskerLeft W (.of t₁) (w₂ := (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))) (w₂' := (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))) (κ₂.hom ▷ v₁) ((rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W)) c2
  have h2 : (tensorFun B).map₂ (a ◁ (t₁ ◁ (κ₂.hom ▷ v₁)) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))).hom = (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))).hom ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W))) :=
    splitRight_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁)))) (w₂' := (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))) (t₁ ◁ (κ₂.hom ▷ v₁)) ((t₁ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W))) d2
  have b3 : (tensorFun B).map₂ ((α_ u₂ v₂ v₁).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))).hom = (splitRight W (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))).hom ≫ (α_ (u₂ ⊗ₘ 𝟙 W) (v₂ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).hom :=
    splitRight_assoc W (.of u₂) (.of v₂) (.of v₁)
  have d3 : (tensorFun B).map₂ (t₁ ◁ ((α_ u₂ v₂ v₁).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))).hom = (splitRight W (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))).hom ≫ (t₁ ⊗ₘ 𝟙 W) ◁ ((α_ (u₂ ⊗ₘ 𝟙 W) (v₂ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).hom) :=
    splitRight_whiskerLeft W (.of t₁) (w₂ := (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))) (w₂' := (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))) ((α_ u₂ v₂ v₁).hom) ((α_ (u₂ ⊗ₘ 𝟙 W) (v₂ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).hom) b3
  have h3 : (tensorFun B).map₂ (a ◁ (t₁ ◁ (α_ u₂ v₂ v₁).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))).hom = (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))).hom ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (u₂ ⊗ₘ 𝟙 W) (v₂ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).hom) :=
    splitRight_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁)))) (w₂' := (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))) (t₁ ◁ (α_ u₂ v₂ v₁).hom) ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (u₂ ⊗ₘ 𝟙 W) (v₂ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).hom) d3
  have b4 : (tensorFun B).map₂ ((α_ t₁ u₂ (v₂ ≫ v₁)).inv ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))).hom = (splitRight W (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))).hom ≫ (α_ (t₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv :=
    splitRight_assoc_inv W (.of t₁) (.of u₂) (.comp (.of v₂) (.of v₁))
  have h4 : (tensorFun B).map₂ (a ◁ ((α_ t₁ u₂ (v₂ ≫ v₁)).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))).hom = (splitRight W (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))).hom ≫ (a ⊗ₘ 𝟙 W) ◁ ((α_ (t₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv) :=
    splitRight_whiskerLeft W (.of a) (w₂ := (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁))))) (w₂' := (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))) ((α_ t₁ u₂ (v₂ ≫ v₁)).inv) ((α_ (t₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv) b4
  have b5 : (tensorFun B).map₂ (κ₃.hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₃) (.of v₃))).hom = (splitRight W (.comp (.of t₁) (.of u₂))).hom ≫ (rightStrandLift κ₃ W).hom :=
    splitRight_lift_h W κ₃
  have c5 : (tensorFun B).map₂ (κ₃.hom ▷ (v₂ ≫ v₁) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))).hom = (splitRight W (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))).hom ≫ (rightStrandLift κ₃ W).hom ▷ ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W)) :=
    splitRight_whiskerRight W (w₁ := (.comp (.of t₁) (.of u₂))) (w₁' := (.comp (.of u₃) (.of v₃))) (.comp (.of v₂) (.of v₁)) (κ₃.hom) ((rightStrandLift κ₃ W).hom) b5
  have h5 : (tensorFun B).map₂ (a ◁ (κ₃.hom ▷ (v₂ ≫ v₁)) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))).hom = (splitRight W (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))).hom ≫ (a ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₃ W).hom ▷ ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))) :=
    splitRight_whiskerLeft W (.of a) (w₂ := (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁)))) (w₂' := (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))) (κ₃.hom ▷ (v₂ ≫ v₁)) ((rightStrandLift κ₃ W).hom ▷ ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))) c5
  have b6 : (tensorFun B).map₂ ((α_ u₃ v₃ (v₂ ≫ v₁)).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom = (splitRight W (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))).hom ≫ (α_ (u₃ ⊗ₘ 𝟙 W) (v₃ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom :=
    splitRight_assoc W (.of u₃) (.of v₃) (.comp (.of v₂) (.of v₁))
  have h6 : (tensorFun B).map₂ (a ◁ ((α_ u₃ v₃ (v₂ ≫ v₁)).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom = (splitRight W (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))).hom ≫ (a ⊗ₘ 𝟙 W) ◁ ((α_ (u₃ ⊗ₘ 𝟙 W) (v₃ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom) :=
    splitRight_whiskerLeft W (.of a) (w₂ := (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁)))) (w₂' := (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) ((α_ u₃ v₃ (v₂ ≫ v₁)).hom) ((α_ (u₃ ⊗ₘ 𝟙 W) (v₃ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom) b6
  have h7 : (tensorFun B).map₂ ((α_ a u₃ (v₃ ≫ v₂ ≫ v₁)).inv ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom = (splitRight W (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom ≫ (α_ (a ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W) ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv :=
    splitRight_assoc_inv W (.of a) (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))
  have b8 : (tensorFun B).map₂ (κ₄.hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₄) (.of v₄))).hom = (splitRight W (.comp (.of a) (.of u₃))).hom ≫ (rightStrandLift κ₄ W).hom :=
    splitRight_lift_h W κ₄
  have h8 : (tensorFun B).map₂ (κ₄.hom ▷ (v₃ ≫ (v₂ ≫ v₁)) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom = (splitRight W (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom ≫ (rightStrandLift κ₄ W).hom ▷ ((v₃ ⊗ₘ 𝟙 W) ≫ ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))) :=
    splitRight_whiskerRight W (w₁ := (.comp (.of a) (.of u₃))) (w₁' := (.comp (.of u₄) (.of v₄))) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))) (κ₄.hom) ((rightStrandLift κ₄ W).hom) b8
  have h9 : (tensorFun B).map₂ ((α_ u₄ v₄ (v₃ ≫ v₂ ≫ v₁)).hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₄) (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom = (splitRight W (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom ≫ (α_ (u₄ ⊗ₘ 𝟙 W) (v₄ ⊗ₘ 𝟙 W) ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom :=
    splitRight_assoc W (.of u₄) (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))
  have b10 : (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.of r₂)).hom = (splitRight W (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))).hom ≫ (tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W)) :=
    splitRight_lift₃_h W κ₅
  have d10 : (tensorFun B).map₂ (v₄ ◁ (κ₅.hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of v₄) (.of r₂))).hom = (splitRight W (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))).hom ≫ (v₄ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W))) :=
    splitRight_whiskerLeft W (.of v₄) (w₂ := (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))) (w₂' := (.of r₂)) (κ₅.hom) ((tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W))) b10
  have h10 : (tensorFun B).map₂ (u₄ ◁ (v₄ ◁ κ₅.hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitRight W (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))).hom = (splitRight W (.comp (.of u₄) (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))).hom ≫ (u₄ ⊗ₘ 𝟙 W) ◁ ((v₄ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W)))) :=
    splitRight_whiskerLeft W (.of u₄) (w₂ := (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₂' := (.comp (.of v₄) (.of r₂))) (v₄ ◁ κ₅.hom) ((v₄ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W)))) d10
  have H : (tensorFun B).map₂ (a ◁ (t₁ ◁ (t₂ ◁ κ₁.hom)) ≫ a ◁ (t₁ ◁ (α_ t₂ u₁ v₁).inv) ≫ a ◁ (t₁ ◁ (κ₂.hom ▷ v₁)) ≫ a ◁ (t₁ ◁ (α_ u₂ v₂ v₁).hom) ≫ a ◁ (α_ t₁ u₂ (v₂ ≫ v₁)).inv ≫ a ◁ (κ₃.hom ▷ (v₂ ≫ v₁)) ≫ a ◁ (α_ u₃ v₃ (v₂ ≫ v₁)).hom ≫ (α_ a u₃ (v₃ ≫ v₂ ≫ v₁)).inv ≫ κ₄.hom ▷ (v₃ ≫ v₂ ≫ v₁) ≫ (α_ u₄ v₄ (v₃ ≫ v₂ ≫ v₁)).hom ≫ u₄ ◁ (v₄ ◁ κ₅.hom) ×ₘ 𝟙 (𝟙 W)) ≫ (splitLadderEnd (u₄ := u₄) (v₄ := v₄) (r₂ := r₂) W).hom =
      (splitLadder0 a t₁ t₂ t₃ t₄ W).hom ≫ ((a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((t₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift κ₁ W).hom)) ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (t₂ ⊗ₘ 𝟙 W) (u₁ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).inv) ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W))) ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (u₂ ⊗ₘ 𝟙 W) (v₂ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).hom) ≫ (a ⊗ₘ 𝟙 W) ◁ (α_ (t₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv ≫ (a ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₃ W).hom ▷ ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))) ≫ (a ⊗ₘ 𝟙 W) ◁ (α_ (u₃ ⊗ₘ 𝟙 W) (v₃ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom ≫ (α_ (a ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W) ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv ≫ (rightStrandLift κ₄ W).hom ▷ ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W)) ≫ (α_ (u₄ ⊗ₘ 𝟙 W) (v₄ ⊗ₘ 𝟙 W) ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom ≫ (u₄ ⊗ₘ 𝟙 W) ◁ ((v₄ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W))))) :=
    (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.of t₄)))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h0 (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.of t₂) (.comp (.of u₁) (.of v₁)))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h1 (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of t₂) (.of u₁)) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h2 (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.comp (.of u₂) (.of v₂)) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h3 (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.of t₁) (.comp (.of u₂) (.comp (.of v₂) (.of v₁)))))) (w₁ := (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h4 (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.comp (.of t₁) (.of u₂)) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h5 (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.comp (.of u₃) (.of v₃)) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h6 (splitRight_rot_comp W (w₀ := (.comp (.of a) (.comp (.of u₃) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))) (w₁ := (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h7 (splitRight_rot_comp W (w₀ := (.comp (.comp (.of a) (.of u₃)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h8 (splitRight_rot_comp W (w₀ := (.comp (.comp (.of u₄) (.of v₄)) (.comp (.of v₃) (.comp (.of v₂) (.of v₁))))) (w₁ := (.comp (.of u₄) (.comp (.of v₄) (.comp (.of v₃) (.comp (.of v₂) (.of v₁)))))) (w₂ := (.comp (.of u₄) (.comp (.of v₄) (.of r₂)))) h9 h10))))))))))
  have hT : (tensorFun B).map₂ (tailPass a t₁ t₂ t₃ t₄ κ₁ κ₂ κ₃ κ₄ κ₅ ×ₘ 𝟙 (𝟙 W)) =
      (splitLadder0 a t₁ t₂ t₃ t₄ W).hom ≫ ((a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((t₂ ⊗ₘ 𝟙 W) ◁ (rightStrandLift κ₁ W).hom)) ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (t₂ ⊗ₘ 𝟙 W) (u₁ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).inv) ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₂ W).hom ▷ (v₁ ⊗ₘ 𝟙 W))) ≫ (a ⊗ₘ 𝟙 W) ◁ ((t₁ ⊗ₘ 𝟙 W) ◁ (α_ (u₂ ⊗ₘ 𝟙 W) (v₂ ⊗ₘ 𝟙 W) (v₁ ⊗ₘ 𝟙 W)).hom) ≫ (a ⊗ₘ 𝟙 W) ◁ (α_ (t₁ ⊗ₘ 𝟙 W) (u₂ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv ≫ (a ⊗ₘ 𝟙 W) ◁ ((rightStrandLift κ₃ W).hom ▷ ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))) ≫ (a ⊗ₘ 𝟙 W) ◁ (α_ (u₃ ⊗ₘ 𝟙 W) (v₃ ⊗ₘ 𝟙 W) ((v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom ≫ (α_ (a ⊗ₘ 𝟙 W) (u₃ ⊗ₘ 𝟙 W) ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).inv ≫ (rightStrandLift κ₄ W).hom ▷ ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W)) ≫ (α_ (u₄ ⊗ₘ 𝟙 W) (v₄ ⊗ₘ 𝟙 W) ((v₃ ⊗ₘ 𝟙 W) ≫ (v₂ ⊗ₘ 𝟙 W) ≫ (v₁ ⊗ₘ 𝟙 W))).hom ≫ (u₄ ⊗ₘ 𝟙 W) ◁ ((v₄ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp₃ v₃ v₂ v₁ W).hom ≫ (tensorFun B).map₂ (κ₅.hom ×ₘ 𝟙 (𝟙 W))))) ≫ (splitLadderEnd (u₄ := u₄) (v₄ := v₄) (r₂ := r₂) W).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact H
  rw [hT, splitLadder0_eq, splitLadderEnd_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  bicategory

end Ladder

section Interchange

variable {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')

/-- The inverse interchange at a composite block, the second block's tensorator after it moved to the other side. -/
theorem blockInterchange_inv_tailSplit :
    (blockInterchange (u ≫ v) G).inv ≫ (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u v Y').inv =
      (tensorRightComp u v Y).inv ▷ (𝟙 X'' ⊗ₘ G) ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom := by
  rw [blockInterchange_comp_left_inv]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The inverse interchange at a composite block, solved for the second block's passage alone. -/
theorem blockInterchange_inv_frontSplit :
    (tensorRightComp u v Y).inv ▷ (𝟙 X'' ⊗ₘ G) ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv =
      (blockInterchange (u ≫ v) G).inv ≫ (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u v Y').inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange u G).hom ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom := by
  rw [blockInterchange_comp_left_inv]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse interchange at a composite block, the block merged in front. -/
theorem blockInterchange_inv_merge :
    (tensorRightComp u v Y).hom ▷ (𝟙 X'' ⊗ₘ G) ≫ (blockInterchange (u ≫ v) G).inv =
      (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y') ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u v Y').hom := by
  rw [blockInterchange_comp_left_inv, hom_inv_whiskerRight_assoc]

end Interchange

section Join

variable {I₀ I₁ I₂ A A₁ A₂ A₃ A₁' A₂' Y Y' : B} (p₁ : I₀ ⟶ I₁) (p₂ : I₁ ⟶ I₂) (p₃ : I₂ ⟶ A ⊗ Y) (x : A ⟶ A₁) (a : A₁ ⟶ A₂) (t : A₂ ⟶ A₃)
  {q : A₁ ⟶ A₁'} {r₁ : A₁' ⟶ A₂'} {r₂ : A₂' ⟶ A₃} (η : a ≫ t ⟶ q ≫ r₁ ≫ r₂) {x' : A ⟶ A₁'} (j : x ≫ q ⟶ x') (g : Y ⟶ Y')

set_option maxHeartbeats 3200000 in
/-- **The join past the block.** At the strand `(−) ⊗ 1_Y` before the block `U ⊗ g`: the lift of `η : a ⊙ t ⟶ q ⊙ r₁ ⊙ r₂` on the factors `a ⊗ 1`,
`t ⊗ 1`, the join `j : x ⊙ q ⟶ x'` of `x ⊗ 1` with `q ⊗ 1`, the split of `r₁ ⊙ r₂`, the two interchanges of `r₂ ⊗ 1`, `r₁ ⊗ 1` with the block and
`blockUnitMerge x' g`; equals: the two interchanges of `t ⊗ 1`, `a ⊗ 1` with the block, `blockUnitMerge x g`, then at the strand `(−) ⊗ 1_{Y'}`
after the block the lift of `η`, the split of `r₁ ⊙ r₂`, and the join of `x ⊗ g` with `q ⊗ 1` (`compTensorRightId g x q`, `⊗(j, 1)`).
Step (5) of `bottom_eq_cut_qhalf`: `Qhalf`'s (γ)(δ) against `omegaBotOpen`'s tail. Through `blockInterchange_comp_left_inv` (the interchange at the
composite blocks `r₁ ⊙ r₂`, `q ⊙ r₁ ⊙ r₂`, `a ⊙ t`), `blockInterchange_inv_natural_left_weak` (at `η`), `blockUnitMerge_natural_left` (at `j`) and
`blockUnitMerge_comp_left` (the merge at `x ⊙ q`); three `whisker_exchange`s. The inverse interchange at a composite block is lv's landed
`blockInterchange_comp_left_inv` (`SortBotLevelsCoevExtractEqMirror`), solved here in the three forms the join needs. -/
theorem tailJoinPastBlock :
    𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((tensorRightComp a t Y).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp q (r₁ ≫ r₂) Y).inv) ▷ (𝟙 A₃ ⊗ₘ g))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y)) ▷ (𝟙 A₃ ⊗ₘ g)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x' ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp r₁ r₂ Y).inv ▷ (𝟙 A₃ ⊗ₘ g))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x' ⊗ₘ 𝟙 Y) ◁ ((r₁ ⊗ₘ 𝟙 Y) ◁ (blockInterchange r₂ g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x' ⊗ₘ 𝟙 Y) ◁ ((blockInterchange r₁ g).inv ▷ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) =
    𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x g).hom ▷ ((a ⊗ₘ 𝟙 Y') ≫ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ g) ◁ ((q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorRightId g x q).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 g)) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
  calc _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((tensorRightComp a t Y).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp q (r₁ ≫ r₂) Y).inv) ▷ (𝟙 A₃ ⊗ₘ g))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ (((r₁ ≫ r₂) ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ≫ (x' ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp r₁ r₂ Y).inv ▷ (𝟙 A₃ ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ (r₁ ⊗ₘ 𝟙 Y) ◁ (blockInterchange r₂ g).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange r₁ g).inv ▷ (r₂ ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((tensorRightComp a t Y).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp q (r₁ ≫ r₂) Y).inv) ▷ (𝟙 A₃ ⊗ₘ g))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((x ⊗ₘ 𝟙 Y) ≫ (q ⊗ₘ 𝟙 Y)) ◁ ((tensorRightComp r₁ r₂ Y).inv ▷ (𝟙 A₃ ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ (r₁ ⊗ₘ 𝟙 Y) ◁ (blockInterchange r₂ g).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange r₁ g).inv ▷ (r₂ ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom) ≫ ((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [← whisker_exchange ((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ((tensorRightComp r₁ r₂ Y).inv ▷ (𝟙 A₃ ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ (r₁ ⊗ₘ 𝟙 Y) ◁ (blockInterchange r₂ g).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange r₁ g).inv ▷ (r₂ ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom)]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((tensorRightComp a t Y).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp q (r₁ ≫ r₂) Y).inv) ▷ (𝟙 A₃ ⊗ₘ g))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((x ⊗ₘ 𝟙 Y) ≫ (q ⊗ₘ 𝟙 Y)) ◁ ((blockInterchange (r₁ ≫ r₂) g).inv ≫ (𝟙 A₁' ⊗ₘ g) ◁ (tensorRightComp r₁ r₂ Y').inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [blockInterchange_inv_tailSplit]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp a t Y).hom ▷ (𝟙 A₃ ⊗ₘ g) ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 A₃ ⊗ₘ g) ≫ ((tensorRightComp q (r₁ ≫ r₂) Y).inv ▷ (𝟙 A₃ ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ (q ⊗ₘ 𝟙 Y) ◁ (blockInterchange (r₁ ≫ r₂) g).inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((q ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁' ⊗ₘ g) ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp a t Y).hom ▷ (𝟙 A₃ ⊗ₘ g) ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 A₃ ⊗ₘ g) ≫ ((blockInterchange (q ≫ r₁ ≫ r₂) g).inv ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (α_ _ _ _).inv ≫ (blockInterchange q g).hom ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((q ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁' ⊗ₘ g) ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [blockInterchange_inv_frontSplit]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp a t Y).hom ▷ (𝟙 A₃ ⊗ₘ g) ≫ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 A₃ ⊗ₘ g) ≫ (blockInterchange (q ≫ r₁ ≫ r₂) g).inv) ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (α_ _ _ _).inv ≫ (blockInterchange q g).hom ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((q ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁' ⊗ₘ g) ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp a t Y).hom ▷ (𝟙 A₃ ⊗ₘ g) ≫ ((blockInterchange (a ≫ t) g).inv ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y'))) ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (α_ _ _ _).inv ≫ (blockInterchange q g).hom ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((q ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁' ⊗ₘ g) ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [blockInterchange_inv_natural_left_weak]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((tensorRightComp a t Y).hom ▷ (𝟙 A₃ ⊗ₘ g) ≫ (blockInterchange (a ≫ t) g).inv) ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (α_ _ _ _).inv ≫ (blockInterchange q g).hom ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((q ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁' ⊗ₘ g) ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((α_ _ _ _).hom ≫ (a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorRightComp a t Y').hom) ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (𝟙 A₁ ⊗ₘ g) ◁ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (α_ _ _ _).inv ≫ (blockInterchange q g).hom ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((q ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁' ⊗ₘ g) ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [blockInterchange_inv_merge]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange q g).hom ▷ ((r₁ ≫ r₂) ⊗ₘ 𝟙 Y') ≫ ((q ⊗ₘ 𝟙 Y) ≫ (𝟙 A₁' ⊗ₘ g)) ◁ (tensorRightComp r₁ r₂ Y').inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((𝟙 A₁ ⊗ₘ g) ≫ (q ⊗ₘ 𝟙 Y')) ◁ (tensorRightComp r₁ r₂ Y').inv ≫ (blockInterchange q g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y))) ▷ ((𝟙 A₁' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x' g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [← whisker_exchange (blockInterchange q g).hom (tensorRightComp r₁ r₂ Y').inv]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange q g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ▷ (𝟙 A₁' ⊗ₘ g) ≫ ((tensorFun B).map₂ (j ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 A₁' ⊗ₘ g) ≫ (blockUnitMerge x' g).hom)) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange q g).hom ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((tensorRightComp x q Y).hom ▷ (𝟙 A₁' ⊗ₘ g) ≫ (((tensorRightComp x q Y).inv ▷ (𝟙 A₁' ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ (x ⊗ₘ 𝟙 Y) ◁ (blockInterchange q g).inv ≫ (α_ _ _ _).inv ≫ (blockUnitMerge x g).hom ▷ (q ⊗ₘ 𝟙 Y') ≫ (compTensorRightId g x q).hom) ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 g))) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [blockUnitMerge_natural_left, blockUnitMerge_comp_left]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ (((blockInterchange q g).hom ≫ (blockInterchange q g).inv) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((blockUnitMerge x g).hom ▷ (q ⊗ₘ 𝟙 Y')) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorRightId g x q).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 g)) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        simp only [Category.assoc, hom_inv_whiskerRight_assoc]; bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 A₁ ⊗ₘ g) ◁ ((q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((𝟙 ((𝟙 A₁ ⊗ₘ g) ≫ (q ⊗ₘ 𝟙 Y'))) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((blockUnitMerge x g).hom ▷ (q ⊗ₘ 𝟙 Y')) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorRightId g x q).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 g)) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [Iso.hom_inv_id]
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((x ⊗ₘ 𝟙 Y) ≫ (𝟙 A₁ ⊗ₘ g)) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv) ≫ (blockUnitMerge x g).hom ▷ ((q ⊗ₘ 𝟙 Y') ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorRightId g x q).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 g)) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        bicategory
    _ = 𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ 𝟙 Y) ≫ (t ⊗ₘ 𝟙 Y) ≫ (𝟙 A₃ ⊗ₘ g)) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((a ⊗ₘ 𝟙 Y) ◁ (blockInterchange t g).inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((x ⊗ₘ 𝟙 Y) ◁ ((blockInterchange a g).inv ▷ (t ⊗ₘ 𝟙 Y'))))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ ((blockUnitMerge x g).hom ▷ ((a ⊗ₘ 𝟙 Y') ≫ (t ⊗ₘ 𝟙 Y')) ≫ (x ⊗ₘ g) ◁ ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv)))) ⊗≫
      p₁ ◁ (p₂ ◁ (p₃ ◁ (((compTensorRightId g x q).hom ≫ (tensorFun B).map₂ (j ×ₘ 𝟙 g)) ▷ ((r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y'))))) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ p₃ ≫ (x' ⊗ₘ g) ≫ (r₁ ⊗ₘ 𝟙 Y') ≫ (r₂ ⊗ₘ 𝟙 Y')) := by
        rw [whisker_exchange (blockUnitMerge x g).hom ((tensorRightComp a t Y').hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')) ≫ (tensorRightComp q (r₁ ≫ r₂) Y').inv ≫ (q ⊗ₘ 𝟙 Y') ◁ (tensorRightComp r₁ r₂ Y').inv)]
    _ = _ := by
        bicategory

end Join

end Cattrace.MonoidalBicategory
