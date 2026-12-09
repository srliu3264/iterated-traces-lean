import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftAssocInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftTensorRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftComp

/-!
# The carrying cell `shiftCell (assocInv X Y Z) g` in letters

For the evaluation link's (I') cut (node `lem_three_block_openings_eval_link_post_structural`, rightB): the `a•` companion of et's
`shiftCell_assoc` (EvalGenShiftAssoc) and `shiftCell_tensorRight` (EvalGenShiftTensorRight) — the slot block of the pair `(X, Y ⊗ Z)`
carried past `a•_{X,Y,Z}` in the letters of et's `evalGen_assocInv_evaluator` (Shift 3 at `a• ⊙ u`): inside `U_X ⊗ (−)` the slot block of
`Y ⊗ Z` opens to its window (`evalWindow Y Z g` through `tensorLeftComp`/`tensorLeftComp₃`), the counit of `a•_{X,Y,Z} ⊗ U_A` inserts
`(a• ⊗ U_A) ⊙ (a ⊗ U_A)`, the pentagonator `(a ⊗ U) ⊙ a ⊙ (U ⊗ a) ≅ a ⊙ a`, `a_{X,Y,−}` passes the two slot letters (`k16Gen X Y (U_Z ⊗ g)`,
`k16Gen X Y (R_Z)`) and `a_{X,Y,Z} ⊙ a•_{X,Y,Z}` cancels (`assocUnit`). Proof: `evalGen (a• ⊙ U) g` two ways — `evalGen_comp_evaluator_shift`
(`shiftCell a• g ▷ U`, then `evalGen U g` and the merge) and `evalGen_assocInv_evaluator` (the letters, then the same `evalGen U g` and merge) —
and the common suffix, an isomorphism, cancelled. G2 hand cb, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `evalGen u g` is an isomorphism (a composite of the isomorphisms `k16Gen`, `ρ⁻¹`, `R`'s naturality, `unitBlockMerge`). -/
instance evalGen_isIso {X' X T A : B} (u : X' ⊗ X ⟶ T) (g : A ⟶ unitObj B) : IsIso (evalGen u g) := by
  unfold evalGen bicategoricalComp
  infer_instance

/-- **`shiftCell` at `a•_{X,Y,Z}`, in letters** (the `a•` companion of `shiftCell_assoc`; the letters of et's `evalGen_assocInv_evaluator`):
the window of `(Y, Z)` opened inside `U_X ⊗ (−)`, the counit of `a• ⊗ U_A` inserted, the pentagonator, `k16Gen X Y (U_Z ⊗ g)`,
`k16Gen X Y (R_Z)`, and `a_{X,Y,Z} ⊙ a•_{X,Y,Z}` cancelled by `assocUnit⁻¹`. -/
theorem shiftCell_assocInv (X Y Z : B) {A : B} (g : A ⟶ unitObj B) :
    shiftCell (assocInv X Y Z) g =
      𝟙 ((assoc X (Y ⊗ Z) A ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ≫ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ≫ assocInv X Y Z) ⊗≫
        assoc X (Y ⊗ Z) A ◁ (((tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ g) (runit (Y ⊗ Z))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (evalWindow Y Z g).hom) ≫
            (tensorLeftComp₃ X (assoc Y Z A) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ runit Z)).inv) ▷ assocInv X Y Z) ⊗≫
        (whiskerRightEquivCounit (assocCounit X Y Z) A).inv ▷
          (assoc X (Y ⊗ Z) A ≫ (𝟙 X ⊗ₘ assoc Y Z A) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫
            assocInv X Y Z) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ ((pentagonator X Y Z A).hom ▷
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ assocInv X Y Z)) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁
          ((k16Gen X Y (𝟙 Z ⊗ₘ g)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ assocInv X Y Z))) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ◁
          ((k16Gen X Y (runit Z)).hom ▷ assocInv X Y Z))) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ◁ ((𝟙 (X ⊗ Y) ⊗ₘ runit Z) ◁
          (assocUnit X Y Z).inv))) ⊗≫
        𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 A) ≫ (assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 (X ⊗ Y) ⊗ₘ runit Z))) := by
  have h1 := evalGen_comp_evaluator_shift (assocInv X Y Z) (𝟙 ((X ⊗ Y) ⊗ Z)) g
  have h2 := evalGen_assocInv_evaluator (X' := X) (M := Y) (W := Z) (𝟙 ((X ⊗ Y) ⊗ Z)) g
  have e := h1.symm.trans h2
  -- both readings of `evalGen (a• ⊙ U) g`, with the unitor of `a• ⊙ U` in front and the common suffix (`evalGen U g` and the merge,
  -- an isomorphism) behind; the prefix and the suffix cancel
  have e' : ((assoc X (Y ⊗ Z) A ◁ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ◁ ((𝟙 X ⊗ₘ runit (Y ⊗ Z)) ◁ (ρ_ (assocInv X Y Z)).hom)) ≫
          assoc X (Y ⊗ Z) A ◁ (α_ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) (𝟙 X ⊗ₘ runit (Y ⊗ Z)) (assocInv X Y Z)).inv ≫
          (α_ (assoc X (Y ⊗ Z) A) ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ≫ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) (assocInv X Y Z)).inv) ≫ shiftCell (assocInv X Y Z) g) ≫
        ((assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ◁ (ρ_ (𝟙 (X ⊗ Y) ⊗ₘ runit Z)).inv) ≫
          evalGen (𝟙 ((X ⊗ Y) ⊗ Z)) g) ≫ (α_ _ _ _).inv ≫
        (tensorIdCompRight g (assocInv X Y Z) (𝟙 ((X ⊗ Y) ⊗ Z))).hom ▷ runit ((X ⊗ Y) ⊗ Z)) =
      ((assoc X (Y ⊗ Z) A ◁ ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ◁ ((𝟙 X ⊗ₘ runit (Y ⊗ Z)) ◁ (ρ_ (assocInv X Y Z)).hom)) ≫
          assoc X (Y ⊗ Z) A ◁ (α_ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) (𝟙 X ⊗ₘ runit (Y ⊗ Z)) (assocInv X Y Z)).inv ≫
          (α_ (assoc X (Y ⊗ Z) A) ((𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ≫ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) (assocInv X Y Z)).inv) ≫
        (𝟙 ((assoc X (Y ⊗ Z) A ≫ (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ g)) ≫ (𝟙 X ⊗ₘ runit (Y ⊗ Z))) ≫ assocInv X Y Z) ⊗≫
        assoc X (Y ⊗ Z) A ◁ (((tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ g) (runit (Y ⊗ Z))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (evalWindow Y Z g).hom) ≫
            (tensorLeftComp₃ X (assoc Y Z A) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g)) (𝟙 Y ⊗ₘ runit Z)).inv) ▷ assocInv X Y Z) ⊗≫
        (whiskerRightEquivCounit (assocCounit X Y Z) A).inv ▷
          (assoc X (Y ⊗ Z) A ≫ (𝟙 X ⊗ₘ assoc Y Z A) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫
            assocInv X Y Z) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ ((pentagonator X Y Z A).hom ▷
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ g))) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ assocInv X Y Z)) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁
          ((k16Gen X Y (𝟙 Z ⊗ₘ g)).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ assocInv X Y Z))) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ◁
          ((k16Gen X Y (runit Z)).hom ▷ assocInv X Y Z))) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ◁ ((𝟙 (X ⊗ Y) ⊗ₘ runit Z) ◁
          (assocUnit X Y Z).inv))) ⊗≫
        𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 A) ≫ (assoc (X ⊗ Y) Z A ≫ (𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ (𝟙 (X ⊗ Y) ⊗ₘ runit Z))))) ≫
        ((assocInv X Y Z ⊗ₘ 𝟙 A) ◁ (assoc (X ⊗ Y) Z A ◁ ((𝟙 (X ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ g)) ◁ (ρ_ (𝟙 (X ⊗ Y) ⊗ₘ runit Z)).inv) ≫
          evalGen (𝟙 ((X ⊗ Y) ⊗ Z)) g) ≫ (α_ _ _ _).inv ≫
        (tensorIdCompRight g (assocInv X Y Z) (𝟙 ((X ⊗ Y) ⊗ Z))).hom ▷ runit ((X ⊗ Y) ⊗ Z)) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · bicategory
    · bicategory
  have e'' := (cancel_mono _).mp e'
  exact (cancel_epi _).mp e''

/-- **`shiftCell` at the bottom route's `L3P = a•_{X',Y⊗Z,W} ⊙ (a•_{X',Y,Z} ⊗ U_W) ⊙ a_{X'⊗Y,Z,W}`, as one explicit cell**: the three
shifts `shiftCell_assocInv` (at `(X', Y ⊗ Z, W)`), `shiftCell_tensorRight` (at `a•_{X',Y,Z}`), `shiftCell_assoc` (at `(X' ⊗ Y, Z, W)`) in
turn, each letter whiskered in place, the three boxes merged behind by `tensorRightComp₃` (`shiftCell_comp₃` with the three letter lemmas
substituted). -/
theorem shiftCell_L3P (X' Y Z W : B) {A : B} (g : A ⟶ unitObj B) :
    shiftCell (assocInv X' (Y ⊗ Z) W ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) g =
      𝟙 ((assoc X' ((Y ⊗ Z) ⊗ W) A ≫ (𝟙 X' ⊗ₘ (𝟙 ((Y ⊗ Z) ⊗ W) ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit ((Y ⊗ Z) ⊗ W))) ≫ (assocInv X' (Y ⊗ Z) W ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W)) ⊗≫
        (assoc X' ((Y ⊗ Z) ⊗ W) A ◁ (((tensorLeftComp X' (𝟙 ((Y ⊗ Z) ⊗ W) ⊗ₘ g) (runit ((Y ⊗ Z) ⊗ W))).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (evalWindow (Y ⊗ Z) W g).hom) ≫
            (tensorLeftComp₃ X' (assoc (Y ⊗ Z) W A) (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 (Y ⊗ Z) ⊗ₘ runit W)).inv) ▷ assocInv X' (Y ⊗ Z) W)) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫
        ((whiskerRightEquivCounit (assocCounit X' (Y ⊗ Z) W) A).inv ▷
          (assoc X' ((Y ⊗ Z) ⊗ W) A ≫ (𝟙 X' ⊗ₘ assoc (Y ⊗ Z) W A) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ≫
            (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W)) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((pentagonator X' (Y ⊗ Z) W A).hom ▷
          ((𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁
          ((k16Gen X' (Y ⊗ Z) (𝟙 W ⊗ₘ g)).hom ▷ ((𝟙 X' ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ runit W)) ≫ assocInv X' (Y ⊗ Z) W)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁
          ((k16Gen X' (Y ⊗ Z) (runit W)).hom ▷ assocInv X' (Y ⊗ Z) W)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ ((𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ runit W) ◁
          (assocUnit X' (Y ⊗ Z) W).inv)))) ▷ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗≫
        (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((assoc (X' ⊗ (Y ⊗ Z)) W A ◁ (𝟙 (X' ⊗ (Y ⊗ Z)) ⊗ₘ (𝟙 W ⊗ₘ g)) ◁ (blockInterchange (assocInv X' Y Z) (runit W)).hom) ▷ assoc (X' ⊗ Y) Z W) ⊗≫
        (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ ((assoc (X' ⊗ (Y ⊗ Z)) W A ◁ ((blockInterchange (assocInv X' Y Z) (𝟙 W ⊗ₘ g)).hom ▷ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ runit W))) ▷ assoc (X' ⊗ Y) Z W) ⊗≫
        (assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ◁ (((assocNatFirst (assocInv X' Y Z) W A).inv ▷ ((𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g)) ≫ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ runit W))) ▷ assoc (X' ⊗ Y) Z W) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ ((assoc ((X' ⊗ Y) ⊗ Z) W A ≫ (𝟙 ((X' ⊗ Y) ⊗ Z) ⊗ₘ (𝟙 W ⊗ₘ g))) ◁ (k16Gen (X' ⊗ Y) Z (runit W)).inv) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ (assoc ((X' ⊗ Y) ⊗ Z) W A ◁ ((k16Gen (X' ⊗ Y) Z (𝟙 W ⊗ₘ g)).inv ▷ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W)))) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ ((pentagonator (X' ⊗ Y) Z W A).inv ▷ ((𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g))) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Z ⊗ₘ runit W)))) ⊗≫
        ((assocInv X' (Y ⊗ Z) W ⊗ₘ 𝟙 A) ≫ ((assocInv X' Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 A)) ◁ (((assoc (X' ⊗ Y) Z W ⊗ₘ 𝟙 A) ≫ assoc (X' ⊗ Y) (Z ⊗ W) A) ◁
          ((tensorLeftComp₃ (X' ⊗ Y) (assoc Z W A) (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ g)) (𝟙 Z ⊗ₘ runit W)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ Y)) ×ₘ (evalWindow Z W g).inv) ≫
            (tensorLeftComp (X' ⊗ Y) (𝟙 (Z ⊗ W) ⊗ₘ g) (runit (Z ⊗ W))).inv)) ⊗≫
        (tensorRightComp₃ (assocInv X' (Y ⊗ Z) W) (assocInv X' Y Z ⊗ₘ 𝟙 W) (assoc (X' ⊗ Y) Z W) A).hom ▷ (assoc (X' ⊗ Y) (Z ⊗ W) A ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 (Z ⊗ W) ⊗ₘ g)) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ runit (Z ⊗ W))) ⊗≫
        𝟙 (((assocInv X' (Y ⊗ Z) W ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W) ⊗ₘ 𝟙 A) ≫ (assoc (X' ⊗ Y) (Z ⊗ W) A ≫ (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 (Z ⊗ W) ⊗ₘ g)) ≫ (𝟙 (X' ⊗ Y) ⊗ₘ runit (Z ⊗ W)))) := by
  rw [shiftCell_comp₃, shiftCell_assocInv, shiftCell_tensorRight, shiftCell_assoc]
  bicategory

end Cattrace.MonoidalBicategory
