import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftAssocInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftTensorLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftComp

/-!
# The carrying cell `shiftCellMirror (assoc X Y Z) g` in letters

For the evaluation link's (I') cut (node `lem_three_block_openings_eval_link_post_structural`, rightB): the `a•` companion of et's
`shiftCell_assoc_mirror` (EvalGenShiftAssoc) and `shiftCell_tensorRight_mirror` (EvalGenShiftTensorRight) — the slot block of the pair `(X, Y ⊗ Z)`
carried past `a•_{X,Y,Z}` in the letters of et's `evalGen_assocInv_evaluator_mirror` (Shift 3 at `a• ⊙ u`): inside `U_X ⊗ (−)` the slot block of
`Y ⊗ Z` opens to its window (`evalWindowMirror Y Z g` through `tensorRightComp`/`tensorRightComp₃`), the counit of `a•_{X,Y,Z} ⊗ U_A` inserts
`(a• ⊗ U_A) ⊙ (a ⊗ U_A)`, the pentagonator `(a ⊗ U) ⊙ a ⊙ (U ⊗ a) ≅ a ⊙ a`, `a_{X,Y,−}` passes the two slot letters (`k6Gen X Y (U_Z ⊗ g)`,
`k6Gen X Y (R_Z)`) and `a_{X,Y,Z} ⊙ a•_{X,Y,Z}` cancels (`assocCounit`). Proof: `evalGenMirror (a• ⊙ U) g` two ways — `evalGen_comp_evaluator_shift_mirror`
(`shiftCellMirror a• g ▷ U`, then `evalGenMirror U g` and the merge) and `evalGen_assocInv_evaluator_mirror` (the letters, then the same `evalGenMirror U g` and merge) —
and the common suffix, an isomorphism, cancelled. G2 hand cb, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `evalGenMirror u g` is an isomorphism (a composite of the isomorphisms `k6Gen`, `ρ⁻¹`, `R`'s naturality, `blockUnitMerge`). -/
instance evalGenMirror_isIso {X' X T A : B} (u : X ⊗ X' ⟶ T) (g : A ⟶ unitObj B) : IsIso (evalGenMirror u g) := by
  unfold evalGenMirror bicategoricalComp
  infer_instance

/-- **`shiftCellMirror` at `a•_{X,Y,Z}`, in letters** (the `a•` companion of `shiftCell_assoc_mirror`; the letters of et's `evalGen_assocInv_evaluator_mirror`):
the window of `(Y, Z)` opened inside `U_X ⊗ (−)`, the counit of `a• ⊗ U_A` inserted, the pentagonator, `k6Gen X Y (U_Z ⊗ g)`,
`k6Gen X Y (R_Z)`, and `a_{X,Y,Z} ⊙ a•_{X,Y,Z}` cancelled by `assocCounit⁻¹`. -/
theorem shiftCell_assocInv_mirror (X Y Z : B) {A : B} (g : A ⟶ unitObj B) :
    shiftCellMirror (assoc Z Y X) g =
      𝟙 ((assocInv A (Z ⊗ Y) X ≫ ((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ≫ assoc Z Y X) ⊗≫
        assocInv A (Z ⊗ Y) X ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit (Z ⊗ Y)) X).hom ≫
            (tensorFun B).map₂ ((evalWindowMirror Y Z g).hom ×ₘ 𝟙 (𝟙 X)) ≫
            (tensorRightComp₃ (assocInv A Z Y) ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) (lunit Z ⊗ₘ 𝟙 Y) X).inv) ▷ assoc Z Y X) ⊗≫
        (whiskerLeftEquivCounit A (assocUnit Z Y X).symm).inv ▷
          (assocInv A (Z ⊗ Y) X ≫ (assocInv A Z Y ⊗ₘ 𝟙 X) ≫ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫
            assoc Z Y X) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ ((pentRev A Z Y X).hom ▷
          ((((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc Z Y X)) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁
          ((k6Gen (g ⊗ₘ 𝟙 Z) Y X).hom ▷ (((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc Z Y X))) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ◁
          ((k6Gen (lunit Z) Y X).hom ▷ assoc Z Y X))) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((lunit Z ⊗ₘ 𝟙 (Y ⊗ X)) ◁
          (assocCounit Z Y X).hom))) ⊗≫
        𝟙 ((𝟙 A ⊗ₘ assoc Z Y X) ≫ (assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (lunit Z ⊗ₘ 𝟙 (Y ⊗ X)))) := by
  have h1 := evalGen_comp_evaluator_shift_mirror (assoc Z Y X) (𝟙 (Z ⊗ (Y ⊗ X))) g
  have h2 := evalGen_assocInv_evaluator_mirror (X' := X) (M := Y) (W := Z) (𝟙 (Z ⊗ (Y ⊗ X))) g
  have e := h1.symm.trans h2
  -- both readings of `evalGenMirror (a• ⊙ U) g`, with the unitor of `a• ⊙ U` in front and the common suffix (`evalGenMirror U g` and the merge,
  -- an isomorphism) behind; the prefix and the suffix cancel
  have e' : ((assocInv A (Z ⊗ Y) X ◁ (((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ◁ ((lunit (Z ⊗ Y) ⊗ₘ 𝟙 X) ◁ (ρ_ (assoc Z Y X)).hom)) ≫
          assocInv A (Z ⊗ Y) X ◁ (α_ ((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X) (assoc Z Y X)).inv ≫
          (α_ (assocInv A (Z ⊗ Y) X) (((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) (assoc Z Y X)).inv) ≫ shiftCellMirror (assoc Z Y X) g) ≫
        ((𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (ρ_ (lunit Z ⊗ₘ 𝟙 (Y ⊗ X))).inv) ≫
          evalGenMirror (𝟙 (Z ⊗ (Y ⊗ X))) g) ≫ (α_ _ _ _).inv ≫
        (tensorIdCompLeft g (assoc Z Y X) (𝟙 (Z ⊗ (Y ⊗ X)))).hom ▷ lunit (Z ⊗ (Y ⊗ X))) =
      ((assocInv A (Z ⊗ Y) X ◁ (((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ◁ ((lunit (Z ⊗ Y) ⊗ₘ 𝟙 X) ◁ (ρ_ (assoc Z Y X)).hom)) ≫
          assocInv A (Z ⊗ Y) X ◁ (α_ ((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X) (assoc Z Y X)).inv ≫
          (α_ (assocInv A (Z ⊗ Y) X) (((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) (assoc Z Y X)).inv) ≫
        (𝟙 ((assocInv A (Z ⊗ Y) X ≫ ((g ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (lunit (Z ⊗ Y) ⊗ₘ 𝟙 X)) ≫ assoc Z Y X) ⊗≫
        assocInv A (Z ⊗ Y) X ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit (Z ⊗ Y)) X).hom ≫
            (tensorFun B).map₂ ((evalWindowMirror Y Z g).hom ×ₘ 𝟙 (𝟙 X)) ≫
            (tensorRightComp₃ (assocInv A Z Y) ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) (lunit Z ⊗ₘ 𝟙 Y) X).inv) ▷ assoc Z Y X) ⊗≫
        (whiskerLeftEquivCounit A (assocUnit Z Y X).symm).inv ▷
          (assocInv A (Z ⊗ Y) X ≫ (assocInv A Z Y ⊗ₘ 𝟙 X) ≫ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫
            assoc Z Y X) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ ((pentRev A Z Y X).hom ▷
          ((((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc Z Y X)) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁
          ((k6Gen (g ⊗ₘ 𝟙 Z) Y X).hom ▷ (((lunit Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc Z Y X))) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ◁
          ((k6Gen (lunit Z) Y X).hom ▷ assoc Z Y X))) ⊗≫
        (𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((lunit Z ⊗ₘ 𝟙 (Y ⊗ X)) ◁
          (assocCounit Z Y X).hom))) ⊗≫
        𝟙 ((𝟙 A ⊗ₘ assoc Z Y X) ≫ (assocInv A Z (Y ⊗ X) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (lunit Z ⊗ₘ 𝟙 (Y ⊗ X)))))) ≫
        ((𝟙 A ⊗ₘ assoc Z Y X) ◁ (assocInv A Z (Y ⊗ X) ◁ (((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (ρ_ (lunit Z ⊗ₘ 𝟙 (Y ⊗ X))).inv) ≫
          evalGenMirror (𝟙 (Z ⊗ (Y ⊗ X))) g) ≫ (α_ _ _ _).inv ≫
        (tensorIdCompLeft g (assoc Z Y X) (𝟙 (Z ⊗ (Y ⊗ X)))).hom ▷ lunit (Z ⊗ (Y ⊗ X))) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · bicategory
    · bicategory
  have e'' := (cancel_mono _).mp e'
  exact (cancel_epi _).mp e''

/-- **`shiftCellMirror` at the bottom route's `L3P = a•_{X',Y⊗Z,W} ⊙ (a•_{X',Y,Z} ⊗ U_W) ⊙ a_{X'⊗Y,Z,W}`, as one explicit cell**: the three
shifts `shiftCell_assocInv_mirror` (at `(X', Y ⊗ Z, W)`), `shiftCell_tensorRight_mirror` (at `a•_{X',Y,Z}`), `shiftCell_assoc_mirror` (at `(X' ⊗ Y, Z, W)`) in
turn, each letter whiskered in place, the three boxes merged behind by `tensorLeftComp₃` (`shiftCell_comp₃_mirror` with the three letter lemmas
substituted). -/
theorem shiftCell_L3P_mirror (X' Y Z W : B) {A : B} (g : A ⟶ unitObj B) :
    shiftCellMirror (assoc W (Z ⊗ Y) X' ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) g =
      𝟙 ((assocInv A (W ⊗ (Z ⊗ Y)) X' ≫ ((g ⊗ₘ 𝟙 (W ⊗ (Z ⊗ Y))) ⊗ₘ 𝟙 X') ≫ (lunit (W ⊗ (Z ⊗ Y)) ⊗ₘ 𝟙 X')) ≫ (assoc W (Z ⊗ Y) X' ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X'))) ⊗≫
        (assocInv A (W ⊗ (Z ⊗ Y)) X' ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ (Z ⊗ Y))) (lunit (W ⊗ (Z ⊗ Y))) X').hom ≫
            (tensorFun B).map₂ ((evalWindowMirror (Z ⊗ Y) W g).hom ×ₘ 𝟙 (𝟙 X')) ≫
            (tensorRightComp₃ (assocInv A W (Z ⊗ Y)) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) (lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) X').inv) ▷ assoc W (Z ⊗ Y) X')) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫
        ((whiskerLeftEquivCounit A (assocUnit W (Z ⊗ Y) X').symm).inv ▷
          (assocInv A (W ⊗ (Z ⊗ Y)) X' ≫ (assocInv A W (Z ⊗ Y) ⊗ₘ 𝟙 X') ≫ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫
            ((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X')) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((pentRev A W (Z ⊗ Y) X').hom ▷
          ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ ((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X'))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁
          ((k6Gen (g ⊗ₘ 𝟙 W) (Z ⊗ Y) X').hom ▷ (((lunit W ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X') ≫ assoc W (Z ⊗ Y) X')))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁
          ((k6Gen (lunit W) (Z ⊗ Y) X').hom ▷ assoc W (Z ⊗ Y) X')))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (assocInv A W ((Z ⊗ Y) ⊗ X') ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ ((lunit W ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁
          (assocCounit W (Z ⊗ Y) X').hom)))) ▷ ((𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X')) ⊗≫
        (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z ⊗ Y) ⊗ X')) ◁ (blockInterchange (lunit W) (assoc Z Y X')).inv) ▷ assocInv W Z (Y ⊗ X')) ⊗≫
        (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ ((assocInv A W ((Z ⊗ Y) ⊗ X') ◁ ((blockInterchange (g ⊗ₘ 𝟙 W) (assoc Z Y X')).inv ▷ (lunit W ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))))) ▷ assocInv W Z (Y ⊗ X')) ⊗≫
        (𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ◁ (((assocInvNatLast A W (assoc Z Y X')).inv ▷ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))) ≫ (lunit W ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X'))))) ▷ assocInv W Z (Y ⊗ X')) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ ((assocInv A W (Z ⊗ (Y ⊗ X')) ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (Z ⊗ (Y ⊗ X')))) ◁ (k6Gen (lunit W) Z (Y ⊗ X')).inv) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ (assocInv A W (Z ⊗ (Y ⊗ X')) ◁ ((k6Gen (g ⊗ₘ 𝟙 W) Z (Y ⊗ X')).inv ▷ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')))) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ ((pentRev A W Z (Y ⊗ X')).inv ▷ ((((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ ((lunit W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 (Y ⊗ X')))) ⊗≫
        ((𝟙 A ⊗ₘ assoc W (Z ⊗ Y) X') ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X'))) ◁ (((𝟙 A ⊗ₘ assocInv W Z (Y ⊗ X')) ≫ assocInv A (W ⊗ Z) (Y ⊗ X')) ◁
          ((tensorRightComp₃ (assocInv A W Z) ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Z) (lunit W ⊗ₘ 𝟙 Z) (Y ⊗ X')).hom ≫
            (tensorFun B).map₂ ((evalWindowMirror Z W g).inv ×ₘ 𝟙 (𝟙 (Y ⊗ X'))) ≫
            (tensorRightComp (g ⊗ₘ 𝟙 (W ⊗ Z)) (lunit (W ⊗ Z)) (Y ⊗ X')).inv)) ⊗≫
        (tensorLeftComp₃ A (assoc W (Z ⊗ Y) X') (𝟙 W ⊗ₘ assoc Z Y X') (assocInv W Z (Y ⊗ X'))).hom ▷ (assocInv A (W ⊗ Z) (Y ⊗ X') ≫ ((g ⊗ₘ 𝟙 (W ⊗ Z)) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (lunit (W ⊗ Z) ⊗ₘ 𝟙 (Y ⊗ X'))) ⊗≫
        𝟙 ((𝟙 A ⊗ₘ (assoc W (Z ⊗ Y) X' ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X'))) ≫ (assocInv A (W ⊗ Z) (Y ⊗ X') ≫ ((g ⊗ₘ 𝟙 (W ⊗ Z)) ⊗ₘ 𝟙 (Y ⊗ X')) ≫ (lunit (W ⊗ Z) ⊗ₘ 𝟙 (Y ⊗ X')))) := by
  rw [shiftCell_comp₃_mirror, shiftCell_assocInv_mirror, shiftCell_tensorRight_mirror, shiftCell_assoc_mirror]
  bicategory

end Cattrace.MonoidalBicategory
