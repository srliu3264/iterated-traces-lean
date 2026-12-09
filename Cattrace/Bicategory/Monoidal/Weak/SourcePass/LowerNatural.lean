import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerNaturalAbstract
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrame
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The lower route of the source pass is natural in the second source

Three theorems, proved, no `sorry` (proved by SHEAF G2 hand t1 for G4, 2026-12-02), for sources `c : I ⟶ R' ⊗ A`, `c' : I ⟶ Z`
(arbitrary 1-cells out of the unit 0-cell `I`):

* `sourcePassLowerNatural c c' : SourcePassLowerNatural c c'`, that is
  `sourcePassLower c c' = sourcePassFrameP₁ c c' ≪≫ whiskerRightIso (sourcePassLower c (𝟙 I)) (sourcePassBox R' A c') ≪≫
    (sourcePassFrameQ₁ c c').symm`;
* two local lemmas at a general second source, `sourcePassLowerNatural_srcSnk R' c'` and `sourcePassLowerNatural_merge_split c c'`.

The proposition `SourcePassLowerNatural c c'` and the two frames are those of the statement module, unchanged
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`); the words and the route are those of
`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`.

## In words

`U` is an identity 1-cell, `b` the braiding, `a•` the adjoint inverse of the associator, `L•`, `R•` the adjoint inverses of the unitors.
The source pass compares two 1-cells `I ⟶ (Z ⊗ A) ⊗ R'`,

* `sourcePassP c c' = c ⊙ b_{R',A} ⊙ (R•_A ⊗ U_{R'}) ⊙ ((U_A ⊗ c') ⊗ U_{R'}) ⊙ (b_{A,Z} ⊗ U_{R'})`,
* `sourcePassQ c c' = R•_I ⊙ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A}) ⊙ a•_{Z,A,R'}`,

and `sourcePassLower c c' : sourcePassP c c' ≅ sourcePassQ c c'` is its LOWER ROUTE, six steps (in the declaration docstrings: (ℓ1)–(ℓ6),
and the theorem is called (L-c′), "the lower route, natural in `c'`"):

1. `sourcePassSrcSnk R' c'` — the strand `A` passes the second source: the pseudonaturality square `braidNat (𝟙 A) c'` of the braiding
   and `braidUnitInvZeta A : R•_A ⊙ b_{A,I} ≅ L•_A`, under `− ⊗ U_{R'}`;
2. `lunitInvTensor A R' : L•_A ⊗ U_{R'} ≅ L•_{A⊗R'} ⊙ a•_{I,A,R'}`;
3. the pseudonaturality of `L•` at `c ⊙ b_{R',A}` (`DualPair.lunitInvNat`), inverted;
4. the pseudonaturality of `a•` at `(c', U_A, U_{R'})` (`assocInvNat c' (𝟙 A) (𝟙 R')`), inverted, and `tensorIdRight c' A R'`;
5. the merge `unitBlockMerge c' (c ⊙ b_{R',A}) : (U_I ⊗ (c ⊙ b_{R',A})) ⊙ (c' ⊗ U_{A⊗R'}) ≅ c' ⊗ (c ⊙ b_{R',A})`;
6. `Swallowtail.lunitInvIsoRunitInv : L•_I ≅ R•_I` and the split
   `sourcePassSplit c c' : c' ⊗ (c ⊙ b_{R',A}) ≅ (c' ⊗ c) ⊙ (U_Z ⊗ b_{R',A})`.

**The theorem**: the route at `(c, c')` is the route at `(c, 𝟙 I)` — the same route at `Z = I` — whiskered behind by the box
`sourcePassBox R' A c' = (c' ⊗ U_A) ⊗ U_{R'}`, between the two frames

* `sourcePassFrameP₁ c c' : sourcePassP c c' ≅ sourcePassP c (𝟙 I) ⊙ box` — the square `whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')`, then
  the identity letter `(U_A ⊗ U_I) ⊗ U_{R'}` inserted (`sourcePassIdLetter R' A`, inverted);
* `sourcePassFrameQ₁ c c' : sourcePassQ c c' ≅ sourcePassQ c (𝟙 I) ⊙ box` — `unitBlockMerge c' c` inverted, `blockInterchange c' b_{R',A}`
  inverted, `tensorIdRight c' A R'` inverted, `assocInvNat c' (𝟙 A) (𝟙 R')`.

**The local lemmas.**

* `sourcePassLowerNatural_srcSnk R' c'`: step 1 is the square `whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')` of the first frame behind
  `R•_A ⊗ U_{R'}`, followed by `trComp₂₁ (braidUnitInvZeta A) R'` (`R•_A ⊙ b_{A,I} ≅ L•_A` under `− ⊗ U_{R'}`) in front of the box.
* `sourcePassLowerNatural_merge_split c c'`: the merge of step 5 followed by the split of step 6 is the split
  `sourcePassSplit c (𝟙 I)` at the identity second source in front of `c' ⊗ U_{A⊗R'}`, the interchange `blockInterchange c' b_{R',A}`
  behind `U_I ⊗ c`, and the merge `unitBlockMerge c' c` in front of `U_Z ⊗ b_{R',A}`.

## The class

The three theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the cells of
`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells` and the proposition are
typed. The landed facts of the proof are stated over weaker classes (`MonoidalBicategoryStruct`, `MonoidalBicategoryWeak`,
`BraidedMonoidalBicategoryStructWeak`, and `SyllepticMonoidalBicategoryStructWeak` for `assocInvNat_id_id_id_eq`). The proof uses no
hexagon modification, no syllepsis, and no relation satisfied by `braidUnitInvZeta A` or `Swallowtail.lunitInvIsoRunitInv`: both are
carried along as cells.

## Proof

Both sides are read as the two sides of the abstract pasting `Cattrace.sourcePassLowerNatural_pasting`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.LowerNaturalAbstract`; any bicategory, one letter per 1-cell and per
cell) — the route at any second source by unfolding its definition and the tactic `bicategory` (step `key` of the proof), the frames
likewise. The six hypotheses of the pasting:

* (`hS`, at `c'` and at `𝟙 I`) `sourcePassLowerNatural_srcSnk`. Its proof: `⊗.map₂ (−, 𝟙)` is functorial and carries the three factors
  of `Cattrace.ZigzagBraided.zbSrcSnk A c'` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) into the slot `− ⊗ U_{R'}` by
  `tensorRight_map₂_whiskerLeft_weak`, `tensorRight_map₂_whiskerRight_weak`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`) and `tensorRight_map₂_associator_inv`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`); the adjacent tensorators cancel, and what is left is the slot
  form `whiskerNatRight_id_hom` of the square (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`) and the definition of `trComp₂₁`
  (`Cattrace.Bicategory.Monoidal.NecklaceMoves`).
* (`hW₁`) The square `whiskerNatRight (braidNat (𝟙 A) (𝟙 I)) (𝟙 R')` is the unit swap of the identity letters `(U_A ⊗ U_I) ⊗ U_{R'}`,
  `(U_I ⊗ U_A) ⊗ U_{R'}`: the unit axiom `braidNat_id_id_hom` of the braiding (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) read as a
  `unitSwapIso` (`unitSwapIso_hom`), then `whiskerNatRight_unitSwapIso` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`) and
  `blockInterchange_id_right` (it and `unitSwapIso_hom`: `Cattrace.Bicategory.Monoidal.SlotRemovalSteps`).
* (`han`) `assocInvNat (𝟙 I) (𝟙 A) (𝟙 R')` is the unit swap of the identity letters `U_I ⊗ (U_A ⊗ U_{R'})`, `(U_I ⊗ U_A) ⊗ U_{R'}`:
  `assocInvNat_id_id_id_eq I A R'` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality`).
* (`hubm`) `unitBlockMerge (𝟙 I) g` removes the identity letter `U_I ⊗ U_{A⊗R'}` behind `U_I ⊗ g`: the right unit axiom of `⊗` in the form
  `runitInv_whiskerLeft_mapId_inv g` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), with Mathlib's `unitors_equal`.
* (`hsp`) `sourcePassLowerNatural_merge_split`. Its proof: `unitBlockMerge_comp_right c' c b_{R',A}`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2`) writes the merge at the composite as `(tensorLeftComp I c b)⁻¹`, the
  merge `unitBlockMerge c' b` behind `U_I ⊗ c`, and `tensorIdCompLeft c' c b`; the two splits are `(compTensorLeftId c' c b)⁻¹` and
  `(tensorLeftComp I c b)⁻¹` (the cells of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` and
  `Cattrace.Bicategory.Monoidal.Struct`; Mathlib's `unitors_inv_equal`); `unitBlockMerge_blockUnitMerge_tensorIdCompLeft c b`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrame`), inverted, gives the rest, `blockInterchange` being
  `unitBlockMerge ≪≫ blockUnitMerge.symm` by definition (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).

The three facts at the identity (`hW₁`, `han`, `hubm`) are steps inside the proof of the theorem; the two facts at a general second
source are the local lemmas.

**Source.** No document states it. The proposition is one of the four of
`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction` that reduce the source pass
(`SourcePassSquare c c'` of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`: the mirror route equals the lower route) to its unit core
(`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCore`): it is the hypothesis `hL₁` of `sourcePassSquareUpTo_of_core` and of
`sourcePassSquare_of_core` there. The consumer is the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- **(ℓ1) through the frame.** The cell `sourcePassSrcSnk R' c'` ("the strand `A` passes the second source on the other side", under
`− ⊗ U_{R'}`) is the naturality square `whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')` of the `P`-frame behind `R•_A ⊗ U_{R'}`, followed by
`ζ•_A ⊗ U_{R'}` (`trComp₂₁ (braidUnitInvZeta A) R'`) in front of the box `(c' ⊗ U_A) ⊗ U_{R'}`.

Proof. `Cattrace.ZigzagBraided.zbSrcSnk A c'` is `R•_A ◁ braidNat (𝟙 A) c'`, an associator, and `braidUnitInvZeta A ▷ (c' ⊗ U_A)`; `⊗.map₂ (−, 𝟙)` is
functorial, and carries the three factors into the slot by `tensorRight_map₂_whiskerLeft_weak`, `tensorRight_map₂_associator_inv`,
`tensorRight_map₂_whiskerRight_weak`; the adjacent tensorators cancel, and what is left is the slot form `whiskerNatRight_id_hom` of
the square and the definition of `trComp₂₁`. -/
theorem sourcePassLowerNatural_srcSnk (R' : B) {A Z : B} (c' : unitObj B ⟶ Z) :
    (sourcePassSrcSnk R' c').hom =
      (α_ (runitInv A ⊗ₘ 𝟙 R') ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R') (braid A Z ⊗ₘ 𝟙 R')).hom ≫
        (runitInv A ⊗ₘ 𝟙 R') ◁ (whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')).hom ≫
        (α_ (runitInv A ⊗ₘ 𝟙 R') (braid A (unitObj B) ⊗ₘ 𝟙 R') ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R')).inv ≫
        (trComp₂₁ (braidUnitInvZeta A) R').hom ▷ ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R') := by
  have e : ((Cattrace.ZigzagBraided.zbSrcSnk A c').hom ×ₘ 𝟙 (𝟙 R') :
        (runitInv A ≫ ((𝟙 A ⊗ₘ c') ≫ braid A Z)) ×ₘ 𝟙 R' ⟶ (lunitInv A ≫ (c' ⊗ₘ 𝟙 A)) ×ₘ 𝟙 R') =
      ((runitInv A ◁ (braidNat (𝟙 A) c').hom) ×ₘ 𝟙 (𝟙 R')) ≫
        ((α_ (runitInv A) (braid A (unitObj B)) (c' ⊗ₘ 𝟙 A)).inv ×ₘ 𝟙 (𝟙 R')) ≫
        (((braidUnitInvZeta A).hom ▷ (c' ⊗ₘ 𝟙 A)) ×ₘ 𝟙 (𝟙 R')) :=
    Prod.ext (by simp [Cattrace.ZigzagBraided.zbSrcSnk]) (by simp)
  simp only [sourcePassSrcSnk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, tensorRight_map₂_whiskerLeft_weak,
    tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak, whiskerNatRight_id_hom]
  simp only [trComp₂₁, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **(ℓ5), (ℓ6) against the `Q`-frame.** The merge `unitBlockMerge c' (c ≫ b_{R',A})` followed by the split
`sourcePassSplit c c' : c' ⊗ (c ≫ b_{R',A}) ≅ (c' ⊗ c) ≫ (U_Z ⊗ b_{R',A})` is the split at the identity second source in front of
`c' ⊗ U_{A⊗R'}`, the block interchange of `c'` with the crossing, and the merge `unitBlockMerge c' c`.

Proof. `unitBlockMerge_comp_right c' c b` writes the merge at the composite as `(tensorLeftComp I c b)⁻¹`, the merge
`unitBlockMerge c' b` behind `U_I ⊗ c`, and `tensorIdCompLeft c' c b`; the two splits are `(compTensorLeftId c' c b)⁻¹` and
`(tensorLeftComp I c b)⁻¹` (`l_{U_I} = r_{U_I}`); `unitBlockMerge_blockUnitMerge_tensorIdCompLeft c b`, inverted, is
`tensorIdCompLeft ; compTensorLeftId⁻¹ = ((U_I ⊗ c) ◁ blockUnitMerge⁻¹) ; α⁻¹ ; (unitBlockMerge c' c ▷ (U_Z ⊗ b))`, and
`blockInterchange` is `unitBlockMerge ; blockUnitMerge⁻¹` by definition. -/
theorem sourcePassLowerNatural_merge_split :
    (unitBlockMerge c' (c ≫ braid R' A)).hom ≫ (sourcePassSplit c c').hom =
      (sourcePassSplit c (𝟙 (unitObj B))).hom ▷ (c' ⊗ₘ 𝟙 (A ⊗ R')) ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ c) (𝟙 (unitObj B) ⊗ₘ braid R' A) (c' ⊗ₘ 𝟙 (A ⊗ R'))).hom ≫
        (𝟙 (unitObj B) ⊗ₘ c) ◁ (blockInterchange c' (braid R' A)).hom ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ c) (c' ⊗ₘ 𝟙 (R' ⊗ A)) (𝟙 Z ⊗ₘ braid R' A)).inv ≫
        (unitBlockMerge c' c).hom ▷ (𝟙 Z ⊗ₘ braid R' A) := by
  have h1 := unitBlockMerge_comp_right c' c (braid R' A)
  have h2 := unitBlockMerge_blockUnitMerge_tensorIdCompLeft (f := c') c (braid R' A)
  have e1 : (sourcePassSplit c c').hom = (compTensorLeftId c' c (braid R' A)).inv := by
    simp [sourcePassSplit, compTensorLeftId]
  have e2 : (sourcePassSplit c (𝟙 (unitObj B))).hom = (tensorLeftComp (unitObj B) c (braid R' A)).inv := by
    simp [sourcePassSplit, tensorLeftComp, unitors_inv_equal]
  have h3 : (tensorIdCompLeft c' c (braid R' A)).hom ≫ (compTensorLeftId c' c (braid R' A)).inv =
      (𝟙 (unitObj B) ⊗ₘ c) ◁ (blockUnitMerge c' (braid R' A)).inv ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ c) (c' ⊗ₘ 𝟙 (R' ⊗ A)) (𝟙 Z ⊗ₘ braid R' A)).inv ≫
        (unitBlockMerge c' c).hom ▷ (𝟙 Z ⊗ₘ braid R' A) := by
    rw [← cancel_epi ((compTensorLeftId c' c (braid R' A)).hom ≫ (tensorIdCompLeft c' c (braid R' A)).inv)]
    conv_rhs => rw [← h2]
    simp
  rw [h1, e1, e2]
  simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]
  rw [h3]

/-- **(L-c′), in the reduction of the source pass to its unit core: the lower route is natural in the second source.** For arbitrary sources
`c : I ⟶ R' ⊗ A`, `c' : I ⟶ Z` the lower route `sourcePassLower c c'` is the lower route at `(c, 𝟙 I)` whiskered behind by the box
`sourcePassBox R' A c' = (c' ⊗ U_A) ⊗ U_{R'}`, between the frames `sourcePassFrameP₁ c c'` and `sourcePassFrameQ₁ c c'` (the proposition
`SourcePassLowerNatural c c'` of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`, unchanged). No unit leaf, no hexagon.

Proof. Both routes are read as the two sides of the formal pasting `Cattrace.sourcePassLowerNatural_pasting` (step `key`:
the cells' definitions unfolded, and coherence): the route at `c'` with the cells (ℓ1) `sourcePassSrcSnk R' c'`, (ℓ2) `lunitInvTensor A R'`, (ℓ3)
`(DualPair.lunitInvNat (c ≫ b_{R',A}))⁻¹`, (ℓ4) `(assocInvNat c' (𝟙 A) (𝟙 R'))⁻¹`, `tensorIdRight c' A R'`, (ℓ5)
`unitBlockMerge c' (c ≫ b_{R',A})`, (ℓ6) `Swallowtail.lunitInvIsoRunitInv`, `sourcePassSplit c c'`; the right side with the same route at
`𝟙 I` behind the cells of the `P`-frame and in front of the cells of the inverse `Q`-frame. The six hypotheses of the pasting:
`hS` at `c'` and at `𝟙 I` is `sourcePassLowerNatural_srcSnk`; `hW₁` — the square `whiskerNatRight (braidNat (𝟙 A) (𝟙 I)) (𝟙 R')` is the
unit swap of the identity letters `(U_A ⊗ U_I) ⊗ U_{R'}`, `(U_I ⊗ U_A) ⊗ U_{R'}` — is `braidNat_id_id_hom` (the unit axiom of `b`) read as a
`unitSwapIso`, `whiskerNatRight_unitSwapIso` and `blockInterchange_id_right`; `han` is `assocInvNat_id_id_id_eq I A R'`; `hubm` —
`unitBlockMerge (𝟙 I) g = ((U_I ⊗ g) ◁ ι_{I,A⊗R'}) ; r` — is the right unit axiom of `⊗` in the form
`runitInv_whiskerLeft_mapId_inv g` with `(l_{U_I}, r_g) = r_{(U_I, g)}` (`unitors_equal`); `hsp` is
`sourcePassLowerNatural_merge_split c c'`. -/
theorem sourcePassLowerNatural : SourcePassLowerNatural c c' := by
  unfold SourcePassLowerNatural
  -- the lower route, read as the left side of the formal pasting (at any second source)
  have key : ∀ {Z : B} (c' : unitObj B ⟶ Z), (sourcePassLower c c').hom =
      (𝟙 _ ⊗≫ (c ≫ braid R' A) ◁ (sourcePassSrcSnk R' c').hom ⊗≫
        (c ≫ braid R' A) ◁ (lunitInvTensor A R').hom ▷ ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R') ⊗≫
        (DualPair.lunitInvNat (c ≫ braid R' A)).inv ▷ (assocInv (unitObj B) A R' ≫ ((c' ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R')) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A))) ◁ (assocInvNat c' (𝟙 A) (𝟙 R')).inv ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A))) ◁ (tensorIdRight c' A R').hom ▷ assocInv Z A R' ⊗≫
        lunitInv (unitObj B) ◁ (unitBlockMerge c' (c ≫ braid R' A)).hom ▷ assocInv Z A R' ⊗≫
        (Swallowtail.lunitInvIsoRunitInv (B := B)).hom ▷ ((c' ⊗ₘ (c ≫ braid R' A)) ≫ assocInv Z A R') ⊗≫
        runitInv (unitObj B) ◁ (sourcePassSplit c c').hom ▷ assocInv Z A R' ⊗≫ 𝟙 _ :
        c ≫ braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ c') ⊗ₘ 𝟙 R') ≫ (braid A Z ⊗ₘ 𝟙 R') ⟶
          runitInv (unitObj B) ≫ (c' ⊗ₘ c) ≫ (𝟙 Z ⊗ₘ braid R' A) ≫ assocInv Z A R') := by
    intro Z c'
    simp only [sourcePassLower, sourcePassSourceCellsLower, sourcePassLowerFin, bicategoricalIsoComp, Iso.trans_hom,
      Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  -- (hW₁) the square of the frame at the identity second source is the unit swap of the identity letters
  have hW : whiskerNatRight (braidNat (𝟙 A) (𝟙 (unitObj B))) (𝟙 R') =
      whiskerRightIso (sourcePassIdLetter R' A) (braid A (unitObj B) ⊗ₘ 𝟙 R') ≪≫ λ_ (braid A (unitObj B) ⊗ₘ 𝟙 R') ≪≫
        (ρ_ (braid A (unitObj B) ⊗ₘ 𝟙 R')).symm ≪≫
        whiskerLeftIso (braid A (unitObj B) ⊗ₘ 𝟙 R')
          (tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R')).symm := by
    have hb : braidNat (𝟙 A) (𝟙 (unitObj B)) =
        unitSwapIso ((tensorFun B).mapId (A, unitObj B)) ((tensorFun B).mapId (unitObj B, A)) (braid A (unitObj B)) := by
      ext
      rw [braidNat_id_id_hom, unitSwapIso_hom]
    rw [hb, whiskerNatRight_unitSwapIso, blockInterchange_id_right]
    ext
    simp [unitSwapIso, sourcePassIdLetter, tensorIdLeft]
  -- (han) the naturality cell of `a•` at the identity letter is the unit swap
  have han : assocInvNat (𝟙 (unitObj B)) (𝟙 A) (𝟙 R') =
      whiskerRightIso (tensorIdRight (𝟙 (unitObj B)) A R' ≪≫ (tensorFun B).mapId (unitObj B, A ⊗ R'))
          (assocInv (unitObj B) A R') ≪≫ λ_ (assocInv (unitObj B) A R') ≪≫ (ρ_ (assocInv (unitObj B) A R')).symm ≪≫
        whiskerLeftIso (assocInv (unitObj B) A R')
          (tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R')).symm := by
    rw [assocInvNat_id_id_id_eq, Iso.trans_assoc]
    rfl
  -- (hubm) the merge with an identity block removes the identity letter
  have hubm : (unitBlockMerge (𝟙 (unitObj B)) (c ≫ braid R' A)).hom =
      (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A)) ◁ ((tensorFun B).mapId (unitObj B, A ⊗ R')).hom ≫
        (ρ_ (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A))).hom := by
    have h := runitInv_whiskerLeft_mapId_inv (X := unitObj B) (c ≫ braid R' A)
    rw [← cancel_epi ((ρ_ (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A))).inv ≫
      (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A)) ◁ ((tensorFun B).mapId (unitObj B, A ⊗ R')).inv)]
    have hr : ((ρ_ (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A))).inv ≫
        (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A)) ◁ ((tensorFun B).mapId (unitObj B, A ⊗ R')).inv) ≫
        (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A)) ◁ ((tensorFun B).mapId (unitObj B, A ⊗ R')).hom ≫
        (ρ_ (𝟙 (unitObj B) ⊗ₘ (c ≫ braid R' A))).hom = 𝟙 _ := by simp
    rw [hr, h]
    simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc]
    -- `𝟙 (I, A ⊗ R')` and `𝟙 I ×ₘ 𝟙 (A ⊗ R')` are the same 1-cell of `B × B` by definition
    erw [Iso.hom_inv_id_assoc]
    rw [← PrelaxFunctor.map₂_comp]
    have e : (ρ_ (𝟙 (unitObj B) ×ₘ (c ≫ braid R' A))).inv ≫ ((λ_ (𝟙 (unitObj B))).hom ×ₘ (ρ_ (c ≫ braid R' A)).hom) = 𝟙 _ :=
      Prod.ext (by simp [unitors_equal]) (by simp)
    rw [e, PrelaxFunctor.map₂_id]
  have hA := sourcePassLowerNatural_pasting (c := c) (b := braid R' A)
    (sourcePassSrcSnk R' c') (sourcePassSrcSnk R' (𝟙 (unitObj B)))
    (whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')) (whiskerNatRight (braidNat (𝟙 A) (𝟙 (unitObj B))) (𝟙 R'))
    (sourcePassIdLetter R' A) (tensorIdLeft (unitObj B) A (𝟙 R') ≪≫ (tensorFun B).mapId (unitObj B ⊗ A, R'))
    (trComp₂₁ (braidUnitInvZeta A) R') (lunitInvTensor A R')
    (DualPair.lunitInvNat (c ≫ braid R' A))
    (assocInvNat c' (𝟙 A) (𝟙 R')) (tensorIdRight c' A R') (assocInvNat (𝟙 (unitObj B)) (𝟙 A) (𝟙 R'))
    (tensorIdRight (𝟙 (unitObj B)) A R') ((tensorFun B).mapId (unitObj B, A ⊗ R'))
    (unitBlockMerge c' (c ≫ braid R' A)) (unitBlockMerge (𝟙 (unitObj B)) (c ≫ braid R' A))
    (Swallowtail.lunitInvIsoRunitInv (B := B))
    (sourcePassSplit c c') (sourcePassSplit c (𝟙 (unitObj B))) (unitBlockMerge c' c) (blockInterchange c' (braid R' A))
    (sourcePassLowerNatural_srcSnk R' c') (sourcePassLowerNatural_srcSnk R' (𝟙 (unitObj B))) hW han hubm
    (sourcePassLowerNatural_merge_split c c')
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [key c', key (𝟙 (unitObj B))]
  refine Eq.trans ?_ (Eq.trans hA ?_)
  · bicategory
  · simp only [sourcePassFrameP₁, sourcePassFrameQ₁, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom,
      Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
