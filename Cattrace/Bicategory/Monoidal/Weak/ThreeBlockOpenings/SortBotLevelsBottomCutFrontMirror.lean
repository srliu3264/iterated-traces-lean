import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutK13Mirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutFront
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompRightInv

/-!
# MIRROR — `bottom_eq_cut_qhalf_mirror`, part C′ (the front): the merged seven-letter box against lv's front cut, generically

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`SortBotLevelsBottomCutFront` (999225a7), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `treeReassocE` is its own mirror (cited); `blockInterchange_comp_hom ↦ blockInterchange_comp_right_inv`).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (3), BOXES_WORDS §4). Seven letters `f₁ … f₇`
at a strand, merged along the pair-word tree (`splitPairShape⁻¹`), re-associated in the slot (`treeReassocE`), joined to the block `g`
(`blockUnitMerge`), moved to the front (`unitBlockMerge⁻¹`) and isolated in the slot `(−) ⊗ cR` (`compTensorLeftId`), equal lv's cut: merge the
front three letters (`merge₃`) and the tail four (`merge₄`), interchange each with `g` (`blockInterchange_comp_right_inv`), isolate the front in the slot
and absorb the tail (`compTensorLeftId_comp`), up to the re-association `α_ cS F3 T4` in the slot.
* `boxCellTransport`: a 2-cell of the box passes `blockUnitMerge`, `unitBlockMerge⁻¹` and `compTensorLeftId` into the slot (the three
  naturalities of `w1_transport`, for any cell);
* `splitPairShape_inv_reassoc`: `splitLeft_pairShape_frontTail` read on the merges, tensorators written out;
* `boxFrontSeven`: the front identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Transport

variable {A A' Y Y' : B} (cS : unitObj B ⟶ A) (cR : unitObj B ⟶ Y) (g : Y ⟶ Y')

set_option maxHeartbeats 800000 in
/-- Mirror of `boxCellTransport` (`SortBotLevelsBottomCutFront`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). A 2-cell `θ` of the box passes `blockUnitMerge` (`blockUnitMerge_natural_right`), `blockUnitMerge⁻¹` (`blockUnitMerge_inv_natural_right`) and
`compTensorLeftId` (`compTensorLeftId_natural`) into the slot `(−) ⊗ cR`, as `cS ◁ θ`. -/
theorem boxCellTransportMirror {b b' : A ⟶ A'} (θ : b ⟶ b') :
    𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A) ≫ (𝟙 Y' ⊗ₘ b)) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ θ))) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (blockUnitMerge g b').hom) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (unitBlockMerge g b').inv) ⊗≫ runitInv (unitObj B) ◁ ((compTensorLeftId cR cS b').hom ▷ (g ⊗ₘ 𝟙 A')) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ b')) ≫ (g ⊗ₘ 𝟙 A')) =
      𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A) ≫ (𝟙 Y' ⊗ₘ b)) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (blockUnitMerge g b).hom) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (unitBlockMerge g b).inv) ⊗≫
      runitInv (unitObj B) ◁ ((compTensorLeftId cR cS b).hom ▷ (g ⊗ₘ 𝟙 A')) ⊗≫
      runitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 cR ×ₘ (cS ◁ θ)) ▷ (g ⊗ₘ 𝟙 A')) ⊗≫
      𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ b')) ≫ (g ⊗ₘ 𝟙 A')) := by
  calc _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A) ≫ (𝟙 Y' ⊗ₘ b)) ⊗≫
        runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ θ) ≫ (blockUnitMerge g b').hom)) ⊗≫
        runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (unitBlockMerge g b').inv) ⊗≫
        runitInv (unitObj B) ◁ ((compTensorLeftId cR cS b').hom ▷ (g ⊗ₘ 𝟙 A')) ⊗≫
        𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ b')) ≫ (g ⊗ₘ 𝟙 A')) := by
        bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A) ≫ (𝟙 Y' ⊗ₘ b)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (blockUnitMerge g b).hom) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((tensorFun B).map₂ (𝟙 g ×ₘ θ) ≫ (unitBlockMerge g b').inv)) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId cR cS b').hom ▷ (g ⊗ₘ 𝟙 A')) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ b')) ≫ (g ⊗ₘ 𝟙 A')) := by
        rw [blockUnitMerge_natural_right]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A) ≫ (𝟙 Y' ⊗ₘ b)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (blockUnitMerge g b).hom) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (unitBlockMerge g b).inv) ⊗≫
          runitInv (unitObj B) ◁ (((cR ⊗ₘ cS) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ θ) ≫ (compTensorLeftId cR cS b').hom) ▷ (g ⊗ₘ 𝟙 A')) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ b')) ≫ (g ⊗ₘ 𝟙 A')) := by
        rw [← unitBlockMerge_inv_natural_right]; bicategory
    _ = _ := by
        rw [compTensorLeftId_natural]; bicategory

end Transport

section Seven

variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : B} (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ A₂) (f₃ : A₂ ⟶ A₃) (f₄ : A₃ ⟶ A₄) (f₅ : A₄ ⟶ A₅) (f₆ : A₅ ⟶ A₆) (f₇ : A₆ ⟶ A₇) {Y Y' : B}
  (g : Y ⟶ Y') (cS : unitObj B ⟶ A₀) (cR : unitObj B ⟶ Y)

/-- Mirror of `splitPairShape` (`SortBotLevelsBottomCutFront`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitLeft` along the pair-word tree of seven letters, boundary written out. -/
abbrev splitPairShapeMirror (Y : B) :
    (𝟙 Y ⊗ₘ (f₁ ≫ (f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆) ≫ f₇)) ≅
      (𝟙 Y ⊗ₘ f₁) ≫ ((𝟙 Y ⊗ₘ f₂) ≫ (𝟙 Y ⊗ₘ f₃) ≫ (𝟙 Y ⊗ₘ f₄) ≫ (𝟙 Y ⊗ₘ f₅) ≫ (𝟙 Y ⊗ₘ f₆)) ≫ (𝟙 Y ⊗ₘ f₇) :=
  splitLeft Y (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇)

-- `treeReassocE` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBottomCutFront`, not re-stated.

/-- Mirror of `treeReassocWE` (`SortBotLevelsBottomCutFront`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `treeReassocWMirror`, boundary written out: the same re-association of the seven factors `fᵢ ⊗ 1_Y`. -/
abbrev treeReassocWEMirror (Y : B) :
    (𝟙 Y ⊗ₘ f₁) ≫ ((𝟙 Y ⊗ₘ f₂) ≫ (𝟙 Y ⊗ₘ f₃) ≫ (𝟙 Y ⊗ₘ f₄) ≫ (𝟙 Y ⊗ₘ f₅) ≫ (𝟙 Y ⊗ₘ f₆)) ≫ (𝟙 Y ⊗ₘ f₇) ⟶
      ((𝟙 Y ⊗ₘ f₁) ≫ (𝟙 Y ⊗ₘ f₂) ≫ (𝟙 Y ⊗ₘ f₃)) ≫ ((𝟙 Y ⊗ₘ f₄) ≫ (𝟙 Y ⊗ₘ f₅) ≫ (𝟙 Y ⊗ₘ f₆) ≫ (𝟙 Y ⊗ₘ f₇)) :=
  treeReassocWMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y

set_option backward.isDefEq.respectTransparency false in
/-- Mirror of `splitPairShape_inv_reassoc` (`SortBotLevelsBottomCutFront`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The merge along the pair-word tree followed by the re-association in the slot: the re-association of the seven factors, the merge of the
front three (`merge₃`) and of the tail four (`merge₄`), and the tensorator at the root. -/
theorem splitPairShapeMirror_inv_reassoc (Y : B) :
    (splitPairShapeMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ treeReassocE f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
      treeReassocWEMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y ≫ ((𝟙 Y ⊗ₘ f₁) ≫ (𝟙 Y ⊗ₘ f₂) ≫ (𝟙 Y ⊗ₘ f₃)) ◁ ((𝟙 Y ⊗ₘ f₄) ◁ ((𝟙 Y ⊗ₘ f₅) ◁ (tensorLeftComp Y f₆ f₇).hom ≫ (tensorLeftComp Y f₅ (f₆ ≫ f₇)).hom) ≫ (tensorLeftComp Y f₄ (f₅ ≫ f₆ ≫ f₇)).hom) ≫ ((𝟙 Y ⊗ₘ f₁) ◁ (tensorLeftComp Y f₂ f₃).hom ≫ (tensorLeftComp Y f₁ (f₂ ≫ f₃)).hom) ▷ (𝟙 Y ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ≫ (tensorLeftComp Y (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom := by
  have h := splitLeft_pairShape_frontTail_inv f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y
  rw [splitLeft_frontTail_eq] at h
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using h

set_option maxHeartbeats 1600000 in
/-- Mirror of `boxFrontSeven` (`SortBotLevelsBottomCutFront`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The front identity.** The seven letters merged along the pair-word tree, re-associated to the front/tail tree in the slot, joined to the block
`g` (`blockUnitMerge`), moved to the front (`blockUnitMerge⁻¹`) and isolated in the slot `(−) ⊗ cR` (`compTensorLeftId`) equal lv's cut: the front
three letters merged (`merge₃`), the tail four merged (`merge₄`), each interchanged with `g` (`blockInterchange_comp_right_inv`), the front isolated and the
tail absorbed into the slot (`compTensorLeftId_comp`), up to the re-association `α_ cS F3 T4` in the slot. The re-association of the seven factors
(`treeReassocWMirror`) is structural and absorbed by `⊗≫`. -/
theorem boxFrontSevenMirror :
    𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A₀) ≫ (𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃) ≫ (𝟙 Y' ⊗ₘ f₄) ≫ (𝟙 Y' ⊗ₘ f₅) ≫ (𝟙 Y' ⊗ₘ f₆) ≫ (𝟙 Y' ⊗ₘ f₇)) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ ((splitPairShapeMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y').inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ treeReassocE f₁ f₂ f₃ f₄ f₅ f₆ f₇)))) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (blockUnitMerge g ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (unitBlockMerge g ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).inv) ⊗≫ runitInv (unitObj B) ◁ ((compTensorLeftId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (g ⊗ₘ 𝟙 A₇)) =
      𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A₀) ≫ (𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃) ≫ (𝟙 Y' ⊗ₘ f₄) ≫ (𝟙 Y' ⊗ₘ f₅) ≫ (𝟙 Y' ⊗ₘ f₆) ≫ (𝟙 Y' ⊗ₘ f₇)) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (((𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃)) ◁ ((𝟙 Y' ⊗ₘ f₄) ◁ ((𝟙 Y' ⊗ₘ f₅) ◁ (tensorLeftComp Y' f₆ f₇).hom ≫ (tensorLeftComp Y' f₅ (f₆ ≫ f₇)).hom) ≫ (tensorLeftComp Y' f₄ (f₅ ≫ f₆ ≫ f₇)).hom)))) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (((𝟙 Y' ⊗ₘ f₁) ◁ (tensorLeftComp Y' f₂ f₃).hom ≫ (tensorLeftComp Y' f₁ (f₂ ≫ f₃)).hom) ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((blockInterchange g (f₁ ≫ f₂ ≫ f₃)).inv ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((𝟙 Y ⊗ₘ (f₁ ≫ f₂ ≫ f₃)) ◁ (blockInterchange g (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ⊗≫
      runitInv (unitObj B) ◁ ((compTensorLeftId cR cS (f₁ ≫ f₂ ≫ f₃)).hom ▷ ((𝟙 Y ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ≫ (g ⊗ₘ 𝟙 A₇))) ⊗≫
      runitInv (unitObj B) ◁ ((compTensorLeftId cR (cS ≫ (f₁ ≫ f₂ ≫ f₃)) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
      runitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 cR ×ₘ (α_ cS (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
      𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (g ⊗ₘ 𝟙 A₇)) := by
  calc _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A₀) ≫ (𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃) ≫ (𝟙 Y' ⊗ₘ f₄) ≫ (𝟙 Y' ⊗ₘ f₅) ≫ (𝟙 Y' ⊗ₘ f₆) ≫ (𝟙 Y' ⊗ₘ f₇)) ⊗≫
        runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (treeReassocWEMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃)) ◁ ((𝟙 Y' ⊗ₘ f₄) ◁ ((𝟙 Y' ⊗ₘ f₅) ◁ (tensorLeftComp Y' f₆ f₇).hom ≫ (tensorLeftComp Y' f₅ (f₆ ≫ f₇)).hom) ≫ (tensorLeftComp Y' f₄ (f₅ ≫ f₆ ≫ f₇)).hom) ≫ ((𝟙 Y' ⊗ₘ f₁) ◁ (tensorLeftComp Y' f₂ f₃).hom ≫ (tensorLeftComp Y' f₁ (f₂ ≫ f₃)).hom) ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ≫ (tensorLeftComp Y' (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ⊗≫
        runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (blockUnitMerge g ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom) ⊗≫
        runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (unitBlockMerge g ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).inv) ⊗≫
        runitInv (unitObj B) ◁ ((compTensorLeftId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
        𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (g ⊗ₘ 𝟙 A₇)) := by
        rw [splitPairShapeMirror_inv_reassoc]
    _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A₀) ≫ (𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃) ≫ (𝟙 Y' ⊗ₘ f₄) ≫ (𝟙 Y' ⊗ₘ f₅) ≫ (𝟙 Y' ⊗ₘ f₆) ≫ (𝟙 Y' ⊗ₘ f₇)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (treeReassocWEMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃)) ◁ ((𝟙 Y' ⊗ₘ f₄) ◁ ((𝟙 Y' ⊗ₘ f₅) ◁ (tensorLeftComp Y' f₆ f₇).hom ≫ (tensorLeftComp Y' f₅ (f₆ ≫ f₇)).hom) ≫ (tensorLeftComp Y' f₄ (f₅ ≫ f₆ ≫ f₇)).hom) ≫ ((𝟙 Y' ⊗ₘ f₁) ◁ (tensorLeftComp Y' f₂ f₃).hom ≫ (tensorLeftComp Y' f₁ (f₂ ≫ f₃)).hom) ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ≫ (tensorLeftComp Y' (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (blockInterchange g ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).inv) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (g ⊗ₘ 𝟙 A₇)) := by
        simp only [blockInterchange, Iso.trans_inv, Iso.symm_inv]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A₀) ≫ (𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃) ≫ (𝟙 Y' ⊗ₘ f₄) ≫ (𝟙 Y' ⊗ₘ f₅) ≫ (𝟙 Y' ⊗ₘ f₆) ≫ (𝟙 Y' ⊗ₘ f₇)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (treeReassocWEMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃)) ◁ ((𝟙 Y' ⊗ₘ f₄) ◁ ((𝟙 Y' ⊗ₘ f₅) ◁ (tensorLeftComp Y' f₆ f₇).hom ≫ (tensorLeftComp Y' f₅ (f₆ ≫ f₇)).hom) ≫ (tensorLeftComp Y' f₄ (f₅ ≫ f₆ ≫ f₇)).hom) ≫ ((𝟙 Y' ⊗ₘ f₁) ◁ (tensorLeftComp Y' f₂ f₃).hom ≫ (tensorLeftComp Y' f₁ (f₂ ≫ f₃)).hom) ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ≫ ((tensorLeftComp Y' (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ≫ (tensorLeftComp Y' (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((blockInterchange g (f₁ ≫ f₂ ≫ f₃)).inv ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((𝟙 Y ⊗ₘ (f₁ ≫ f₂ ≫ f₃)) ◁ (blockInterchange g (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((tensorLeftComp Y (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ▷ (g ⊗ₘ 𝟙 A₇))) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (g ⊗ₘ 𝟙 A₇)) := by
        rw [blockInterchange_comp_right_inv]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A₀) ≫ (𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃) ≫ (𝟙 Y' ⊗ₘ f₄) ≫ (𝟙 Y' ⊗ₘ f₅) ≫ (𝟙 Y' ⊗ₘ f₆) ≫ (𝟙 Y' ⊗ₘ f₇)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (treeReassocWEMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃)) ◁ ((𝟙 Y' ⊗ₘ f₄) ◁ ((𝟙 Y' ⊗ₘ f₅) ◁ (tensorLeftComp Y' f₆ f₇).hom ≫ (tensorLeftComp Y' f₅ (f₆ ≫ f₇)).hom) ≫ (tensorLeftComp Y' f₄ (f₅ ≫ f₆ ≫ f₇)).hom)))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (((𝟙 Y' ⊗ₘ f₁) ◁ (tensorLeftComp Y' f₂ f₃).hom ≫ (tensorLeftComp Y' f₁ (f₂ ≫ f₃)).hom) ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((blockInterchange g (f₁ ≫ f₂ ≫ f₃)).inv ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((𝟙 Y ⊗ₘ (f₁ ≫ f₂ ≫ f₃)) ◁ (blockInterchange g (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((tensorLeftComp Y (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ▷ (g ⊗ₘ 𝟙 A₇))) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (g ⊗ₘ 𝟙 A₇)) := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ cS) ≫ (g ⊗ₘ 𝟙 A₀) ≫ (𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃) ≫ (𝟙 Y' ⊗ₘ f₄) ≫ (𝟙 Y' ⊗ₘ f₅) ≫ (𝟙 Y' ⊗ₘ f₆) ≫ (𝟙 Y' ⊗ₘ f₇)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (treeReassocWEMirror f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((𝟙 Y' ⊗ₘ f₁) ≫ (𝟙 Y' ⊗ₘ f₂) ≫ (𝟙 Y' ⊗ₘ f₃)) ◁ ((𝟙 Y' ⊗ₘ f₄) ◁ ((𝟙 Y' ⊗ₘ f₅) ◁ (tensorLeftComp Y' f₆ f₇).hom ≫ (tensorLeftComp Y' f₅ (f₆ ≫ f₇)).hom) ≫ (tensorLeftComp Y' f₄ (f₅ ≫ f₆ ≫ f₇)).hom)))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((g ⊗ₘ 𝟙 A₀) ◁ (((𝟙 Y' ⊗ₘ f₁) ◁ (tensorLeftComp Y' f₂ f₃).hom ≫ (tensorLeftComp Y' f₁ (f₂ ≫ f₃)).hom) ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((blockInterchange g (f₁ ≫ f₂ ≫ f₃)).inv ▷ (𝟙 Y' ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ ((𝟙 Y ⊗ₘ (f₁ ≫ f₂ ≫ f₃)) ◁ (blockInterchange g (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ⊗≫
          runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (((tensorLeftComp Y (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ≫ (tensorLeftComp Y (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ▷ (g ⊗ₘ 𝟙 A₇))) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId cR cS (f₁ ≫ f₂ ≫ f₃)).hom ▷ ((𝟙 Y ⊗ₘ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ≫ (g ⊗ₘ 𝟙 A₇))) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId cR (cS ≫ (f₁ ≫ f₂ ≫ f₃)) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
          runitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 cR ×ₘ (α_ cS (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ▷ (g ⊗ₘ 𝟙 A₇)) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (cR ⊗ₘ (cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (g ⊗ₘ 𝟙 A₇)) := by
        rw [compTensorLeftId_comp]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

end Seven

end Cattrace.MonoidalBicategory
