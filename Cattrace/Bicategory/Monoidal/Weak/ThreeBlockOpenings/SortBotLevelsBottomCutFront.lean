import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutK13

/-!
# `bottom_eq_cut_qhalf`, part C′ (the front): the merged seven-letter box against lv's front cut, generically

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's step (3), BOXES_WORDS §4). Seven letters `f₁ … f₇`
at a strand, merged along the pair-word tree (`splitPairShape⁻¹`), re-associated in the slot (`treeReassocE`), joined to the block `g`
(`unitBlockMerge`), moved to the front (`blockUnitMerge⁻¹`) and isolated in the slot `(−) ⊗ cR` (`compTensorRightId`), equal lv's cut: merge the
front three letters (`merge₃`) and the tail four (`merge₄`), interchange each with `g` (`blockInterchange_comp_hom`), isolate the front in the slot
and absorb the tail (`compTensorRightId_comp`), up to the re-association `α_ cS F3 T4` in the slot.
* `boxCellTransport`: a 2-cell of the box passes `unitBlockMerge`, `blockUnitMerge⁻¹` and `compTensorRightId` into the slot (the three
  naturalities of `w1_transport`, for any cell);
* `splitPairShape_inv_reassoc`: `splitRight_pairShape_frontTail` read on the merges, tensorators written out;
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
/-- A 2-cell `θ` of the box passes `unitBlockMerge` (`unitBlockMerge_natural_left`), `blockUnitMerge⁻¹` (`blockUnitMerge_inv_natural_left`) and
`compTensorRightId` (`compTensorRightId_natural`) into the slot `(−) ⊗ cR`, as `cS ◁ θ`. -/
theorem boxCellTransport {b b' : A ⟶ A'} (θ : b ⟶ b') :
    𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A ⊗ₘ g) ≫ (b ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A ⊗ₘ g) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Y')))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (unitBlockMerge b' g).hom) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (blockUnitMerge b' g).inv) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS b').hom ▷ (𝟙 A' ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ b') ⊗ₘ cR) ≫ (𝟙 A' ⊗ₘ g)) =
    𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A ⊗ₘ g) ≫ (b ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (unitBlockMerge b g).hom) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (blockUnitMerge b g).inv) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS b).hom ▷ (𝟙 A' ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ ((cS ◁ θ) ×ₘ 𝟙 cR) ▷ (𝟙 A' ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ b') ⊗ₘ cR) ≫ (𝟙 A' ⊗ₘ g)) := by
  calc _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A ⊗ₘ g) ≫ (b ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A ⊗ₘ g) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Y')) ≫ (unitBlockMerge b' g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (blockUnitMerge b' g).inv) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS b').hom ▷ (𝟙 A' ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ b') ⊗ₘ cR) ≫ (𝟙 A' ⊗ₘ g)) := by
        bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A ⊗ₘ g) ≫ (b ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (unitBlockMerge b g).hom) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 g) ≫ (blockUnitMerge b' g).inv)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS b').hom ▷ (𝟙 A' ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ b') ⊗ₘ cR) ≫ (𝟙 A' ⊗ₘ g)) := by
        rw [unitBlockMerge_natural_left]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A ⊗ₘ g) ≫ (b ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (unitBlockMerge b g).hom) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (blockUnitMerge b g).inv) ⊗≫
      lunitInv (unitObj B) ◁ (((cS ⊗ₘ cR) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Y)) ≫ (compTensorRightId cR cS b').hom) ▷ (𝟙 A' ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ b') ⊗ₘ cR) ≫ (𝟙 A' ⊗ₘ g)) := by
        rw [← blockUnitMerge_inv_natural_left]; bicategory
    _ = _ := by
        rw [compTensorRightId_natural]; bicategory

end Transport

section Seven

variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : B} (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ A₂) (f₃ : A₂ ⟶ A₃) (f₄ : A₃ ⟶ A₄) (f₅ : A₄ ⟶ A₅) (f₆ : A₅ ⟶ A₆)
  (f₇ : A₆ ⟶ A₇) {Y Y' : B} (g : Y ⟶ Y') (cS : unitObj B ⟶ A₀) (cR : unitObj B ⟶ Y)

/-- `splitRight` along the pair-word tree of seven letters, boundary written out. -/
abbrev splitPairShape (Y : B) :
    ((f₁ ≫ (f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆) ≫ f₇) ⊗ₘ 𝟙 Y) ≅
      (f₁ ⊗ₘ 𝟙 Y) ≫ ((f₂ ⊗ₘ 𝟙 Y) ≫ (f₃ ⊗ₘ 𝟙 Y) ≫ (f₄ ⊗ₘ 𝟙 Y) ≫ (f₅ ⊗ₘ 𝟙 Y) ≫ (f₆ ⊗ₘ 𝟙 Y)) ≫ (f₇ ⊗ₘ 𝟙 Y) :=
  splitRight Y (wordPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇)

/-- `treeReassoc`, boundary written out: the pair-word tree to the front/tail tree. -/
abbrev treeReassocE : (f₁ ≫ (f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆) ≫ f₇) ⟶ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇) :=
  treeReassoc f₁ f₂ f₃ f₄ f₅ f₆ f₇

/-- `treeReassocW`, boundary written out: the same re-association of the seven factors `fᵢ ⊗ 1_Y`. -/
abbrev treeReassocWE (Y : B) :
    (f₁ ⊗ₘ 𝟙 Y) ≫ ((f₂ ⊗ₘ 𝟙 Y) ≫ (f₃ ⊗ₘ 𝟙 Y) ≫ (f₄ ⊗ₘ 𝟙 Y) ≫ (f₅ ⊗ₘ 𝟙 Y) ≫ (f₆ ⊗ₘ 𝟙 Y)) ≫ (f₇ ⊗ₘ 𝟙 Y) ⟶
      ((f₁ ⊗ₘ 𝟙 Y) ≫ (f₂ ⊗ₘ 𝟙 Y) ≫ (f₃ ⊗ₘ 𝟙 Y)) ≫ ((f₄ ⊗ₘ 𝟙 Y) ≫ (f₅ ⊗ₘ 𝟙 Y) ≫ (f₆ ⊗ₘ 𝟙 Y) ≫ (f₇ ⊗ₘ 𝟙 Y)) :=
  treeReassocW f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y

set_option backward.isDefEq.respectTransparency false in
/-- The merge along the pair-word tree followed by the re-association in the slot: the re-association of the seven factors, the merge of the
front three (`merge₃`) and of the tail four (`merge₄`), and the tensorator at the root. -/
theorem splitPairShape_inv_reassoc (Y : B) :
    (splitPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y).inv ≫ (tensorFun B).map₂ (treeReassocE f₁ f₂ f₃ f₄ f₅ f₆ f₇ ×ₘ 𝟙 (𝟙 Y)) =
      treeReassocWE f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y ≫
        ((f₁ ⊗ₘ 𝟙 Y) ≫ (f₂ ⊗ₘ 𝟙 Y) ≫ (f₃ ⊗ₘ 𝟙 Y)) ◁
          ((f₄ ⊗ₘ 𝟙 Y) ◁ ((f₅ ⊗ₘ 𝟙 Y) ◁ (tensorRightComp f₆ f₇ Y).hom ≫ (tensorRightComp f₅ (f₆ ≫ f₇) Y).hom) ≫
            (tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) Y).hom) ≫
        ((f₁ ⊗ₘ 𝟙 Y) ◁ (tensorRightComp f₂ f₃ Y).hom ≫ (tensorRightComp f₁ (f₂ ≫ f₃) Y).hom) ▷
          ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y) ≫
        (tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y).hom := by
  have h := splitRight_pairShape_frontTail_inv f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y
  rw [splitRight_frontTail_eq] at h
  simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using h

set_option maxHeartbeats 1600000 in
/-- **The front identity.** The seven letters merged along the pair-word tree, re-associated to the front/tail tree in the slot, joined to the block
`g` (`unitBlockMerge`), moved to the front (`blockUnitMerge⁻¹`) and isolated in the slot `(−) ⊗ cR` (`compTensorRightId`) equal lv's cut: the front
three letters merged (`merge₃`), the tail four merged (`merge₄`), each interchanged with `g` (`blockInterchange_comp_hom`), the front isolated and the
tail absorbed into the slot (`compTensorRightId_comp`), up to the re-association `α_ cS F3 T4` in the slot. The re-association of the seven factors
(`treeReassocW`) is structural and absorbed by `⊗≫`. -/
theorem boxFrontSeven :
    𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A₀ ⊗ₘ g) ≫ (f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y') ≫ (f₄ ⊗ₘ 𝟙 Y') ≫ (f₅ ⊗ₘ 𝟙 Y') ≫ (f₆ ⊗ₘ 𝟙 Y') ≫ (f₇ ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ ((splitPairShape f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y').inv ≫ (tensorFun B).map₂ (treeReassocE f₁ f₂ f₃ f₄ f₅ f₆ f₇ ×ₘ 𝟙 (𝟙 Y'))))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((unitBlockMerge ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((blockUnitMerge ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) g).inv)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ⊗ₘ cR) ≫ (𝟙 A₇ ⊗ₘ g)) =
    𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A₀ ⊗ₘ g) ≫ (f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y') ≫ (f₄ ⊗ₘ 𝟙 Y') ≫ (f₅ ⊗ₘ 𝟙 Y') ≫ (f₆ ⊗ₘ 𝟙 Y') ≫ (f₇ ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (((f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y')) ◁ ((f₄ ⊗ₘ 𝟙 Y') ◁ ((f₅ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₆ f₇ Y').hom ≫ (tensorRightComp f₅ (f₆ ≫ f₇) Y').hom) ≫ (tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) Y').hom)))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (((f₁ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₂ f₃ Y').hom ≫ (tensorRightComp f₁ (f₂ ≫ f₃) Y').hom) ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y')))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((blockInterchange (f₁ ≫ f₂ ≫ f₃) g).hom ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y'))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (((f₁ ≫ f₂ ≫ f₃) ⊗ₘ 𝟙 Y) ◁ (blockInterchange (f₄ ≫ f₅ ≫ f₆ ≫ f₇) g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS (f₁ ≫ f₂ ≫ f₃)).hom ▷ (((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y) ≫ (𝟙 A₇ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR (cS ≫ (f₁ ≫ f₂ ≫ f₃)) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ ((α_ cS (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ×ₘ 𝟙 cR) ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ⊗ₘ cR) ≫ (𝟙 A₇ ⊗ₘ g)) := by
  calc _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A₀ ⊗ₘ g) ≫ (f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y') ≫ (f₄ ⊗ₘ 𝟙 Y') ≫ (f₅ ⊗ₘ 𝟙 Y') ≫ (f₆ ⊗ₘ 𝟙 Y') ≫ (f₇ ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (treeReassocWE f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y')) ◁ ((f₄ ⊗ₘ 𝟙 Y') ◁ ((f₅ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₆ f₇ Y').hom ≫ (tensorRightComp f₅ (f₆ ≫ f₇) Y').hom) ≫ (tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) Y').hom) ≫ ((f₁ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₂ f₃ Y').hom ≫ (tensorRightComp f₁ (f₂ ≫ f₃) Y').hom) ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y') ≫ (tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y').hom))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((unitBlockMerge ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((blockUnitMerge ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) g).inv)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ⊗ₘ cR) ≫ (𝟙 A₇ ⊗ₘ g)) := by
        rw [splitPairShape_inv_reassoc]
    _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A₀ ⊗ₘ g) ≫ (f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y') ≫ (f₄ ⊗ₘ 𝟙 Y') ≫ (f₅ ⊗ₘ 𝟙 Y') ≫ (f₆ ⊗ₘ 𝟙 Y') ≫ (f₇ ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (treeReassocWE f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y')) ◁ ((f₄ ⊗ₘ 𝟙 Y') ◁ ((f₅ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₆ f₇ Y').hom ≫ (tensorRightComp f₅ (f₆ ≫ f₇) Y').hom) ≫ (tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) Y').hom) ≫ ((f₁ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₂ f₃ Y').hom ≫ (tensorRightComp f₁ (f₂ ≫ f₃) Y').hom) ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y') ≫ (tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y').hom))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((blockInterchange ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ⊗ₘ cR) ≫ (𝟙 A₇ ⊗ₘ g)) := by
        simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A₀ ⊗ₘ g) ≫ (f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y') ≫ (f₄ ⊗ₘ 𝟙 Y') ≫ (f₅ ⊗ₘ 𝟙 Y') ≫ (f₆ ⊗ₘ 𝟙 Y') ≫ (f₇ ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (treeReassocWE f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y')) ◁ ((f₄ ⊗ₘ 𝟙 Y') ◁ ((f₅ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₆ f₇ Y').hom ≫ (tensorRightComp f₅ (f₆ ≫ f₇) Y').hom) ≫ (tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) Y').hom) ≫ ((f₁ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₂ f₃ Y').hom ≫ (tensorRightComp f₁ (f₂ ≫ f₃) Y').hom) ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y') ≫ ((tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y').hom ≫ (tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y').inv)))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((blockInterchange (f₁ ≫ f₂ ≫ f₃) g).hom ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y'))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (((f₁ ≫ f₂ ≫ f₃) ⊗ₘ 𝟙 Y) ◁ (blockInterchange (f₄ ≫ f₅ ≫ f₆ ≫ f₇) g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y).hom ▷ (𝟙 A₇ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ⊗ₘ cR) ≫ (𝟙 A₇ ⊗ₘ g)) := by
        rw [blockInterchange_comp_hom]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A₀ ⊗ₘ g) ≫ (f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y') ≫ (f₄ ⊗ₘ 𝟙 Y') ≫ (f₅ ⊗ₘ 𝟙 Y') ≫ (f₆ ⊗ₘ 𝟙 Y') ≫ (f₇ ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (treeReassocWE f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y')) ◁ ((f₄ ⊗ₘ 𝟙 Y') ◁ ((f₅ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₆ f₇ Y').hom ≫ (tensorRightComp f₅ (f₆ ≫ f₇) Y').hom) ≫ (tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) Y').hom)))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (((f₁ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₂ f₃ Y').hom ≫ (tensorRightComp f₁ (f₂ ≫ f₃) Y').hom) ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y')))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((blockInterchange (f₁ ≫ f₂ ≫ f₃) g).hom ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y'))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (((f₁ ≫ f₂ ≫ f₃) ⊗ₘ 𝟙 Y) ◁ (blockInterchange (f₄ ≫ f₅ ≫ f₆ ≫ f₇) g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y).hom ▷ (𝟙 A₇ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS ((f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))).hom ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ⊗ₘ cR) ≫ (𝟙 A₇ ⊗ₘ g)) := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (lunitInv (unitObj B) ≫ (cS ⊗ₘ cR) ≫ (𝟙 A₀ ⊗ₘ g) ≫ (f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y') ≫ (f₄ ⊗ₘ 𝟙 Y') ≫ (f₅ ⊗ₘ 𝟙 Y') ≫ (f₆ ⊗ₘ 𝟙 Y') ≫ (f₇ ⊗ₘ 𝟙 Y')) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (treeReassocWE f₁ f₂ f₃ f₄ f₅ f₆ f₇ Y' ≫ ((f₁ ⊗ₘ 𝟙 Y') ≫ (f₂ ⊗ₘ 𝟙 Y') ≫ (f₃ ⊗ₘ 𝟙 Y')) ◁ ((f₄ ⊗ₘ 𝟙 Y') ◁ ((f₅ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₆ f₇ Y').hom ≫ (tensorRightComp f₅ (f₆ ≫ f₇) Y').hom) ≫ (tensorRightComp f₄ (f₅ ≫ f₆ ≫ f₇) Y').hom)))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((𝟙 A₀ ⊗ₘ g) ◁ (((f₁ ⊗ₘ 𝟙 Y') ◁ (tensorRightComp f₂ f₃ Y').hom ≫ (tensorRightComp f₁ (f₂ ≫ f₃) Y').hom) ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y')))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ ((blockInterchange (f₁ ≫ f₂ ≫ f₃) g).hom ▷ ((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y'))) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (((f₁ ≫ f₂ ≫ f₃) ⊗ₘ 𝟙 Y) ◁ (blockInterchange (f₄ ≫ f₅ ≫ f₆ ≫ f₇) g).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (((tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y).hom ≫ (tensorRightComp (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇) Y).inv) ▷ (𝟙 A₇ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR cS (f₁ ≫ f₂ ≫ f₃)).hom ▷ (((f₄ ≫ f₅ ≫ f₆ ≫ f₇) ⊗ₘ 𝟙 Y) ≫ (𝟙 A₇ ⊗ₘ g))) ⊗≫
      lunitInv (unitObj B) ◁ ((compTensorRightId cR (cS ≫ (f₁ ≫ f₂ ≫ f₃)) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ ((α_ cS (f₁ ≫ f₂ ≫ f₃) (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom ×ₘ 𝟙 cR) ▷ (𝟙 A₇ ⊗ₘ g)) ⊗≫
      𝟙 (lunitInv (unitObj B) ≫ ((cS ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ⊗ₘ cR) ≫ (𝟙 A₇ ⊗ₘ g)) := by
        rw [compTensorRightId_comp]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

end Seven

end Cattrace.MonoidalBicategory
