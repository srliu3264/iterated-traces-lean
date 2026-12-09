import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCutFrontMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# MIRROR — `bottom_eq_cut_qhalf_mirror`, part D (the tail): the tail letters absorbed into the slot, unfolded, and joined past the block

DAG node `lem_three_block_openings_sort_bot_upper_levels_bottom_cut` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of hb's
`SortBotLevelsBottomCutTail` (48b46973), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `tensorIdCompRight/compTensorRightId ↦ tensorIdCompLeft/compTensorLeftId`; su's `blockInterchange_inv_natural_left_weak φ g ↦ blockInterchange_natural_right g φ` (TensoratorCellsNatural)).
The Lean text is authoritative; the paragraph below is hb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_bottom_cut` (G2 hand hb; the docstring's steps (4)–(5), BOXES_WORDS §4). Generic lemmas on
the tensorator cells of `MonoidalBicategoryWeak`:
* `tensorIdCompLeft_comp_absorb`, `compTensorLeftId_comp_absorb`: su's `*_comp` read as "absorb the last letter, then split the first" = "split the
  first, then merge at the strand";
* `slotTailUnfoldPrefix`: a tail letter `t` absorbed into the slot `(p₁ ⊙ p₂ ⊙ k) ⊗ f`, a cell `Θ` of the slot content, and the unfolding of the two
  prefix letters, equal the unfolding first and the cell at the strand `(−) ⊗ 1_Y`;
* `slotTailUnfoldCore`: the cell `x ◁ η ; j ▷ r` of the slot content at the strand, read letterwise (`tensorRight_map₂_*`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Absorb

/-- Mirror of `tensorIdCompRight_comp_absorb` (`SortBotLevelsBottomCutTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `tensorIdCompLeft_comp` solved: absorbing `k` into the slot `(g ⊙ h) ⊗ f`, re-associating and splitting `g` off equals splitting `g` off
first and absorbing `k` into `h ⊗ f`. -/
theorem tensorIdCompLeft_comp_absorb {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    (compTensorLeftId f (g ≫ h) k).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ g h k).hom) ≫ (tensorIdCompLeft f g (h ≫ k)).inv =
      (tensorIdCompLeft f g h).inv ▷ (𝟙 X' ⊗ₘ k) ≫ (α_ (𝟙 X ⊗ₘ g) (f ⊗ₘ h) (𝟙 X' ⊗ₘ k)).hom ≫ (𝟙 X ⊗ₘ g) ◁ (compTensorLeftId f h k).hom := by
  rw [tensorIdCompLeft_comp]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ _) ((tensorFun B).map₂ _), map₂_hom_inv_snd, Category.id_comp, Iso.hom_inv_id_assoc]

/-- Mirror of `compTensorRightId_comp_absorb` (`SortBotLevelsBottomCutTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `compTensorLeftId_comp` solved: absorbing `k` into the slot `(g ⊙ h) ⊗ f`, re-associating and splitting `g` off equals splitting `g` off
first and merging `h` with `k` at the strand. -/
theorem compTensorLeftId_comp_absorb {X X' Y Y' Y'' Y''' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') (k : Y'' ⟶ Y''') :
    (compTensorLeftId f (g ≫ h) k).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ g h k).hom) ≫ (compTensorLeftId f g (h ≫ k)).inv =
      (compTensorLeftId f g h).inv ▷ (𝟙 X' ⊗ₘ k) ≫ (α_ (f ⊗ₘ g) (𝟙 X' ⊗ₘ h) (𝟙 X' ⊗ₘ k)).hom ≫ (f ⊗ₘ g) ◁ (tensorLeftComp X' h k).hom := by
  rw [compTensorLeftId_comp]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ _) ((tensorFun B).map₂ _), map₂_hom_inv_snd, Category.id_comp, Iso.hom_inv_id_assoc]

end Absorb

section Core

variable {A A₁ A₂ A₃ A₁' A₂' Y : B} (x : A ⟶ A₁) (a : A₁ ⟶ A₂) (t : A₂ ⟶ A₃) {q : A₁ ⟶ A₁'} {r₁ : A₁' ⟶ A₂'} {r₂ : A₂' ⟶ A₃} (η : a ≫ t ⟶ q ≫ r₁ ≫ r₂)
  {x' : A ⟶ A₁'} (j : x ≫ q ⟶ x') (Y : B)

/-- Mirror of `slotTailUnfoldCore` (`SortBotLevelsBottomCutTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The cell `x ◁ η ; j ▷ (r₁ ⊙ r₂)` of the merged slot content `(x ⊙ a) ⊙ t`, read on the factors at the strand `(−) ⊗ 1_Y`: split `x` off, the
lift of `η` on `a ⊙ t`, the join `j` of `x` with `q`. -/
theorem slotTailUnfoldCoreMirror :
    (tensorLeftComp Y (x ≫ a) t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ ((α_ x a t).hom ≫ x ◁ η ≫ (α_ x q (r₁ ≫ r₂)).inv ≫ j ▷ (r₁ ≫ r₂))) ≫ (tensorLeftComp Y x' (r₁ ≫ r₂)).inv =
      (tensorLeftComp Y x a).inv ▷ (𝟙 Y ⊗ₘ t) ≫ (α_ (𝟙 Y ⊗ₘ x) (𝟙 Y ⊗ₘ a) (𝟙 Y ⊗ₘ t)).hom ≫ (𝟙 Y ⊗ₘ x) ◁ ((tensorLeftComp Y a t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η) ≫ (tensorLeftComp Y q (r₁ ≫ r₂)).inv) ≫ (α_ (𝟙 Y ⊗ₘ x) (𝟙 Y ⊗ₘ q) (𝟙 Y ⊗ₘ (r₁ ≫ r₂))).inv ≫ ((tensorLeftComp Y x q).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ j)) ▷ (𝟙 Y ⊗ₘ (r₁ ≫ r₂)) := by
  rw [map₂_comp_snd, map₂_comp_snd, map₂_comp_snd, tensorLeft_map₂_associator, tensorLeft_map₂_associator_inv, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_whiskerRight_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]

end Core

section Prefix

variable {I₂ A A₂ A₃ Y Y' : B} (f : unitObj B ⟶ Y) (p₁ : unitObj B ⟶ I₂) (p₂ : I₂ ⟶ A) (k : A ⟶ A₂) (t : A₂ ⟶ A₃) {k' : A ⟶ A₃} (Θ : k ≫ t ⟶ k') (g : Y ⟶ Y')

set_option maxHeartbeats 800000 in
/-- Mirror of `slotTailUnfoldPrefix` (`SortBotLevelsBottomCutTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The tail letter `t` absorbed into the slot `(p₁ ⊙ p₂ ⊙ k) ⊗ f` (`compTensorLeftId`), a cell `Θ : k ⊙ t ⟶ k'` of the slot content under the
two prefix letters, and the unfolding of the prefix (`tensorIdCompLeft⁻¹`, `compTensorLeftId⁻¹`), equal the unfolding first and then, at the
strand `(−) ⊗ 1_Y`, the merge of `k` with `t` and the cell `Θ`. -/
theorem slotTailUnfoldPrefixMirror :
    𝟙 (runitInv (unitObj B) ≫ (f ⊗ₘ (p₁ ≫ p₂ ≫ k)) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫ runitInv (unitObj B) ◁ ((compTensorLeftId f (p₁ ≫ p₂ ≫ k) t).hom ▷ (g ⊗ₘ 𝟙 A₃)) ⊗≫ runitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 f ×ₘ ((α_ p₁ (p₂ ≫ k) t).hom ≫ p₁ ◁ ((α_ p₂ k t).hom ≫ p₂ ◁ Θ))) ▷ (g ⊗ₘ 𝟙 A₃)) ⊗≫ runitInv (unitObj B) ◁ ((tensorIdCompLeft f p₁ (p₂ ≫ k')).inv ▷ (g ⊗ₘ 𝟙 A₃)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ ((compTensorLeftId f p₂ k').inv ▷ (g ⊗ₘ 𝟙 A₃))) ⊗≫ 𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ p₁) ≫ (f ⊗ₘ p₂) ≫ (𝟙 Y ⊗ₘ k') ≫ (g ⊗ₘ 𝟙 A₃)) =
      𝟙 (runitInv (unitObj B) ≫ (f ⊗ₘ (p₁ ≫ p₂ ≫ k)) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
      runitInv (unitObj B) ◁ ((tensorIdCompLeft f p₁ (p₂ ≫ k)).inv ▷ ((𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ ((compTensorLeftId f p₂ k).inv ▷ ((𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ ((f ⊗ₘ p₂) ◁ (((tensorLeftComp Y k t).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ Θ)) ▷ (g ⊗ₘ 𝟙 A₃)))) ⊗≫
      𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ p₁) ≫ (f ⊗ₘ p₂) ≫ (𝟙 Y ⊗ₘ k') ≫ (g ⊗ₘ 𝟙 A₃)) := by
  calc _ = 𝟙 (runitInv (unitObj B) ≫ (f ⊗ₘ (p₁ ≫ p₂ ≫ k)) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
        runitInv (unitObj B) ◁ (((compTensorLeftId f (p₁ ≫ p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ p₁ (p₂ ≫ k) t).hom) ≫ ((tensorFun B).map₂ (𝟙 f ×ₘ (p₁ ◁ ((α_ p₂ k t).hom ≫ p₂ ◁ Θ))) ≫ (tensorIdCompLeft f p₁ (p₂ ≫ k')).inv)) ▷ (g ⊗ₘ 𝟙 A₃)) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ ((compTensorLeftId f p₂ k').inv ▷ (g ⊗ₘ 𝟙 A₃))) ⊗≫
        𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ p₁) ≫ (f ⊗ₘ p₂) ≫ (𝟙 Y ⊗ₘ k') ≫ (g ⊗ₘ 𝟙 A₃)) := by
        rw [map₂_comp_snd]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (f ⊗ₘ (p₁ ≫ p₂ ≫ k)) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          runitInv (unitObj B) ◁ (((compTensorLeftId f (p₁ ≫ p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ p₁ (p₂ ≫ k) t).hom) ≫ (tensorIdCompLeft f p₁ ((p₂ ≫ k) ≫ t)).inv) ▷ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ (((tensorFun B).map₂ (𝟙 f ×ₘ ((α_ p₂ k t).hom ≫ p₂ ◁ Θ)) ≫ (compTensorLeftId f p₂ k').inv) ▷ (g ⊗ₘ 𝟙 A₃))) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ p₁) ≫ (f ⊗ₘ p₂) ≫ (𝟙 Y ⊗ₘ k') ≫ (g ⊗ₘ 𝟙 A₃)) := by
        rw [tensorIdCompLeft_inv_natural]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (f ⊗ₘ (p₁ ≫ p₂ ≫ k)) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          runitInv (unitObj B) ◁ ((tensorIdCompLeft f p₁ (p₂ ≫ k)).inv ▷ ((𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ (((compTensorLeftId f (p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ p₂ k t).hom) ≫ ((tensorFun B).map₂ (𝟙 f ×ₘ (p₂ ◁ Θ)) ≫ (compTensorLeftId f p₂ k').inv)) ▷ (g ⊗ₘ 𝟙 A₃))) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ p₁) ≫ (f ⊗ₘ p₂) ≫ (𝟙 Y ⊗ₘ k') ≫ (g ⊗ₘ 𝟙 A₃)) := by
        rw [tensorIdCompLeft_comp_absorb, map₂_comp_snd]; bicategory
    _ = 𝟙 (runitInv (unitObj B) ≫ (f ⊗ₘ (p₁ ≫ p₂ ≫ k)) ≫ (𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃)) ⊗≫
          runitInv (unitObj B) ◁ ((tensorIdCompLeft f p₁ (p₂ ≫ k)).inv ▷ ((𝟙 Y ⊗ₘ t) ≫ (g ⊗ₘ 𝟙 A₃))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ (((compTensorLeftId f (p₂ ≫ k) t).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ p₂ k t).hom) ≫ (compTensorLeftId f p₂ (k ≫ t)).inv) ▷ (g ⊗ₘ 𝟙 A₃))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ p₁) ◁ ((f ⊗ₘ p₂) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ Θ) ▷ (g ⊗ₘ 𝟙 A₃)))) ⊗≫
          𝟙 (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ p₁) ≫ (f ⊗ₘ p₂) ≫ (𝟙 Y ⊗ₘ k') ≫ (g ⊗ₘ 𝟙 A₃)) := by
        rw [compTensorLeftId_inv_natural]; bicategory
    _ = _ := by
        rw [compTensorLeftId_comp_absorb]; bicategory

end Prefix

end Cattrace.MonoidalBicategory
