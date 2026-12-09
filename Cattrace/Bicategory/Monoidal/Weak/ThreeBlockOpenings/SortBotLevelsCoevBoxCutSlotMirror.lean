import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxLHSMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxRHSMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingSndThdMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingThdMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxTensoratorMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeCompLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxCutSlot

/-!
# MIRROR — `SortBotLevelsCoevBoxCutSlot`: a part of the box brick's proof (G1, step (E), B345; G2 hand lv)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevBoxCutSlot` (a05085a2), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (E, R1–R5) lv's `pextF₁_box` cut, part `BoxCutSlot` of the 19-module chain (gen_split.py), on the upper side).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev`. One module of the chain into which `SortBotLevelsCoevBoxCut`
is cut so that every module compiles under the landing limit; the statements of the public names are unchanged.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section SlotL

/-- Mirror of `slotL` (`SortBotLevelsCoevBoxCutSlot`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot `U_Z ⊗ −` on 2-cells, as a function (the mirror of `slotRMirror`): `⊗` applied to `(𝟙 (𝟙 Z), θ)`. -/
def slotLMirror (Z : B) {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    f ⊗ₘ 𝟙 Z ⟶
      g ⊗ₘ 𝟙 Z :=
  (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z))

variable (Z : B)

theorem slotLMirror_comp {X Y : B} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) :
    slotLMirror Z (η ≫ θ) =
      slotLMirror Z η ≫ slotLMirror Z θ := by
  unfold slotLMirror
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (Category.comp_id _).symm

theorem slotLMirror_id {X Y : B} (f : X ⟶ Y) :
    slotLMirror Z (𝟙 f) =
      𝟙 (f ⊗ₘ 𝟙 Z) :=
  (tensorFun B).map₂_id _

theorem slotLMirror_hom_inv_assoc {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) {k : X ⊗ Z ⟶ Y ⊗ Z} (h : (f ⊗ₘ 𝟙 Z) ⟶ k) :
    slotLMirror Z e.hom ≫ slotLMirror Z e.inv ≫ h =
      h := by
  rw [← Category.assoc, ← slotLMirror_comp, Iso.hom_inv_id, slotLMirror_id, Category.id_comp]

theorem slotLMirror_whiskerLeft {X Y W : B} (f : X ⟶ Y) {g h : Y ⟶ W} (η : g ⟶ h) :
    slotLMirror Z (f ◁ η) =
      (tensorRightComp f g Z).inv ≫ (f ⊗ₘ 𝟙 Z) ◁ slotLMirror Z η ≫ (tensorRightComp f h Z).hom :=
  tensorRight_map₂_whiskerLeft_weak f η Z

theorem slotLMirror_whiskerRight {X Y W : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ W) :
    slotLMirror Z (η ▷ h) =
      (tensorRightComp f h Z).inv ≫ slotLMirror Z η ▷ (h ⊗ₘ 𝟙 Z) ≫ (tensorRightComp g h Z).hom :=
  tensorRight_map₂_whiskerRight_weak η h Z

theorem slotLMirror_associator {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotLMirror Z (α_ f g h).hom =
      (tensorRightComp (f ≫ g) h Z).inv ≫ (tensorRightComp f g Z).inv ▷ (h ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 Z) ◁ (tensorRightComp g h Z).hom ≫ (tensorRightComp f (g ≫ h) Z).hom :=
  tensorRight_map₂_associator f g h Z

theorem slotLMirror_associator_inv {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    slotLMirror Z (α_ f g h).inv =
      (tensorRightComp f (g ≫ h) Z).inv ≫ (f ⊗ₘ 𝟙 Z) ◁ (tensorRightComp g h Z).inv ≫ (α_ _ _ _).inv ≫ (tensorRightComp f g Z).hom ▷ (h ⊗ₘ 𝟙 Z) ≫ (tensorRightComp (f ≫ g) h Z).hom :=
  tensorRight_map₂_associator_inv f g h Z

end SlotL


section NestedCancel

-- `whiskerLeft₂_hom_inv_assoc` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevBoxCutSlot`, not re-stated.
-- `whiskerLeft₂_inv_hom_assoc` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevBoxCutSlot`, not re-stated.
-- `whiskerLeft₃_hom_inv_assoc` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevBoxCutSlot`, not re-stated.
-- `whiskerLeft₃_inv_hom_assoc` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsCoevBoxCutSlot`, not re-stated.

end NestedCancel


section UnitSplit

/-- Mirror of `lunitInvUnitSplit_inv` (`SortBotLevelsCoevBoxCutSlot`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `runitInvUnitSplit⁻¹` cell by cell: the naturality of `L•` at `R•_I` inverted, then Stay's `λ_{I,I}` for `L•` inverted. -/
theorem lunitInvUnitSplitMirror_inv :
    (@runitInvUnitSplit B _ _).inv =
      (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (runitInv (unitObj B))).inv ▷ assoc (unitObj B) (unitObj B) (unitObj B) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ (runitInvTensor (unitObj B) (unitObj B)).inv := by
  simp only [runitInvUnitSplit, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.id_comp, Category.assoc]
  rw [show @runitInvNatRunitInv B _ _ = runitInvNaturalityWeak (runitInv (unitObj B)) from rfl]
  bicategory

end UnitSplit

section PrefixInv

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `prefixMove_inv` (`SortBotLevelsCoevBoxCutSlot`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse of `prefixMoveMirror`, cell by cell. -/
theorem prefixMoveMirror_inv :
    (prefixMoveMirror cR cS M N).inv =
      𝟙 _ ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (R' ⊗ R) cS (𝟙 S' ⊗ₘ N)).inv ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)))) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ cS) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom)) ⊗≫
      runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)))) ⊗≫
      𝟙 _ := by
  simp only [prefixMoveMirror, bicategoricalIsoComp, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.id_comp, whiskerLeft_comp, Category.assoc]
  bicategory

/-- Mirror of `prefixMove_inv_explicit` (`SortBotLevelsCoevBoxCutSlot`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `prefixMoveMirror⁻¹` with the associators written out. -/
theorem prefixMoveMirror_inv_explicit :
    (prefixMoveMirror cR cS M N).inv =
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (R' ⊗ R) cS (𝟙 S' ⊗ₘ N)).inv ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).hom) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ cS) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom)) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)))) := by
  simp only [prefixMoveMirror, bicategoricalIsoComp, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.id_comp, whiskerLeft_comp, Category.assoc]
  bicategory

end PrefixInv

section LHS

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `slot_lift_prefix` (`SortBotLevelsCoevBoxCutSlot`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(R1) The slot lift of `prefixMoveMirror⁻¹`, letter by letter.** The three merges of the slot (`tensorLeftComp`), `prefixMoveMirror⁻¹` in the slot and
the split `splitLeftGen₂Mirror` equal the three cells of `prefixMoveMirror⁻¹` lifted into the slot `U_A ⊗ −` one letter at a time (the split of
`(C'_S ⊙ (N ⊗ U)) ⊗ U`, the interchange of `(N ⊗ U) ⊗ U` with `U ⊗ (M ⊗ U)` inverted, the merge `blockUnitMerge C'_S C'_R`), each between
the `tensorLeftComp`s of its two letters. -/
theorem slot_lift_prefix_mirror :
    (tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (α_ _ _ _).inv ≫ (tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ≫ slotLMirror (P' ⊗ P) (prefixMoveMirror cR cS M N).inv ≫ (splitLeftGen₂Mirror cR cS M N (P' ⊗ P)).hom =
      (𝟙 _ ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((slotLMirror (P' ⊗ P) (tensorLeftComp (R' ⊗ R) cS (𝟙 S' ⊗ₘ N)).inv ≫ (tensorRightComp (𝟙 (R' ⊗ R) ⊗ₘ cS) (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ N)) (P' ⊗ P)).inv) ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)))) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((tensorRightComp (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ N)) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ≫ slotLMirror (P' ⊗ P) (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom))) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((tensorRightComp (cR ⊗ₘ 𝟙 (unitObj B)) (𝟙 (R' ⊗ R) ⊗ₘ cS) (P' ⊗ P)).hom ≫ slotLMirror (P' ⊗ P) (blockUnitMerge cR cS).hom) ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P))) ⊗≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (tensorRightComp ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (P' ⊗ P)).inv) ⊗≫ 𝟙 _ : ((runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ⟶ (runitInv (unitObj B) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((cR ⊗ₘ cS) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) := by
  rw [prefixMoveMirror_inv_explicit, splitLeftGen₂Mirror_hom]
  simp only [slotLMirror_comp, slotLMirror_associator, slotLMirror_associator_inv, slotLMirror_whiskerLeft, slotLMirror_whiskerRight, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, whiskerLeft₂_hom_inv_assoc]
  rw [whisker_exchange_assoc]
  simp only [hom_inv_whiskerRight_assoc, comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft₂_hom_inv_assoc]
  bicategory


/-- Mirror of `slot_merge_bum` (`SortBotLevelsCoevBoxCutSlot`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot cells of `prefixMoveMirror⁻¹` and of the slot join at the letters `(N ⊗ U) ⊗ U`, `U ⊗ (M ⊗ U)`: the lifted `blockInterchange⁻¹`, the
split and merge of `U ⊗ (M ⊗ U)`, `(N ⊗ U) ⊗ U` and the lifted `blockUnitMerge` make the lifted `blockUnitMerge (N ⊗ U) (M ⊗ U)`. -/
theorem slot_merge_bum_mirror :
    ((tensorRightComp (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ N)) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ≫ slotLMirror (P' ⊗ P) (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom) ≫ (tensorRightComp ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (P' ⊗ P)).inv ≫ ((tensorRightComp ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)) (P' ⊗ P)).hom ≫ (tensorFun B).map₂ ((blockUnitMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P)))) =
      (tensorRightComp (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ N)) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ≫ (tensorFun B).map₂ (((unitBlockMerge (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P)) : (((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ N)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P))) ×ₘ 𝟙 (P' ⊗ P)) ⟶ (((𝟙 R' ⊗ₘ M) ⊗ₘ (𝟙 S' ⊗ₘ N)) ×ₘ 𝟙 (P' ⊗ P)))) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  unfold slotLMirror
  rw [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp [blockInterchange]) (by simp)

end LHS

end Cattrace.MonoidalBicategory
