import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotBoxMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConvMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevRHS

/-!
# MIRROR — The right side of G1 through `pextMirror` at the moved prefix (G1, step (C))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevRHS` (e02c3e58), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the right side of G1° through `pext` at the moved prefix).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `coevPGenMirror ⊙ coevSGenMirror ⊙ boxNGenMirror ⊙ Conv` equals `sLevelGenMirror ▷ Ψ`
(the `S`-level cell on the prefix, with the suffix `Ψ = (R•_P ⊗ U) ⊙ ((U_P ⊗ C'_P) ⊗ U) ⊙ closing of P ⊙ tail` behind), then `pextMirror Φ' C'_P`
at the moved prefix `Φ' = sPrefixGenMirror'` (with the closing of `P` and the tail behind), then `slotOutGenMirror` and `Conv`. Proof: `coevPGenMirror` is
`C'_R ◁ boxSplitGenMirror⁻¹ ; coevExtractMirror C'_R C'_P F ; R•_I ◁ (C'_P ⊗ C'_R) ◁ mergeSlotGenMirror⁻¹` (`coevPGen_hom_eq`), `coevExtractMirror` is `pextMirror` at the
composite prefix plus bookkeeping (`coevExtractMirror_eq_pext`), `coevSGenMirror ⊙ boxNGenMirror` is `slotMergeGenMirror ; U ⊗ sLevelGenMirror ; slotOutGenMirror`
(`coevSGenMirror_boxNGenMirror_eq_lift`); `unitBlockMerge C'_P C'_R` passes `mergeSlotGenMirror⁻¹` (`whisker_exchange`) and cancels, the merges in the slot
compose to `U ⊗ (C'_R ◁ boxSplitGenMirror)` (`slot_boxSplit_eq`), and `pextMirror` is natural in the prefix (`pextMirror_natural`) at
`θ = C'_R ◁ boxSplitGenMirror ; sLevelGenMirror`, whose first factor cancels `boxSplitGenMirror⁻¹`.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `tensorLeft_map₂_id_comp` (`SortBotLevelsCoevRHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂ (𝟙, −)` of a composite in the slot `U_Z ⊗ (−)`: the pseudofunctor law of `tensorRight Z`, as a rewrite rule. -/
theorem tensorRight_map₂_id_comp (Z : B) {X Y : B} {f g h : X ⟶ Y} (a : f ⟶ g) (b : g ⟶ h) :
    (tensorFun B).map₂ (((a ≫ b) ×ₘ 𝟙 (𝟙 Z) : (f ×ₘ 𝟙 Z) ⟶ (h ×ₘ 𝟙 Z))) =
      (tensorFun B).map₂ ((a ×ₘ 𝟙 (𝟙 Z) : (f ×ₘ 𝟙 Z) ⟶ (g ×ₘ 𝟙 Z))) ≫ (tensorFun B).map₂ ((b ×ₘ 𝟙 (𝟙 Z) : (g ×ₘ 𝟙 Z) ⟶ (h ×ₘ 𝟙 Z))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

section RHS

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `pClosingTailGen` (`SortBotLevelsCoevRHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The closing of `P` and the tail, after `a_{P⊗P',P,R'}`: `pCloseTailGenMirror` without its first factor. -/
abbrev pClosingTailGenMirror :
    R' ⊗ (P ⊗ (P' ⊗ P)) ⟶
      V :=
  (𝟙 R' ⊗ₘ assocInv P P' P) ≫ (𝟙 R' ⊗ₘ (eP ⊗ₘ 𝟙 P)) ≫ (𝟙 R' ⊗ₘ lunit P) ≫ tail

/-- Mirror of `nestedCoevRHS_eq` (`SortBotLevelsCoevRHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(C) The right side of G1 through `pextMirror` at the moved prefix.** -/
theorem nestedCoevRHSMirror_eq :
    coevPGenMirror cR cS cP eS eP M N tail ≪≫ coevSGenMirror cR cS cP eS eP M N tail ≪≫ boxNGenMirror cR cS cP eS eP M N tail ≪≫ nestedCoevConvMirror cR cS cP eS eP M N tail =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (sLevelGenMirror cR cS eS M N) (pSuffixGenMirror cP eP tail) ≪⊗≫
      whiskerRightIso (pextMirror (sPrefixGenMirror' cR cS eS M N) cP) (pClosingTailGenMirror eP tail) ≪⊗≫
      slotOutGenMirror cR cS cP eS eP M N tail ≪⊗≫
      nestedCoevConvMirror cR cS cP eS eP M N tail := by
  ext
  have hB2 := congrArg Iso.hom (coevSGenMirror_boxNGenMirror_eq_lift cR cS cP eS eP M N tail)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] at hB2
  simp only [Iso.trans_hom, bicategoricalIsoComp, Iso.refl_hom, whiskerRightIso_hom, Category.id_comp]
  rw [reassoc_of% hB2, coevPGenMirror_hom_eq, coevExtractMirror_eq_pext]
  simp only [slotMergeGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc]
  have e₁ : cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ≫ cR ◁ ((boxSplitGenMirror cS eS M N).hom ▷ pSuffixGenMirror cP eP tail) = 𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫
        cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫
        (pextMirror (cR ≫ (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N)))) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N))) (P' ⊗ P)).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫
        runitInv (unitObj B) ◁ (((unitBlockMerge cR cP).hom ▷ (((𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ pCloseTailGenMirror eP tail) ≫ (cR ⊗ₘ cP) ◁ ((mergeSlotGenMirror cS eS M N).inv ▷ pCloseTailGenMirror eP tail)) ≫ (unitBlockMerge cR cP).inv ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ runitInv S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ assocInv S S' S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 S)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ lunit S) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ N) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ pCloseTailGenMirror eP tail)) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitRightGenMirror cR cS eS M N (P' ⊗ P)).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorFun B).map₂ ((sLevelGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ▷ pCloseTailGenMirror eP tail)) ⊗≫
        (slotOutGenMirror cR cS cP eS eP M N tail).hom ⊗≫
        (nestedCoevConvMirror cR cS cP eS eP M N tail).hom := by
        bicategory
    -- `unitBlockMerge C'_P C'_R` past `mergeSlotGenMirror⁻¹` and cancelled
    _ = 𝟙 _ ⊗≫
          cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫
          (pextMirror (cR ≫ (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N)))) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N))) (P' ⊗ P)).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cP) ≫ (cR ⊗ₘ 𝟙 (P' ⊗ P))) ◁ ((mergeSlotGenMirror cS eS M N).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((splitRightGenMirror cR cS eS M N (P' ⊗ P)).inv ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorFun B).map₂ ((sLevelGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          (slotOutGenMirror cR cS cP eS eP M N tail).hom ⊗≫
          (nestedCoevConvMirror cR cS cP eS eP M N tail).hom := by
        rw [← whisker_exchange (unitBlockMerge cR cP).hom]
        simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    -- the merges in the slot composed
    _ = 𝟙 _ ⊗≫
          cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫
          (pextMirror (cR ≫ (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N)))) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((tensorRightComp cR (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N))) (P' ⊗ P)).inv ≫ (cR ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (mergeSlotGenMirror cS eS M N).inv ≫ (splitRightGenMirror cR cS eS M N (P' ⊗ P)).inv) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorFun B).map₂ ((sLevelGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          (slotOutGenMirror cR cS cP eS eP M N tail).hom ⊗≫
          (nestedCoevConvMirror cR cS cP eS eP M N tail).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫
          cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫
          (pextMirror (cR ≫ (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N)))) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ (((tensorFun B).map₂ ((cR ◁ (boxSplitGenMirror cS eS M N).hom) ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ≫ (tensorFun B).map₂ ((sLevelGenMirror cR cS eS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P)))) ▷ pCloseTailGenMirror eP tail)) ⊗≫
          (slotOutGenMirror cR cS cP eS eP M N tail).hom ⊗≫
          (nestedCoevConvMirror cR cS cP eS eP M N tail).hom := by
        rw [slot_boxSplit_eq_mirror]
        bicategory
    -- `pextMirror` natural at `θ = C'_R ◁ boxSplitGenMirror ; sLevelGenMirror`
    _ = 𝟙 _ ⊗≫
          cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫
          ((pextMirror (cR ≫ (𝟙 R' ⊗ₘ (M ≫ (triangleOneCellDual cS eS ≫ N)))) cP).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorFun B).map₂ ((cR ◁ (boxSplitGenMirror cS eS M N).hom ≫ (sLevelGenMirror cR cS eS M N).hom) ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ▷ assoc R' P (P' ⊗ P)))) ▷ pClosingTailGenMirror eP tail ⊗≫
          (slotOutGenMirror cR cS cP eS eP M N tail).hom ⊗≫
          (nestedCoevConvMirror cR cS cP eS eP M N tail).hom := by
        rw [tensorRight_map₂_id_comp]
        bicategory
    _ = 𝟙 _ ⊗≫
          cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ⊗≫
          ((cR ◁ (boxSplitGenMirror cS eS M N).hom ≫ (sLevelGenMirror cR cS eS M N).hom) ▷ ((𝟙 R' ⊗ₘ runitInv P) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ cP))) ≫ (pextMirror (sPrefixGenMirror' cR cS eS M N) cP).hom) ▷ pClosingTailGenMirror eP tail ⊗≫
          (slotOutGenMirror cR cS cP eS eP M N tail).hom ⊗≫
          (nestedCoevConvMirror cR cS cP eS eP M N tail).hom := by
        rw [pextMirror_natural]
    _ = 𝟙 _ ⊗≫
          (cR ◁ ((boxSplitGenMirror cS eS M N).inv ▷ pSuffixGenMirror cP eP tail) ≫ cR ◁ ((boxSplitGenMirror cS eS M N).hom ▷ pSuffixGenMirror cP eP tail)) ⊗≫
          (sLevelGenMirror cR cS eS M N).hom ▷ pSuffixGenMirror cP eP tail ⊗≫
          (pextMirror (sPrefixGenMirror' cR cS eS M N) cP).hom ▷ pClosingTailGenMirror eP tail ⊗≫
          (slotOutGenMirror cR cS cP eS eP M N tail).hom ⊗≫
          (nestedCoevConvMirror cR cS cP eS eP M N tail).hom := by
        bicategory
    _ = _ := by rw [e₁]; bicategory

end RHS

end Cattrace.MonoidalBicategory
