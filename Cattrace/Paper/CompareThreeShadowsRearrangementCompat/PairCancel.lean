import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart

/-!
# `pre`'s pair assembly against the `A`-frame's opening: they cancel on the opened start word (left residue, G3; PIECES.md `PairCancel`)

`pentLPre = (pentLA4Open ≪≫ pentLPreStep1 ≪≫ pentLPreStep2 ≪≫ u).hom` with `u` the assembly `pairAssembly d.coevDual d.coev d.coev` whiskered
(the pair `C*_2 ⊙ C_5 ⊙ C_1` made the block `R• ⊙ ((C*_2 ⊙ C_5) ⊗ C_1) ⊙ a`), and `pentLFrameAOpen Z₀` opens the frame by `(slotAssemble Z₀ d.coev).symm`
whiskered at the same block (plus the `eqToIso` of the frame's object): the two are the same constraint cells (`topInsertUnnest`,
`runitInvNaturality`, `blockUnitMerge`) at `Z₀ = C*_2 ≫ C_5`, so `u ≫ FrameAOpen` is the identity up to the opening of the slot content —
and the opened start word `rcLW0ApentText` (`OpenStart`) is text for text the word `pentLPreWord2` after `pre`'s two swaps. One named
sorry `rcL_pairCancel`, a cast-only identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **`pre` followed by the `A`-frame's opening and the opening of the slot content is `pre`'s opening and two swaps** (one named sorry,
AGENTS.md §5). SOURCE: WIDENING_REQUEST.md §5.4 (b). CLAIM: `pentLPre ≫ (pentLFrameAOpen Z₀).hom ≫ (rcL_open0APent).hom =
(pentLA4Open ≪≫ pentLPreStep1 ≪≫ pentLPreStep2).hom` as 2-cells `pentLA4 ⟶ pentLPreWord2` (`rcLW0ApentText` is `pentLPreWord2` text for
text). PROOF: unfold `pentLPre` (`pentLA4Open ≪≫ Step1 ≪≫ Step2 ≪≫ whiskerLeftIso³ (α⁻¹ ≪≫ α⁻¹ ≪≫ whiskerRightIso (pairAssembly d.coevDual
d.coev d.coev) _ ≪≫ α ≪≫ whiskerLeftIso _ α) ≪⊗≫ Iso.refl`) and `pentLFrameAOpen` (`eqToIso (pentLFrameA_obj …) ≪⊗≫ whiskerLeftIso (E8 ≫ b' ≫ P)
(whiskerRightIso (slotAssemble Z₀ d.coev).symm W')`): `pairAssembly F S S'` and `slotAssemble (F ≫ S) S'` are the same composite
(`whiskerLeftIso _ (topInsertUnnest) ≪⊗≫ whiskerRightIso (runitInvNaturality _) _ ≪⊗≫ whiskerLeftIso _ (whiskerRightIso (blockUnitMerge _ _) _)
≪⊗≫ Iso.refl`), so after the `eqToIso` (a rewriting of the frame's object, `rfl`-equal 1-cells) they cancel by `Iso.hom_inv_id`, and what is
left on the left is `(pentLA4Open ≪≫ Step1 ≪≫ Step2).hom` followed by the associator re-association `rcL_open0APent` (the slot content
`C*_2 ≫ C_5` at a bare depth-0 position: `Iso.refl ≪⊗≫ Iso.refl`), whose target is `pentLPreWord2` itself — `ext; simp only [Iso.trans_hom,
bicategoricalIsoComp, …]` closes it. Under the quasistrict fields every factor is a cast. -/
theorem rcL_pairCancel (d : TwoDualizableData A) (M N P : A ⟶ A) :
    pentLPre d M N P ≫ (pentLFrameAOpen d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcL_open0APent d M N P).hom =
      (pentLA4Open d M N P ≪≫ pentLPreStep1 d M N P ≪≫ pentLPreStep2 d M N P).hom := by
  -- `pentLPre` with the frame's object written as its word (`pentLFrameA_obj` is `rfl`): its tail is `pairAssembly` on the block
  -- `C*_2 ⊙ C_5 ⊙ C_1`, between re-associations of `⊙`
  have ha : pentLPre d M N P =
      (pentLA4Open d M N P ≪≫ pentLPreStep1 d M N P ≪≫ pentLPreStep2 d M N P ≪≫
        (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (pairAssembly d.coevDual d.coev d.coev) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)))) ≪⊗≫
          Iso.refl (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P))).hom := rfl
  -- `pentLFrameAOpen Z` likewise: `slotAssemble⁻¹` on the same block (stated for every `Z`, so that the coherence cells of `≪⊗≫`
  -- are the definition's own)
  have hbZ : ∀ Z : A ⊗ d.dual ⟶ A ⊗ d.dual, (pentLFrameAOpen d M N P Z).hom =
      (Iso.refl (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ (Z ⊗ₘ d.coev) ≫ pentLWprime d M N P) ≪⊗≫
        whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) (whiskerRightIso (slotAssemble Z d.coev).symm
          ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫ Iso.refl (pentLnAWord0 d M N P Z)).hom := fun Z => rfl
  -- `pairAssembly F S S'` is `slotAssemble (F ≫ S) S'`: the same three cells between re-associations
  have hpa : pairAssembly d.coevDual d.coev d.coev = slotAssemble (d.coevDual ≫ d.coev) d.coev := by
    ext
    simp only [pairAssembly, slotAssemble, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.comp_id]
    bicategory
  rw [ha, hbZ]
  show (pentLA4Open d M N P ≪≫ pentLPreStep1 d M N P ≪≫ pentLPreStep2 d M N P ≪≫
        (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (pairAssembly d.coevDual d.coev d.coev) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)))) ≪⊗≫
          Iso.refl (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P))).hom ≫ (_ ≫ (rcL_open0APent d M N P).hom) = _
  -- the assembly and its inverse on the same block cancel
  have key : (pentLA4Open d M N P).hom ≫ (pentLPreStep1 d M N P).hom ≫ (pentLPreStep2 d M N P).hom ≫
      (_ ◁ (_ ◁ (_ ◁ ((α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (((slotAssemble (d.coevDual ≫ d.coev) d.coev).hom ≫ (slotAssemble (d.coevDual ≫ d.coev) d.coev).inv) ▷ _) ≫
        (α_ _ _ _).hom ≫ (α_ _ _ _).hom)))) =
      (pentLA4Open d M N P).hom ≫ (pentLPreStep1 d M N P).hom ≫ (pentLPreStep2 d M N P).hom := by
    simp only [Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.comp_id]
  refine Eq.trans ?_ key
  -- what remains is the coherence of `⊙` between the two positions of the block
  simp only [hpa, rcL_open0APent, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
