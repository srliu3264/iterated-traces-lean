import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsA
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc

/-!
# The front of Part B3a of the lower levels proof: the slot merge, the lifted `w1` and the slot split compose to the identity

Node `lem_three_block_openings_sort_top_levels` (G2's; text protocol, G3 hand DS for G3 hand MS's B3Core, which imports this module):
`mergeSlot` (LevelsA: the seven slot factors `U ⊗ (fᵢ ⊗ 1)` of the pair `S` merged into `U ⊗ (F ⊗ 1)`), followed by the slot lift of the
splitting cell `w1` and the split `splitLeft` of the seven slot letters, is the identity. Statement by MS (STATUS.md 17:04Z, verbatim);
`slotChainWord` is consumed by B3Core under this name.

Contents: the generic brick `Cattrace.MonoidalBicategory.splitLeft_flattenFive` (letters free: `splitLeft` against the flattening
`ShadowDatum.flattenFive` of five factors before a last one — four `splitLeft_assoc` / `splitLeft_whiskerLeft` nodes), then
`slotChainWord` and `mergeSlot_w1_split`: `mergeSlot` unfolded and `splitRightLeft⁻¹` split along the composite pseudofunctor
(`wordSplitIso_comp_pseudofunctor`), `w1 = w1Gen = splitPairW ≫ flatPair`, the two `tensorLeft U` images of `splitRight R' pairWord`
cancelled, `flatPair` carried through the split by the brick lifted through `(M ⊗ 1) ◁ −` (`splitLeft_whiskerLeft`), the split of the
tree and its inverse cancelled, `wordSplitComp`'s whiskered `Iso.refl`s removed, and `bicategory` for the two coherence isos between
the right-nested word and the tree. Every cell genuine.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

set_option backward.isDefEq.respectTransparency false in
/-- `splitLeft` against the flattening of five factors before a last one (`ShadowDatum.flattenFive`, the four associators under
whiskers): lifting the flattening into the box `W ⊗ −` and splitting the right-nested word is splitting the tree and flattening the split
factors. Letters free; `splitLeft_assoc` and `splitLeft_whiskerLeft` at the four nodes. -/
theorem splitLeft_flattenFive (W : B) {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : B} (t₁ : a₀ ⟶ a₁) (t₂ : a₁ ⟶ a₂) (t₃ : a₂ ⟶ a₃) (t₄ : a₃ ⟶ a₄)
    (t₅ : a₄ ⟶ a₅) (g : a₅ ⟶ a₆) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ShadowDatum.flattenFive t₁ t₂ t₃ t₄ t₅ g) ≫
        (splitLeft W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g))))))).hom =
      (splitLeft W (.comp (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅))))) (.of g))).hom ≫
        ShadowDatum.flattenFive (𝟙 W ⊗ₘ t₁) (𝟙 W ⊗ₘ t₂) (𝟙 W ⊗ₘ t₃) (𝟙 W ⊗ₘ t₄) (𝟙 W ⊗ₘ t₅) (𝟙 W ⊗ₘ g) := by
  -- node 4: the associator at `(t₄, t₅, g)`
  have h4 := splitLeft_assoc W (.of t₄) (.of t₅) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordL_of] at h4
  -- node 3: `t₃ ◁ (node 4)`, then the associator at `(t₃, t₄ ⊙ t₅, g)`
  have h3w := splitLeft_whiskerLeft W (.of t₃) (w₂ := .comp (.comp (.of t₄) (.of t₅)) (.of g))
    (w₂' := .comp (.of t₄) (.comp (.of t₅) (.of g))) _ _ h4
  have h3a := splitLeft_assoc W (.of t₃) (.comp (.of t₄) (.of t₅)) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordL_of, wordL_comp] at h3w h3a
  have h3 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((α_ t₃ (t₄ ≫ t₅) g).hom ≫ t₃ ◁ (α_ t₄ t₅ g).hom)) ≫
        (splitLeft W (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g))))).hom =
      (splitLeft W (.comp (.comp (.of t₃) (.comp (.of t₄) (.of t₅))) (.of g))).hom ≫
        ((α_ (𝟙 W ⊗ₘ t₃) ((𝟙 W ⊗ₘ t₄) ≫ (𝟙 W ⊗ₘ t₅)) (𝟙 W ⊗ₘ g)).hom ≫
          (𝟙 W ⊗ₘ t₃) ◁ (α_ (𝟙 W ⊗ₘ t₄) (𝟙 W ⊗ₘ t₅) (𝟙 W ⊗ₘ g)).hom) := by
    rw [← tensorLeft_map₂, (tensorLeft W).map₂_comp, tensorLeft_map₂, tensorLeft_map₂, Category.assoc, h3w, ← Category.assoc, h3a, Category.assoc]
  -- node 2
  have h2w := splitLeft_whiskerLeft W (.of t₂) (w₂ := .comp (.comp (.of t₃) (.comp (.of t₄) (.of t₅))) (.of g))
    (w₂' := .comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g)))) _ _ h3
  have h2a := splitLeft_assoc W (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅))) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordL_of, wordL_comp] at h2w h2a
  have h2 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((α_ t₂ (t₃ ≫ t₄ ≫ t₅) g).hom ≫ t₂ ◁ ((α_ t₃ (t₄ ≫ t₅) g).hom ≫ t₃ ◁ (α_ t₄ t₅ g).hom))) ≫
        (splitLeft W (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g)))))).hom =
      (splitLeft W (.comp (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅)))) (.of g))).hom ≫
        ((α_ (𝟙 W ⊗ₘ t₂) ((𝟙 W ⊗ₘ t₃) ≫ (𝟙 W ⊗ₘ t₄) ≫ (𝟙 W ⊗ₘ t₅)) (𝟙 W ⊗ₘ g)).hom ≫
          (𝟙 W ⊗ₘ t₂) ◁ ((α_ (𝟙 W ⊗ₘ t₃) ((𝟙 W ⊗ₘ t₄) ≫ (𝟙 W ⊗ₘ t₅)) (𝟙 W ⊗ₘ g)).hom ≫
            (𝟙 W ⊗ₘ t₃) ◁ (α_ (𝟙 W ⊗ₘ t₄) (𝟙 W ⊗ₘ t₅) (𝟙 W ⊗ₘ g)).hom)) := by
    rw [← tensorLeft_map₂, (tensorLeft W).map₂_comp, tensorLeft_map₂, tensorLeft_map₂, Category.assoc, h2w, ← Category.assoc, h2a, Category.assoc]
  -- node 1
  have h1w := splitLeft_whiskerLeft W (.of t₁) (w₂ := .comp (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅)))) (.of g))
    (w₂' := .comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g))))) _ _ h2
  have h1a := splitLeft_assoc W (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅)))) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordL_of, wordL_comp] at h1w h1a
  simp only [ShadowDatum.flattenFive]
  rw [← tensorLeft_map₂, (tensorLeft W).map₂_comp, tensorLeft_map₂, tensorLeft_map₂, Category.assoc, h1w, ← Category.assoc, h1a, Category.assoc]

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P)

/-- The seven slot letters of the pair `S` as a right-nested Word: `wordL U` of it is the slot part of W1a. -/
def slotChainWord : Word (R ⊗ dR.dual) (P ⊗ dR.dual) :=
  .comp (.of (M ⊗ₘ 𝟙 dR.dual)) (.comp (.of (lunitInv S ⊗ₘ 𝟙 dR.dual)) (.comp (.of ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))
    (.comp (.of (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (.comp (.of ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))
      (.comp (.of (runit S ⊗ₘ 𝟙 dR.dual)) (.of (N ⊗ₘ 𝟙 dR.dual)))))))
set_option backward.isDefEq.respectTransparency false in
/-- The front of B3a: the slot merge, the slot lift of `w1` and the split of the seven slot letters compose to the identity. -/
theorem mergeSlot_w1_split :
    (mergeSlot dR dS dP M N).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ dP.dual)) ×ₘ (w1 dR dS M N).hom) ≫
      (splitLeft (P ⊗ dP.dual) (slotChainWord dR dS M N)).hom = 𝟙 (wordL (P ⊗ dP.dual) (slotChainWord dR dS M N)) := by
  -- (a) the merge: the re-association, then `splitRightLeft⁻¹` split along the composite pseudofunctor
  simp only [mergeSlot, splitRightLeft, Iso.trans_hom, Iso.symm_hom, wordSplitIso_comp_pseudofunctor, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_inv, Category.assoc]
  -- (b) `w1 = w1Gen = splitPairW ≫ flatPair`; the two `tensorLeft U` images of `splitRight R' pairWord` cancel
  rw [w1_eq_w1Gen, w1Gen_hom_eq]
  simp only [splitPairW, splitRight]
  change _ ≫ _ ≫ _ ≫ _ ≫ (tensorLeft (P ⊗ dP.dual)).map₂ (_ ≫ _) ≫ _ = _
  rw [(tensorLeft (P ⊗ dP.dual)).map₂_comp]
  simp only [Category.assoc]
  rw [← (tensorLeft (P ⊗ dP.dual)).map₂_comp_assoc, Iso.inv_hom_id, (tensorLeft (P ⊗ dP.dual)).map₂_id, Category.id_comp]
  -- (c) the flattening of the five triangle factors through the split: the brick, lifted through `(M ⊗ 1) ◁ −`
  have hlift := splitLeft_whiskerLeft (P ⊗ dP.dual) (.of (M ⊗ₘ 𝟙 dR.dual))
    (w₂ := .comp (.comp (.of (lunitInv S ⊗ₘ 𝟙 dR.dual)) (.comp (.of ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))
      (.comp (.of (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (.comp (.of ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) (.of (runit S ⊗ₘ 𝟙 dR.dual))))))
      (.of (N ⊗ₘ 𝟙 dR.dual)))
    (w₂' := .comp (.of (lunitInv S ⊗ₘ 𝟙 dR.dual)) (.comp (.of ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))
      (.comp (.of (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) (.comp (.of ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual))
        (.comp (.of (runit S ⊗ₘ 𝟙 dR.dual)) (.of (N ⊗ₘ 𝟙 dR.dual)))))))
    _ _ (splitLeft_flattenFive (P ⊗ dP.dual) (lunitInv S ⊗ₘ 𝟙 dR.dual) ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual))
  simp only [Word.eval_of, wordL_of] at hlift
  simp only [slotChainWord, flatPair, pairWord, triangleWord, Word.map_comp, Word.map_of, tensorRight_map]
  have hlift' : (tensorLeft (P ⊗ dP.dual)).map₂ ((M ⊗ₘ 𝟙 dR.dual) ◁ flattenFive (lunitInv S ⊗ₘ 𝟙 dR.dual)
      ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit S ⊗ₘ 𝟙 dR.dual)
      (N ⊗ₘ 𝟙 dR.dual)) ≫ _ = _ := hlift
  rw [hlift']
  -- (d) the split of the tree and its inverse cancel; the comparison of the two spellings of the tree is whiskered `Iso.refl`s;
  -- what remains is two coherence isos between the same two words
  rw [Iso.inv_hom_id_assoc]
  simp only [wordSplitComp_comp, wordSplitComp_of, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    wordL_comp, wordL_of, flattenFive]
  bicategory

end Cattrace.ShadowDatum
