import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsA
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitAssoc

/-!
# The front of Part B3a° of the upper levels proof: the slot merge, the lifted `w1Mirror` and the slot split compose to the identity

Node `lem_three_block_openings_sort_top_upper_levels` (G2's; text protocol, G3 hand MF): the MIRROR of DS's landed
`ThreeBlockOpeningsSortTopLevelsB3Front` (md5 1eeb6a96) under the dictionary of `def_shadow_functor_either_side` (slot `U ⊗ (−) ↔ (−) ⊗ U`,
`splitLeft ↔ splitRight`, `wordL ↔ wordR`, `tensorLeft ↔ tensorRight`, the pair kit ↔ su's mirror kit), for B3Core°, which imports this module:
`mergeSlotMirror` (LevelsA°: the seven slot factors `(1 ⊗ fᵢ) ⊗ U` of the pair `S` merged into `(1 ⊗ F) ⊗ U`), followed by the slot lift of the
splitting cell `w1Mirror` and the split `splitRight` of the seven slot letters, is the identity. `slotChainWordMirror` is consumed by B3Core° under this name.

Contents: the generic brick `Cattrace.MonoidalBicategory.splitRight_flattenFive` (the right-slot twin of DS's `splitLeft_flattenFive`, same proof,
letters free: `splitRight` against the flattening
`ShadowDatum.flattenFive` of five factors before a last one — four `splitRight_assoc` / `splitRight_whiskerLeft` nodes), then
`slotChainWordMirror` and `mergeSlotMirror_w1Mirror_split`: `mergeSlotMirror` unfolded and `splitLeftRight⁻¹` split along the composite pseudofunctor
(`wordSplitIso_comp_pseudofunctor`), `w1Mirror = w1MirrorGen = splitPairWMirror ≫ flatPairMirror`, the two `tensorRight U` images of `splitLeft R' pairWordMirror`
cancelled, `flatPairMirror` carried through the split by the brick lifted through `(1 ⊗ M) ◁ −` (`splitRight_whiskerLeft`), the split of the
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
/-- `splitRight` against the flattening of five factors before a last one (`ShadowDatum.flattenFive`, the four associators under
whiskers): lifting the flattening into the box `− ⊗ W` and splitting the right-nested word is splitting the tree and flattening the split
factors. Letters free; `splitRight_assoc` and `splitRight_whiskerLeft` at the four nodes. -/
theorem splitRight_flattenFive (W : B) {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : B} (t₁ : a₀ ⟶ a₁) (t₂ : a₁ ⟶ a₂) (t₃ : a₂ ⟶ a₃) (t₄ : a₃ ⟶ a₄)
    (t₅ : a₄ ⟶ a₅) (g : a₅ ⟶ a₆) :
    (tensorFun B).map₂ (ShadowDatum.flattenFive t₁ t₂ t₃ t₄ t₅ g ×ₘ 𝟙 (𝟙 W)) ≫
        (splitRight W (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g))))))).hom =
      (splitRight W (.comp (.comp (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅))))) (.of g))).hom ≫
        ShadowDatum.flattenFive (t₁ ⊗ₘ 𝟙 W) (t₂ ⊗ₘ 𝟙 W) (t₃ ⊗ₘ 𝟙 W) (t₄ ⊗ₘ 𝟙 W) (t₅ ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) := by
  -- node 4: the associator at `(t₄, t₅, g)`
  have h4 := splitRight_assoc W (.of t₄) (.of t₅) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordR_of] at h4
  -- node 3: `t₃ ◁ (node 4)`, then the associator at `(t₃, t₄ ⊙ t₅, g)`
  have h3w := splitRight_whiskerLeft W (.of t₃) (w₂ := .comp (.comp (.of t₄) (.of t₅)) (.of g))
    (w₂' := .comp (.of t₄) (.comp (.of t₅) (.of g))) _ _ h4
  have h3a := splitRight_assoc W (.of t₃) (.comp (.of t₄) (.of t₅)) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordR_of, wordR_comp] at h3w h3a
  have h3 : (tensorFun B).map₂ (((α_ t₃ (t₄ ≫ t₅) g).hom ≫ t₃ ◁ (α_ t₄ t₅ g).hom) ×ₘ 𝟙 (𝟙 W)) ≫
        (splitRight W (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g))))).hom =
      (splitRight W (.comp (.comp (.of t₃) (.comp (.of t₄) (.of t₅))) (.of g))).hom ≫
        ((α_ (t₃ ⊗ₘ 𝟙 W) ((t₄ ⊗ₘ 𝟙 W) ≫ (t₅ ⊗ₘ 𝟙 W)) (g ⊗ₘ 𝟙 W)).hom ≫
          (t₃ ⊗ₘ 𝟙 W) ◁ (α_ (t₄ ⊗ₘ 𝟙 W) (t₅ ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W)).hom) := by
    rw [← tensorRight_map₂, (tensorRight W).map₂_comp, tensorRight_map₂, tensorRight_map₂, Category.assoc, h3w, ← Category.assoc, h3a, Category.assoc]
  -- node 2
  have h2w := splitRight_whiskerLeft W (.of t₂) (w₂ := .comp (.comp (.of t₃) (.comp (.of t₄) (.of t₅))) (.of g))
    (w₂' := .comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g)))) _ _ h3
  have h2a := splitRight_assoc W (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅))) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordR_of, wordR_comp] at h2w h2a
  have h2 : (tensorFun B).map₂ (((α_ t₂ (t₃ ≫ t₄ ≫ t₅) g).hom ≫ t₂ ◁ ((α_ t₃ (t₄ ≫ t₅) g).hom ≫ t₃ ◁ (α_ t₄ t₅ g).hom)) ×ₘ 𝟙 (𝟙 W)) ≫
        (splitRight W (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g)))))).hom =
      (splitRight W (.comp (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅)))) (.of g))).hom ≫
        ((α_ (t₂ ⊗ₘ 𝟙 W) ((t₃ ⊗ₘ 𝟙 W) ≫ (t₄ ⊗ₘ 𝟙 W) ≫ (t₅ ⊗ₘ 𝟙 W)) (g ⊗ₘ 𝟙 W)).hom ≫
          (t₂ ⊗ₘ 𝟙 W) ◁ ((α_ (t₃ ⊗ₘ 𝟙 W) ((t₄ ⊗ₘ 𝟙 W) ≫ (t₅ ⊗ₘ 𝟙 W)) (g ⊗ₘ 𝟙 W)).hom ≫
            (t₃ ⊗ₘ 𝟙 W) ◁ (α_ (t₄ ⊗ₘ 𝟙 W) (t₅ ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W)).hom)) := by
    rw [← tensorRight_map₂, (tensorRight W).map₂_comp, tensorRight_map₂, tensorRight_map₂, Category.assoc, h2w, ← Category.assoc, h2a, Category.assoc]
  -- node 1
  have h1w := splitRight_whiskerLeft W (.of t₁) (w₂ := .comp (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅)))) (.of g))
    (w₂' := .comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.comp (.of t₅) (.of g))))) _ _ h2
  have h1a := splitRight_assoc W (.of t₁) (.comp (.of t₂) (.comp (.of t₃) (.comp (.of t₄) (.of t₅)))) (.of g)
  simp only [Word.eval_of, Word.eval_comp, wordR_of, wordR_comp] at h1w h1a
  simp only [ShadowDatum.flattenFive]
  rw [← tensorRight_map₂, (tensorRight W).map₂_comp, tensorRight_map₂, tensorRight_map₂, Category.assoc, h1w, ← Category.assoc, h1a, Category.assoc]

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P)

/-- The seven slot letters of the pair `S` as a right-nested Word: `wordR U` of it is the slot part of W1a°. Mirror of `slotChainWord`. -/
def slotChainWordMirror : Word (dR.dual ⊗ R) (dR.dual ⊗ P) :=
  .comp (.of (𝟙 dR.dual ⊗ₘ M)) (.comp (.of (𝟙 dR.dual ⊗ₘ runitInv S)) (.comp (.of (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)))
    (.comp (.of (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (.comp (.of (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)))
      (.comp (.of (𝟙 dR.dual ⊗ₘ lunit S)) (.of (𝟙 dR.dual ⊗ₘ N)))))))
set_option backward.isDefEq.respectTransparency false in
/-- The front of B3a°: the slot merge, the slot lift of `w1Mirror` and the split of the seven slot letters compose to the identity. Mirror of `mergeSlot_w1_split`. -/
theorem mergeSlotMirror_w1Mirror_split :
    (mergeSlotMirror dR dS dP M N).hom ≫ (tensorFun B).map₂ ((w1Mirror dR dS M N).hom ×ₘ 𝟙 (𝟙 (dP.dual ⊗ P))) ≫
      (splitRight (dP.dual ⊗ P) (slotChainWordMirror dR dS M N)).hom = 𝟙 (wordR (dP.dual ⊗ P) (slotChainWordMirror dR dS M N)) := by
  -- (a) the merge: the re-association, then `splitLeftRight⁻¹` split along the composite pseudofunctor
  simp only [mergeSlotMirror, splitLeftRight, Iso.trans_hom, Iso.symm_hom, wordSplitIso_comp_pseudofunctor, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_inv, Category.assoc]
  -- (b) `w1Mirror = w1MirrorGen = splitPairWMirror ≫ flatPairMirror`; the two `tensorRight U` images of `splitLeft R' pairWordMirror` cancel
  rw [w1Mirror_eq_w1MirrorGen, w1MirrorGen_hom_eq]
  simp only [splitPairWMirror, splitLeft]
  change _ ≫ _ ≫ _ ≫ _ ≫ (tensorRight (dP.dual ⊗ P)).map₂ (_ ≫ _) ≫ _ = _
  rw [(tensorRight (dP.dual ⊗ P)).map₂_comp]
  simp only [Category.assoc]
  rw [← (tensorRight (dP.dual ⊗ P)).map₂_comp_assoc, Iso.inv_hom_id, (tensorRight (dP.dual ⊗ P)).map₂_id, Category.id_comp]
  -- (c) the flattening of the five triangle factors through the split: the brick, lifted through `(1 ⊗ M) ◁ −`
  have hlift := splitRight_whiskerLeft (dP.dual ⊗ P) (.of (𝟙 dR.dual ⊗ₘ M))
    (w₂ := .comp (.comp (.of (𝟙 dR.dual ⊗ₘ runitInv S)) (.comp (.of (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)))
      (.comp (.of (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (.comp (.of (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))) (.of (𝟙 dR.dual ⊗ₘ lunit S))))))
      (.of (𝟙 dR.dual ⊗ₘ N)))
    (w₂' := .comp (.of (𝟙 dR.dual ⊗ₘ runitInv S)) (.comp (.of (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)))
      (.comp (.of (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (.comp (.of (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)))
        (.comp (.of (𝟙 dR.dual ⊗ₘ lunit S)) (.of (𝟙 dR.dual ⊗ₘ N)))))))
    _ _ (splitRight_flattenFive (dP.dual ⊗ P) (𝟙 dR.dual ⊗ₘ runitInv S) (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))
      (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S) (𝟙 dR.dual ⊗ₘ N))
  simp only [Word.eval_of, wordR_of] at hlift
  simp only [slotChainWordMirror, flatPairMirror, pairWordMirror, triangleWordMirror, Word.map_comp, Word.map_of, tensorLeft_map]
  have hlift' : (tensorRight (dP.dual ⊗ P)).map₂ ((𝟙 dR.dual ⊗ₘ M) ◁ flattenFive (𝟙 dR.dual ⊗ₘ runitInv S)
      (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ lunit S)
      (𝟙 dR.dual ⊗ₘ N)) ≫ _ = _ := hlift
  rw [hlift']
  -- (d) the split of the tree and its inverse cancel; the comparison of the two spellings of the tree is whiskered `Iso.refl`s;
  -- what remains is two coherence isos between the same two words
  rw [Iso.inv_hom_id_assoc]
  simp only [wordSplitComp_comp, wordSplitComp_of, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    wordR_comp, wordR_of, flattenFive]
  bicategory

end Cattrace.ShadowDatum
