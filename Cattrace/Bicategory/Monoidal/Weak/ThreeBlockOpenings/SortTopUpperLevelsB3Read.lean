import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Walk
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitRightCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2

/-!
# Sorting the upper top opening, Part B3a° (the readings): each cell of the walk read on the split slot words is bc's slot lift (G3 hand MF, the mirror of MS's landed module)

The walk (`B3Walk`) leaves `innerOpen`'s cells as `(splitRight U w)⁻¹ ≫ ⊗.map₂ (𝟙, θ) ≫ (splitRight U w').hom` between the slot words
`swA₁Mirror … swB₂₀Mirror`. Here each is computed with `SplitRightCell`: the cells `k2Mirror, k3Mirror, k6Mirror, k8Mirror, w9Mirror-w12Mirror`, `blockUnitMerge` at two letters are bc's
slot lifts `tensorRightComp ≫ ⊗.map₂ (c, 𝟙) ≫ tensorRightComp⁻¹` whiskered into place, `runitInvTensor` is `⊗.map₂ ≫ tensorRightComp⁻¹`, the
closing merge is `tensorRightComp₃ ≫ ⊗.map₂`, and every glue associator is the associator of the split letters.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P)

set_option backward.isDefEq.respectTransparency false

local notation "f₁" => (𝟙 dR.dual ⊗ₘ M)
local notation "f₂" => (𝟙 dR.dual ⊗ₘ runitInv S)
local notation "f₃" => (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))
local notation "f₄" => (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
local notation "f₅" => (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))
local notation "f₆" => (𝟙 dR.dual ⊗ₘ lunit S)
local notation "f₇" => (𝟙 dR.dual ⊗ₘ N)
local notation "g₁" => (𝟙 dR.dual ⊗ₘ runitInv R)
local notation "g₂" => (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))
local notation "h₁" => (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))
local notation "h₂" => (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S)))
local notation "LRR" => runitInv (dR.dual ⊗ R)
local notation "aIRR" => assoc dR.dual R (unitObj B)
local notation "pI" => runitInv (unitObj B)
local notation "qR" => (dR.coev ⊗ₘ 𝟙 (unitObj B))
local notation "cS1" => (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev)
local notation "aSRR" => assoc dR.dual R (dS.dual ⊗ S)
local notation "CCS" => (dR.coev ⊗ₘ dS.coev)
local notation "m₁" => ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
local notation "aSSR" => assoc dR.dual S (dS.dual ⊗ S)
local notation "n₀" => (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))
local notation "rP" => (𝟙 dR.dual ⊗ₘ lunit P)
local notation "n₁" => (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N))
local notation "eP" => (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P))
local notation "n₂" => (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))
local notation "aP" => (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P)
local notation "n₃" => (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
local notation "aPSR" => assoc dR.dual S (dS.dual ⊗ P)
local notation "Abox" => ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
local notation "Cbox" => (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)
local notation "UP" => (dP.dual ⊗ P)

/-- Reading `rdA₂Mirror`. -/
theorem rdA₂Mirror :
    (splitRight UP (slotChainWordMirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ f₁ f₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₁Mirror dR dS M N)).hom =
      (α_ (f₁ ⊗ₘ 𝟙 UP) (f₂ ⊗ₘ 𝟙 UP) ((f₃ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv := by
  erw [splitRight_cell_assoc_inv UP (Word.of f₁) (Word.of f₂) (swR₃Mirror dR dS N)]
  simp only [wordR_of, wordR_comp]

/-- Reading `rdA₃Mirror`. -/
theorem rdA₃Mirror :
    (splitRight UP (swA₁Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((k2Mirror dR M).hom ▷ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₂Mirror dR dS M N)).hom =
      ((tensorRightComp f₁ f₂ UP).hom ≫ (tensorFun B).map₂ ((k2Mirror dR M).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp g₁ g₂ UP).inv) ▷ ((f₃ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP)) := by
  erw [splitRight_cell_whiskerRight UP (u := Word.comp (Word.of f₁) (Word.of f₂)) (u' := Word.comp (Word.of g₁) (Word.of g₂)) _ (swR₃Mirror dR dS N)]
  simp only [splitRight_two_inv, splitRight_two_hom, wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₄aMirror`. -/
theorem rdA₄aMirror :
    (splitRight UP (swA₂Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ g₁ g₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₃Mirror dR dS M N)).hom =
      (α_ (g₁ ⊗ₘ 𝟙 UP) (g₂ ⊗ₘ 𝟙 UP) ((f₃ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom := by
  erw [splitRight_cell_assoc UP (Word.of g₁) (Word.of g₂) (swR₃Mirror dR dS N)]
  simp only [wordR_of, wordR_comp]

/-- Reading `rdA₄bMirror`. -/
theorem rdA₄bMirror :
    (splitRight UP (swA₃Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((g₁ ◁ (α_ g₂ f₃ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₄Mirror dR dS M N)).hom =
      (g₁ ⊗ₘ 𝟙 UP) ◁ (α_ (g₂ ⊗ₘ 𝟙 UP) (f₃ ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv := by
  erw [splitRight_cell_whiskerLeft UP (Word.of g₁) (u := Word.comp (Word.of g₂) (swR₃Mirror dR dS N)) (u' := Word.comp (Word.comp (Word.of g₂) (Word.of f₃)) (swR₄Mirror dR dS N)) _,
    splitRight_cell_assoc_inv UP (Word.of g₂) (Word.of f₃) (swR₄Mirror dR dS N)]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdA₅Mirror`. -/
theorem rdA₅Mirror :
    (splitRight UP (swA₄Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((g₁ ◁ ((k3Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₅Mirror dR dS M N)).hom =
      (g₁ ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp g₂ f₃ UP).hom ≫ (tensorFun B).map₂ ((k3Mirror dR dS M).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp h₁ h₂ UP).inv) ▷ ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of g₁) (u := Word.comp (Word.comp (Word.of g₂) (Word.of f₃)) (swR₄Mirror dR dS N)) (u' := Word.comp (Word.comp (Word.of h₁) (Word.of h₂)) (swR₄Mirror dR dS N)) _,
    splitRight_cell_whiskerRight UP (u := Word.comp (Word.of g₂) (Word.of f₃)) (u' := Word.comp (Word.of h₁) (Word.of h₂)) _ (swR₄Mirror dR dS N)]
  simp only [splitRight_two_inv, splitRight_two_hom, 
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₆Mirror`. -/
theorem rdA₆Mirror :
    (splitRight UP (swA₅Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((g₁ ◁ (α_ h₁ h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₆Mirror dR dS M N)).hom =
      (g₁ ⊗ₘ 𝟙 UP) ◁ (α_ (h₁ ⊗ₘ 𝟙 UP) (h₂ ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom := by
  erw [splitRight_cell_whiskerLeft UP (Word.of g₁) (u := Word.comp (Word.comp (Word.of h₁) (Word.of h₂)) (swR₄Mirror dR dS N)) (u' := Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N))) _,
    splitRight_cell_assoc UP (Word.of h₁) (Word.of h₂) (swR₄Mirror dR dS N)]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdA₇Mirror`. -/
theorem rdA₇Mirror :
    (splitRight UP (swA₆Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((runitInvTensor dR.dual R).hom ▷ (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₇Mirror dR dS M N)).hom =
      ((tensorFun B).map₂ ((runitInvTensor dR.dual R).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp LRR aIRR UP).inv) ▷ ((h₁ ⊗ₘ 𝟙 UP) ≫ (h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP)) := by
  erw [splitRight_cell_whiskerRight UP (u := Word.of g₁) (u' := Word.comp (Word.of LRR) (Word.of aIRR)) _ (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N)))]
  simp only [splitRight_two_hom, splitRight_of, Iso.refl_inv, Category.id_comp,
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₈Mirror`. -/
theorem rdA₈Mirror :
    (splitRight UP (swA₇Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ LRR aIRR (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₈Mirror dR dS M N)).hom =
      (α_ (LRR ⊗ₘ 𝟙 UP) (aIRR ⊗ₘ 𝟙 UP) ((h₁ ⊗ₘ 𝟙 UP) ≫ (h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom := by
  erw [splitRight_cell_assoc UP (Word.of LRR) (Word.of aIRR) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N)))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₁₂Mirror`. -/
theorem rdB₁₂Mirror :
    (splitRight UP (swB₀Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁Mirror dR dS M N)).hom =
      (α_ (aIRR ⊗ₘ 𝟙 UP) (h₁ ⊗ₘ 𝟙 UP) ((h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv := by
  erw [splitRight_cell_assoc_inv UP (Word.of aIRR) (Word.of h₁) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₁₃Mirror`. -/
theorem rdB₁₃Mirror :
    (splitRight UP (swB₁Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((k6Mirror dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₂Mirror dR dS M N)).hom =
      ((tensorRightComp aIRR h₁ UP).hom ≫ (tensorFun B).map₂ ((k6Mirror dR dS).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp cS1 aSRR UP).inv) ▷ ((h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP)) := by
  erw [splitRight_cell_whiskerRight UP (u := Word.comp (Word.of aIRR) (Word.of h₁)) (u' := Word.comp (Word.of cS1) (Word.of aSRR)) _ (Word.comp (Word.of h₂) (swR₄Mirror dR dS N))]
  simp only [splitRight_two_inv, splitRight_two_hom, 
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₄aMirror`. -/
theorem rdB₁₄aMirror :
    (splitRight UP (swB₂Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₃Mirror dR dS M N)).hom =
      (α_ (cS1 ⊗ₘ 𝟙 UP) (aSRR ⊗ₘ 𝟙 UP) ((h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom := by
  erw [splitRight_cell_assoc UP (Word.of cS1) (Word.of aSRR) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₁₆Mirror`. -/
theorem rdB₁₆Mirror :
    (splitRight UP (swB₄Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₅Mirror dR dS M N)).hom =
      (α_ (aSRR ⊗ₘ 𝟙 UP) (h₂ ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv := by
  erw [splitRight_cell_assoc_inv UP (Word.of aSRR) (Word.of h₂) (swR₄Mirror dR dS N)]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₁₇Mirror`. -/
theorem rdB₁₇Mirror :
    (splitRight UP (swB₅Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((k8Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₆Mirror dR dS M N)).hom =
      ((tensorRightComp aSRR h₂ UP).hom ≫ (tensorFun B).map₂ ((k8Mirror dR dS M).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp m₁ aSSR UP).inv) ▷ ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP)) := by
  erw [splitRight_cell_whiskerRight UP (u := Word.comp (Word.of aSRR) (Word.of h₂)) (u' := Word.comp (Word.of m₁) (Word.of aSSR)) _ (swR₄Mirror dR dS N)]
  simp only [splitRight_two_inv, splitRight_two_hom, 
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₈Mirror`. -/
theorem rdB₁₈Mirror :
    (splitRight UP (swB₆Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₇Mirror dR dS M N)).hom =
      (α_ (m₁ ⊗ₘ 𝟙 UP) (aSSR ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom := by
  erw [splitRight_cell_assoc UP (Word.of m₁) (Word.of aSSR) (swR₄Mirror dR dS N)]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₁₉Mirror`. -/
theorem rdB₁₉Mirror :
    (splitRight UP (swB₇Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9Mirror dR N).hom)))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₈Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ ((f₅ ⊗ₘ 𝟙 UP) ◁ ((tensorRightComp f₆ f₇ UP).hom ≫ (tensorFun B).map₂ ((w9Mirror dR N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₀ rP UP).inv)))) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (swR₄Mirror dR dS N)) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))))) _,
    splitRight_cell_whiskerLeft UP (Word.of aSSR) (u := swR₄Mirror dR dS N) (u' := Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP)))) _,
    splitRight_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.of f₅) (Word.comp (Word.of f₆) (Word.of f₇))) (u' := Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))) _,
    splitRight_cell_whiskerLeft UP (Word.of f₅) (u := Word.comp (Word.of f₆) (Word.of f₇)) (u' := Word.comp (Word.of n₀) (Word.of rP)) _]
  simp only [splitRight_two_inv, splitRight_two_hom, 
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₀Mirror`. -/
theorem rdB₂₀Mirror :
    (splitRight UP (swB₈Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₉Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ (α_ (f₅ ⊗ₘ 𝟙 UP) (n₀ ⊗ₘ 𝟙 UP) (rP ⊗ₘ 𝟙 UP)).inv)) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)))) _,
    splitRight_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP)))) (u' := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP))) _,
    splitRight_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))) (u' := Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)) _,
    splitRight_cell_assoc_inv UP (Word.of f₅) (Word.of n₀) (Word.of rP)]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₂₁Mirror`. -/
theorem rdB₂₁Mirror :
    (splitRight UP (swB₉Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10Mirror dR dS N).hom ▷ rP)))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₀Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp f₅ n₀ UP).hom ≫ (tensorFun B).map₂ ((w10Mirror dR dS N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₁ eP UP).inv) ▷ (rP ⊗ₘ 𝟙 UP)))) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)))) _,
    splitRight_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP))) (u' := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP))) _,
    splitRight_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)) (u' := Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)) _,
    splitRight_cell_whiskerRight UP (u := Word.comp (Word.of f₅) (Word.of n₀)) (u' := Word.comp (Word.of n₁) (Word.of eP)) _ (Word.of rP)]
  simp only [splitRight_two_inv, splitRight_two_hom, 
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₂aMirror`. -/
theorem rdB₂₂aMirror :
    (splitRight UP (swB₁₀Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₁Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ (α_ (n₁ ⊗ₘ 𝟙 UP) (eP ⊗ₘ 𝟙 UP) (rP ⊗ₘ 𝟙 UP)).hom)) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))))) _,
    splitRight_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP))) (u' := Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitRight_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)) (u' := Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))) _,
    splitRight_cell_assoc UP (Word.of n₁) (Word.of eP) (Word.of rP)]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₂₂bMirror`. -/
theorem rdB₂₂bMirror :
    (splitRight UP (swB₁₁Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₂Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ (α_ (f₄ ⊗ₘ 𝟙 UP) (n₁ ⊗ₘ 𝟙 UP) ((eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).inv) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitRight_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP))) _,
    splitRight_cell_assoc_inv UP (Word.of f₄) (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₂₃Mirror`. -/
theorem rdB₂₃Mirror :
    (splitRight UP (swB₁₂Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ ((w11Mirror dR dS N).hom ▷ (eP ≫ rP)))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₃Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp f₄ n₁ UP).hom ≫ (tensorFun B).map₂ ((w11Mirror dR dS N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₂ aP UP).inv) ▷ ((eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP)))) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitRight_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP))) (u' := Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP))) _,
    splitRight_cell_whiskerRight UP (u := Word.comp (Word.of f₄) (Word.of n₁)) (u' := Word.comp (Word.of n₂) (Word.of aP)) _ (Word.comp (Word.of eP) (Word.of rP))]
  simp only [splitRight_two_inv, splitRight_two_hom, 
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₄aMirror`. -/
theorem rdB₂₄aMirror :
    (splitRight UP (swB₁₃Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (α_ n₂ aP (eP ≫ rP)).hom)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₄Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ (α_ (n₂ ⊗ₘ 𝟙 UP) (aP ⊗ₘ 𝟙 UP) ((eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).hom) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))) _,
    splitRight_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP))) (u' := Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitRight_cell_assoc UP (Word.of n₂) (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₂₄bMirror`. -/
theorem rdB₂₄bMirror :
    (splitRight UP (swB₁₄Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (α_ aSSR n₂ (aP ≫ eP ≫ rP)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₅Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ (α_ (aSSR ⊗ₘ 𝟙 UP) (n₂ ⊗ₘ 𝟙 UP) ((aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).inv := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))) (u' := Word.comp (Word.comp (Word.of aSSR) (Word.of n₂)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitRight_cell_assoc_inv UP (Word.of aSSR) (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₂₅Mirror`. -/
theorem rdB₂₅Mirror :
    (splitRight UP (swB₁₅Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ ((w12Mirror dR dS N).hom ▷ (aP ≫ eP ≫ rP))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₆Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp aSSR n₂ UP).hom ≫ (tensorFun B).map₂ ((w12Mirror dR dS N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₃ aPSR UP).inv) ▷ ((aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.comp (Word.of aSSR) (Word.of n₂)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.comp (Word.of n₃) (Word.of aPSR)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitRight_cell_whiskerRight UP (u := Word.comp (Word.of aSSR) (Word.of n₂)) (u' := Word.comp (Word.of n₃) (Word.of aPSR)) _ (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))]
  simp only [splitRight_two_inv, splitRight_two_hom, 
    wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₆aMirror`. -/
theorem rdB₂₆aMirror :
    (splitRight UP (swB₁₆Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (α_ n₃ aPSR (aP ≫ eP ≫ rP)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₇Mirror dR dS M N)).hom =
      (m₁ ⊗ₘ 𝟙 UP) ◁ (α_ (n₃ ⊗ₘ 𝟙 UP) (aPSR ⊗ₘ 𝟙 UP) ((aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).hom := by
  erw [splitRight_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.comp (Word.of n₃) (Word.of aPSR)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of n₃) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))) _,
    splitRight_cell_assoc UP (Word.of n₃) (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₂₆bMirror`. -/
theorem rdB₂₆bMirror :
    (splitRight UP (swB₁₇Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ m₁ n₃ (aPSR ≫ aP ≫ eP ≫ rP)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₈Mirror dR dS M N)).hom =
      (α_ (m₁ ⊗ₘ 𝟙 UP) (n₃ ⊗ₘ 𝟙 UP) ((aPSR ⊗ₘ 𝟙 UP) ≫ (aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).inv := by
  erw [splitRight_cell_assoc_inv UP (Word.of m₁) (Word.of n₃) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))]
  simp only [
    wordR_of, wordR_comp]

/-- Reading `rdB₂₇Mirror`. -/
theorem rdB₂₇Mirror :
    (splitRight UP (swB₁₈Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((blockUnitMerge f₁ (𝟙 dS.dual ⊗ₘ N)).hom ▷ (aPSR ≫ aP ≫ eP ≫ rP)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₉Mirror dR dS M N)).hom =
      ((tensorRightComp m₁ n₃ UP).hom ≫ (tensorFun B).map₂ ((blockUnitMerge f₁ (𝟙 dS.dual ⊗ₘ N)).hom ×ₘ 𝟙 (𝟙 UP))) ▷ ((aPSR ⊗ₘ 𝟙 UP) ≫ (aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP)) := by
  erw [splitRight_cell_whiskerRight UP (u := Word.comp (Word.of m₁) (Word.of n₃)) (u' := Word.of Abox) _ (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))]
  simp only [splitRight_two_inv, splitRight_of, Iso.refl_hom, 
    Category.comp_id, wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₈Mirror`. -/
theorem rdB₂₈Mirror :
    (splitRight UP (swB₁₉Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((Abox ◁ (aPSR ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P)).hom)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₂₀Mirror dR dS M N)).hom =
      (Abox ⊗ₘ 𝟙 UP) ◁ ((aPSR ⊗ₘ 𝟙 UP) ◁ ((tensorRightComp₃ aP eP rP UP).hom ≫ (tensorFun B).map₂ ((tensorLeftComp₃ dR.dual (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P)).hom ×ₘ 𝟙 (𝟙 UP)))) := by
  erw [splitRight_cell_whiskerLeft UP (Word.of Abox) (u := Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of aPSR) (Word.of Cbox)) _,
    splitRight_cell_whiskerLeft UP (Word.of aPSR) (u := Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))) (u' := Word.of Cbox) _]
  simp only [splitRight_three_inv, splitRight_of, Iso.refl_hom, 
    Category.comp_id, wordR_of, wordR_comp, Word.eval_of, Word.eval_comp]

end Cattrace.ShadowDatum
