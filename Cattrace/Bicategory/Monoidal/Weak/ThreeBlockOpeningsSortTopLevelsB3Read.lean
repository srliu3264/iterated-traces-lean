import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Walk
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitLeftCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.LowerCellsComp

/-!
# Sorting the top opening, Part B3a (the readings): each cell of the walk read on the split slot words is bc's slot lift (hand MS)

The walk (`B3Walk`) leaves `innerOpen`'s cells as `(splitLeft U w)⁻¹ ≫ ⊗.map₂ (𝟙, θ) ≫ (splitLeft U w').hom` between the slot words
`swA₁ … swB₂₀`. Here each is computed with `SplitLeftCell`: the cells `k2, k3, k6, k8, w9-w12`, `unitBlockMerge` at two letters are bc's
slot lifts `tensorLeftComp ≫ ⊗.map₂ (𝟙, c) ≫ tensorLeftComp⁻¹` whiskered into place, `lunitInvTensor` is `⊗.map₂ ≫ tensorLeftComp⁻¹`, the
closing merge is `tensorLeftComp₃ ≫ ⊗.map₂`, and every glue associator is the associator of the split letters.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P)

set_option backward.isDefEq.respectTransparency false

local notation "f₁" => (M ⊗ₘ 𝟙 dR.dual)
local notation "f₂" => (lunitInv S ⊗ₘ 𝟙 dR.dual)
local notation "f₃" => ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
local notation "f₄" => (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
local notation "f₅" => ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
local notation "f₆" => (runit S ⊗ₘ 𝟙 dR.dual)
local notation "f₇" => (N ⊗ₘ 𝟙 dR.dual)
local notation "g₁" => (lunitInv R ⊗ₘ 𝟙 dR.dual)
local notation "g₂" => ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)
local notation "h₁" => ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)
local notation "h₂" => ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)
local notation "LRR" => lunitInv (R ⊗ dR.dual)
local notation "aIRR" => assocInv (unitObj B) R dR.dual
local notation "pI" => lunitInv (unitObj B)
local notation "qR" => (𝟙 (unitObj B) ⊗ₘ dR.coev)
local notation "cS1" => (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))
local notation "aSRR" => assocInv (S ⊗ dS.dual) R dR.dual
local notation "CCS" => (dS.coev ⊗ₘ dR.coev)
local notation "m₁" => (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
local notation "aSSR" => assocInv (S ⊗ dS.dual) S dR.dual
local notation "n₀" => ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)
local notation "rP" => (runit P ⊗ₘ 𝟙 dR.dual)
local notation "n₁" => ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)
local notation "eP" => ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
local notation "n₂" => (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
local notation "aP" => (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)
local notation "n₃" => ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))
local notation "aPSR" => assocInv (P ⊗ dS.dual) S dR.dual
local notation "Abox" => ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
local notation "Cbox" => (blockClose dS P ⊗ₘ 𝟙 dR.dual)
local notation "UP" => (P ⊗ dP.dual)

/-- Reading `rdA₂`. -/
theorem rdA₂ :
    (splitLeft UP (slotChainWord dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ f₁ f₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swA₁ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ f₁) (𝟙 UP ⊗ₘ f₂) ((𝟙 UP ⊗ₘ f₃) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv := by
  erw [splitLeft_cell_assoc_inv UP (Word.of f₁) (Word.of f₂) (swR₃ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₃`. -/
theorem rdA₃ :
    (splitLeft UP (swA₁ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((k2 dR M).hom ▷ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swA₂ dR dS M N)).hom =
      ((tensorLeftComp UP f₁ f₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k2 dR M).hom) ≫ (tensorLeftComp UP g₁ g₂).inv) ▷ ((𝟙 UP ⊗ₘ f₃) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇)) := by
  erw [splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of f₁) (Word.of f₂)) (u' := Word.comp (Word.of g₁) (Word.of g₂)) _ (swR₃ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₄a`. -/
theorem rdA₄a :
    (splitLeft UP (swA₂ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ g₁ g₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swA₃ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ g₁) (𝟙 UP ⊗ₘ g₂) ((𝟙 UP ⊗ₘ f₃) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom := by
  erw [splitLeft_cell_assoc UP (Word.of g₁) (Word.of g₂) (swR₃ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₄b`. -/
theorem rdA₄b :
    (splitLeft UP (swA₃ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (g₁ ◁ (α_ g₂ f₃ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swA₄ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ g₁) ◁ (α_ (𝟙 UP ⊗ₘ g₂) (𝟙 UP ⊗ₘ f₃) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of g₁) (u := Word.comp (Word.of g₂) (swR₃ dR dS N)) (u' := Word.comp (Word.comp (Word.of g₂) (Word.of f₃)) (swR₄ dR dS N)) _,
    splitLeft_cell_assoc_inv UP (Word.of g₂) (Word.of f₃) (swR₄ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₅`. -/
theorem rdA₅ :
    (splitLeft UP (swA₄ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (g₁ ◁ ((k3 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ≫ (splitLeft UP (swA₅ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ g₁) ◁ (((tensorLeftComp UP g₂ f₃).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k3 dR dS M).hom) ≫ (tensorLeftComp UP h₁ h₂).inv) ▷ ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of g₁) (u := Word.comp (Word.comp (Word.of g₂) (Word.of f₃)) (swR₄ dR dS N)) (u' := Word.comp (Word.comp (Word.of h₁) (Word.of h₂)) (swR₄ dR dS N)) _,
    splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of g₂) (Word.of f₃)) (u' := Word.comp (Word.of h₁) (Word.of h₂)) _ (swR₄ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₆`. -/
theorem rdA₆ :
    (splitLeft UP (swA₅ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (g₁ ◁ (α_ h₁ h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swA₆ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ g₁) ◁ (α_ (𝟙 UP ⊗ₘ h₁) (𝟙 UP ⊗ₘ h₂) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of g₁) (u := Word.comp (Word.comp (Word.of h₁) (Word.of h₂)) (swR₄ dR dS N)) (u' := Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄ dR dS N))) _,
    splitLeft_cell_assoc UP (Word.of h₁) (Word.of h₂) (swR₄ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₇`. -/
theorem rdA₇ :
    (splitLeft UP (swA₆ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((lunitInvTensor R dR.dual).hom ▷ (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swA₇ dR dS M N)).hom =
      ((tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (lunitInvTensor R dR.dual).hom) ≫ (tensorLeftComp UP LRR aIRR).inv) ▷ ((𝟙 UP ⊗ₘ h₁) ≫ (𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇)) := by
  erw [splitLeft_cell_whiskerRight UP (u := Word.of g₁) (u' := Word.comp (Word.of LRR) (Word.of aIRR)) _ (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄ dR dS N)))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdA₈`. -/
theorem rdA₈ :
    (splitLeft UP (swA₇ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ LRR aIRR (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swA₈ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ LRR) (𝟙 UP ⊗ₘ aIRR) ((𝟙 UP ⊗ₘ h₁) ≫ (𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom := by
  erw [splitLeft_cell_assoc UP (Word.of LRR) (Word.of aIRR) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄ dR dS N)))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₂`. -/
theorem rdB₁₂ :
    (splitLeft UP (swB₀ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swB₁ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ aIRR) (𝟙 UP ⊗ₘ h₁) ((𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv := by
  erw [splitLeft_cell_assoc_inv UP (Word.of aIRR) (Word.of h₁) (Word.comp (Word.of h₂) (swR₄ dR dS N))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₃`. -/
theorem rdB₁₃ :
    (splitLeft UP (swB₁ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((k6 dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swB₂ dR dS M N)).hom =
      ((tensorLeftComp UP aIRR h₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k6 dR dS).hom) ≫ (tensorLeftComp UP cS1 aSRR).inv) ▷ ((𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇)) := by
  erw [splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of aIRR) (Word.of h₁)) (u' := Word.comp (Word.of cS1) (Word.of aSRR)) _ (Word.comp (Word.of h₂) (swR₄ dR dS N))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₄a`. -/
theorem rdB₁₄a :
    (splitLeft UP (swB₂ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swB₃ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ cS1) (𝟙 UP ⊗ₘ aSRR) ((𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom := by
  erw [splitLeft_cell_assoc UP (Word.of cS1) (Word.of aSRR) (Word.comp (Word.of h₂) (swR₄ dR dS N))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₆`. -/
theorem rdB₁₆ :
    (splitLeft UP (swB₄ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swB₅ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ aSRR) (𝟙 UP ⊗ₘ h₂) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv := by
  erw [splitLeft_cell_assoc_inv UP (Word.of aSRR) (Word.of h₂) (swR₄ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₇`. -/
theorem rdB₁₇ :
    (splitLeft UP (swB₅ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((k8 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swB₆ dR dS M N)).hom =
      ((tensorLeftComp UP aSRR h₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k8 dR dS M).hom) ≫ (tensorLeftComp UP m₁ aSSR).inv) ▷ ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇)) := by
  erw [splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of aSRR) (Word.of h₂)) (u' := Word.comp (Word.of m₁) (Word.of aSSR)) _ (swR₄ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₈`. -/
theorem rdB₁₈ :
    (splitLeft UP (swB₆ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swB₇ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ m₁) (𝟙 UP ⊗ₘ aSSR) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom := by
  erw [splitLeft_cell_assoc UP (Word.of m₁) (Word.of aSSR) (swR₄ dR dS N)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₁₉`. -/
theorem rdB₁₉ :
    (splitLeft UP (swB₇ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9 dR N).hom))))) ≫ (splitLeft UP (swB₈ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ ((𝟙 UP ⊗ₘ f₅) ◁ ((tensorLeftComp UP f₆ f₇).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (w9 dR N).hom) ≫ (tensorLeftComp UP n₀ rP).inv)))) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (swR₄ dR dS N)) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))))) _,
    splitLeft_cell_whiskerLeft UP (Word.of aSSR) (u := swR₄ dR dS N) (u' := Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP)))) _,
    splitLeft_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.of f₅) (Word.comp (Word.of f₆) (Word.of f₇))) (u' := Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))) _,
    splitLeft_cell_whiskerLeft UP (Word.of f₅) (u := Word.comp (Word.of f₆) (Word.of f₇)) (u' := Word.comp (Word.of n₀) (Word.of rP)) _]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₀`. -/
theorem rdB₂₀ :
    (splitLeft UP (swB₈ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv)))) ≫ (splitLeft UP (swB₉ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ (α_ (𝟙 UP ⊗ₘ f₅) (𝟙 UP ⊗ₘ n₀) (𝟙 UP ⊗ₘ rP)).inv)) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)))) _,
    splitLeft_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP)))) (u' := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP))) _,
    splitLeft_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP))) (u' := Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)) _,
    splitLeft_cell_assoc_inv UP (Word.of f₅) (Word.of n₀) (Word.of rP)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₁`. -/
theorem rdB₂₁ :
    (splitLeft UP (swB₉ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10 dR dS N).hom ▷ rP))))) ≫ (splitLeft UP (swB₁₀ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ (((tensorLeftComp UP f₅ n₀).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (w10 dR dS N).hom) ≫ (tensorLeftComp UP n₁ eP).inv) ▷ (𝟙 UP ⊗ₘ rP)))) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)))) _,
    splitLeft_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP))) (u' := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP))) _,
    splitLeft_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP)) (u' := Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)) _,
    splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of f₅) (Word.of n₀)) (u' := Word.comp (Word.of n₁) (Word.of eP)) _ (Word.of rP)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₂a`. -/
theorem rdB₂₂a :
    (splitLeft UP (swB₁₀ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom)))) ≫ (splitLeft UP (swB₁₁ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ (α_ (𝟙 UP ⊗ₘ n₁) (𝟙 UP ⊗ₘ eP) (𝟙 UP ⊗ₘ rP)).hom)) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))))) _,
    splitLeft_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP))) (u' := Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitLeft_cell_whiskerLeft UP (Word.of f₄) (u := Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP)) (u' := Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))) _,
    splitLeft_cell_assoc UP (Word.of n₁) (Word.of eP) (Word.of rP)]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₂b`. -/
theorem rdB₂₂b :
    (splitLeft UP (swB₁₁ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv))) ≫ (splitLeft UP (swB₁₂ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ (α_ (𝟙 UP ⊗ₘ f₄) (𝟙 UP ⊗ₘ n₁) ((𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).inv) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitLeft_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP))) _,
    splitLeft_cell_assoc_inv UP (Word.of f₄) (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₃`. -/
theorem rdB₂₃ :
    (splitLeft UP (swB₁₂ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ ((w11 dR dS N).hom ▷ (eP ≫ rP))))) ≫ (splitLeft UP (swB₁₃ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ (((tensorLeftComp UP f₄ n₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (w11 dR dS N).hom) ≫ (tensorLeftComp UP n₂ aP).inv) ▷ ((𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP)))) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitLeft_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP))) (u' := Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP))) _,
    splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of f₄) (Word.of n₁)) (u' := Word.comp (Word.of n₂) (Word.of aP)) _ (Word.comp (Word.of eP) (Word.of rP))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₄a`. -/
theorem rdB₂₄a :
    (splitLeft UP (swB₁₃ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (α_ n₂ aP (eP ≫ rP)).hom))) ≫ (splitLeft UP (swB₁₄ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ (α_ (𝟙 UP ⊗ₘ n₂) (𝟙 UP ⊗ₘ aP) ((𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).hom) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of aSSR) (Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))) _,
    splitLeft_cell_whiskerLeft UP (Word.of aSSR) (u := Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP))) (u' := Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitLeft_cell_assoc UP (Word.of n₂) (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₄b`. -/
theorem rdB₂₄b :
    (splitLeft UP (swB₁₄ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (α_ aSSR n₂ (aP ≫ eP ≫ rP)).inv)) ≫ (splitLeft UP (swB₁₅ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ (α_ (𝟙 UP ⊗ₘ aSSR) (𝟙 UP ⊗ₘ n₂) ((𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).inv := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.of aSSR) (Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))) (u' := Word.comp (Word.comp (Word.of aSSR) (Word.of n₂)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitLeft_cell_assoc_inv UP (Word.of aSSR) (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₅`. -/
theorem rdB₂₅ :
    (splitLeft UP (swB₁₅ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ ((w12 dR dS N).hom ▷ (aP ≫ eP ≫ rP)))) ≫ (splitLeft UP (swB₁₆ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ (((tensorLeftComp UP aSSR n₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (w12 dR dS N).hom) ≫ (tensorLeftComp UP n₃ aPSR).inv) ▷ ((𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.comp (Word.of aSSR) (Word.of n₂)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.comp (Word.of n₃) (Word.of aPSR)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) _,
    splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of aSSR) (Word.of n₂)) (u' := Word.comp (Word.of n₃) (Word.of aPSR)) _ (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₆a`. -/
theorem rdB₂₆a :
    (splitLeft UP (swB₁₆ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (α_ n₃ aPSR (aP ≫ eP ≫ rP)).hom)) ≫ (splitLeft UP (swB₁₇ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ m₁) ◁ (α_ (𝟙 UP ⊗ₘ n₃) (𝟙 UP ⊗ₘ aPSR) ((𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).hom := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of m₁) (u := Word.comp (Word.comp (Word.of n₃) (Word.of aPSR)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of n₃) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))) _,
    splitLeft_cell_assoc UP (Word.of n₃) (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₆b`. -/
theorem rdB₂₆b :
    (splitLeft UP (swB₁₇ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ m₁ n₃ (aPSR ≫ aP ≫ eP ≫ rP)).inv)) ≫ (splitLeft UP (swB₁₈ dR dS M N)).hom =
      (α_ (𝟙 UP ⊗ₘ m₁) (𝟙 UP ⊗ₘ n₃) ((𝟙 UP ⊗ₘ aPSR) ≫ (𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).inv := by
  erw [splitLeft_cell_assoc_inv UP (Word.of m₁) (Word.of n₃) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₇`. -/
theorem rdB₂₇ :
    (splitLeft UP (swB₁₈ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) f₁).hom ▷ (aPSR ≫ aP ≫ eP ≫ rP))) ≫ (splitLeft UP (swB₁₉ dR dS M N)).hom =
      ((tensorLeftComp UP m₁ n₃).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) f₁).hom)) ▷ ((𝟙 UP ⊗ₘ aPSR) ≫ (𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP)) := by
  erw [splitLeft_cell_whiskerRight UP (u := Word.comp (Word.of m₁) (Word.of n₃)) (u' := Word.of Abox) _ (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

/-- Reading `rdB₂₈`. -/
theorem rdB₂₈ :
    (splitLeft UP (swB₁₉ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (Abox ◁ (aPSR ◁ (tensorRightComp₃ (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).hom))) ≫ (splitLeft UP (swB₂₀ dR dS M N)).hom =
      (𝟙 UP ⊗ₘ Abox) ◁ ((𝟙 UP ⊗ₘ aPSR) ◁ ((tensorLeftComp₃ UP aP eP rP).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (tensorRightComp₃ (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).hom))) := by
  erw [splitLeft_cell_whiskerLeft UP (Word.of Abox) (u := Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))) (u' := Word.comp (Word.of aPSR) (Word.of Cbox)) _,
    splitLeft_cell_whiskerLeft UP (Word.of aPSR) (u := Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))) (u' := Word.of Cbox) _]
  simp only [splitLeft_two_inv, splitLeft_two_hom, splitLeft_three_inv, splitLeft_of, Iso.refl_inv, Iso.refl_hom, Category.id_comp,
    Category.comp_id, wordL_of, wordL_comp, Word.eval_of, Word.eval_comp]

end Cattrace.ShadowDatum
