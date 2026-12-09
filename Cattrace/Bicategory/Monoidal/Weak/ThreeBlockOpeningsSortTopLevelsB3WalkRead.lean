import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3WalkB1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3WalkB2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3WalkB3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Read

/-!
# Sorting the top opening, Part B3a: the walk read (hand MS)

The four walk lemmas (`B3Walk`, `B3WalkB1`-`B3WalkB3`) with every reading `(splitLeft U w)⁻¹ ≫ ⊗.map₂ (𝟙, θ) ≫ (splitLeft U w').hom`
replaced by bc's slot lift (`B3Read`) and `w9`-`w12` by `k9Gen`-`k12Gen` (LowerCellsComp): the right-hand sides are the cells of
`slotS` and `slotN` (`B3Slot`) one by one. Separate from `B3Core` to keep every module under the compile-time cut.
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

/-- Factors #2-#11 of `innerOpen` through the carrier, each cell read as bc's slot lift (`B3Read`). -/
theorem walkA' :
    tensorCarrier dP.coev dR.coev (slotChainWord dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ ((α_ f₁ f₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ ((k2 dR M).hom ▷ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ ((α_ g₁ g₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (g₁ ◁ (α_ g₂ f₃ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (g₁ ◁ ((k3 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (g₁ ◁ (α_ h₁ h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ ((α_ LRR aIRR (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ ((α_ dR.coev LRR (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ ((k5 dR).hom ▷ (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ ((α_ pI qR (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) =
      (dP.coev ⊗ₘ dR.coev) ◁ ((α_ (𝟙 UP ⊗ₘ f₁) (𝟙 UP ⊗ₘ f₂) ((𝟙 UP ⊗ₘ f₃) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ (((tensorLeftComp UP f₁ f₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k2 dR M).hom) ≫ (tensorLeftComp UP g₁ g₂).inv) ▷ ((𝟙 UP ⊗ₘ f₃) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((α_ (𝟙 UP ⊗ₘ g₁) (𝟙 UP ⊗ₘ g₂) ((𝟙 UP ⊗ₘ f₃) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((𝟙 UP ⊗ₘ g₁) ◁ (α_ (𝟙 UP ⊗ₘ g₂) (𝟙 UP ⊗ₘ f₃) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((𝟙 UP ⊗ₘ g₁) ◁ (((tensorLeftComp UP g₂ f₃).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k3 dR dS M).hom) ≫ (tensorLeftComp UP h₁ h₂).inv) ▷ ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇)))) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((𝟙 UP ⊗ₘ g₁) ◁ (α_ (𝟙 UP ⊗ₘ h₁) (𝟙 UP ⊗ₘ h₂) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (lunitInvTensor R dR.dual).hom) ≫ (tensorLeftComp UP LRR aIRR).inv) ▷ ((𝟙 UP ⊗ₘ h₁) ≫ (𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((α_ (𝟙 UP ⊗ₘ LRR) (𝟙 UP ⊗ₘ aIRR) ((𝟙 UP ⊗ₘ h₁) ≫ (𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom) ≫
      (α_ (dP.coev ⊗ₘ dR.coev) (𝟙 UP ⊗ₘ LRR) (wordL UP (swB₀ dR dS M N))).inv ≫
      (compTensorLeftId dP.coev dR.coev LRR).hom ▷ wordL UP (swB₀ dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (k5 dR).hom) ▷ wordL UP (swB₀ dR dS M N) ≫
      (tensorIdCompLeft dP.coev pI qR).inv ▷ wordL UP (swB₀ dR dS M N) ≫
      (α_ (𝟙 (unitObj B) ⊗ₘ pI) (dP.coev ⊗ₘ qR) (wordL UP (swB₀ dR dS M N))).hom ≫
      tensorCarrier₂ dP.coev pI qR (swB₀ dR dS M N) := by
  rw [walkA, rdA₂, rdA₃, rdA₄a, rdA₄b, rdA₅, rdA₆, rdA₇, rdA₈]

/-- Factors #12-#15 through the two-level carrier, each cell read as bc's slot lift (`B3Read`). -/
theorem walkB₁' :
    tensorCarrier₂ dP.coev pI qR (swB₀ dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((k6 dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ ((α_ qR cS1 (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ ((unitBlockMerge dS.coev dR.coev).hom ▷ (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) =
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ qR) ◁ ((α_ (𝟙 UP ⊗ₘ aIRR) (𝟙 UP ⊗ₘ h₁) ((𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ qR) ◁ (((tensorLeftComp UP aIRR h₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k6 dR dS).hom) ≫ (tensorLeftComp UP cS1 aSRR).inv) ▷ ((𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇)))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ qR) ◁ ((α_ (𝟙 UP ⊗ₘ cS1) (𝟙 UP ⊗ₘ aSRR) ((𝟙 UP ⊗ₘ h₂) ≫ (𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((α_ (dP.coev ⊗ₘ qR) (𝟙 UP ⊗ₘ cS1) (wordL UP (swB₄ dR dS M N))).inv ≫ (compTensorLeftId dP.coev qR cS1).hom ▷ wordL UP (swB₄ dR dS M N)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (unitBlockMerge dS.coev dR.coev).hom) ▷ wordL UP (swB₄ dR dS M N)) ≫
      tensorCarrier₂ dP.coev pI CCS (swB₄ dR dS M N) := by
  rw [walkB₁, rdB₁₂, rdB₁₃, rdB₁₄a]

/-- Factors #16-#22b through the two-level carrier, read as bc's slot lifts, `w9`/`w10` as `k9Gen`/`k10Gen`. -/
theorem walkB₂' :
    tensorCarrier₂ dP.coev pI CCS (swB₄ dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((k8 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9 dR N).hom))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10 dR dS N).hom ▷ rP))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv))))) =
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((α_ (𝟙 UP ⊗ₘ aSRR) (𝟙 UP ⊗ₘ h₂) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).inv)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ (((tensorLeftComp UP aSRR h₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k8 dR dS M).hom) ≫ (tensorLeftComp UP m₁ aSSR).inv) ▷ ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇)))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((α_ (𝟙 UP ⊗ₘ m₁) (𝟙 UP ⊗ₘ aSSR) ((𝟙 UP ⊗ₘ f₄) ≫ (𝟙 UP ⊗ₘ f₅) ≫ (𝟙 UP ⊗ₘ f₆) ≫ (𝟙 UP ⊗ₘ f₇))).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ ((𝟙 UP ⊗ₘ f₅) ◁ ((tensorLeftComp UP f₆ f₇).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k9Gen N dR.dual).hom) ≫ (tensorLeftComp UP n₀ rP).inv)))))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ (α_ (𝟙 UP ⊗ₘ f₅) (𝟙 UP ⊗ₘ n₀) (𝟙 UP ⊗ₘ rP)).inv)))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ (((tensorLeftComp UP f₅ n₀).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k10Gen dS.ev N dR.dual).hom) ≫ (tensorLeftComp UP n₁ eP).inv) ▷ (𝟙 UP ⊗ₘ rP)))))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ ((𝟙 UP ⊗ₘ f₄) ◁ (α_ (𝟙 UP ⊗ₘ n₁) (𝟙 UP ⊗ₘ eP) (𝟙 UP ⊗ₘ rP)).hom)))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ (α_ (𝟙 UP ⊗ₘ f₄) (𝟙 UP ⊗ₘ n₁) ((𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).inv))) ≫
      tensorCarrier₂ dP.coev pI CCS (swB₁₂ dR dS M N) := by
  rw [walkB₂, rdB₁₆, rdB₁₇, rdB₁₈, rdB₁₉, rdB₂₀, rdB₂₁, rdB₂₂a, rdB₂₂b, w9_eq_k9Gen, w10_eq_k10Gen]

/-- Factors #23-#28 through the two-level carrier, read as bc's slot lifts, `w11`/`w12` as `k11Gen`/`k12Gen`. -/
theorem walkB₃' :
    tensorCarrier₂ dP.coev pI CCS (swB₁₂ dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ ((w11 dR dS N).hom ▷ (eP ≫ rP))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ n₂ aP (eP ≫ rP)).hom))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (α_ aSSR n₂ (aP ≫ eP ≫ rP)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ ((w12 dR dS N).hom ▷ (aP ≫ eP ≫ rP)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (α_ n₃ aPSR (aP ≫ eP ≫ rP)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ m₁ n₃ (aPSR ≫ aP ≫ eP ≫ rP)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) f₁).hom ▷ (aPSR ≫ aP ≫ eP ≫ rP))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (Abox ◁ (aPSR ◁ (tensorRightComp₃ (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).hom))))) =
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ (((tensorLeftComp UP f₄ n₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k11Gen dS.dual S N dR.dual).hom) ≫ (tensorLeftComp UP n₂ aP).inv) ▷ ((𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP)))))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ ((𝟙 UP ⊗ₘ aSSR) ◁ (α_ (𝟙 UP ⊗ₘ n₂) (𝟙 UP ⊗ₘ aP) ((𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).hom))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ (α_ (𝟙 UP ⊗ₘ aSSR) (𝟙 UP ⊗ₘ n₂) ((𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).inv)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ (((tensorLeftComp UP aSSR n₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (k12Gen dS.dual S N dR.dual).hom) ≫ (tensorLeftComp UP n₃ aPSR).inv) ▷ ((𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ m₁) ◁ (α_ (𝟙 UP ⊗ₘ n₃) (𝟙 UP ⊗ₘ aPSR) ((𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((α_ (𝟙 UP ⊗ₘ m₁) (𝟙 UP ⊗ₘ n₃) ((𝟙 UP ⊗ₘ aPSR) ≫ (𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP))).inv)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ (((tensorLeftComp UP m₁ n₃).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) f₁).hom)) ▷ ((𝟙 UP ⊗ₘ aPSR) ≫ (𝟙 UP ⊗ₘ aP) ≫ (𝟙 UP ⊗ₘ eP) ≫ (𝟙 UP ⊗ₘ rP)))) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((𝟙 UP ⊗ₘ Abox) ◁ ((𝟙 UP ⊗ₘ aPSR) ◁ ((tensorLeftComp₃ UP aP eP rP).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (tensorRightComp₃ (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).hom))))) ≫
      tensorCarrier₂ dP.coev pI CCS (swB₂₀ dR dS M N) := by
  rw [walkB₃, rdB₂₃, rdB₂₄a, rdB₂₄b, rdB₂₅, rdB₂₆a, rdB₂₆b, rdB₂₇, rdB₂₈, w11_eq_k11Gen, w12_eq_k12Gen]

end Cattrace.ShadowDatum
