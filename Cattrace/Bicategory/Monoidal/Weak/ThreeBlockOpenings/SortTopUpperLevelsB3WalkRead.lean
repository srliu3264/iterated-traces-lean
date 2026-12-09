import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3WalkB1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3WalkB2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3WalkB3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Read

/-!
# Sorting the upper top opening, Part B3a°: the walk read (G3 hand MF, the mirror of MS's landed module)

The four walk lemmas (`B3Walk`, `B3WalkB1`-`B3WalkB3`) with every reading `(splitRight U w)⁻¹ ≫ ⊗.map₂ (𝟙, θ) ≫ (splitRight U w').hom`
replaced by bc's slot lift (`B3Read`) and `w9Mirror`-`w12Mirror` by `k9MirrorGen`-`k12MirrorGen` (KappaMirrorGenericCells): the right-hand sides are the cells of
`slotS` and `slotN` (`B3Slot`) one by one. Separate from `B3Core` to keep every module under the compile-time cut.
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

/-- Factors #2-#11 of `innerOpen` through the carrier, each cell read as bc's slot lift (`B3Read`). -/
theorem walkAMirror' :
    tensorCarrierRight dP.coev dR.coev (slotChainWordMirror dR dS M N) ≫
      (tensorFun B).map₂ ((dR.coev ◁ ((α_ f₁ f₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((dR.coev ◁ ((k2Mirror dR M).hom ▷ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((dR.coev ◁ ((α_ g₁ g₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((dR.coev ◁ (g₁ ◁ (α_ g₂ f₃ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((dR.coev ◁ (g₁ ◁ ((k3Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((dR.coev ◁ (g₁ ◁ (α_ h₁ h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((dR.coev ◁ ((runitInvTensor dR.dual R).hom ▷ (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((dR.coev ◁ ((α_ LRR aIRR (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ (((α_ dR.coev LRR (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ (((k5Mirror dR).hom ▷ (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ (((α_ pI qR (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 dP.coev) =
      (dR.coev ⊗ₘ dP.coev) ◁ ((α_ (f₁ ⊗ₘ 𝟙 UP) (f₂ ⊗ₘ 𝟙 UP) ((f₃ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ (((tensorRightComp f₁ f₂ UP).hom ≫ (tensorFun B).map₂ ((k2Mirror dR M).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp g₁ g₂ UP).inv) ▷ ((f₃ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((α_ (g₁ ⊗ₘ 𝟙 UP) (g₂ ⊗ₘ 𝟙 UP) ((f₃ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((g₁ ⊗ₘ 𝟙 UP) ◁ (α_ (g₂ ⊗ₘ 𝟙 UP) (f₃ ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((g₁ ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp g₂ f₃ UP).hom ≫ (tensorFun B).map₂ ((k3Mirror dR dS M).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp h₁ h₂ UP).inv) ▷ ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP)))) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((g₁ ⊗ₘ 𝟙 UP) ◁ (α_ (h₁ ⊗ₘ 𝟙 UP) (h₂ ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ (((tensorFun B).map₂ ((runitInvTensor dR.dual R).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp LRR aIRR UP).inv) ▷ ((h₁ ⊗ₘ 𝟙 UP) ≫ (h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((α_ (LRR ⊗ₘ 𝟙 UP) (aIRR ⊗ₘ 𝟙 UP) ((h₁ ⊗ₘ 𝟙 UP) ≫ (h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom) ≫
      (α_ (dR.coev ⊗ₘ dP.coev) (LRR ⊗ₘ 𝟙 UP) (wordR UP (swB₀Mirror dR dS M N))).inv ≫
      (compTensorRightId dP.coev dR.coev LRR).hom ▷ wordR UP (swB₀Mirror dR dS M N) ≫
      (tensorFun B).map₂ ((k5Mirror dR).hom ×ₘ 𝟙 dP.coev) ▷ wordR UP (swB₀Mirror dR dS M N) ≫
      (tensorIdCompRight dP.coev pI qR).inv ▷ wordR UP (swB₀Mirror dR dS M N) ≫
      (α_ (pI ⊗ₘ 𝟙 (unitObj B)) (qR ⊗ₘ dP.coev) (wordR UP (swB₀Mirror dR dS M N))).hom ≫
      tensorCarrierRight₂ dP.coev pI qR (swB₀Mirror dR dS M N) := by
  rw [walkAMirror, rdA₂Mirror, rdA₃Mirror, rdA₄aMirror, rdA₄bMirror, rdA₅Mirror, rdA₆Mirror, rdA₇Mirror, rdA₈Mirror]

/-- Factors #12-#15 through the two-level carrier, each cell read as bc's slot lift (`B3Read`). -/
theorem walkB₁Mirror' :
    tensorCarrierRight₂ dP.coev pI qR (swB₀Mirror dR dS M N) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((k6Mirror dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ ((α_ qR cS1 (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ ((blockUnitMerge dR.coev dS.coev).hom ▷ (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ×ₘ 𝟙 dP.coev) =
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((qR ⊗ₘ dP.coev) ◁ ((α_ (aIRR ⊗ₘ 𝟙 UP) (h₁ ⊗ₘ 𝟙 UP) ((h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((qR ⊗ₘ dP.coev) ◁ (((tensorRightComp aIRR h₁ UP).hom ≫ (tensorFun B).map₂ ((k6Mirror dR dS).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp cS1 aSRR UP).inv) ▷ ((h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP)))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((qR ⊗ₘ dP.coev) ◁ ((α_ (cS1 ⊗ₘ 𝟙 UP) (aSRR ⊗ₘ 𝟙 UP) ((h₂ ⊗ₘ 𝟙 UP) ≫ (f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((α_ (qR ⊗ₘ dP.coev) (cS1 ⊗ₘ 𝟙 UP) (wordR UP (swB₄Mirror dR dS M N))).inv ≫ (compTensorRightId dP.coev qR cS1).hom ▷ wordR UP (swB₄Mirror dR dS M N)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).map₂ ((blockUnitMerge dR.coev dS.coev).hom ×ₘ 𝟙 dP.coev) ▷ wordR UP (swB₄Mirror dR dS M N)) ≫
      tensorCarrierRight₂ dP.coev pI CCS (swB₄Mirror dR dS M N) := by
  rw [walkB₁Mirror, rdB₁₂Mirror, rdB₁₃Mirror, rdB₁₄aMirror]

/-- Factors #16-#22b through the two-level carrier, read as bc's slot lifts, `w9Mirror`/`w10Mirror` as `k9MirrorGen`/`k10MirrorGen`. -/
theorem walkB₂Mirror' :
    tensorCarrierRight₂ dP.coev pI CCS (swB₄Mirror dR dS M N) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((k8Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9Mirror dR N).hom)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10Mirror dR dS N).hom ▷ rP)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv)))) ×ₘ 𝟙 dP.coev) =
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((α_ (aSRR ⊗ₘ 𝟙 UP) (h₂ ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).inv)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ (((tensorRightComp aSRR h₂ UP).hom ≫ (tensorFun B).map₂ ((k8Mirror dR dS M).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp m₁ aSSR UP).inv) ▷ ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP)))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((α_ (m₁ ⊗ₘ 𝟙 UP) (aSSR ⊗ₘ 𝟙 UP) ((f₄ ⊗ₘ 𝟙 UP) ≫ (f₅ ⊗ₘ 𝟙 UP) ≫ (f₆ ⊗ₘ 𝟙 UP) ≫ (f₇ ⊗ₘ 𝟙 UP))).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ ((f₅ ⊗ₘ 𝟙 UP) ◁ ((tensorRightComp f₆ f₇ UP).hom ≫ (tensorFun B).map₂ ((k9MirrorGen dR.dual N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₀ rP UP).inv)))))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ (α_ (f₅ ⊗ₘ 𝟙 UP) (n₀ ⊗ₘ 𝟙 UP) (rP ⊗ₘ 𝟙 UP)).inv)))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp f₅ n₀ UP).hom ≫ (tensorFun B).map₂ ((k10MirrorGen dR.dual dS.ev N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₁ eP UP).inv) ▷ (rP ⊗ₘ 𝟙 UP)))))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ ((f₄ ⊗ₘ 𝟙 UP) ◁ (α_ (n₁ ⊗ₘ 𝟙 UP) (eP ⊗ₘ 𝟙 UP) (rP ⊗ₘ 𝟙 UP)).hom)))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ (α_ (f₄ ⊗ₘ 𝟙 UP) (n₁ ⊗ₘ 𝟙 UP) ((eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).inv))) ≫
      tensorCarrierRight₂ dP.coev pI CCS (swB₁₂Mirror dR dS M N) := by
  rw [walkB₂Mirror, rdB₁₆Mirror, rdB₁₇Mirror, rdB₁₈Mirror, rdB₁₉Mirror, rdB₂₀Mirror, rdB₂₁Mirror, rdB₂₂aMirror, rdB₂₂bMirror, w9Mirror_eq_k9MirrorGen, w10Mirror_eq_k10MirrorGen]

/-- Factors #23-#28 through the two-level carrier, read as bc's slot lifts, `w11Mirror`/`w12Mirror` as `k11MirrorGen`/`k12MirrorGen`. -/
theorem walkB₃Mirror' :
    tensorCarrierRight₂ dP.coev pI CCS (swB₁₂Mirror dR dS M N) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ ((w11Mirror dR dS N).hom ▷ (eP ≫ rP)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ n₂ aP (eP ≫ rP)).hom)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (α_ aSSR n₂ (aP ≫ eP ≫ rP)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ ((w12Mirror dR dS N).hom ▷ (aP ≫ eP ≫ rP))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (α_ n₃ aPSR (aP ≫ eP ≫ rP)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ m₁ n₃ (aPSR ≫ aP ≫ eP ≫ rP)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((blockUnitMerge f₁ (𝟙 dS.dual ⊗ₘ N)).hom ▷ (aPSR ≫ aP ≫ eP ≫ rP)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (Abox ◁ (aPSR ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P)).hom)))) ×ₘ 𝟙 dP.coev) =
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp f₄ n₁ UP).hom ≫ (tensorFun B).map₂ ((k11MirrorGen dR.dual S dS.dual N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₂ aP UP).inv) ▷ ((eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP)))))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ ((aSSR ⊗ₘ 𝟙 UP) ◁ (α_ (n₂ ⊗ₘ 𝟙 UP) (aP ⊗ₘ 𝟙 UP) ((eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).hom))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ (α_ (aSSR ⊗ₘ 𝟙 UP) (n₂ ⊗ₘ 𝟙 UP) ((aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).inv)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ (((tensorRightComp aSSR n₂ UP).hom ≫ (tensorFun B).map₂ ((k12MirrorGen dR.dual S dS.dual N).hom ×ₘ 𝟙 (𝟙 UP)) ≫ (tensorRightComp n₃ aPSR UP).inv) ▷ ((aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((m₁ ⊗ₘ 𝟙 UP) ◁ (α_ (n₃ ⊗ₘ 𝟙 UP) (aPSR ⊗ₘ 𝟙 UP) ((aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((α_ (m₁ ⊗ₘ 𝟙 UP) (n₃ ⊗ₘ 𝟙 UP) ((aPSR ⊗ₘ 𝟙 UP) ≫ (aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP))).inv)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ (((tensorRightComp m₁ n₃ UP).hom ≫ (tensorFun B).map₂ ((blockUnitMerge f₁ (𝟙 dS.dual ⊗ₘ N)).hom ×ₘ 𝟙 (𝟙 UP))) ▷ ((aPSR ⊗ₘ 𝟙 UP) ≫ (aP ⊗ₘ 𝟙 UP) ≫ (eP ⊗ₘ 𝟙 UP) ≫ (rP ⊗ₘ 𝟙 UP)))) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((Abox ⊗ₘ 𝟙 UP) ◁ ((aPSR ⊗ₘ 𝟙 UP) ◁ ((tensorRightComp₃ aP eP rP UP).hom ≫ (tensorFun B).map₂ ((tensorLeftComp₃ dR.dual (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P)).hom ×ₘ 𝟙 (𝟙 UP)))))) ≫
      tensorCarrierRight₂ dP.coev pI CCS (swB₂₀Mirror dR dS M N) := by
  rw [walkB₃Mirror, rdB₂₃Mirror, rdB₂₄aMirror, rdB₂₄bMirror, rdB₂₅Mirror, rdB₂₆aMirror, rdB₂₆bMirror, rdB₂₇Mirror, rdB₂₈Mirror, w11Mirror_eq_k11MirrorGen, w12Mirror_eq_k12MirrorGen]

end Cattrace.ShadowDatum
