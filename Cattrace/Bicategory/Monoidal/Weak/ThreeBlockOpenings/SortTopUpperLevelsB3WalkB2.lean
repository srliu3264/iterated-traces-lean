import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Walk

/-!
# Sorting the upper top opening, Part B3a° (the walk, part B2): factors #16-#22b of `innerOpen` through the two-level carrier (G3 hand MF, the mirror of MS's landed module)

The cells under `R•_I ◁ (C'_S ⊗ C'_R) ◁`: `k8`, `w9`, `w10` and their glue. Each cell comes out read on the split slot words of `B3Walk`. Split from the walk for the compile budget.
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

/-- Factors #16-#22b through the two-level carrier. -/
theorem walkB₂Mirror :
    tensorCarrierRight₂ dP.coev pI CCS (swB₄Mirror dR dS M N) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((k8Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9Mirror dR N).hom)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10Mirror dR dS N).hom ▷ rP)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv)))) ×ₘ 𝟙 dP.coev) =
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₄Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₅Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₅Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((k8Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₆Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₆Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₇Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₇Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9Mirror dR N).hom)))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₈Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₈Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₉Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₉Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10Mirror dR dS N).hom ▷ rP)))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₀Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₁₀Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₁Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₁₁Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁₂Mirror dR dS M N)).hom)) ≫
      tensorCarrierRight₂ dP.coev pI CCS (swB₁₂Mirror dR dS M N) := by
  erw [reassoc_of% tensorCarrierRight₂_step dP.coev pI CCS (w := swB₄Mirror dR dS M N) (w' := swB₅Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI CCS (w := swB₅Mirror dR dS M N) (w' := swB₆Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI CCS (w := swB₆Mirror dR dS M N) (w' := swB₇Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI CCS (w := swB₇Mirror dR dS M N) (w' := swB₈Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI CCS (w := swB₈Mirror dR dS M N) (w' := swB₉Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI CCS (w := swB₉Mirror dR dS M N) (w' := swB₁₀Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI CCS (w := swB₁₀Mirror dR dS M N) (w' := swB₁₁Mirror dR dS M N),
    tensorCarrierRight₂_step dP.coev pI CCS (w := swB₁₁Mirror dR dS M N) (w' := swB₁₂Mirror dR dS M N)]

end Cattrace.ShadowDatum
