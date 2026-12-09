import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Walk

/-!
# Sorting the top opening, Part B3a (the walk, part B2): factors #16-#22b of `innerOpen` through the two-level carrier (hand MS)

The cells under `L•_I ◁ (C'_S ⊗ C'_R) ◁`: `k8`, `w9`, `w10` and their glue. Each cell comes out read on the split slot words of `B3Walk`. Split from the walk for the compile budget.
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

/-- Factors #16-#22b through the two-level carrier. -/
theorem walkB₂ :
    tensorCarrier₂ dP.coev pI CCS (swB₄ dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((k8 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9 dR N).hom))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10 dR dS N).hom ▷ rP))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv))))) =
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₄ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swB₅ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₅ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((k8 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swB₆ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₆ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swB₇ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₇ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9 dR N).hom))))) ≫ (splitLeft UP (swB₈ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₈ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv)))) ≫ (splitLeft UP (swB₉ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₉ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10 dR dS N).hom ▷ rP))))) ≫ (splitLeft UP (swB₁₀ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₁₀ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom)))) ≫ (splitLeft UP (swB₁₁ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ ((splitLeft UP (swB₁₁ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv))) ≫ (splitLeft UP (swB₁₂ dR dS M N)).hom)) ≫
      tensorCarrier₂ dP.coev pI CCS (swB₁₂ dR dS M N) := by
  erw [reassoc_of% tensorCarrier₂_step dP.coev pI CCS (w := swB₄ dR dS M N) (w' := swB₅ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI CCS (w := swB₅ dR dS M N) (w' := swB₆ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI CCS (w := swB₆ dR dS M N) (w' := swB₇ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI CCS (w := swB₇ dR dS M N) (w' := swB₈ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI CCS (w := swB₈ dR dS M N) (w' := swB₉ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI CCS (w := swB₉ dR dS M N) (w' := swB₁₀ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI CCS (w := swB₁₀ dR dS M N) (w' := swB₁₁ dR dS M N),
    tensorCarrier₂_step dP.coev pI CCS (w := swB₁₁ dR dS M N) (w' := swB₁₂ dR dS M N)]

end Cattrace.ShadowDatum
