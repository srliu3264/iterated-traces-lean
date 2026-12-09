import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Walk

/-!
# Sorting the top opening, Part B3a (the walk, part B1): factors #12-#15 of `innerOpen` through the two-level carrier (hand MS)

The cells under `L•_I ◁ (U_I ⊗ C'_R) ◁` (#12-#14a), the glue that lets the prefix absorb `C'_S ⊗ U` (#14b, `tensorCarrier₂_shift`) and `unitBlockMerge` joining the prefix into `C'_S ⊗ C'_R` (#15, `tensorCarrier₂_step_left`). Each cell comes out read on the split slot words of `B3Walk`. Split from the walk for the compile budget.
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

/-- Factors #12-#15 through the two-level carrier. -/
theorem walkB₁ :
    tensorCarrier₂ dP.coev pI qR (swB₀ dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((k6 dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ ((α_ qR cS1 (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ ((unitBlockMerge dS.coev dR.coev).hom ▷ (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) =
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ qR) ◁ ((splitLeft UP (swB₀ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swB₁ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ qR) ◁ ((splitLeft UP (swB₁ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((k6 dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swB₂ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ qR) ◁ ((splitLeft UP (swB₂ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swB₃ dR dS M N)).hom)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((α_ (dP.coev ⊗ₘ qR) (𝟙 UP ⊗ₘ cS1) (wordL UP (swB₄ dR dS M N))).inv ≫ (compTensorLeftId dP.coev qR cS1).hom ▷ wordL UP (swB₄ dR dS M N)) ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (unitBlockMerge dS.coev dR.coev).hom) ▷ wordL UP (swB₄ dR dS M N)) ≫
      tensorCarrier₂ dP.coev pI CCS (swB₄ dR dS M N) := by
  erw [reassoc_of% tensorCarrier₂_step dP.coev pI qR (w := swB₀ dR dS M N) (w' := swB₁ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI qR (w := swB₁ dR dS M N) (w' := swB₂ dR dS M N),
    reassoc_of% tensorCarrier₂_step dP.coev pI qR (w := swB₂ dR dS M N) (w' := swB₃ dR dS M N),
    reassoc_of% tensorCarrier₂_shift dP.coev pI qR cS1 (swB₄ dR dS M N),
    tensorCarrier₂_step_left dP.coev pI (unitBlockMerge dS.coev dR.coev).hom (swB₄ dR dS M N)]

end Cattrace.ShadowDatum
