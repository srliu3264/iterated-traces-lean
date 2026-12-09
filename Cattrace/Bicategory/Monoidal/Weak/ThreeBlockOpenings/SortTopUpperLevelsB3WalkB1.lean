import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Walk

/-!
# Sorting the upper top opening, Part B3a° (the walk, part B1): factors #12-#15 of `innerOpen` through the two-level carrier (G3 hand MF, the mirror of MS's landed module)

The cells under `R•_I ◁ (U_I ⊗ C'_R) ◁` (#12-#14a), the glue that lets the prefix absorb `U ⊗ C'_S` (#14b, `tensorCarrierRight₂_shift`) and `blockUnitMerge` joining the prefix into `C'_R ⊗ C'_S` (#15, `tensorCarrierRight₂_step_left`). Each cell comes out read on the split slot words of `B3Walk`. Split from the walk for the compile budget.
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

/-- Factors #12-#15 through the two-level carrier. -/
theorem walkB₁Mirror :
    tensorCarrierRight₂ dP.coev pI qR (swB₀Mirror dR dS M N) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((k6Mirror dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ ((α_ qR cS1 (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ ((blockUnitMerge dR.coev dS.coev).hom ▷ (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ×ₘ 𝟙 dP.coev) =
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((qR ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₀Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₁Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((qR ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₁Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((k6Mirror dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₂Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((qR ⊗ₘ dP.coev) ◁ ((splitRight UP (swB₂Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swB₃Mirror dR dS M N)).hom)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((α_ (qR ⊗ₘ dP.coev) (cS1 ⊗ₘ 𝟙 UP) (wordR UP (swB₄Mirror dR dS M N))).inv ≫ (compTensorRightId dP.coev qR cS1).hom ▷ wordR UP (swB₄Mirror dR dS M N)) ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).map₂ ((blockUnitMerge dR.coev dS.coev).hom ×ₘ 𝟙 dP.coev) ▷ wordR UP (swB₄Mirror dR dS M N)) ≫
      tensorCarrierRight₂ dP.coev pI CCS (swB₄Mirror dR dS M N) := by
  erw [reassoc_of% tensorCarrierRight₂_step dP.coev pI qR (w := swB₀Mirror dR dS M N) (w' := swB₁Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI qR (w := swB₁Mirror dR dS M N) (w' := swB₂Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_step dP.coev pI qR (w := swB₂Mirror dR dS M N) (w' := swB₃Mirror dR dS M N),
    reassoc_of% tensorCarrierRight₂_shift dP.coev pI qR cS1 (swB₄Mirror dR dS M N),
    tensorCarrierRight₂_step_left dP.coev pI (blockUnitMerge dR.coev dS.coev).hom (swB₄Mirror dR dS M N)]

end Cattrace.ShadowDatum
