import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Walk

/-!
# Sorting the top opening, Part B3a: `innerOpen`'s cells under `⊗.map₂ (𝟙 C'_P, −)` (hand MS)

`(tensorFun B).map₂ (𝟙 dP.coev ×ₘ (innerOpen dR dS M N).hom)` is the composite of its thirty-three factors, one `map₂` per cell of
`innerOpen` and per piece of associator glue: the normal form the walk (`B3Walk`, `B3WalkB1`-`B3WalkB3`) consumes. Separate from `B3Core`
to keep every module under the compile-time cut.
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

/-- `⊗.map₂ (𝟙 f, η ≫ θ)` splits as the two `map₂`s (`Prod.ext` on the pair, `map₂_comp`). -/
private theorem map₂_prod_id_comp {X X' Y Y' : B} (f : X ⟶ X') {a b c : Y ⟶ Y'} (η : a ⟶ b) (θ : b ⟶ c) :
    (tensorFun B).map₂ (𝟙 f ×ₘ (η ≫ θ)) =
      (tensorFun B).map₂ ((𝟙 f ×ₘ η : (f ×ₘ a) ⟶ (f ×ₘ b))) ≫ (tensorFun B).map₂ ((𝟙 f ×ₘ θ : (f ×ₘ b) ⟶ (f ×ₘ c))) := by
  rw [← PrelaxFunctor.map₂_comp]; congr 1; exact Prod.ext (by simp) rfl

/-- `innerOpen`'s hom under `⊗.map₂ (𝟙 C'_P, −)`: its thirty-three factors (fourteen cells of `innerOpen` and the associator glue,
each a `map₂`). -/
theorem map₂_innerOpen_hom :
    (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (innerOpen dR dS M N).hom) =
      ((tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (w1 dR dS M N).hom)) ≫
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
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ ((α_ pI qR (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((k6 dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (qR ◁ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ ((α_ qR cS1 (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ ((unitBlockMerge dS.coev dR.coev).hom ▷ (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((k8 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9 dR N).hom))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10 dR dS N).hom ▷ rP))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ ((w11 dR dS N).hom ▷ (eP ≫ rP))))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ n₂ aP (eP ≫ rP)).hom))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (α_ aSSR n₂ (aP ≫ eP ≫ rP)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ ((w12 dR dS N).hom ▷ (aP ≫ eP ≫ rP)))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (m₁ ◁ (α_ n₃ aPSR (aP ≫ eP ≫ rP)).hom)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((α_ m₁ n₃ (aPSR ≫ aP ≫ eP ≫ rP)).inv)))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ ((unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) f₁).hom ▷ (aPSR ≫ aP ≫ eP ≫ rP))))) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (pI ◁ (CCS ◁ (Abox ◁ (aPSR ◁ (tensorRightComp₃ (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).hom))))) :
        (dP.coev ⊗ₘ (dR.coev ≫ ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual))) ⟶ (dP.coev ⊗ₘ (pI ≫ CCS ≫ Abox ≫ aPSR ≫ Cbox))) := by
  simp only [innerOpen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, id_whiskerRight, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso]
  repeat rw [map₂_prod_id_comp]

end Cattrace.ShadowDatum
