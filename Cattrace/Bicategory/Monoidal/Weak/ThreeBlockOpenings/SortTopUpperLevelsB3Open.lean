import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Walk

/-!
# Sorting the upper top opening, Part B3a°: `innerOpen`'s cells under `⊗.map₂ (−, 𝟙 C'_P)` (G3 hand MF, the mirror of MS's landed module)

`(tensorFun B).map₂ ((innerOpenMirror dR dS M N).hom ×ₘ 𝟙 dP.coev)` is the composite of its thirty-three factors, one `map₂` per cell of
`innerOpen` and per piece of associator glue: the normal form the walk (`B3Walk`, `B3WalkB1`-`B3WalkB3`) consumes. Separate from `B3Core`
to keep every module under the compile-time cut.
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

/-- `⊗.map₂ (η ≫ θ, 𝟙 f)` splits as the two `map₂`s (`Prod.ext` on the pair, `map₂_comp`). -/
private theorem map₂_prod_comp_id_cell {X X' Y Y' : B} (f : X ⟶ X') {a b c : Y ⟶ Y'} (η : a ⟶ b) (θ : b ⟶ c) :
    (tensorFun B).map₂ ((η ≫ θ) ×ₘ 𝟙 f) =
      (tensorFun B).map₂ ((η ×ₘ 𝟙 f : (a ×ₘ f) ⟶ (b ×ₘ f))) ≫ (tensorFun B).map₂ ((θ ×ₘ 𝟙 f : (b ×ₘ f) ⟶ (c ×ₘ f))) := by
  rw [← PrelaxFunctor.map₂_comp]; congr 1; exact Prod.ext rfl (by simp)

/-- `innerOpen`'s hom under `⊗.map₂ (−, 𝟙 C'_P)`: its thirty-three factors (fourteen cells of `innerOpen` and the associator glue,
each a `map₂`). -/
theorem map₂_innerOpenMirror_hom :
    (tensorFun B).map₂ ((innerOpenMirror dR dS M N).hom ×ₘ 𝟙 dP.coev) =
      ((tensorFun B).map₂ ((dR.coev ◁ (w1Mirror dR dS M N).hom) ×ₘ 𝟙 dP.coev) ≫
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
      (tensorFun B).map₂ (((α_ pI qR (aIRR ≫ h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((α_ aIRR h₁ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((k6Mirror dR dS).hom ▷ (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (qR ◁ ((α_ cS1 aSRR (h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ ((α_ qR cS1 (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ ((blockUnitMerge dR.coev dS.coev).hom ▷ (aSRR ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ aSRR h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((k8Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ m₁ aSSR (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (f₅ ◁ (w9Mirror dR N).hom)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ f₅ n₀ rP).inv))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ ((w10Mirror dR dS N).hom ▷ rP)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (f₄ ◁ (α_ n₁ eP rP).hom))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ f₄ n₁ (eP ≫ rP)).inv)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ ((w11Mirror dR dS N).hom ▷ (eP ≫ rP)))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (aSSR ◁ (α_ n₂ aP (eP ≫ rP)).hom)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (α_ aSSR n₂ (aP ≫ eP ≫ rP)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ ((w12Mirror dR dS N).hom ▷ (aP ≫ eP ≫ rP))))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (m₁ ◁ (α_ n₃ aPSR (aP ≫ eP ≫ rP)).hom))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((α_ m₁ n₃ (aPSR ≫ aP ≫ eP ≫ rP)).inv))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ ((blockUnitMerge f₁ (𝟙 dS.dual ⊗ₘ N)).hom ▷ (aPSR ≫ aP ≫ eP ≫ rP)))) ×ₘ 𝟙 dP.coev) ≫
      (tensorFun B).map₂ ((pI ◁ (CCS ◁ (Abox ◁ (aPSR ◁ (tensorLeftComp₃ dR.dual (assocInv S dS.dual P) (dS.ev ⊗ₘ 𝟙 P) (lunit P)).hom)))) ×ₘ 𝟙 dP.coev) :
        ((dR.coev ≫ (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)))) ⊗ₘ dP.coev) ⟶ ((pI ≫ CCS ≫ Abox ≫ aPSR ≫ Cbox) ⊗ₘ dP.coev)) := by
  simp only [innerOpenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc,
    whiskerLeft_comp, id_whiskerRight, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso]
  repeat rw [map₂_prod_comp_id_cell]

end Cattrace.ShadowDatum
