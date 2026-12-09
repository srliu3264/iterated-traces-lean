import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Front
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopKappa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdCarrier

/-!
# Sorting the top opening, Part B3a (the walk): `innerOpen`'s cells through the carrier (hand MS)

The twenty-eight factors of `innerOpen`'s hom (fourteen cells and their associator glue, STATUS.md 15:5xZ) pass the carrier of the slot
`dP.coev ⊗ (−)` one by one (`CompTensorLeftIdCarrier`): under `C'_R ◁` by `tensorCarrier_step`, the prefix change at `k5` by
`tensorCarrier_shift`, `tensorCarrier_step_left`, `tensorCarrier_to₂`, under `L•_I ◁ (U ⊗ C'_R) ◁` and `L•_I ◁ (C'_S ⊗ C'_R) ◁` by the
two-level moves. Each cell comes out as itself read on the split slot words, `(splitLeft U w)⁻¹ ≫ ⊗.map₂ (𝟙, θ) ≫ (splitLeft U w').hom`,
between the slot words listed here (`swA₁ … swB₂₀`, the bracketings of `innerOpen`'s intermediate 1-cells). The identification of those
readings with bc's slot lifts is `SplitLeftCell`; the assembly is `matchB3core` (B3Core).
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

/-! ### The slot words: the bracketings of `innerOpen`'s intermediate 1-cells (after `C'_R`, resp. after `L•_I ⊙ (U ⊗ C'_R)`, `L•_I ⊙ (C'_S ⊗ C'_R)`) -/

/-- Slot word `swR₃`. -/
abbrev swR₃ := Word.comp (Word.of f₃) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of f₆) (Word.of f₇))))

/-- Slot word `swR₄`. -/
abbrev swR₄ := Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of f₆) (Word.of f₇)))

/-- Slot word `swA₁`. -/
abbrev swA₁ := Word.comp (Word.comp (Word.of f₁) (Word.of f₂)) (swR₃ dR dS N)

/-- Slot word `swA₂`. -/
abbrev swA₂ := Word.comp (Word.comp (Word.of g₁) (Word.of g₂)) (swR₃ dR dS N)

/-- Slot word `swA₃`. -/
abbrev swA₃ := Word.comp (Word.of g₁) (Word.comp (Word.of g₂) (swR₃ dR dS N))

/-- Slot word `swA₄`. -/
abbrev swA₄ := Word.comp (Word.of g₁) (Word.comp (Word.comp (Word.of g₂) (Word.of f₃)) (swR₄ dR dS N))

/-- Slot word `swA₅`. -/
abbrev swA₅ := Word.comp (Word.of g₁) (Word.comp (Word.comp (Word.of h₁) (Word.of h₂)) (swR₄ dR dS N))

/-- Slot word `swA₆`. -/
abbrev swA₆ := Word.comp (Word.of g₁) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄ dR dS N)))

/-- Slot word `swA₇`. -/
abbrev swA₇ := Word.comp (Word.comp (Word.of LRR) (Word.of aIRR)) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄ dR dS N)))

/-- Slot word `swB₀`. -/
abbrev swB₀ := Word.comp (Word.of aIRR) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄ dR dS N)))

/-- Slot word `swA₈`. -/
abbrev swA₈ := Word.comp (Word.of LRR) (swB₀ dR dS M N)

/-- Slot word `swB₁`. -/
abbrev swB₁ := Word.comp (Word.comp (Word.of aIRR) (Word.of h₁)) (Word.comp (Word.of h₂) (swR₄ dR dS N))

/-- Slot word `swB₂`. -/
abbrev swB₂ := Word.comp (Word.comp (Word.of cS1) (Word.of aSRR)) (Word.comp (Word.of h₂) (swR₄ dR dS N))

/-- Slot word `swB₄`. -/
abbrev swB₄ := Word.comp (Word.of aSRR) (Word.comp (Word.of h₂) (swR₄ dR dS N))

/-- Slot word `swB₃`. -/
abbrev swB₃ := Word.comp (Word.of cS1) (swB₄ dR dS M N)

/-- Slot word `swB₅`. -/
abbrev swB₅ := Word.comp (Word.comp (Word.of aSRR) (Word.of h₂)) (swR₄ dR dS N)

/-- Slot word `swB₆`. -/
abbrev swB₆ := Word.comp (Word.comp (Word.of m₁) (Word.of aSSR)) (swR₄ dR dS N)

/-- Slot word `swB₇`. -/
abbrev swB₇ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (swR₄ dR dS N))

/-- Slot word `swB₈`. -/
abbrev swB₈ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP)))))

/-- Slot word `swB₉`. -/
abbrev swB₉ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP))))

/-- Slot word `swB₁₀`. -/
abbrev swB₁₀ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP))))

/-- Slot word `swB₁₁`. -/
abbrev swB₁₁ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP)))))

/-- Slot word `swB₁₂`. -/
abbrev swB₁₂ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₃`. -/
abbrev swB₁₃ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₄`. -/
abbrev swB₁₄ := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))))

/-- Slot word `swB₁₅`. -/
abbrev swB₁₅ := Word.comp (Word.of m₁) (Word.comp (Word.comp (Word.of aSSR) (Word.of n₂)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₆`. -/
abbrev swB₁₆ := Word.comp (Word.of m₁) (Word.comp (Word.comp (Word.of n₃) (Word.of aPSR)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₇`. -/
abbrev swB₁₇ := Word.comp (Word.of m₁) (Word.comp (Word.of n₃) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))))

/-- Slot word `swB₁₈`. -/
abbrev swB₁₈ := Word.comp (Word.comp (Word.of m₁) (Word.of n₃)) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₉`. -/
abbrev swB₁₉ := Word.comp (Word.of Abox) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₂₀`. -/
abbrev swB₂₀ := Word.comp (Word.of Abox) (Word.comp (Word.of aPSR) (Word.of Cbox))




/-! ### The walk, first half: `C'_R`'s cells (#2-#8), the prefix change at `k5` (#9-#11) -/

/-- Factors #2-#11 of `innerOpen` through the carrier: each cell under `C'_R ◁` comes out read on the split slot words; the glue `a⁻¹`
before `k5` absorbs `L•_{R⊗R'}` into the prefix (`tensorCarrier_shift`), `k5` acts on the prefix (`tensorCarrier_step_left`), the glue `a`
after it reads the prefix `L•_I ⊙ (U_I ⊗ C'_R)` through `tensorIdCompLeft` (`tensorCarrier_to₂`). -/
theorem walkA :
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
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (slotChainWord dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ f₁ f₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swA₁ dR dS M N)).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (swA₁ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((k2 dR M).hom ▷ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swA₂ dR dS M N)).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (swA₂ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ g₁ g₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swA₃ dR dS M N)).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (swA₃ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (g₁ ◁ (α_ g₂ f₃ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv)) ≫ (splitLeft UP (swA₄ dR dS M N)).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (swA₄ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (g₁ ◁ ((k3 dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)))) ≫ (splitLeft UP (swA₅ dR dS M N)).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (swA₅ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ (g₁ ◁ (α_ h₁ h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swA₆ dR dS M N)).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (swA₆ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((lunitInvTensor R dR.dual).hom ▷ (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ≫ (splitLeft UP (swA₇ dR dS M N)).hom) ≫
      (dP.coev ⊗ₘ dR.coev) ◁ ((splitLeft UP (swA₇ dR dS M N)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 UP) ×ₘ ((α_ LRR aIRR (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom)) ≫ (splitLeft UP (swA₈ dR dS M N)).hom) ≫
      (α_ (dP.coev ⊗ₘ dR.coev) (𝟙 UP ⊗ₘ LRR) (wordL UP (swB₀ dR dS M N))).inv ≫
      (compTensorLeftId dP.coev dR.coev LRR).hom ▷ wordL UP (swB₀ dR dS M N) ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (k5 dR).hom) ▷ wordL UP (swB₀ dR dS M N) ≫
      (tensorIdCompLeft dP.coev pI qR).inv ▷ wordL UP (swB₀ dR dS M N) ≫
      (α_ (𝟙 (unitObj B) ⊗ₘ pI) (dP.coev ⊗ₘ qR) (wordL UP (swB₀ dR dS M N))).hom ≫
      tensorCarrier₂ dP.coev pI qR (swB₀ dR dS M N) := by
  erw [reassoc_of% tensorCarrier_step dP.coev dR.coev (w := slotChainWord dR dS M N) (w' := swA₁ dR dS M N) ,
    reassoc_of% tensorCarrier_step dP.coev dR.coev (w := swA₁ dR dS M N) (w' := swA₂ dR dS M N) ,
    reassoc_of% tensorCarrier_step dP.coev dR.coev (w := swA₂ dR dS M N) (w' := swA₃ dR dS M N) ,
    reassoc_of% tensorCarrier_step dP.coev dR.coev (w := swA₃ dR dS M N) (w' := swA₄ dR dS M N) ,
    reassoc_of% tensorCarrier_step dP.coev dR.coev (w := swA₄ dR dS M N) (w' := swA₅ dR dS M N) ,
    reassoc_of% tensorCarrier_step dP.coev dR.coev (w := swA₅ dR dS M N) (w' := swA₆ dR dS M N) ,
    reassoc_of% tensorCarrier_step dP.coev dR.coev (w := swA₆ dR dS M N) (w' := swA₇ dR dS M N) ,
    reassoc_of% tensorCarrier_step dP.coev dR.coev (w := swA₇ dR dS M N) (w' := swA₈ dR dS M N),
    reassoc_of% tensorCarrier_shift dP.coev dR.coev LRR (swB₀ dR dS M N),
    reassoc_of% tensorCarrier_step_left dP.coev (k5 dR).hom (swB₀ dR dS M N),
    tensorCarrier_to₂ dP.coev pI qR (swB₀ dR dS M N)]

end Cattrace.ShadowDatum
