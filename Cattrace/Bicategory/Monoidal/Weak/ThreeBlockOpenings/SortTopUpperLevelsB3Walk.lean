import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Front
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperKappa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdCarrier

/-!
# Sorting the upper top opening, Part B3a° (the walk): `innerOpen`'s cells through the carrier (G3 hand MF, the mirror of MS's landed module)

The twenty-eight factors of `innerOpen`'s hom (fourteen cells and their associator glue, STATUS.md 15:5xZ) pass the carrier of the slot
`dP.coev ⊗ (−)` one by one (`CompTensorLeftIdCarrier`): under `C'_R ◁` by `tensorCarrierRight_step`, the prefix change at `k5` by
`tensorCarrierRight_shift`, `tensorCarrierRight_step_left`, `tensorCarrierRight_to₂`, under `R•_I ◁ (U ⊗ C'_R) ◁` and `R•_I ◁ (C'_S ⊗ C'_R) ◁` by the
two-level moves. Each cell comes out as itself read on the split slot words, `(splitRight U w)⁻¹ ≫ ⊗.map₂ (𝟙, θ) ≫ (splitRight U w').hom`,
between the slot words listed here (`swA₁Mirror … swB₂₀Mirror`, the bracketings of `innerOpen`'s intermediate 1-cells). The identification of those
readings with bc's slot lifts is `SplitRightCell`; the assembly is `matchB3coreMirror` (B3Core).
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

/-! ### The slot words: the bracketings of `innerOpen`'s intermediate 1-cells (after `C'•_R`, resp. after `R•_I ⊙ (C'_R ⊗ U)`, `R•_I ⊙ (C'_R ⊗ C'_S)`) -/

/-- Slot word `swR₃Mirror`. -/
abbrev swR₃Mirror := Word.comp (Word.of f₃) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of f₆) (Word.of f₇))))

/-- Slot word `swR₄Mirror`. -/
abbrev swR₄Mirror := Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of f₆) (Word.of f₇)))

/-- Slot word `swA₁Mirror`. -/
abbrev swA₁Mirror := Word.comp (Word.comp (Word.of f₁) (Word.of f₂)) (swR₃Mirror dR dS N)

/-- Slot word `swA₂Mirror`. -/
abbrev swA₂Mirror := Word.comp (Word.comp (Word.of g₁) (Word.of g₂)) (swR₃Mirror dR dS N)

/-- Slot word `swA₃Mirror`. -/
abbrev swA₃Mirror := Word.comp (Word.of g₁) (Word.comp (Word.of g₂) (swR₃Mirror dR dS N))

/-- Slot word `swA₄Mirror`. -/
abbrev swA₄Mirror := Word.comp (Word.of g₁) (Word.comp (Word.comp (Word.of g₂) (Word.of f₃)) (swR₄Mirror dR dS N))

/-- Slot word `swA₅Mirror`. -/
abbrev swA₅Mirror := Word.comp (Word.of g₁) (Word.comp (Word.comp (Word.of h₁) (Word.of h₂)) (swR₄Mirror dR dS N))

/-- Slot word `swA₆Mirror`. -/
abbrev swA₆Mirror := Word.comp (Word.of g₁) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N)))

/-- Slot word `swA₇Mirror`. -/
abbrev swA₇Mirror := Word.comp (Word.comp (Word.of LRR) (Word.of aIRR)) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N)))

/-- Slot word `swB₀Mirror`. -/
abbrev swB₀Mirror := Word.comp (Word.of aIRR) (Word.comp (Word.of h₁) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N)))

/-- Slot word `swA₈Mirror`. -/
abbrev swA₈Mirror := Word.comp (Word.of LRR) (swB₀Mirror dR dS M N)

/-- Slot word `swB₁Mirror`. -/
abbrev swB₁Mirror := Word.comp (Word.comp (Word.of aIRR) (Word.of h₁)) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N))

/-- Slot word `swB₂Mirror`. -/
abbrev swB₂Mirror := Word.comp (Word.comp (Word.of cS1) (Word.of aSRR)) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N))

/-- Slot word `swB₄Mirror`. -/
abbrev swB₄Mirror := Word.comp (Word.of aSRR) (Word.comp (Word.of h₂) (swR₄Mirror dR dS N))

/-- Slot word `swB₃Mirror`. -/
abbrev swB₃Mirror := Word.comp (Word.of cS1) (swB₄Mirror dR dS M N)

/-- Slot word `swB₅Mirror`. -/
abbrev swB₅Mirror := Word.comp (Word.comp (Word.of aSRR) (Word.of h₂)) (swR₄Mirror dR dS N)

/-- Slot word `swB₆Mirror`. -/
abbrev swB₆Mirror := Word.comp (Word.comp (Word.of m₁) (Word.of aSSR)) (swR₄Mirror dR dS N)

/-- Slot word `swB₇Mirror`. -/
abbrev swB₇Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (swR₄Mirror dR dS N))

/-- Slot word `swB₈Mirror`. -/
abbrev swB₈Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of f₅) (Word.comp (Word.of n₀) (Word.of rP)))))

/-- Slot word `swB₉Mirror`. -/
abbrev swB₉Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of f₅) (Word.of n₀)) (Word.of rP))))

/-- Slot word `swB₁₀Mirror`. -/
abbrev swB₁₀Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.comp (Word.of n₁) (Word.of eP)) (Word.of rP))))

/-- Slot word `swB₁₁Mirror`. -/
abbrev swB₁₁Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of f₄) (Word.comp (Word.of n₁) (Word.comp (Word.of eP) (Word.of rP)))))

/-- Slot word `swB₁₂Mirror`. -/
abbrev swB₁₂Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of f₄) (Word.of n₁)) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₃Mirror`. -/
abbrev swB₁₃Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.comp (Word.of n₂) (Word.of aP)) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₄Mirror`. -/
abbrev swB₁₄Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of aSSR) (Word.comp (Word.of n₂) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))))

/-- Slot word `swB₁₅Mirror`. -/
abbrev swB₁₅Mirror := Word.comp (Word.of m₁) (Word.comp (Word.comp (Word.of aSSR) (Word.of n₂)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₆Mirror`. -/
abbrev swB₁₆Mirror := Word.comp (Word.of m₁) (Word.comp (Word.comp (Word.of n₃) (Word.of aPSR)) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₇Mirror`. -/
abbrev swB₁₇Mirror := Word.comp (Word.of m₁) (Word.comp (Word.of n₃) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP)))))

/-- Slot word `swB₁₈Mirror`. -/
abbrev swB₁₈Mirror := Word.comp (Word.comp (Word.of m₁) (Word.of n₃)) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₁₉Mirror`. -/
abbrev swB₁₉Mirror := Word.comp (Word.of Abox) (Word.comp (Word.of aPSR) (Word.comp (Word.of aP) (Word.comp (Word.of eP) (Word.of rP))))

/-- Slot word `swB₂₀Mirror`. -/
abbrev swB₂₀Mirror := Word.comp (Word.of Abox) (Word.comp (Word.of aPSR) (Word.of Cbox))




/-! ### The walk, first half: `C'•_R`'s cells (#2-#8), the prefix change at `k5` (#9-#11) -/

/-- Factors #2-#11 of `innerOpen` through the carrier: each cell under `C'_R ◁` comes out read on the split slot words; the glue `a⁻¹`
before `k5` absorbs `R•_{R'⊗R}` into the prefix (`tensorCarrierRight_shift`), `k5` acts on the prefix (`tensorCarrierRight_step_left`), the glue `a`
after it reads the prefix `R•_I ⊙ (C'_R ⊗ U_I)` through `tensorIdCompRight` (`tensorCarrierRight_to₂`). -/
theorem walkAMirror :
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
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (slotChainWordMirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ f₁ f₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₁Mirror dR dS M N)).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (swA₁Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((k2Mirror dR M).hom ▷ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₂Mirror dR dS M N)).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (swA₂Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ g₁ g₂ (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₃Mirror dR dS M N)).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (swA₃Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((g₁ ◁ (α_ g₂ f₃ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).inv) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₄Mirror dR dS M N)).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (swA₄Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((g₁ ◁ ((k3Mirror dR dS M).hom ▷ (f₄ ≫ f₅ ≫ f₆ ≫ f₇))) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₅Mirror dR dS M N)).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (swA₅Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ ((g₁ ◁ (α_ h₁ h₂ (f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₆Mirror dR dS M N)).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (swA₆Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((runitInvTensor dR.dual R).hom ▷ (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₇Mirror dR dS M N)).hom) ≫
      (dR.coev ⊗ₘ dP.coev) ◁ ((splitRight UP (swA₇Mirror dR dS M N)).inv ≫ (tensorFun B).map₂ (((α_ LRR aIRR (h₁ ≫ h₂ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇)).hom) ×ₘ 𝟙 (𝟙 UP)) ≫ (splitRight UP (swA₈Mirror dR dS M N)).hom) ≫
      (α_ (dR.coev ⊗ₘ dP.coev) (LRR ⊗ₘ 𝟙 UP) (wordR UP (swB₀Mirror dR dS M N))).inv ≫
      (compTensorRightId dP.coev dR.coev LRR).hom ▷ wordR UP (swB₀Mirror dR dS M N) ≫
      (tensorFun B).map₂ ((k5Mirror dR).hom ×ₘ 𝟙 dP.coev) ▷ wordR UP (swB₀Mirror dR dS M N) ≫
      (tensorIdCompRight dP.coev pI qR).inv ▷ wordR UP (swB₀Mirror dR dS M N) ≫
      (α_ (pI ⊗ₘ 𝟙 (unitObj B)) (qR ⊗ₘ dP.coev) (wordR UP (swB₀Mirror dR dS M N))).hom ≫
      tensorCarrierRight₂ dP.coev pI qR (swB₀Mirror dR dS M N) := by
  erw [reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := slotChainWordMirror dR dS M N) (w' := swA₁Mirror dR dS M N) ,
    reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := swA₁Mirror dR dS M N) (w' := swA₂Mirror dR dS M N) ,
    reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := swA₂Mirror dR dS M N) (w' := swA₃Mirror dR dS M N) ,
    reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := swA₃Mirror dR dS M N) (w' := swA₄Mirror dR dS M N) ,
    reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := swA₄Mirror dR dS M N) (w' := swA₅Mirror dR dS M N) ,
    reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := swA₅Mirror dR dS M N) (w' := swA₆Mirror dR dS M N) ,
    reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := swA₆Mirror dR dS M N) (w' := swA₇Mirror dR dS M N) ,
    reassoc_of% tensorCarrierRight_step dP.coev dR.coev (w := swA₇Mirror dR dS M N) (w' := swA₈Mirror dR dS M N),
    reassoc_of% tensorCarrierRight_shift dP.coev dR.coev LRR (swB₀Mirror dR dS M N),
    reassoc_of% tensorCarrierRight_step_left dP.coev (k5Mirror dR).hom (swB₀Mirror dR dS M N),
    tensorCarrierRight_to₂ dP.coev pI qR (swB₀Mirror dR dS M N)]

end Cattrace.ShadowDatum
