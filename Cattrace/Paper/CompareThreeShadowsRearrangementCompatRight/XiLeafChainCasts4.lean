import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiOpen
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIcKit

/-! # `XiLeafChainCasts4`: the cast certificates of the slot Ξ chain (`slotBraidCompatR1/R2`, `rcR_XiSlotOpen`)

G3 (D2 core hand, for the right-residue hand RESIDUE_R), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts4` (sorry-free). The leaf `rcR_xi_leaf`
(`CompareThreeShadowsRearrangementCompatRight.Leaves`) is a 12-rung ladder whose rung casts are built from the four landed braid
chains; under the quasistrict fields (`coord/changes/quasistrict.md`) every cell of those chains — the stations' `rebr`s, the hexagon
variants, the Yang–Baxter atoms, the syllepsis, the whisker and context wrappers — is a cast (`IsCastIso`, `Cattrace.Bicategory.Monoidal.Quasistrict`),
and the certificates here say so segment by segment, closed by G4's `kit_closure` (`NecklaceCasts.Tactic`: the closure of the cast kit along the
structure of the cell, leaves by the `isCast_<cell>` convention — which is why the theorems below are named `isCast_<segment>`, so that the
certificate of a composite reaches them by name). This part: the segments `g1rCmp1A1`, `g1rCmp1B1`, `g1rCmp1B2`, `g1rCmp2A1`, `g1rCmp2B1` of the two slot comparison chains (`ThreeFoldTwistingGamma1SlotR/Compare*`), the chains `slotBraidCompatR1`, `slotBraidCompatR2` and the opening `rcR_XiSlotOpen` (`XiOpen`). Pattern: G4's `NecklaceCasts/Beta/S*.lean`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Segment A1 of the first slot comparison chain is a cast. -/
theorem isCast_g1rCmp1A1 (d : TwoDualizableData A) : IsCastIso (g1rCmp1A1 d) := by
  unfold g1rCmp1A1
  kit_closure

/-- Segment B1 of the first slot comparison chain is a cast. -/
theorem isCast_g1rCmp1B1 (d : TwoDualizableData A) : IsCastIso (g1rCmp1B1 d) := by
  unfold g1rCmp1B1
  kit_closure

/-- Segment B2 of the first slot comparison chain is a cast. -/
theorem isCast_g1rCmp1B2 (d : TwoDualizableData A) : IsCastIso (g1rCmp1B2 d) := by
  unfold g1rCmp1B2
  kit_closure

/-- Segment A1 of the second slot comparison chain is a cast. -/
theorem isCast_g1rCmp2A1 (d : TwoDualizableData A) : IsCastIso (g1rCmp2A1 d) := by
  unfold g1rCmp2A1
  kit_closure

/-- Segment B1 of the second slot comparison chain is a cast. -/
theorem isCast_g1rCmp2B1 (d : TwoDualizableData A) : IsCastIso (g1rCmp2B1 d) := by
  unfold g1rCmp2B1
  kit_closure

/-- The first slot braid comparison chain is a cast (its `rebr`s and segments). -/
theorem isCast_slotBraidCompatR1 (d : TwoDualizableData A) : IsCastIso (slotBraidCompatR1 d) := by
  unfold slotBraidCompatR1
  kit_closure

/-- The second slot braid comparison chain is a cast. -/
theorem isCast_slotBraidCompatR2 (d : TwoDualizableData A) : IsCastIso (slotBraidCompatR2 d) := by
  unfold slotBraidCompatR2
  kit_closure

/-- The slot-side Ξ opening of the right residue is a cast (the two chains whiskered, with the associators). -/
theorem isCast_rcR_XiSlotOpen (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_XiSlotOpen d M N P) := by
  unfold rcR_XiSlotOpen
  kit_closure

end Cattrace
