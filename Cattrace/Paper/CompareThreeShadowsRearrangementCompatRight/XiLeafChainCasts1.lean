import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIcKit

/-! # `XiLeafChainCasts1`: the cast certificates of the braid chain `rcR_betaA`, part 1

G3 (D2 core hand, for the right-residue hand RESIDUE_R), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts1` (sorry-free). The leaf `rcR_xi_leaf`
(`CompareThreeShadowsRearrangementCompatRight.Leaves`) is a 12-rung ladder whose rung casts are built from the four landed braid
chains; under the quasistrict fields (`coord/changes/quasistrict.md`) every cell of those chains — the stations' `rebr`s, the hexagon
variants, the Yang–Baxter atoms, the syllepsis, the whisker and context wrappers — is a cast (`IsCastIso`, `Cattrace.Bicategory.Monoidal.Quasistrict`),
and the certificates here say so segment by segment, closed by G4's `kit_closure` (`NecklaceCasts.Tactic`: the closure of the cast kit along the
structure of the cell, leaves by the `isCast_<cell>` convention — which is why the theorems below are named `isCast_<segment>`, so that the
certificate of a composite reaches them by name). This part: the slot-side block: the Π word's `rcRbetaAPiS_eq` and the five comparison segments `rcRbetaACmpS1 … S5` (`BetaACmpS1–5`). Pattern: G4's `NecklaceCasts/Beta/S*.lean`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The slot-side block's `Word.eval` identification `rcRbetaAPiS_eq` is a cast. -/
theorem isCast_rcRbetaAPiS_eq (d : TwoDualizableData A) : IsCastIso (rcRbetaAPiS_eq d) := by
  unfold rcRbetaAPiS_eq
  kit_closure

/-- Segment S1 of the slot-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpS1 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpS1 d) := by
  unfold rcRbetaACmpS1
  kit_closure

/-- Segment S2 of the slot-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpS2 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpS2 d) := by
  unfold rcRbetaACmpS2
  kit_closure

/-- Segment S3 of the slot-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpS3 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpS3 d) := by
  unfold rcRbetaACmpS3
  kit_closure

/-- Segment S4 of the slot-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpS4 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpS4 d) := by
  unfold rcRbetaACmpS4
  kit_closure

/-- Segment S5 of the slot-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpS5 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpS5 d) := by
  unfold rcRbetaACmpS5
  kit_closure

end Cattrace
