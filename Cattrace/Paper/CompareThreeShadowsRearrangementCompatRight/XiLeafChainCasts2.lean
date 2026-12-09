import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIcKit

/-! # `XiLeafChainCasts2`: the cast certificates of the braid chain `rcR_betaA`, part 2

G3 (D2 core hand, for the right-residue hand RESIDUE_R), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts2` (sorry-free). The leaf `rcR_xi_leaf`
(`CompareThreeShadowsRearrangementCompatRight.Leaves`) is a 12-rung ladder whose rung casts are built from the four landed braid
chains; under the quasistrict fields (`coord/changes/quasistrict.md`) every cell of those chains — the stations' `rebr`s, the hexagon
variants, the Yang–Baxter atoms, the syllepsis, the whisker and context wrappers — is a cast (`IsCastIso`, `Cattrace.Bicategory.Monoidal.Quasistrict`),
and the certificates here say so segment by segment, closed by G4's `kit_closure` (`NecklaceCasts.Tactic`: the closure of the cast kit along the
structure of the cell, leaves by the `isCast_<cell>` convention — which is why the theorems below are named `isCast_<segment>`, so that the
certificate of a composite reaches them by name). This part: the pentagon-side block: the Π word's `rcRbetaAPiP_eq` and the six comparison segments `rcRbetaACmpP1 … P6` (`BetaACmpP1–6`). Pattern: G4's `NecklaceCasts/Beta/S*.lean`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The pentagon-side block's `Word.eval` identification `rcRbetaAPiP_eq` is a cast. -/
theorem isCast_rcRbetaAPiP_eq (d : TwoDualizableData A) : IsCastIso (rcRbetaAPiP_eq d) := by
  unfold rcRbetaAPiP_eq
  kit_closure

/-- Segment P1 of the pentagon-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpP1 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpP1 d) := by
  unfold rcRbetaACmpP1
  kit_closure

/-- Segment P2 of the pentagon-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpP2 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpP2 d) := by
  unfold rcRbetaACmpP2
  kit_closure

/-- Segment P3 of the pentagon-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpP3 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpP3 d) := by
  unfold rcRbetaACmpP3
  kit_closure

/-- Segment P4 of the pentagon-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpP4 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpP4 d) := by
  unfold rcRbetaACmpP4
  kit_closure

/-- Segment P5 of the pentagon-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpP5 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpP5 d) := by
  unfold rcRbetaACmpP5
  kit_closure

/-- Segment P6 of the pentagon-side comparison chain of `rcR_betaA` is a cast. -/
theorem isCast_rcRbetaACmpP6 (d : TwoDualizableData A) : IsCastIso (rcRbetaACmpP6 d) := by
  unfold rcRbetaACmpP6
  kit_closure

end Cattrace
