import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiOpen
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIcKit

/-! # `XiLeafChainCasts5`: the cast certificates of the pentagon Ξ chain (`pentRBraidCompat`, `rcR_XiPentOpen`)

G3 (D2 core hand, for the right-residue hand RESIDUE_R), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts5` (sorry-free). The leaf `rcR_xi_leaf`
(`CompareThreeShadowsRearrangementCompatRight.Leaves`) is a 12-rung ladder whose rung casts are built from the four landed braid
chains; under the quasistrict fields (`coord/changes/quasistrict.md`) every cell of those chains — the stations' `rebr`s, the hexagon
variants, the Yang–Baxter atoms, the syllepsis, the whisker and context wrappers — is a cast (`IsCastIso`, `Cattrace.Bicategory.Monoidal.Quasistrict`),
and the certificates here say so segment by segment, closed by G4's `kit_closure` (`NecklaceCasts.Tactic`: the closure of the cast kit along the
structure of the cell, leaves by the `isCast_<cell>` convention — which is why the theorems below are named `isCast_<segment>`, so that the
certificate of a composite reaches them by name). This part: the comparison chain `pentRCompareChain` (`CompareThreeShadowsPentagonRightBraid/Compare`), the chain `pentRBraidCompat` (its `rebr`s around it) and the opening `rcR_XiPentOpen` (`XiOpen`). Pattern: G4's `NecklaceCasts/Beta/S*.lean`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The pentagon braid comparison chain is a cast. -/
theorem isCast_pentRCompareChain (d : TwoDualizableData A) : IsCastIso (pentRCompareChain d) := by
  unfold pentRCompareChain
  kit_closure

/-- The pentagon braid comparison (with its `rebr`s) is a cast. -/
theorem isCast_pentRBraidCompat (d : TwoDualizableData A) : IsCastIso (pentRBraidCompat d) := by
  unfold pentRBraidCompat
  kit_closure

/-- The pentagon-side Ξ opening of the right residue is a cast. -/
theorem isCast_rcR_XiPentOpen (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_XiPentOpen d M N P) := by
  unfold rcR_XiPentOpen
  kit_closure

end Cattrace
