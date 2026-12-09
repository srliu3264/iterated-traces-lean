import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts2

/-! # `XiLeafChainCasts3`: the cast certificates of the braid chain `rcR_betaA`, part 3

G3 (D2 core hand, for the right-residue hand RESIDUE_R), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3` (sorry-free). The leaf `rcR_xi_leaf`
(`CompareThreeShadowsRearrangementCompatRight.Leaves`) is a 12-rung ladder whose rung casts are built from the four landed braid
chains; under the quasistrict fields (`coord/changes/quasistrict.md`) every cell of those chains — the stations' `rebr`s, the hexagon
variants, the Yang–Baxter atoms, the syllepsis, the whisker and context wrappers — is a cast (`IsCastIso`, `Cattrace.Bicategory.Monoidal.Quasistrict`),
and the certificates here say so segment by segment, closed by G4's `kit_closure` (`NecklaceCasts.Tactic`: the closure of the cast kit along the
structure of the cell, leaves by the `isCast_<cell>` convention — which is why the theorems below are named `isCast_<segment>`, so that the
certificate of a composite reaches them by name). This part: the composite `rcRbetaACmp` (the eleven segments of parts 1 and 2 between the two Π identifications, `BetaA`) and `rcR_betaA` itself (the composite under 22 whiskers and 16 associators) — the certificates of parts 1 and 2 are reached by name. Pattern: G4's `NecklaceCasts/Beta/S*.lean`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The slot-to-pentagon comparison `rcRbetaACmp` of the right A-bridge's braid blocks is a cast (its eleven segments and the two Π
identifications, parts 1 and 2). -/
theorem isCast_rcRbetaACmp (d : TwoDualizableData A) : IsCastIso (rcRbetaACmp d) := by
  unfold rcRbetaACmp
  kit_closure

/-- **The braid chain `rcR_betaA` is a cast** (the entry point for the leaf's ladder: `rcRbetaACmp` whiskered into the `N_full` words). -/
theorem isCast_rcR_betaA (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_betaA d M N P) := by
  unfold rcR_betaA
  kit_closure

end Cattrace
