import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.G4Chain
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIcKit

/-! # `G4ChainCasts`: the cast certificates of the braid chain `rcRg4Cmp` (g4, right)

G3 (D2 core hand, for the right-residue hand RESIDUE_R), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.G4ChainCasts` (sorry-free). The rung casts `rcRxl_s7 … s13` of the leaf
`rcR_xi_leaf` (`SCOPE_XI_R_DIRECT.md` §7.3, §7.6) carry G2's braid-block comparison `rcRg4Cmp : rcRg4PiS d ≅ rcRg4PiP d` of the `E*_y`
pass (`G4Chain`, §7.2: the A block `[jEy beta1 s8aa s8ab b]` against the B block `[G2a G2b c1 b]`), and their certificates need
`isCast_rcRg4Cmp`. Under the quasistrict fields (`coord/changes/quasistrict.md`) every cell of that chain — the stations' `rebr`s, the hexagon
variants, the Yang–Baxter atoms, the syllepsis, the whisker and context wrappers — is a cast (`IsCastIso`,
`Cattrace.Bicategory.Monoidal.Quasistrict`), and the certificates here say so segment by segment, closed by G4's `kit_closure`
(`NecklaceCasts.Tactic`: the closure of the cast kit along the structure of the cell, leaves by the `isCast_<cell>` convention — which is
why the theorems below are named `isCast_<segment>`, so that the certificate of a composite reaches them by name). Contents: the two
`Word.eval` identifications `rcRg4PiS_eq`, `rcRg4PiP_eq`, the four A-side segments `rcRg4CmpS1 … S4` (`G4CmpS1–4`), the three B-side segments
`rcRg4CmpP1 … P3` (`G4CmpP1–3`), and the composite `rcRg4Cmp` (`G4Chain`). Pattern: `XiLeafChainCasts1–3` (the same certificates for `rcR_betaA`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The A block's `Word.eval` identification `rcRg4PiS_eq` is a cast. -/
theorem isCast_rcRg4PiS_eq (d : TwoDualizableData A) : IsCastIso (rcRg4PiS_eq d) := by
  unfold rcRg4PiS_eq
  kit_closure

/-- The B block's `Word.eval` identification `rcRg4PiP_eq` is a cast. -/
theorem isCast_rcRg4PiP_eq (d : TwoDualizableData A) : IsCastIso (rcRg4PiP_eq d) := by
  unfold rcRg4PiP_eq
  kit_closure

/-- The first A-side segment of the g4 chain (`G4CmpS1`) is a cast. -/
theorem isCast_rcRg4CmpS1 (d : TwoDualizableData A) : IsCastIso (rcRg4CmpS1 d) := by
  unfold rcRg4CmpS1
  kit_closure

/-- The second A-side segment of the g4 chain (`G4CmpS2`) is a cast. -/
theorem isCast_rcRg4CmpS2 (d : TwoDualizableData A) : IsCastIso (rcRg4CmpS2 d) := by
  unfold rcRg4CmpS2
  kit_closure

/-- The third A-side segment of the g4 chain (`G4CmpS3`) is a cast. -/
theorem isCast_rcRg4CmpS3 (d : TwoDualizableData A) : IsCastIso (rcRg4CmpS3 d) := by
  unfold rcRg4CmpS3
  kit_closure

/-- The fourth A-side segment of the g4 chain (`G4CmpS4`) is a cast. -/
theorem isCast_rcRg4CmpS4 (d : TwoDualizableData A) : IsCastIso (rcRg4CmpS4 d) := by
  unfold rcRg4CmpS4
  kit_closure

/-- The first B-side segment of the g4 chain (`G4CmpP1`) is a cast. -/
theorem isCast_rcRg4CmpP1 (d : TwoDualizableData A) : IsCastIso (rcRg4CmpP1 d) := by
  unfold rcRg4CmpP1
  kit_closure

/-- The second B-side segment of the g4 chain (`G4CmpP2`) is a cast. -/
theorem isCast_rcRg4CmpP2 (d : TwoDualizableData A) : IsCastIso (rcRg4CmpP2 d) := by
  unfold rcRg4CmpP2
  kit_closure

/-- The third B-side segment of the g4 chain (`G4CmpP3`) is a cast. -/
theorem isCast_rcRg4CmpP3 (d : TwoDualizableData A) : IsCastIso (rcRg4CmpP3 d) := by
  unfold rcRg4CmpP3
  kit_closure

/-- **g4 (right) is a cast**: the braid-block comparison `rcRg4Cmp d : rcRg4PiS d ≅ rcRg4PiP d` of the `E*_y` pass is a cast iso — its two
`rebr` stations and its seven segments are, and casts compose and invert (`IsCastIso.trans`, `IsCastIso.symm`). -/
theorem isCast_rcRg4Cmp (d : TwoDualizableData A) : IsCastIso (rcRg4Cmp d) := by
  unfold rcRg4Cmp
  kit_closure

end Cattrace
