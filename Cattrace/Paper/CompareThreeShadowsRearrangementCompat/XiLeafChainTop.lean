import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts6
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts8
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts9
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts10
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts11
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts12
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts13
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts14
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts15
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts16
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts17
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts18
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts19
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts20
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts21
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts22
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts23
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainCasts24
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiOpenSlot
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiOpenPent
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-! # `XiLeafChainTop`: the composite and whiskered cast certificates of the left leaf's four braid chains

G3 (D2 core hand, for the left-residue hand RESIDUES), 2026-10-31; module
`Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop` (sorry-free). RESIDUES' `XiLeafChainCasts1-24` certify the 72
segments (`isCast_rcLbetaACmpS1..20/P1..12`, `isCast_rcLbetaBCmpS1..22/P1`, `isCast_g1sCmpA1..3/B1..4`, `isCast_pentLCmpA1..9/B1`) by G4's
`kit_closure`; this module closes the composites named in the scope's section 7: `rcLbetaACmp`, `rcLbetaBCmp` (`BetaA`, `BetaB`), the two Xi
comparisons `slotBraidCompat` (`ThreeFoldTwistingGamma1Slot`), `pentLBraidCompat` (`CompareThreeShadowsPentagonBraid`), and the whiskered chains
the ladder uses, `rcL_betaA`, `rcL_betaB`, `rcL_xiSlotOp`, `rcL_xiPentOp` (`XiOpenSlot`, `XiOpenPent`), each by `unfold; kit_closure`, the segment
certificates reached by name (the two `rebr` stations of each β composite are given to the closure as `rebr_isCast` hypotheses: the kit has no
rule for `rebr` and would unfold it). The right-side twins are `...CompatRight.XiLeafChainCasts3-6`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The A-side braid comparison of the left bridge (its 32 segments between the Pi identifications) is a cast. -/
theorem isCast_rcLbetaACmp (d : TwoDualizableData A) : IsCastIso (rcLbetaACmp d) := by
  have h₁ : IsCastIso (rebr (rcLbetaAPiSWord d) (rcLbetaACmpSWord0 d)) := rebr_isCast _ _ _
  have h₂ : IsCastIso (rebr (rcLbetaACmpPWord0 d) (rcLbetaAPiPWord d)) := rebr_isCast _ _ _
  unfold rcLbetaACmp
  kit_closure

/-- The B-side braid comparison of the left bridge (its 23 segments) is a cast. -/
theorem isCast_rcLbetaBCmp (d : TwoDualizableData A) : IsCastIso (rcLbetaBCmp d) := by
  have h₁ : IsCastIso (rebr (rcLbetaBPiSWord d) (rcLbetaBCmpSWord0 d)) := rebr_isCast _ _ _
  have h₂ : IsCastIso (rebr (rcLbetaBCmpPWord0 d) (rcLbetaBPiPWord d)) := rebr_isCast _ _ _
  unfold rcLbetaBCmp
  kit_closure

/-- The slot braid comparison `slotBraidCompat` (the Xi_slot chain: `g1sCmpA1..3`, `(g1sCmpB4..1)` inverted, its `rebr`s) is a cast. -/
theorem isCast_slotBraidCompat (d : TwoDualizableData A) : IsCastIso (slotBraidCompat d) := by
  unfold slotBraidCompat
  kit_closure

/-- The pentagon braid comparison `pentLBraidCompat` (the Xi_pent chain) is a cast. -/
theorem isCast_pentLBraidCompat (d : TwoDualizableData A) : IsCastIso (pentLBraidCompat d) := by
  unfold pentLBraidCompat
  kit_closure

/-- **The braid chain `rcL_betaA` is a cast** (entry point of the ladder junction). -/
theorem isCast_rcL_betaA (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcL_betaA d M N P) := by
  unfold rcL_betaA
  kit_closure

/-- **The braid chain `rcL_betaB` is a cast.** -/
theorem isCast_rcL_betaB (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcL_betaB d M N P) := by
  unfold rcL_betaB
  kit_closure

/-- **The slot Xi opening `rcL_xiSlotOp` is a cast** (`slotBraidCompat` whiskered into the block, with the Pi identifications and associators). -/
theorem isCast_rcL_xiSlotOp (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcL_xiSlotOp d M N P) := by
  unfold rcL_xiSlotOp
  kit_closure

/-- **The pentagon Xi opening `rcL_xiPentOp` is a cast.** -/
theorem isCast_rcL_xiPentOp (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcL_xiPentOp d M N P) := by
  unfold rcL_xiPentOp
  kit_closure

end Cattrace
