import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.Natural
import Cattrace.Paper.CompareThreeShadowsPentagonBraid
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Frames
import Cattrace.Paper.ThreeFoldTwistingGamma2Slot
import Cattrace.Paper.ThreeFoldTwistingGamma2Slot.Stage2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.G1IsCastParts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Paper
import Cattrace.Bicategory.Monoidal.NecklaceCasts

/-! # The bridge of the left closed core, cast facts (`CastWhole`): the 8 whole-cast isos of the generated side are casts
(`lem_left_composite_closed_core_bridge_casts`, part (II)). One named theorem per iso, each closed by the cast kit's tactic `kit_closure`
from the landed `isCast_*` lemmas (the cell unfolded first where it is a composite; a landed leaf fact whose name is not the tactic's
convention is handed to it as a local hypothesis). The signatures are the ones the hand side and the assembly of the bridge cite. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The frame conversion `lcnConnOpen : W⁰[N'] ≅ W'` (`connHead`, the two `tensorRightComp⁻¹`, the triangle openings), whiskered as it
stands in the landed residue statement, is a cast. -/
theorem isCast_lcnConnOpen (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (lcnConnOpen d M N P).hom))) := by
  unfold lcnConnOpen
  kit_closure

/-- `pentLFrameAOpen` at the unit slot (`𝔚_A(1)` as its canonical events: `slotAssemble` and associators) is a cast. -/
theorem isCast_pentLFrameAOpen_unit (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentLFrameAOpen d M N P (𝟙 (A ⊗ d.dual))) := by
  unfold pentLFrameAOpen
  kit_closure

/-- The braid comparison of the two normal forms, `pentLNA_eq_NB` (`pentLBraidCompat` whiskered), is a cast at every slot. -/
theorem isCast_pentLNA_eq_NB (d : TwoDualizableData A) (M N P : A ⟶ A) (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) :
    IsCastIso (pentLNA_eq_NB d M N P Z) := by
  unfold pentLNA_eq_NB
  kit_closure

/-- `pentLFrameBOpen` at the unit slot (`𝔚_B(1)` as its canonical events) is a cast. -/
theorem isCast_pentLFrameBOpen_unit (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (pentLFrameBOpen d M N P (𝟙 (A ⊗ d.dual))) := by
  unfold pentLFrameBOpen
  kit_closure

/-- `e_B : 𝔚_B(1) ≅ B4` (`mapId`, the counit of `a`, a left unitor, whiskered) is a cast. -/
theorem isCast_pentLEB (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (pentLEB d M N P) := by
  unfold pentLEB
  kit_closure

/-- The closing re-association `pentLB4OpenClose` of the opened `B4` is a cast. -/
theorem isCast_pentLB4OpenClose (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (pentLB4OpenClose d M N P) := by
  unfold pentLB4OpenClose
  kit_closure

/-- `Ξ'` whiskered, `gamma2SlotXi` (the six-strand braid comparison between the two Pi identifications), is a cast at every slot. -/
theorem isCast_gamma2SlotXi (d : TwoDualizableData A) (M N P Z : A ⟶ A) : IsCastIso (gamma2SlotXi d M N P Z) := by
  have h : IsCastIso (sixStrandBraidCompat A d.dual A d.dual d.dual A) := tsn_isCast_sixStrandBraidCompat _ _ _ _ _ _
  unfold gamma2SlotXi
  kit_closure

/-- (B1) `gamma2SlotOpen`: `Y_{T*}`, `Y_T` split into their canonical events (`tlComp₁₂` of associators), a cast at every slot. -/
theorem isCast_gamma2SlotOpen (d : TwoDualizableData A) (M N P Z : A ⟶ A) : IsCastIso (gamma2SlotOpen d M N P Z) := by
  unfold gamma2SlotOpen
  kit_closure

end TwoDualizableData

end Cattrace
