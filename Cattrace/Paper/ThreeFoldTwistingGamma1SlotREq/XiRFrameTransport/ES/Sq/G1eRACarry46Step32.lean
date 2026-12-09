import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRB16
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part2
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part3
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1Open
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.KC.P20
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# xrs_frame_transport: the κ-square of the Σ step `g1eRACarry46Step32` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL31` (κ of the word before) and `kL32` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **κ-square of the Σ step `g1eRACarry46Step32`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_g1eRACarry46Step32 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step32 d M N P).hom ≫ (XrsFrameTransport.kL32C d M N P).hom = (XrsFrameTransport.kL31C d M N P).hom := by
  simp only [kL31C, kL32C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL31C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL31Step2_isCast d M N P) (CastConj.cast_left (kL31Step3_isCast d M N P) (CastConj.comp_left (kL32Step1_isCast d M N P) (CastConj.comp_left (kL32Step2_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL32Step4_isCast d M N P) (IsCast.comp (kL32Step5_isCast d M N P) (IsCast.comp (kL32Step6_isCast d M N P) (IsCast.comp (kL32Step7_isCast d M N P) (IsCast.comp (kL32Step8_isCast d M N P) (kL32Step9_isCast d M N P))))))) (IsCast.comp (kL31Step5_isCast d M N P) (IsCast.comp (kL31Step6_isCast d M N P) (IsCast.comp (kL31Step7_isCast d M N P) (IsCast.comp (kL31Step8_isCast d M N P) (IsCast.comp (kL31Step9_isCast d M N P) (kL31Step10_isCast d M N P)))))))))))
  · exact CastConj.refl _


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
