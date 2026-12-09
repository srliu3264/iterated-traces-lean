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
# xrs_frame_transport: the κ-square of the Σ step `g1eRACarry46Step35` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL34` (κ of the word before) and `kL35` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `g1eRACarry46Step35`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_g1eRACarry46Step35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step35 d M N P).hom ≫ (XrsFrameTransport.kL35C d M N P).hom = (XrsFrameTransport.kL34C d M N P).hom := by
  simp only [kL34C, kL35C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL34C d M N P).hom) ?_ ?_
  · exact CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL35Step1_isCast d M N P) (IsCast.comp (kL35Step2_isCast d M N P) (IsCast.comp (kL35Step3_isCast d M N P) (IsCast.comp (kL35Step4_isCast d M N P) (IsCast.comp (kL35Step5_isCast d M N P) (kL35Step6_isCast d M N P))))))) (IsCast.comp (kL34Step2_isCast d M N P) (IsCast.comp (kL34Step3_isCast d M N P) (IsCast.comp (kL34Step4_isCast d M N P) (IsCast.comp (kL34Step5_isCast d M N P) (IsCast.comp (kL34Step6_isCast d M N P) (kL34Step7_isCast d M N P))))))
  · exact CastConj.refl _


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
