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
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL

/-!
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step36` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL35` (κ of the word before) and `kL36` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step36` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_g1eRACarry46Step36 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL35Word6 d M N P = XrsFrameTransport.kL36Word5 d M N P := rfl

/-- **κ-square of the cast step `g1eRACarry46Step36`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step36 d M N P).hom ≫ (XrsFrameTransport.kL36C d M N P).hom = (XrsFrameTransport.kL35C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step36 d M N P) := by
  simp only [kL35C, kL36C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step36 d M N P) (IsCast.comp (kL36Step1_isCast d M N P) (IsCast.comp (kL36Step2_isCast d M N P) (IsCast.comp (kL36Step3_isCast d M N P) (IsCast.comp (kL36Step4_isCast d M N P) (kL36Step5_isCast d M N P)))))) (IsCast.comp (IsCast.comp (kL35Step1_isCast d M N P) (IsCast.comp (kL35Step2_isCast d M N P) (IsCast.comp (kL35Step3_isCast d M N P) (IsCast.comp (kL35Step4_isCast d M N P) (IsCast.comp (kL35Step5_isCast d M N P) (kL35Step6_isCast d M N P)))))) (IsCast.eqToHom _))


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
