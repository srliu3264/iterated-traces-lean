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
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step33` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL32` (κ of the word before) and `kL33` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step33` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_g1eRACarry46Step33 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL32Word9 d M N P = XrsFrameTransport.kL33Word8 d M N P := rfl

/-- **κ-square of the cast step `g1eRACarry46Step33`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step33 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step33 d M N P).hom ≫ (XrsFrameTransport.kL33C d M N P).hom = (XrsFrameTransport.kL32C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step33 d M N P) := by
  simp only [kL32C, kL33C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL32C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step33 d M N P) (CastConj.cast_left (kL32Step1_isCast d M N P) (CastConj.cast_left (kL32Step2_isCast d M N P) (CastConj.comp_left (kL33Step1_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL33Step3_isCast d M N P) (IsCast.comp (kL33Step4_isCast d M N P) (IsCast.comp (kL33Step5_isCast d M N P) (IsCast.comp (kL33Step6_isCast d M N P) (IsCast.comp (kL33Step7_isCast d M N P) (kL33Step8_isCast d M N P))))))) (IsCast.comp (kL32Step4_isCast d M N P) (IsCast.comp (kL32Step5_isCast d M N P) (IsCast.comp (kL32Step6_isCast d M N P) (IsCast.comp (kL32Step7_isCast d M N P) (IsCast.comp (kL32Step8_isCast d M N P) (kL32Step9_isCast d M N P))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
