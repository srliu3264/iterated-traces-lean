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
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step29` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL28` (κ of the word before) and `kL29` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step29` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_g1eRACarry46Step29 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL28Word12 d M N P = XrsFrameTransport.kL29Word11 d M N P := rfl

/-- **κ-square of the cast step `g1eRACarry46Step29`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step29 d M N P).hom ≫ (XrsFrameTransport.kL29C d M N P).hom = (XrsFrameTransport.kL28C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step29 d M N P) := by
  simp only [kL28C, kL29C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL28C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step29 d M N P) (CastConj.cast_left (kL28Step1_isCast d M N P) (CastConj.cast_left (kL28Step2_isCast d M N P) (CastConj.comp_left (kL29Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL28Step4_isCast d M N P) (CastConj.cast_left (kL28Step5_isCast d M N P) (CastConj.comp_left (kL29Step3_isCast d M N P) (CastConj.comp_left (kL29Step4_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL29Step6_isCast d M N P) (IsCast.comp (kL29Step7_isCast d M N P) (IsCast.comp (kL29Step8_isCast d M N P) (IsCast.comp (kL29Step9_isCast d M N P) (IsCast.comp (kL29Step10_isCast d M N P) (kL29Step11_isCast d M N P))))))) (IsCast.comp (kL28Step7_isCast d M N P) (IsCast.comp (kL28Step8_isCast d M N P) (IsCast.comp (kL28Step9_isCast d M N P) (IsCast.comp (kL28Step10_isCast d M N P) (IsCast.comp (kL28Step11_isCast d M N P) (kL28Step12_isCast d M N P)))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
