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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkRestPast
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.KC.P20
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL

/-!
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step12` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL11` (κ of the word before) and `kL12` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step12` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-- The end bridge failed: replayed=False; transpose: ('not the same events', ['Cc', 'E8', 'C1', 'Eb', 'M', 'N', 'P', 'beta1', 'C5', 'E6', 's8a'; minbridge: genuine blocks differ after un-jumping: [((1,), (8,)), ((3, 4), (5, 6, 7, 8)), ((4,), (8,); two-leg: two-leg bridge impossible either way: no engine jump creates the cros -/
theorem castEnd_g1eRACarry46Step12 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL11Word0 d M N P = XrsFrameTransport.kL12Word1 d M N P := by
  simp only [kL11Word0, kL12Word1, Category.assoc]
  rw [sink_ov_jump_cross_assoc]

/-- **κ-square of the cast step `g1eRACarry46Step12`** (engine kind `None`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step12 d M N P).hom ≫ (XrsFrameTransport.kL12C d M N P).hom = (XrsFrameTransport.kL11C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step12 d M N P) := by
  simp only [kL11C, kL12C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step12 d M N P) (kL12Step1_isCast d M N P)) (IsCast.comp ((IsCast.id _)) (IsCast.eqToHom _))


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
