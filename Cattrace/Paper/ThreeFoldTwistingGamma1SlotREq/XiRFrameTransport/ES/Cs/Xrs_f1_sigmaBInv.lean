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
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1KappaCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.KC.P20
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# xrs_frame_transport: the κ-square of the cast step `xrs_f1_sigmaBInv` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR48` (κ of the word before) and `kL44` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step is the composite `xrs_f1_sigmaBInv d M N P ≪≫ xrs_f1_kappa_endC2 d M N P`; its IsCastIso is `IsCastIso.trans` of the landed facts `Cattrace.TwoDualizableData.xrs_f1_isCast_sigmaBInv`, `Cattrace.TwoDualizableData.xrs_f1_isCast_kappa_endC2` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells, Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1KappaCells): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_xrs_f1_sigmaBInv (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kR48Word0 d M N P = XrsFrameTransport.kL44Word0 d M N P := rfl

/-- **κ-square of the cast step `xrs_f1_sigmaBInv`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_xrs_f1_sigmaBInv (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xrs_f1_sigmaBInv d M N P ≪≫ xrs_f1_kappa_endC2 d M N P).hom ≫ (XrsFrameTransport.kL44C d M N P).hom = (XrsFrameTransport.kR48C d M N P).hom ≫ eqToHom (castEnd_xrs_f1_sigmaBInv d M N P) := by
  simp only [kR48C, kL44C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp ((IsCastIso.trans (Cattrace.TwoDualizableData.xrs_f1_isCast_sigmaBInv d M N P) (Cattrace.TwoDualizableData.xrs_f1_isCast_kappa_endC2 d M N P))) ((IsCast.id _))) (IsCast.comp ((IsCast.id _)) (IsCast.eqToHom _))


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
