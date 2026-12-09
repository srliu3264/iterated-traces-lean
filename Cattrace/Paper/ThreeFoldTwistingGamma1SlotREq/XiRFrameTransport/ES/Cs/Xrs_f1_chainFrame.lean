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
# xrs_frame_transport: the κ-square of the cast step `xrs_f1_chainFrame` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL43` (κ of the word before) and `kL44` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_f1_isCast_kappa_chain` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1KappaCells): cited, not restated. -/

/-- The end words of the two κ-runs are equal 1-cells: G3's κ-chain `xrs_f1_kappa_chain` (kL43 = gamma1JWord41's engine word, kL44 = gamma1S4Word55's; κ the identity on both). -/
theorem castEnd_xrs_f1_chainFrame (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL43Word0 d M N P = XrsFrameTransport.kL44Word0 d M N P := by
  have e := (xrs_f1_isCast_kappa_chain d M N P).choose
  simp only [kL43Word0, kL44Word0, gamma1JWord41, gamma1S4Word55, Category.assoc] at e ⊢
  exact e

/-- **κ-square of the cast step `xrs_f1_chainFrame`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_xrs_f1_chainFrame (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xrs_f1_kappa_chain d M N P).hom ≫ (XrsFrameTransport.kL44C d M N P).hom = (XrsFrameTransport.kL43C d M N P).hom ≫ eqToHom (castEnd_xrs_f1_chainFrame d M N P) := by
  simp only [kL43C, kL44C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.xrs_f1_isCast_kappa_chain d M N P) ((IsCast.id _))) (IsCast.comp ((IsCast.id _)) (IsCast.eqToHom _))


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
