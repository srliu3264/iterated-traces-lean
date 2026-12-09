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
# xrs_frame_transport: the κ-square of the Σ step `g1eRBCarry16Step15` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR15` (κ of the word before) and `kR16` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- Σ_1: the same swap `('P', 'C5')` on the same word, spelled differently — κ(w): `srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))))))`; the side: `(esRU7 d M N P).symm`. The two cells are cast-conjugate by the bricks' relation (unfold both; `cast_conj`, or the KIND-DIFF star lemmas when the bricks differ in kind); not spelled by the emitter. -/
theorem kapSq_g1eRBCarry16Step15_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kR15Step1 d M N P).hom (g1eRBCarry16Step15 d M N P).hom := by
  unfold XrsFrameTransport.kR15Step1 g1eRBCarry16Step15 g1eRBCarry16U7
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  exact CastConj.refl _

/-- **κ-square of the Σ step `g1eRBCarry16Step15`** (engine kind `None`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_g1eRBCarry16Step15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRBCarry16Step15 d M N P).hom ≫ (XrsFrameTransport.kR16C d M N P).hom = (XrsFrameTransport.kR15C d M N P).hom := by
  simp only [kR15C, kR16C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR15C d M N P).hom) ?_ ?_
  · exact CastConj.comp (kapSq_g1eRBCarry16Step15_head1 d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))
  · exact CastConj.refl _


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
