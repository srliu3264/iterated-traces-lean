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
# xrs_frame_transport: the κ-square of the Σ step `g1eRACarry46Step14` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL13` (κ of the word before) and `kL14` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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


/-- Σ_1: KIND-DIFF head — the same swap `('P', 'C5')` spelled by bricks of different kinds: κ(w) `blockInterchange`; the side (the walk's own step) `(esLU13 d M N P).symm`. Route: the brick relation (StarPartner / the slide cores `sinkTopEmptyPast_slide_core`, `sink_slide_step`, `star_top_src`) after peeling the common `whiskerLeft` layers, as W3 closed S5's Lcj1w7Step76 heads; not spelled by the emitter. -/
theorem kapSq_g1eRACarry46Step14_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL13Step2 d M N P).hom (g1eRACarry46Step14 d M N P).hom := by
  have e : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) := by
    have h := (show IsCastIso (sinkBottomPast d.ev (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) by kit_closure).choose
    have e' := congrArg (fun x => 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ x))))) h
    simpa only [id_tensorHom_comp] using e'
  unfold kL13Step2 g1eRACarry46Step14 g1eRACarry46U13
  simp only [Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- **κ-square of the Σ step `g1eRACarry46Step14`** (engine kind `None`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_g1eRACarry46Step14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step14 d M N P).hom ≫ (XrsFrameTransport.kL14C d M N P).hom = (XrsFrameTransport.kL13C d M N P).hom := by
  simp only [kL13C, kL14C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL13C d M N P).hom) ?_ ?_
  · exact CastConj.cast_left (kL13Step1_isCast d M N P) (CastConj.comp_right (kapSq_g1eRACarry46Step14_head1 d M N P) (kL14Step1_isCast d M N P))
  · exact CastConj.refl _


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
