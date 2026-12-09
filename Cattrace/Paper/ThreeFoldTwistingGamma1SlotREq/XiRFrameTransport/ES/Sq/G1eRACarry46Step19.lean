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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# xrs_frame_transport: the κ-square of the Σ step `g1eRACarry46Step19` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL18` (κ of the word before) and `kL19` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The Σ-sequences differ: κ(w) [('M', 'C5')], the side [('Eb', 'M'), ('M', 'Eb'), ('M', 'C5')]. -/
@[reassoc]
theorem kapSq_g1eRACarry46Step19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step19 d M N P).hom ≫ (XrsFrameTransport.kL19C d M N P).hom = (XrsFrameTransport.kL18C d M N P).hom := by
  -- CANCEL(1) then SAME: κ(w′) re-spells `E6, jEb` by the cast `kL19Step1` (depth 9), undoes the step's swap `M, Eb` by `kL19Step2` (depth 4, the
  -- same cell text as `g1eRACarry46U18`), carries `Eb` before `beta1` (`kL19Step3`, cast) and swaps `C5` past `M` (`kL19Step4`); κ(w) = two casts
  -- (`kL18Step1`, `kL18Step2`) and the same `C5` past `M` (`kL18Step3`, the same cell on the same word). So `s ≫ kL19Step1 ≫ kL19Step2` is a cast
  -- (`IsCast.of_cancel` from `CastConj s.hom (kL19Step2).inv`: equal 1-cells in the tail, letters 9, 10, by the brick of `kL19Step1`), and both
  -- sides are conjugate to κ(w) itself (`square_of_castConj`).
  have bE : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hE := CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A
    (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A bE.choose.symm))))
  have hc : CastConj (g1eRACarry46Step19 d M N P).hom (XrsFrameTransport.kL19Step2 d M N P).inv := by
    simp only [g1eRACarry46Step19, g1eRACarry46U18, XrsFrameTransport.kL19Step2, Iso.symm_hom, Bicategory.whiskerLeftIso_inv, Iso.trans_inv,
      Iso.symm_inv, Bicategory.whiskerRightIso_inv, Category.assoc]
    iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
    exact CastConj.splice_eq_left (by rw [CastConj.comp_comp_congr_tail hE]) (CastConj.refl _)
  have hC : IsCast ((g1eRACarry46Step19 d M N P).hom ≫ (XrsFrameTransport.kL19Step1 d M N P).hom ≫ (XrsFrameTransport.kL19Step2 d M N P).hom) :=
    IsCast.of_cancel hc (kL19Step1_isCast d M N P)
  have h3 : CastConj (XrsFrameTransport.kL18Step3 d M N P).hom (XrsFrameTransport.kL19Step4 d M N P).hom := by
    simp only [XrsFrameTransport.kL18Step3, XrsFrameTransport.kL19Step4]
    exact CastConj.refl _
  simp only [XrsFrameTransport.kL18C, XrsFrameTransport.kL19C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (XrsFrameTransport.kL18Step1 d M N P).hom ≫ (XrsFrameTransport.kL18Step2 d M N P).hom ≫
    (XrsFrameTransport.kL18Step3 d M N P).hom) ?_ (CastConj.refl _)
  refine CastConj.of_eq (CastConj.comp_left hC (CastConj.cast_left (kL18Step1_isCast d M N P) (CastConj.cast_left (kL18Step2_isCast d M N P)
    (CastConj.comp_left (kL19Step3_isCast d M N P) h3)))) ?_
  simp only [Category.assoc]


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
