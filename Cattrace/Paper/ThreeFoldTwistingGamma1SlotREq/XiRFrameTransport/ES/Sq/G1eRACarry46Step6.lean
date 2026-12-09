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

/-!
# xrs_frame_transport: the κ-square of the Σ step `g1eRACarry46Step6` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL5` (κ of the word before) and `kL6` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The Σ-sequences differ: κ(w) [], the side [('Ca', 'Ed'), ('Ed', 'Ca')]. -/
@[reassoc]
theorem kapSq_g1eRACarry46Step6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step6 d M N P).hom ≫ (XrsFrameTransport.kL6C d M N P).hom = (XrsFrameTransport.kL5C d M N P).hom := by
  -- CANCEL(1): κ(w′) re-spells `C5, s8a` by the cast `kL6Step1` and then undoes the step's swap `Ed, Ca` by `kL6Step2`; κ(w) is the same cast alone.
  -- The step and κ(w′)'s swap back are the same cell `tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.coevDual _)))` under 15 whiskers,
  -- differing only in letters 8, 9 (the cast's two letters, equal 1-cells by the brick `srcBottomPast d.coev _`): `CastConj s.hom (kL6Step2).inv`,
  -- so `s ≫ kL6Step1 ≫ kL6Step2` is a cast (`IsCast.of_cancel`), as is `kL5Step1`; two casts between the same 1-cells agree (`IsCast.ext`).
  have bC1 : IsCastIso (srcBottomPast d.coev ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫
      ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) := by
    kit_closure
  have hP := CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A bC1.choose))
  have hc : CastConj (g1eRACarry46Step6 d M N P).hom (XrsFrameTransport.kL6Step2 d M N P).inv := by
    simp only [g1eRACarry46Step6, g1eRACarry46U6, XrsFrameTransport.kL6Step2, Iso.symm_hom, Bicategory.whiskerLeftIso_inv, Iso.trans_inv,
      Iso.symm_inv, Bicategory.whiskerRightIso_inv]
    iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
    refine CastConj.merge_W ?_
    refine CastConj.merge_θ ?_
    exact CastConj.whiskerLeft_congr hP (CastConj.refl _)
  simp only [XrsFrameTransport.kL5C, XrsFrameTransport.kL6C, Iso.trans_hom]
  exact IsCast.ext (by simpa only [Category.assoc] using IsCast.of_cancel hc (kL6Step1_isCast d M N P)) (kL5Step1_isCast d M N P)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
