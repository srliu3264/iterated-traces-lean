import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkPastSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep93` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR138` (κ of the word before) and `kR139` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLpentLnAOpStep93_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep93 d M N P) := by
  unfold rcLpentLnAOpStep93
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLpentLnAOpStep93 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR138Word9 d M N P = RcLSideALeaf.kR139Word8 d M N P := rfl

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('a transposition straddles the pair', 'tpRcLpentLnAOpStep93R1', 0, 16, 15); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcLpentLnAOpStep93_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR138Step2 d M N P).hom (RcLSideALeaf.kR139Step1 d M N P).hom := by
  unfold RcLSideALeaf.kR138Step2 RcLSideALeaf.kR139Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 15 (refine CastConj.whiskerLeft_congr rfl ?_)
  -- the straddle (sink version, `.symm` cells): the crossing `Xr` under the C2 pair, before the pair on the side and after it (as `Xt`) in κ(w)
  have hXr : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))) := by kit_closure
  have hXt : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))))) := by kit_closure
  have hfar := (show IsCastIso (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))) by kit_closure).choose
  have chain := (CastConj.sinkBottomPast_comp_right d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) hXt).symm.trans
    ((CastConj.sinkBottomPast_congr d.coevDual hfar).trans (CastConj.sinkBottomPast_comp_left d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) hXr))
  have core : CastConj ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ◁ ((sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))).symm).hom) (((sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))))) := by
    simpa only [Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Iso.symm_hom] using
      CastConj.inv (W := Bicategory.whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) (sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) (e := Bicategory.whiskerRightIso (sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))))) chain
  exact CastConj.splice_chain _ _ rfl core.symm

/-- **κ-square of the cast step `rcLpentLnAOpStep93`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep93 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep93 d M N P).hom ≫ (RcLSideALeaf.kR139C d M N P).hom = (RcLSideALeaf.kR138C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep93 d M N P) := by
  simp only [kR138C, kR139C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR138C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep93_isCast d M N P) (CastConj.cast_left (kR138Step1_isCast d M N P) (CastConj.comp (castSq_rcLpentLnAOpStep93_head1 d M N P) (CastConj.cast_left (kR138Step3_isCast d M N P) (CastConj.cast_left (kR138Step4_isCast d M N P) (CastConj.cast_left (kR138Step5_isCast d M N P) (CastConj.cast_left (kR138Step6_isCast d M N P) (CastConj.cast_left (kR138Step7_isCast d M N P) (CastConj.comp_left (kR139Step2_isCast d M N P) (CastConj.comp_left (kR139Step3_isCast d M N P) (CastConj.comp_left (kR139Step4_isCast d M N P) (CastConj.comp_left (kR139Step5_isCast d M N P) (CastConj.comp_left (kR139Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
