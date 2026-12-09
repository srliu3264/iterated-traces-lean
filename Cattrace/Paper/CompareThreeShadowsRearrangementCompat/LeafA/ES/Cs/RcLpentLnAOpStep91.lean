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
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep91` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR136` (κ of the word before) and `kR137` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLpentLnAOpStep91_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep91 d M N P) := by
  unfold rcLpentLnAOpStep91
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLpentLnAOpStep91 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR136Word9 d M N P = RcLSideALeaf.kR137Word8 d M N P := rfl

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('a transposition straddles the pair', 'tpRcLpentLnAOpStep91R1', 0, 15, 14); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcLpentLnAOpStep91_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR136Step2 d M N P).hom (RcLSideALeaf.kR137Step1 d M N P).hom := by
  unfold RcLSideALeaf.kR136Step2 RcLSideALeaf.kR137Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 14 (refine CastConj.whiskerLeft_congr rfl ?_)
  -- the straddle (sink version, `.symm` cells): the crossing `Xr` under the C2 pair, before the pair on the side and after it (as `Xt`) in κ(w)
  have hXr : IsCastIso (sinkBottomPast d.coevDual ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) := by kit_closure
  have hXt : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) := by kit_closure
  have hfar := (show IsCastIso (srcBottomPast d.coev ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) by kit_closure).choose
  have chain := (CastConj.sinkBottomPast_comp_right d.coevDual (lunitInv (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) hXt).symm.trans
    ((CastConj.sinkBottomPast_congr d.coevDual hfar).trans (CastConj.sinkBottomPast_comp_left d.coevDual ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) hXr))
  have core : CastConj ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm).hom) (((sinkBottomPast d.coevDual (lunitInv (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))).symm).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) := by
    simpa only [Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Iso.symm_hom] using
      CastConj.inv (W := Bicategory.whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) (sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) (e := Bicategory.whiskerRightIso (sinkBottomPast d.coevDual (lunitInv (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) chain
  exact CastConj.splice_chain _ _ rfl core.symm

/-- **κ-square of the cast step `rcLpentLnAOpStep91`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep91 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep91 d M N P).hom ≫ (RcLSideALeaf.kR137C d M N P).hom = (RcLSideALeaf.kR136C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep91 d M N P) := by
  simp only [kR136C, kR137C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR136C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep91_isCast d M N P) (CastConj.cast_left (kR136Step1_isCast d M N P) (CastConj.comp (castSq_rcLpentLnAOpStep91_head1 d M N P) (CastConj.cast_left (kR136Step3_isCast d M N P) (CastConj.cast_left (kR136Step4_isCast d M N P) (CastConj.cast_left (kR136Step5_isCast d M N P) (CastConj.cast_left (kR136Step6_isCast d M N P) (CastConj.cast_left (kR136Step7_isCast d M N P) (CastConj.comp_left (kR137Step2_isCast d M N P) (CastConj.comp_left (kR137Step3_isCast d M N P) (CastConj.comp_left (kR137Step4_isCast d M N P) (CastConj.comp_left (kR137Step5_isCast d M N P) (CastConj.comp_left (kR137Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
