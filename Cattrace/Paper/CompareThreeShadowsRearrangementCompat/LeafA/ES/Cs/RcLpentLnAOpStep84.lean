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
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep84` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR129` (κ of the word before) and `kR130` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLpentLnAOpStep84_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep84 d M N P) := by
  unfold rcLpentLnAOpStep84
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLpentLnAOpStep84 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR129Word3 d M N P = RcLSideALeaf.kR130Word2 d M N P := rfl

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('a transposition straddles the pair', 'tpRcLpentLnAOpStep84R1', 0, 13, 12); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcLpentLnAOpStep84_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR129Step2 d M N P).hom (RcLSideALeaf.kR130Step1 d M N P).hom := by
  unfold RcLSideALeaf.kR129Step2 RcLSideALeaf.kR130Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 12 (refine CastConj.whiskerLeft_congr rfl ?_)
  -- the straddle (sink version, `.symm` cells): the crossing `Xr` under the C2 pair, before the pair on the side and after it (as `Xt`) in κ(w)
  have hXr : IsCastIso (sinkBottomPast d.coevDual ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) := by kit_closure
  have hXt : IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) := by kit_closure
  have hfar := (show IsCastIso (srcBottomPast d.coev ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) by kit_closure).choose
  have chain := (CastConj.sinkBottomPast_comp_right d.coevDual (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))) hXt).symm.trans
    ((CastConj.sinkBottomPast_congr d.coevDual hfar).trans (CastConj.sinkBottomPast_comp_left d.coevDual ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))) (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) hXr))
  have core : CastConj ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))) ◁ ((sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm).hom) (((sinkBottomPast d.coevDual (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).symm).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) := by
    simpa only [Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Iso.symm_hom] using
      CastConj.inv (W := Bicategory.whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))) (sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) (e := Bicategory.whiskerRightIso (sinkBottomPast d.coevDual (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) chain
  exact CastConj.splice_chain _ _ rfl (CastConj.tlComp₂₂_whisker A core).symm

/-- **κ-square of the cast step `rcLpentLnAOpStep84`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep84 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep84 d M N P).hom ≫ (RcLSideALeaf.kR130C d M N P).hom = (RcLSideALeaf.kR129C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep84 d M N P) := by
  simp only [kR129C, kR130C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR129C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep84_isCast d M N P) (CastConj.cast_left (kR129Step1_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLpentLnAOpStep84_head1 d M N P) (kR130Step2_isCast d M N P)) (kR129Step3_isCast d M N P)))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
