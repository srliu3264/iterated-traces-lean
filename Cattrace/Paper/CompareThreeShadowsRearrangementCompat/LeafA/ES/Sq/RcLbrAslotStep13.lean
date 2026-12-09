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

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLbrAslotStep13` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL47` (κ of the word before) and `kL48` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcLbrAslotStep13" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLbrAslotStep13) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLbrAslotStep13)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLbrAslotStep13)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLbrAslotStep13)
      | (apply Cattrace.CastConj.merge_W; cc_rcLbrAslotStep13)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLbrAslotStep13; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLbrAslotStep13; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLbrAslotStep13; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLbrAslotStep13; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLbrAslotStep13)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLbrAslotStep13)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLbrAslotStep13)
      | (apply Cattrace.CastConj.comp_right; cc_rcLbrAslotStep13))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Eb', 'E8')` on the same word, the two cells spelled differently (own-step route: 2 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem kapSq_rcLbrAslotStep13_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL47Step1 d M N P).hom (rcLbrAslotStep13 d M N P).hom := by
  simp only [kL47Step1, rcLbrAslotStep13, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLbrAslotStep13
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLbrAslotStep13`** (engine kind `whole`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrAslotStep13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep13 d M N P).hom ≫ (RcLSideALeaf.kL48C d M N P).hom = (RcLSideALeaf.kL47C d M N P).hom := by
  simp only [kL47C, kL48C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL47C d M N P).hom) ?_ ?_
  · exact CastConj.comp (kapSq_rcLbrAslotStep13_head1 d M N P) (CastConj.cast_left (kL47Step2_isCast d M N P) (CastConj.comp_left (kL48Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL47Step4_isCast d M N P) (CastConj.comp_left (kL48Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL48Step7_isCast d M N P) (IsCast.comp (kL48Step8_isCast d M N P) (IsCast.comp (kL48Step9_isCast d M N P) (IsCast.comp (kL48Step10_isCast d M N P) (kL48Step11_isCast d M N P)))))) (IsCast.comp (kL47Step8_isCast d M N P) (IsCast.comp (kL47Step9_isCast d M N P) (IsCast.comp (kL47Step10_isCast d M N P) (IsCast.comp (kL47Step11_isCast d M N P) (kL47Step12_isCast d M N P)))))))))))))
  · exact CastConj.refl _


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
