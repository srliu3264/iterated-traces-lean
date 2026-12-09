import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep24` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR23` (κ of the word before) and `kR24` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

syntax "cc_rcRblockSwapOpStep24" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcRblockSwapOpStep24) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcRblockSwapOpStep24)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcRblockSwapOpStep24)
      | (apply Cattrace.CastConj.merge_θ; cc_rcRblockSwapOpStep24)
      | (apply Cattrace.CastConj.merge_W; cc_rcRblockSwapOpStep24)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcRblockSwapOpStep24; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcRblockSwapOpStep24; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcRblockSwapOpStep24; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcRblockSwapOpStep24; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcRblockSwapOpStep24)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcRblockSwapOpStep24)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcRblockSwapOpStep24)
      | (apply Cattrace.CastConj.comp_right; cc_rcRblockSwapOpStep24))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('C1', 'Cc')` on the same word, the two cells spelled differently (own-step route: 5 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem kapSq_rcRblockSwapOpStep24_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kR23Step1 d M N P).hom (rcRblockSwapOpStep24 d M N P).hom := by
  simp only [kR23Step1, rcRblockSwapOpStep24, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcRblockSwapOpStep24
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcRblockSwapOpStep24`** (engine kind `whole`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep24 d M N P).hom ≫ (RcRSideALeaf.kR24C d M N P).hom = (RcRSideALeaf.kR23C d M N P).hom := by
  simp only [kR23C, kR24C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR23C d M N P).hom) ?_ ?_
  · exact CastConj.comp (kapSq_rcRblockSwapOpStep24_head1 d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR23Step5_isCast d M N P) (CastConj.comp_left (kR24Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR23Step9_isCast d M N P) (CastConj.comp_left (kR24Step8_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR23Step15_isCast d M N P) (CastConj.comp_left (kR24Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR23Step25_isCast d M N P) (CastConj.comp_left (kR24Step24_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR23Step27_isCast d M N P) (CastConj.comp_left (kR24Step26_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
