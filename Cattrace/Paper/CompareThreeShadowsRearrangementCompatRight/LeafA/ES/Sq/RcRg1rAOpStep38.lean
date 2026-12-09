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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# rcR_sideA_leaf: the κ-square of the Σ step `rcRg1rAOpStep38` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL37` (κ of the word before) and `kL38` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcRg1rAOpStep38" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcRg1rAOpStep38) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcRg1rAOpStep38)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep38)
      | (apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep38)
      | (apply Cattrace.CastConj.merge_W; cc_rcRg1rAOpStep38)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcRg1rAOpStep38; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcRg1rAOpStep38; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcRg1rAOpStep38; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcRg1rAOpStep38; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcRg1rAOpStep38)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcRg1rAOpStep38)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcRg1rAOpStep38)
      | (apply Cattrace.CastConj.comp_right; cc_rcRg1rAOpStep38))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('Ey', 'N')` on the same word, the two cells spelled differently (own-step route: 8 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_rcRg1rAOpStep38_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcRg1rAOpStep38 d M N P).hom (RcRSideALeaf.kL38Step1 d M N P).inv := by
  simp only [rcRg1rAOpStep38, kL38Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 8 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcRg1rAOpStep38
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcRg1rAOpStep38`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcRg1rAOpStep38 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep38 d M N P).hom ≫ (RcRSideALeaf.kL38C d M N P).hom = (RcRSideALeaf.kL37C d M N P).hom := by
  simp only [kL37C, kL38C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kL37C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_rcRg1rAOpStep38_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL37Step2_isCast d M N P) (CastConj.cast_left (kL37Step3_isCast d M N P) (CastConj.comp_left (kL38Step3_isCast d M N P) (CastConj.comp_left (kL38Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL37Step9_isCast d M N P) (CastConj.cast_left (kL37Step10_isCast d M N P) (CastConj.comp_left (kL38Step10_isCast d M N P) (CastConj.comp_left (kL38Step11_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL37Step14_isCast d M N P) (CastConj.cast_left (kL37Step15_isCast d M N P) (CastConj.comp_left (kL38Step15_isCast d M N P) (CastConj.comp_left (kL38Step16_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL37Step17_isCast d M N P) (CastConj.cast_left (kL37Step18_isCast d M N P) (CastConj.comp_left (kL38Step18_isCast d M N P) (CastConj.comp_left (kL38Step19_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL37Step20_isCast d M N P) (CastConj.cast_left (kL37Step21_isCast d M N P) (CastConj.comp_left (kL38Step21_isCast d M N P) (CastConj.comp_left (kL38Step22_isCast d M N P) (CastConj.refl _))))))))))))))))))))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
