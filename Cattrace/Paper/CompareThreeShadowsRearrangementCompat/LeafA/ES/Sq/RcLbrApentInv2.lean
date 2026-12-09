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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLbrApentInv2` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL124` (κ of the word before) and `kL125` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcLbrApentInv2" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLbrApentInv2) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLbrApentInv2)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLbrApentInv2)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLbrApentInv2)
      | (apply Cattrace.CastConj.merge_W; cc_rcLbrApentInv2)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLbrApentInv2; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLbrApentInv2; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLbrApentInv2; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLbrApentInv2; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLbrApentInv2)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLbrApentInv2)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLbrApentInv2)
      | (apply Cattrace.CastConj.comp_right; cc_rcLbrApentInv2))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('C5', 'Ed')` on the same word, the two cells spelled differently (own-step route: 20 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_rcLbrApentInv2_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj ((rcLbrApentStep2 d M N P).symm).hom (RcLSideALeaf.kL125Step1 d M N P).inv := by
  simp only [rcLbrApentStep2, kL125Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 20 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLbrApentInv2
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLbrApentInv2`** (engine kind `whole`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcLbrApentInv2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcLbrApentStep2 d M N P).symm).hom ≫ (RcLSideALeaf.kL125C d M N P).hom = (RcLSideALeaf.kL124C d M N P).hom := by
  simp only [kL124C, kL125C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kL124C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_rcLbrApentInv2_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL124Step2_isCast d M N P) (CastConj.cast_left (kL124Step3_isCast d M N P) (CastConj.cast_left (kL124Step4_isCast d M N P) (CastConj.cast_left (kL124Step5_isCast d M N P) (CastConj.cast_left (kL124Step6_isCast d M N P) (CastConj.cast_left (kL124Step7_isCast d M N P) (CastConj.cast_left (kL124Step8_isCast d M N P) (CastConj.cast_left (kL124Step9_isCast d M N P) (CastConj.cast_left (kL124Step10_isCast d M N P) (CastConj.cast_left (kL124Step11_isCast d M N P) (CastConj.cast_left (kL124Step12_isCast d M N P) (CastConj.cast_left (kL124Step13_isCast d M N P) (CastConj.comp_left (kL125Step3_isCast d M N P) (CastConj.comp_left (kL125Step4_isCast d M N P) (CastConj.comp_left (kL125Step5_isCast d M N P) (CastConj.comp_left (kL125Step6_isCast d M N P) (CastConj.comp_left (kL125Step7_isCast d M N P) (CastConj.comp_left (kL125Step8_isCast d M N P) (CastConj.comp_left (kL125Step9_isCast d M N P) (CastConj.comp_left (kL125Step10_isCast d M N P) (CastConj.comp_left (kL125Step11_isCast d M N P) (CastConj.comp_left (kL125Step12_isCast d M N P) (CastConj.comp_left (kL125Step13_isCast d M N P) (CastConj.comp_left (kL125Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
