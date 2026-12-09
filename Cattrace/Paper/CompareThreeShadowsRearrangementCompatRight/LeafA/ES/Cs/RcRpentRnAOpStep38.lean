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
# rcR_sideA_leaf: the κ-square of the cast step `rcRpentRnAOpStep38` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR83` (κ of the word before) and `kR84` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcRpentRnAOpStep38_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRpentRnAOpStep38 d M N P) := by
  unfold rcRpentRnAOpStep38
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRpentRnAOpStep38 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR83Word26 d M N P = RcRSideALeaf.kR84Word25 d M N P := rfl

syntax "cc_rcRpentRnAOpStep38" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcRpentRnAOpStep38) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcRpentRnAOpStep38)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcRpentRnAOpStep38)
      | (apply Cattrace.CastConj.merge_θ; cc_rcRpentRnAOpStep38)
      | (apply Cattrace.CastConj.merge_W; cc_rcRpentRnAOpStep38)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcRpentRnAOpStep38; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcRpentRnAOpStep38; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcRpentRnAOpStep38; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcRpentRnAOpStep38; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcRpentRnAOpStep38)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcRpentRnAOpStep38)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcRpentRnAOpStep38)
      | (apply Cattrace.CastConj.comp_right; cc_rcRpentRnAOpStep38))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('C7', 'C1')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 4 common layers peeled). -/
theorem castSq_rcRpentRnAOpStep38_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kR83Step1 d M N P).hom (RcRSideALeaf.kR84Step1 d M N P).hom := by
  have bR11 : IsCastIso (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (braid A d.dual) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR11.choose)]
  simp only [kR83Step1, kR84Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRpentRnAOpStep38
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcRpentRnAOpStep38`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRpentRnAOpStep38 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep38 d M N P).hom ≫ (RcRSideALeaf.kR84C d M N P).hom = (RcRSideALeaf.kR83C d M N P).hom ≫ eqToHom (castEnd_rcRpentRnAOpStep38 d M N P) := by
  simp only [kR83C, kR84C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR83C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRpentRnAOpStep38_isCast d M N P) (CastConj.comp (castSq_rcRpentRnAOpStep38_head1 d M N P) (CastConj.cast_left (kR83Step2_isCast d M N P) (CastConj.cast_left (kR83Step3_isCast d M N P) (CastConj.comp_left (kR84Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR83Step6_isCast d M N P) (CastConj.cast_left (kR83Step7_isCast d M N P) (CastConj.cast_left (kR83Step8_isCast d M N P) (CastConj.comp_left (kR84Step5_isCast d M N P) (CastConj.comp_left (kR84Step6_isCast d M N P) (CastConj.comp_left (kR84Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR83Step12_isCast d M N P) (CastConj.cast_left (kR83Step13_isCast d M N P) (CastConj.cast_left (kR83Step14_isCast d M N P) (CastConj.comp_left (kR84Step11_isCast d M N P) (CastConj.comp_left (kR84Step12_isCast d M N P) (CastConj.comp_left (kR84Step13_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR83Step16_isCast d M N P) (CastConj.comp_left (kR84Step15_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR83Step18_isCast d M N P) (CastConj.comp_left (kR84Step17_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR83Step20_isCast d M N P) (CastConj.cast_left (kR83Step21_isCast d M N P) (CastConj.cast_left (kR83Step22_isCast d M N P) (CastConj.cast_left (kR83Step23_isCast d M N P) (CastConj.comp_left (kR84Step19_isCast d M N P) (CastConj.comp_left (kR84Step20_isCast d M N P) (CastConj.comp_left (kR84Step21_isCast d M N P) (CastConj.comp_left (kR84Step22_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR83Step25_isCast d M N P) (CastConj.comp_left (kR84Step24_isCast d M N P) (CastConj.refl _))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
