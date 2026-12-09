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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRg1rAOpStep53` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL52` (κ of the word before) and `kL53` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcRg1rAOpStep53_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rAOpStep53 d M N P) := by
  unfold rcRg1rAOpStep53
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcRg1rAOpStep53MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL52Word3 d M N P

/-- The word after step 1: `Cc, E8, Eb, C1, M, N, P, beta1, s8a, Z, s8b, jEb, C7, Ca, Ed, C2`. -/
abbrev ceRcRg1rAOpStep53MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (pentRZ0 d ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 1: (B5) the slot `Z` across `s8a` (its pair crossing `ccA*`). -/
noncomputable def ceRcRg1rAOpStep53MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcRg1rAOpStep53MAWord0 d M N P ≅ ceRcRg1rAOpStep53MAWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((Iso.refl _ ≪⊗≫ slotAcrossCrossW d.dual (pentRZ0 d) (d.dual ⊗ A) ≪⊗≫ Iso.refl _))))) _ ≪≫ α_ _ _ _)))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcRg1rAOpStep53MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcRg1rAOpStep53MAStep1 d M N P) := by
  unfold ceRcRg1rAOpStep53MAStep1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcRg1rAOpStep53 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kL52Word3 d M N P = RcRSideALeaf.kL53Word3 d M N P := by
  have e := (ceRcRg1rAOpStep53MAStep1_isCast d M N P).choose
  simp only [ceRcRg1rAOpStep53MAWord0, ceRcRg1rAOpStep53MAWord1, kL52Word3, kL53Word3, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not disjoint', 's8a', 'Z'); two-leg: two-leg bridge impossible either way: ('not disjoint', 'Z', 's8a'); hex: hex two-leg impossible either way: hex split: the split word differs from A beyond re-as). -/
theorem castSq_rcRg1rAOpStep53_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL52Step1 d M N P).hom (RcRSideALeaf.kL53Step1 d M N P).hom := by
  unfold kL52Step1 kL53Step1
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.splice_of_whiskered ((CastConj.refl _).whiskerRight_congr ?_)
  have e := congrArg (𝟙 A ⊗ₘ ·) (congrArg (𝟙 d.dual ⊗ₘ ·) (congrArg (𝟙 A ⊗ₘ ·) (slotAcrossCrossW_src_eq_tgt d.dual (pentRZ0 d) (d.dual ⊗ A))))
  simp only [id_tensorHom_comp, Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not disjoint', 's8a', 'Z'); two-leg: two-leg bridge impossible either way: ('not disjoint', 'Z', 's8a'); hex: hex two-leg impossible either way: hex split: the split word differs from A beyond re-as). -/
theorem castSq_rcRg1rAOpStep53_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL52Step2 d M N P).hom (RcRSideALeaf.kL53Step2 d M N P).hom := by
  unfold kL52Step2 kL53Step2
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.refl _)
  have e := congrArg (𝟙 A ⊗ₘ ·) (congrArg (𝟙 d.dual ⊗ₘ ·) (congrArg (𝟙 A ⊗ₘ ·) (slotAcrossCrossW_src_eq_tgt d.dual (pentRZ0 d) (d.dual ⊗ A))))
  simp only [id_tensorHom_comp, Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (('not disjoint', 's8a', 'Z'); two-leg: two-leg bridge impossible either way: ('not disjoint', 'Z', 's8a'); hex: hex two-leg impossible either way: hex split: the split word differs from A beyond re-as). -/
theorem castSq_rcRg1rAOpStep53_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL52Step3 d M N P).hom (RcRSideALeaf.kL53Step3 d M N P).hom := by
  unfold kL52Step3 kL53Step3
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 3 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.refl _)
  have e := congrArg (𝟙 A ⊗ₘ ·) (congrArg (𝟙 d.dual ⊗ₘ ·) (congrArg (𝟙 A ⊗ₘ ·) (slotAcrossCrossW_src_eq_tgt d.dual (pentRZ0 d) (d.dual ⊗ A))))
  simp only [id_tensorHom_comp, Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- **κ-square of the cast step `rcRg1rAOpStep53`** (engine kind `None`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRg1rAOpStep53 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep53 d M N P).hom ≫ (RcRSideALeaf.kL53C d M N P).hom = (RcRSideALeaf.kL52C d M N P).hom ≫ eqToHom (castEnd_rcRg1rAOpStep53 d M N P) := by
  simp only [kL52C, kL53C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL52C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRg1rAOpStep53_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep53_head1 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep53_head2 d M N P) (castSq_rcRg1rAOpStep53_head3 d M N P)))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
