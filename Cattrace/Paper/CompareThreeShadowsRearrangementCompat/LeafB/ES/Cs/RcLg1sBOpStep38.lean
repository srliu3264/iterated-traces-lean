import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SlotCastLetters
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SlotStraddle
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts5

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep38` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR37` (κ of the word before) and `kR38` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.rcL_cG1sB_O38` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts5): cited, not restated. -/

/-- The end bridge failed: replayed=False; transpose: ('not disjoint', 'P', 'G2b'); minbridge: ('slot_across shape', [4], [5], [1, 2, 4, 5, 3, 9, 8, 10]); two-leg: two-leg bridge impossible either way: ('not disjoint', 'P', 'G2b'); braid legs: block: braid legs (block): the normal forms differ; gather: ('not disjoint', 'P', ' -/
theorem castEnd_rcLg1sBOpStep38 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR37Word6 d M N P = RcLSideBLeaf.kR38Word5 d M N P := by
  simp only [RcLSideBLeaf.kR37Word6, RcLSideBLeaf.kR38Word5, Category.assoc]
  rw [reassoc_of% (wl_swap A (wl_swap d.dual (crossLetter_box_snd d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) P))),
    reassoc_of% (wl_swap A (wl_swap d.dual (slotConjCancel_flat_bFSb d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.ev d.evDual)))]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not disjoint', 'G2b', 'Z'); two-leg: two-leg bridge impossible either way: ('not disjoint', 'Z', 'G2b'); hex: hex two-leg impossible either way: hex split: the split word differs from A beyond re-as). -/
theorem castSq_rcLg1sBOpStep38_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR37Step2 d M N P).hom (RcLSideBLeaf.kR38Step1 d M N P).hom := by
  unfold RcLSideBLeaf.kR37Step2 RcLSideBLeaf.kR38Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  have core := (castConj_tlComp₂₂_lift_straddle A (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) (tlComp₂₂ d.dual (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm) (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))
      (e := (tlComp₂₂ d.dual (slotPast (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm)) (castConj_tlComp₂₂_lift_straddle d.dual ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))
      (e := (slotPast (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm) (castConj_slotPast_inv_straddle d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))
  have hcc : ∀ {T : B} (S : _ ⟶ T), (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ S = S := by
    intro T S; rw [← Category.assoc, ← id_tensorHom_comp, ← id_tensorHom_comp, crossLetter_cancel, id_tensorHom_id, id_tensorHom_id, Category.id_comp]
  refine CastConj.trans ((CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))).whiskerLeft _) ?_
  refine CastConj.of_both (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))) ?_
  refine CastConj.of_both (core.whiskerRight _) ?_
  refine CastConj.trans ?_ (CastConj.of_both (rcL_castConj_whisker_assoc _ _ _) (CastConj.refl _))
  refine CastConj.trans ?_ ((CastConj.of_both (rcL_castConj_whiskerRight_whiskerRight _ _ _) (CastConj.refl _)).whiskerLeft _)
  exact CastConj.whiskerLeft_congr rfl ((CastConj.refl _).whiskerRight_congr (hcc _))

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not disjoint', 'G2b', 'Z'); two-leg: two-leg bridge impossible either way: ('not disjoint', 'Z', 'G2b'); hex: hex two-leg impossible either way: hex split: the split word differs from A beyond re-as). -/
theorem castSq_rcLg1sBOpStep38_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR37Step5 d M N P).hom (RcLSideBLeaf.kR38Step5 d M N P).hom := by
  unfold RcLSideBLeaf.kR37Step5 RcLSideBLeaf.kR38Step5
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.refl _)
  simp only [Category.assoc]
  exact wl_swap A (wl_swap d.dual (slotConjCancel_flat_bFSb d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.ev d.evDual))

/-- **κ-square of the cast step `rcLg1sBOpStep38`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep38 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep38 d M N P).hom ≫ (RcLSideBLeaf.kR38C d M N P).hom = (RcLSideBLeaf.kR37C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep38 d M N P) := by
  simp only [kR37C, kR38C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR37C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.rcL_cG1sB_O38 d M N P) (CastConj.cast_left (kR37Step1_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep38_head1 d M N P) (CastConj.cast_left (kR37Step3_isCast d M N P) (CastConj.cast_left (kR37Step4_isCast d M N P) (CastConj.comp_left (kR38Step2_isCast d M N P) (CastConj.comp_left (kR38Step3_isCast d M N P) (CastConj.comp_left (kR38Step4_isCast d M N P) (CastConj.cast_right (castSq_rcLg1sBOpStep38_head2 d M N P) (kR37Step6_isCast d M N P)))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
