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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts4

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep35` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR34` (κ of the word before) and `kR35` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.rcL_cG1sB_O35` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts4): cited, not restated. -/

/-- The end bridge failed: replayed=False; transpose: ('not the same events', ['Cc', 'C1', 'Eb', 'C5', 'M', 'N', 'G1', 'b4', 'b', 'Z', 'P', 'bp'; minbridge: genuine blocks differ after un-jumping: [((3,), (4, 5)), ((4,), (5,)), ((4,), (5,)), ((4,); two-leg: two-leg bridge impossible either way: no engine jump creates the cros -/
theorem castEnd_rcLg1sBOpStep35 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR34Word13 d M N P = RcLSideBLeaf.kR35Word10 d M N P := by
  simp only [RcLSideBLeaf.kR34Word13, RcLSideBLeaf.kR35Word10, Category.assoc]
  rw [reassoc_of% (wl_swap A (wl_swap d.dual (wl_swap A (crossLetter_box_snd d.dual A (d.dual ⊗ (d.dual ⊗ A)) P)))),
    reassoc_of% (wl_fuse3 A (wl_fuse3 d.dual (wl_fuse3 A (slotConj_flat_FS A d.dual (d.dual ⊗ (d.dual ⊗ A)) d.ev d.evDual))))]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'Eb', 'C5', 'M', 'G1', 'b4', 'b', 'Z', 'N', 'bp', 'b5', 'G2a', 'G2b', 'Ed', 'P', 'C; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sBOpStep35_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR34Step5 d M N P).hom (RcLSideBLeaf.kR35Step4 d M N P).hom := by
  unfold RcLSideBLeaf.kR34Step5 RcLSideBLeaf.kR35Step4
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  have core := (castConj_tlComp₂₂_lift_straddle A (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) (tlComp₂₂ d.dual (tlComp₂₂ A (slotPast (d.ev ≫ d.evDual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm)) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))
      (e := (tlComp₂₂ d.dual (tlComp₂₂ A (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm))) (castConj_tlComp₂₂_lift_straddle d.dual (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) (tlComp₂₂ A (slotPast (d.ev ≫ d.evDual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm) (𝟙 A ⊗ₘ ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))
      (e := (tlComp₂₂ A (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm)) (castConj_tlComp₂₂_lift_straddle A ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)) ≫ (braid A d.dual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))) (slotPast (d.ev ≫ d.evDual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm ((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))
      (e := (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm) (castConj_slotPast_inv_straddle A d.dual (d.dual ⊗ (d.dual ⊗ A)) (d.dual ⊗ (d.dual ⊗ A)) (d.ev ≫ d.evDual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))
  refine CastConj.trans (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))) ?_
  refine CastConj.of_both ?_ (core.whiskerRight _)
  refine CastConj.of_both ?_ ((CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))).whiskerLeft _)
  exact (rcL_castConj_whisker_assoc _ _ _).trans ((rcL_castConj_whiskerRight_whiskerRight _ _ _).whiskerLeft _)

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'Eb', 'C5', 'M', 'N', 'G1', 'b4', 'b', 'Z', 'bp', 'b5', 'G2a', 'G2b', 'Ed', 'P', 'C; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sBOpStep35_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR34Step9 d M N P).hom (RcLSideBLeaf.kR35Step7 d M N P).hom := by
  unfold RcLSideBLeaf.kR34Step9 RcLSideBLeaf.kR35Step7
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.refl _)
  simp only [Category.assoc]
  rw [reassoc_of% (wl_fuse3 A (wl_fuse3 d.dual (wl_fuse3 A (slotConj_flat_FS A d.dual (d.dual ⊗ (d.dual ⊗ A)) d.ev d.evDual))))]

/-- **κ-square of the cast step `rcLg1sBOpStep35`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep35 d M N P).hom ≫ (RcLSideBLeaf.kR35C d M N P).hom = (RcLSideBLeaf.kR34C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep35 d M N P) := by
  simp only [kR34C, kR35C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR34C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.rcL_cG1sB_O35 d M N P) (CastConj.cast_left (kR34Step1_isCast d M N P) (CastConj.cast_left (kR34Step2_isCast d M N P) (CastConj.cast_left (kR34Step3_isCast d M N P) (CastConj.cast_left (kR34Step4_isCast d M N P) (CastConj.comp_left (kR35Step1_isCast d M N P) (CastConj.comp_left (kR35Step2_isCast d M N P) (CastConj.comp_left (kR35Step3_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep35_head1 d M N P) (CastConj.cast_left (kR34Step6_isCast d M N P) (CastConj.cast_left (kR34Step7_isCast d M N P) (CastConj.cast_left (kR34Step8_isCast d M N P) (CastConj.comp_left (kR35Step5_isCast d M N P) (CastConj.comp_left (kR35Step6_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLg1sBOpStep35_head2 d M N P) (IsCast.comp (kR35Step8_isCast d M N P) (IsCast.comp (kR35Step9_isCast d M N P) (kR35Step10_isCast d M N P)))) (IsCast.comp (kR34Step10_isCast d M N P) (IsCast.comp (kR34Step11_isCast d M N P) (IsCast.comp (kR34Step12_isCast d M N P) (kR34Step13_isCast d M N P))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
