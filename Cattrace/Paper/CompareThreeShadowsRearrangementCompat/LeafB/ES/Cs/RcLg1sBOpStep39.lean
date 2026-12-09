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
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep39` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR38` (κ of the word before) and `kR39` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.rcL_cG1sB_O39` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts5): cited, not restated. -/

/-- The end bridge failed: replayed=False; transpose: no engine move creates the crossing b ((5,), (4,)) on ['Cc', 'C1', 'Eb', 'C5', 'M', 'N', '; minbridge: genuine blocks differ after un-jumping: [((3,), (4, 5)), ((4,), (5,)), ((8,), (9,))] vs [(; two-leg: two-leg bridge impossible either way: no engine move creates the cros -/
theorem castEnd_rcLg1sBOpStep39 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR38Word5 d M N P = RcLSideBLeaf.kR39Word8 d M N P := by
  simp only [RcLSideBLeaf.kR38Word5, RcLSideBLeaf.kR39Word8, Category.assoc]
  rw [reassoc_of% (wl_swap A (wl_swap d.dual (crossLetter_box_snd d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) P))),
    reassoc_of% (wl_fuse3 A (wl_fuse3 d.dual (slotConj_flat_FS A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.ev d.evDual)))]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'Eb', 'C5', 'M', 'G1', 'G2a', 'G2b', 'b', 'Z', 'N', 'bp', 'Ed', 'P', 'C2', 'E6', 'C; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcLg1sBOpStep39_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR38Step1 d M N P).hom (RcLSideBLeaf.kR39Step2 d M N P).hom := by
  unfold RcLSideBLeaf.kR38Step1 RcLSideBLeaf.kR39Step2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  have core := (castConj_tlComp₂₂_lift_straddle A (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) (tlComp₂₂ d.dual (slotPast (d.ev ≫ d.evDual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm) (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))
      (e := (tlComp₂₂ d.dual (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm)) (castConj_tlComp₂₂_lift_straddle d.dual ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) (slotPast (d.ev ≫ d.evDual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))
      (e := (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm) (castConj_slotPast_inv_straddle A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) (d.ev ≫ d.evDual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))
  refine CastConj.trans ((CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))).whiskerLeft _) ?_
  refine CastConj.trans (CastConj.of_both ((rcL_castConj_whisker_assoc _ _ _).trans ((rcL_castConj_whiskerRight_whiskerRight _ _ _).whiskerLeft _)) (CastConj.refl _)) ?_
  refine CastConj.trans (CastConj.of_both (core.whiskerRight _) (CastConj.refl _)) ?_
  exact CastConj.of_both (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))) (CastConj.refl _)

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'Eb', 'C5', 'M', 'N', 'G1', 'G2a', 'G2b', 'b', 'Z', 'bp', 'Ed', 'P', 'C2', 'E6', 'C; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcLg1sBOpStep39_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR38Step5 d M N P).hom (RcLSideBLeaf.kR39Step7 d M N P).hom := by
  unfold RcLSideBLeaf.kR38Step5 RcLSideBLeaf.kR39Step7
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.refl _)
  simp only [Category.assoc]
  exact (wl_fuse3 A (wl_fuse3 d.dual (slotConj_flat_FS A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.ev d.evDual))).symm

/-- **κ-square of the cast step `rcLg1sBOpStep39`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep39 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep39 d M N P).hom ≫ (RcLSideBLeaf.kR39C d M N P).hom = (RcLSideBLeaf.kR38C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep39 d M N P) := by
  simp only [kR38C, kR39C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR38C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.rcL_cG1sB_O39 d M N P) (CastConj.comp_left (kR39Step1_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep39_head1 d M N P) (CastConj.cast_left (kR38Step2_isCast d M N P) (CastConj.cast_left (kR38Step3_isCast d M N P) (CastConj.cast_left (kR38Step4_isCast d M N P) (CastConj.comp_left (kR39Step3_isCast d M N P) (CastConj.comp_left (kR39Step4_isCast d M N P) (CastConj.comp_left (kR39Step5_isCast d M N P) (CastConj.comp_left (kR39Step6_isCast d M N P) (CastConj.comp_right (castSq_rcLg1sBOpStep39_head2 d M N P) (kR39Step8_isCast d M N P)))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
