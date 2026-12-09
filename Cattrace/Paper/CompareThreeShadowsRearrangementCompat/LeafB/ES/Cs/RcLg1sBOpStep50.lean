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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BoxPastCrossNested
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts5

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep50` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR49` (κ of the word before) and `kR50` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.rcL_cG1sB_O50` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts5): cited, not restated. -/

/-- The end bridge failed: replayed=False; transpose: ('not the same events', ['Cc', 'C1', 'Eb', 'C5', 'M', 'N', 'G1', 'G2a', 'G2b', 'b', 'Z', '; minbridge: genuine blocks differ after un-jumping: [((3,), (4, 5)), ((4,), (5,)), ((4,), (5,)), ((5,); two-leg: two-leg bridge impossible either way: no engine jump creates the cros -/
theorem castEnd_rcLg1sBOpStep50 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR49Word8 d M N P = RcLSideBLeaf.kR50Word5 d M N P := by
  simp only [RcLSideBLeaf.kR49Word8, RcLSideBLeaf.kR50Word5, Category.assoc]
  rw [reassoc_of% (wl_swap A (wl_swap d.dual (crossLetter_box_snd d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) P))),
    reassoc_of% (wl_fuse3 A (wl_fuse3 d.dual (slotConj_flat_FS A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.ev d.evDual)))]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'C1', 'Eb', 'C5', 'M', 'N', 'G1', 'G2a', 'G2b', 'b', 'Ed', 'Z', 'P', 'bp', 'C2', 'E6', 'C; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcLg1sBOpStep50_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR49Step6 d M N P).hom (RcLSideBLeaf.kR50Step4 d M N P).hom := by
  unfold RcLSideBLeaf.kR49Step6 RcLSideBLeaf.kR50Step4
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  have core := (castConj_tlComp₂₂_lift_straddle A (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) (tlComp₂₂ d.dual (slotPast (d.ev ≫ d.evDual) (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ d.dual) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ assoc A d.dual (A ⊗ d.dual)))
      (e := (tlComp₂₂ d.dual (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) (castConj_tlComp₂₂_lift_straddle d.dual ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) (slotPast (d.ev ≫ d.evDual) (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) ((assocInv d.dual A (A ⊗ d.dual) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ assoc A d.dual (A ⊗ d.dual))
      (e := (slotPast (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) (castConj_slotPast_hom_straddle A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) (A ⊗ d.dual) (d.ev ≫ d.evDual) (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))
  refine CastConj.trans (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))) ?_
  refine CastConj.of_both ?_ (core.whiskerRight _)
  refine CastConj.of_both ?_ ((CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))).whiskerLeft _)
  refine CastConj.trans ((rcL_castConj_whisker_assoc _ _ _).trans ((rcL_castConj_whiskerRight_whiskerRight _ _ _).whiskerLeft _)) ?_
  exact CastConj.whiskerLeft_congr rfl ((CastConj.refl _).whiskerRight_congr (by simp only [Category.assoc]; rw [reassoc_of% (wl_swap A (wl_swap d.dual (crossLetter_box_snd d.dual A (A ⊗ d.dual) P)))]))

/-- Σ_2: braid-separated head (DEPTH TOP; the second hand's star: `star_top` where TOP). Data per crossing (BraidSlide.md): bp: P=[1, 2] Z=[4] W=[5] T=[3, 9] box=P M=P other=Ed class=TOP pre₁/mid₁/D₁={'pre': [1, 2, 4], 'mid': [3], 'D': 9} pre₂/mid₂/D₂={'pre': [1, 2], 'mid': [4, 3], 'D': 9} -/
theorem castSq_rcLg1sBOpStep50_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR49Step7 d M N P).hom (RcLSideBLeaf.kR50Step5 d M N P).hom := by
  unfold RcLSideBLeaf.kR49Step7 RcLSideBLeaf.kR50Step5
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  have hZ : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid A d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ ((d.ev ≫ d.evDual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) =
      𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫
        assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) := by
    simp only [Category.assoc]
    exact wl_fuse3 A (wl_fuse3 d.dual (slotConj_flat_FS A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.ev d.evDual))
  refine CastConj.trans (CastConj.whiskerLeft_congr hZ (CastConj.refl _)) ?_
  refine CastConj.trans (CastConj.whiskerLeft_whiskerLeft _ _ _).symm ?_
  refine CastConj.whiskerLeft_congr rfl ?_
  refine CastConj.trans (CastConj.whiskerLeft_whiskerLeft _ _ _).symm ?_
  refine CastConj.whiskerLeft_congr rfl ?_
  refine CastConj.trans ((CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))).whiskerLeft _) ?_
  refine CastConj.of_both (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))) ?_
  refine CastConj.trans ?_ (rcL_castConj_whiskerRight_whiskerRight _ _ _)
  refine CastConj.trans (CastConj.of_both (rcL_castConj_whisker_assoc _ _ _) (CastConj.refl _)) ?_
  refine CastConj.whiskerRight ?_ _
  exact (CastConj.tlComp₂₂_whisker A (CastConj.tlComp₂₂_whisker d.dual
    (castConj_boxPastCrossLetter_nested P (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).symm

/-- **κ-square of the cast step `rcLg1sBOpStep50`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep50 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep50 d M N P).hom ≫ (RcLSideBLeaf.kR50C d M N P).hom = (RcLSideBLeaf.kR49C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep50 d M N P) := by
  simp only [kR49C, kR50C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR49C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.rcL_cG1sB_O50 d M N P) (CastConj.cast_left (kR49Step1_isCast d M N P) (CastConj.cast_left (kR49Step2_isCast d M N P) (CastConj.cast_left (kR49Step3_isCast d M N P) (CastConj.cast_left (kR49Step4_isCast d M N P) (CastConj.cast_left (kR49Step5_isCast d M N P) (CastConj.comp_left (kR50Step1_isCast d M N P) (CastConj.comp_left (kR50Step2_isCast d M N P) (CastConj.comp_left (kR50Step3_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep50_head1 d M N P) (CastConj.cast_right (castSq_rcLg1sBOpStep50_head2 d M N P) (kR49Step8_isCast d M N P)))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
