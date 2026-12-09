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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarFar
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts3

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep47` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL81` (κ of the word before) and `kL82` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep47` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts3): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep47 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL81Word7 d M N P = RcLSideALeaf.kL82Word6 d M N P := rfl

/-- Σ_1: class (b), the strands below the pair permuted by a crossing (`CastConj.sigma_past_cross_bundles`/`_above` after the engine → canonical bridge; A below: [6], side below: [7]). -/
theorem castSq_rcLbrAslotStep47_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL81Step1 d M N P).hom (RcLSideALeaf.kL82Step2 d M N P).hom := by
  -- the two cells: the sinks `Ed`, `Ex` swapped at the top of the stack below [d.dual, A] (κ(w), the bare `bp` = braid d.dual A after, on the
  -- emptied stack) and below [A, d.dual] (κ(w′), `bp` before, over the four strands). The engine's `tlComp₂₂Top` is `tlComp₂₂` followed by the
  -- unit letter `𝟙 x ⊗ runit y` (JumpCross' `tlComp₂₂_whiskerRight_lift`); the brick passes the braid by `pass_word_nest`, the crossing read
  -- between the two unit letters; the rests are re-associated by BraidTransport's whisker rows.
  have hW := CastConj.tlComp₂₂_whiskerRight_lift d.dual (tlComp₂₂ A (sinkTopEmptyPast d.ev d.ev).symm) (runit A)
  have hθ := CastConj.tlComp₂₂_whiskerRight_lift A (tlComp₂₂ d.dual (sinkTopEmptyPast d.ev d.ev).symm) (runit d.dual)
  have hb : HEq ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫
      assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) :=
    (heq_of_eq (Category.assoc _ _ _)).trans (heq_braid_tensorHom_id_assoc d.dual A _).symm
  have hc : HEq ((𝟙 d.dual ⊗ₘ runit A) ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ runitInv d.dual)) (braid d.dual A ⊗ₘ 𝟙 (unitObj B)) := by
    have h₁ : d.dual ⊗ (A ⊗ unitObj B) = d.dual ⊗ A := by simp only [tensorObj_unit]
    have h₂ : A ⊗ d.dual = A ⊗ (d.dual ⊗ unitObj B) := by simp only [tensorObj_unit]
    have e : (𝟙 d.dual ⊗ₘ runit A) ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ runitInv d.dual) = eqToHom h₁ ≫ braid d.dual A ≫ eqToHom h₂ := by
      simp only [runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom]
    rw [e]; exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans (heq_tensorHom_id_unit (braid d.dual A)).symm
  have core := pass_word_nest [A, d.dual] [d.dual, A] (Word.braid (Obj.atom d.dual) (Obj.atom A))
    (by simp only [nestObj, Obj.eval, tensorObj_unit]) (by simp only [nestObj, Obj.eval, tensorObj_unit])
    (sinkTopEmptyPast d.ev d.ev).symm _ hb _ hc
  simp only [nestComp₂₂] at core
  have eq2 : ((𝟙 d.dual ⊗ₘ runit A) ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ runitInv d.dual)) ≫ ((𝟙 A ⊗ₘ runit d.dual) ≫ d.coevDual) =
      (𝟙 d.dual ⊗ₘ runit A) ≫ (braid d.dual A ≫ d.coevDual) := by
    simp only [runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [kL81Step1, kL82Step2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 20 (refine CastConj.whiskerLeft _ ?_)
  simp only [tlComp₂₂Top]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  -- CastConj (Wc ▷ (braid ≫ C2)) (c ◁ (θc ▷ C2))
  have wl := CastConj.whiskerLeft_whiskerRight ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))
    (tlComp₂₂ A (tlComp₂₂ d.dual (sinkTopEmptyPast d.ev d.ev).symm)).hom ((𝟙 A ⊗ₘ runit d.dual) ≫ d.coevDual)
  have m := ((hθ.whiskerRight d.coevDual).trans (CastConj.whiskerRight_whiskerRight (tlComp₂₂ A (tlComp₂₂ d.dual (sinkTopEmptyPast d.ev d.ev).symm)).hom (𝟙 A ⊗ₘ runit d.dual) d.coevDual)).whiskerLeft
    ((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))
  have k := m.trans (wl.symm.trans (core.whiskerRight ((𝟙 A ⊗ₘ runit d.dual) ≫ d.coevDual)))
  have h'' := k.trans (CastConj.whiskerRight_whiskerRight (tlComp₂₂ d.dual (tlComp₂₂ A (sinkTopEmptyPast d.ev d.ev).symm)).hom
    ((𝟙 d.dual ⊗ₘ runit A) ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ runitInv d.dual)) ((𝟙 A ⊗ₘ runit d.dual) ≫ d.coevDual))
  have hv : CastConj ((tlComp₂₂ d.dual (tlComp₂₂ A (sinkTopEmptyPast d.ev d.ev).symm)).hom ▷
        (((𝟙 d.dual ⊗ₘ runit A) ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ runitInv d.dual)) ≫ ((𝟙 A ⊗ₘ runit d.dual) ≫ d.coevDual)))
      ((tlComp₂₂ d.dual (tlComp₂₂ A (sinkTopEmptyPast d.ev d.ev).symm)).hom ▷ ((𝟙 d.dual ⊗ₘ runit A) ≫ (braid d.dual A ≫ d.coevDual))) :=
    (CastConj.refl _).whiskerRight_congr eq2
  have h' := CastConj.of_both hv h''
  exact (hW.whiskerRight (braid d.dual A ≫ d.coevDual)).of_both
    ((CastConj.whiskerRight_whiskerRight (tlComp₂₂ d.dual (tlComp₂₂ A (sinkTopEmptyPast d.ev d.ev).symm)).hom (𝟙 d.dual ⊗ₘ runit A) (braid d.dual A ≫ d.coevDual)).of_both h')

/-- **κ-square of the cast step `rcLbrAslotStep47`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep47 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep47 d M N P).hom ≫ (RcLSideALeaf.kL82C d M N P).hom = (RcLSideALeaf.kL81C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep47 d M N P) := by
  simp only [kL81C, kL82C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL81C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep47 d M N P) (CastConj.comp_left (kL82Step1_isCast d M N P) (CastConj.comp (castSq_rcLbrAslotStep47_head1 d M N P) (CastConj.cast_left (kL81Step2_isCast d M N P) (CastConj.cast_left (kL81Step3_isCast d M N P) (CastConj.cast_left (kL81Step4_isCast d M N P) (CastConj.comp_left (kL82Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL81Step6_isCast d M N P) (CastConj.comp_left (kL82Step5_isCast d M N P) (CastConj.refl _))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
