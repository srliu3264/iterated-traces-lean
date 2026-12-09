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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep19` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR90` (κ of the word before) and `kR91` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcLbrBslotStep19" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLbrBslotStep19) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLbrBslotStep19)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLbrBslotStep19)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLbrBslotStep19)
      | (apply Cattrace.CastConj.merge_W; cc_rcLbrBslotStep19)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLbrBslotStep19; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLbrBslotStep19; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLbrBslotStep19; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLbrBslotStep19; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLbrBslotStep19)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLbrBslotStep19)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLbrBslotStep19)
      | (apply Cattrace.CastConj.comp_right; cc_rcLbrBslotStep19))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Eb', 'E8')` on the same word, the two cells spelled differently (own-step route: 2 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem kapSq_rcLbrBslotStep19_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR90Step1 d M N P).hom (rcLbrBslotStep19 d M N P).hom := by
  simp only [kR90Step1, rcLbrBslotStep19, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLbrBslotStep19
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLbrBslotStep19`** (engine kind `whole`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep19 d M N P).hom ≫ (RcLSideBLeaf.kR91C d M N P).hom = (RcLSideBLeaf.kR90C d M N P).hom := by
  simp only [kR90C, kR91C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR90C d M N P).hom) ?_ ?_
  · exact CastConj.comp (kapSq_rcLbrBslotStep19_head1 d M N P) (CastConj.cast_left (kR90Step2_isCast d M N P) (CastConj.comp_left (kR91Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR90Step4_isCast d M N P) (CastConj.comp_left (kR91Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR91Step7_isCast d M N P) (IsCast.comp (kR91Step8_isCast d M N P) (IsCast.comp (kR91Step9_isCast d M N P) (IsCast.comp (kR91Step10_isCast d M N P) (IsCast.comp (kR91Step11_isCast d M N P) (IsCast.comp (kR91Step12_isCast d M N P) (IsCast.comp (kR91Step13_isCast d M N P) (IsCast.comp (kR91Step14_isCast d M N P) (IsCast.comp (kR91Step15_isCast d M N P) (IsCast.comp (kR91Step16_isCast d M N P) (kR91Step17_isCast d M N P)))))))))))) (IsCast.comp (kR90Step8_isCast d M N P) (IsCast.comp (kR90Step9_isCast d M N P) (IsCast.comp (kR90Step10_isCast d M N P) (IsCast.comp (kR90Step11_isCast d M N P) (IsCast.comp (kR90Step12_isCast d M N P) (IsCast.comp (kR90Step13_isCast d M N P) (IsCast.comp (kR90Step14_isCast d M N P) (IsCast.comp (kR90Step15_isCast d M N P) (IsCast.comp (kR90Step16_isCast d M N P) (IsCast.comp (kR90Step17_isCast d M N P) (kR90Step18_isCast d M N P)))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
