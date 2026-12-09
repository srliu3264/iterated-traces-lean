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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# rcL_sideB_leaf: the κ-square of the Σ step `pentLRhoBStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL2` (κ of the word before) and `kL3` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_pentLRhoBStep4" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_pentLRhoBStep4) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_pentLRhoBStep4)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_pentLRhoBStep4)
      | (apply Cattrace.CastConj.merge_θ; cc_pentLRhoBStep4)
      | (apply Cattrace.CastConj.merge_W; cc_pentLRhoBStep4)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_pentLRhoBStep4; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_pentLRhoBStep4; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_pentLRhoBStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_pentLRhoBStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_pentLRhoBStep4)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_pentLRhoBStep4)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_pentLRhoBStep4)
      | (apply Cattrace.CastConj.comp_right; cc_pentLRhoBStep4))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('E8', 'M')` on the same word, the two cells spelled differently (own-step route: 3 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_pentLRhoBStep4_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (pentLRhoBStep4 d M N P).hom (RcLSideBLeaf.kL3Step1 d M N P).inv := by
  simp only [pentLRhoBStep4, kL3Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_pentLRhoBStep4
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `pentLRhoBStep4`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_pentLRhoBStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentLRhoBStep4 d M N P).hom ≫ (RcLSideBLeaf.kL3C d M N P).hom = (RcLSideBLeaf.kL2C d M N P).hom := by
  simp only [kL2C, kL3C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kL2C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_pentLRhoBStep4_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL2Step8_isCast d M N P) (CastConj.comp_left (kL3Step9_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL2Step10_isCast d M N P) (CastConj.comp_left (kL3Step11_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL3Step13_isCast d M N P) (kL3Step14_isCast d M N P))) (IsCast.comp (kL2Step12_isCast d M N P) (kL2Step13_isCast d M N P)))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
