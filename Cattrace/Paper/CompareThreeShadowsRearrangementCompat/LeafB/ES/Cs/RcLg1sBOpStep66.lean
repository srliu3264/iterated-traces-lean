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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarFar
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep66` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR65` (κ of the word before) and `kR66` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLg1sBOpStep66_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sBOpStep66 d M N P) := by
  unfold rcLg1sBOpStep66
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLg1sBOpStep66 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR65Word3 d M N P = RcLSideBLeaf.kR66Word2 d M N P := rfl

/-- Σ_1: class (b), the strands below the pair permuted by a crossing (`CastConj.sigma_past_cross_bundles`/`_above` after the engine → canonical bridge; A below: [1, 9, 5], side below: [5, 1, 9]). -/
theorem castSq_rcLg1sBOpStep66_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR65Step1 d M N P).hom (RcLSideBLeaf.kR66Step2 d M N P).hom := by
  -- class (b): the SAME brick σ under the nests [A, A, d.dual] (after the crossing) and [A, d.dual, A] (before it); the crossing letter sits
  -- as layer 14 of the side, the other run has it right after its Σ. StarFar's `pass_word_nest` (the brick passes
  -- the braid word on the strands above it) spliced into the engine's α_-sandwich by DepthCores' `splice_cross`; the K's crossing
  -- letters are the flat braid tensored with their rest up to associator casts (HEq by `heq_of_eq_conj`).
  have core := pass_word_nest [A, A, d.dual] [A, d.dual, A] (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))
    (by simp only [nestObj, Obj.eval, tensorObj_unit, tensorObj_assoc]) (by simp only [nestObj, Obj.eval, tensorObj_unit])
    ((sinkBottomPast d.ev (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).symm) (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (heq_jumpCross_braid A d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (A ⊗ d.dual) d.dual ≫ (𝟙 A ⊗ₘ assoc A d.dual d.dual)) (heq_jumpCross_braid A d.dual A d.dual)
  simp only [nestComp₂₂, nestHom] at core
  unfold RcLSideBLeaf.kR65Step1 RcLSideBLeaf.kR66Step2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 13 (refine CastConj.whiskerLeft_congr rfl ?_)
  have eA : ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) = (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) := by simp only [Category.assoc]
  have eB : ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) = (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (A ⊗ d.dual) d.dual ≫ (𝟙 A ⊗ₘ assoc A d.dual d.dual)) := by simp only [Category.assoc]
  rw [eA, eB]
  exact (splice_cross _ _ _ core.symm).symm

/-- **κ-square of the cast step `rcLg1sBOpStep66`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep66 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep66 d M N P).hom ≫ (RcLSideBLeaf.kR66C d M N P).hom = (RcLSideBLeaf.kR65C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep66 d M N P) := by
  simp only [kR65C, kR66C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR65C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sBOpStep66_isCast d M N P) (CastConj.comp_left (kR66Step1_isCast d M N P) (CastConj.cast_right (castSq_rcLg1sBOpStep66_head1 d M N P) (IsCast.comp (kR65Step2_isCast d M N P) (kR65Step3_isCast d M N P))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
