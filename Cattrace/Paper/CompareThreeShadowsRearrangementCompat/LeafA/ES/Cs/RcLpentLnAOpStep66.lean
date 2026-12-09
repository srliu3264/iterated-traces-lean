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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep66` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR111` (κ of the word before) and `kR112` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLpentLnAOpStep66_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep66 d M N P) := by
  unfold rcLpentLnAOpStep66
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLpentLnAOpStep66 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR111Word6 d M N P = RcLSideALeaf.kR112Word5 d M N P := rfl

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLpentLnAOpStep66R1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))))) ≅ ((((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (none : Option B))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLpentLnAOpStep66R2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))))) ≅ ((((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (none : Option B))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLpentLnAOpStep66R3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))))) ≅ ((((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some A)) (Obj.atom (none : Option B))))

syntax "cc_rcLpentLnAOpStep66" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLpentLnAOpStep66) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLpentLnAOpStep66)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep66)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep66)
      | (apply Cattrace.CastConj.merge_W; cc_rcLpentLnAOpStep66)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLpentLnAOpStep66; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLpentLnAOpStep66; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLpentLnAOpStep66; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLpentLnAOpStep66; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLpentLnAOpStep66)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLpentLnAOpStep66)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLpentLnAOpStep66)
      | (apply Cattrace.CastConj.comp_right; cc_rcLpentLnAOpStep66))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('C2', 'C5')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 10 common layers peeled). -/
theorem castSq_rcLpentLnAOpStep66_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR111Step1 d M N P).hom (RcLSideALeaf.kR112Step1 d M N P).hom := by
  have bR11 : IsCastIso ((tpRcLpentLnAOpStep66R1Aux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv d.dual (A ⊗ d.dual) d.dual))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) d.dual)) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A d.dual) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv d.dual (A ⊗ d.dual) d.dual))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) d.dual)) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A d.dual) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR11.choose)]
  simp only [kR111Step1, kR112Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 10 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep66
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ca', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 14 common layers peeled, the prefix region of 5/5 letters merged). -/
theorem castSq_rcLpentLnAOpStep66_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR111Step2 d M N P).hom (RcLSideALeaf.kR112Step2 d M N P).hom := by
  have bR21 : IsCastIso ((tpRcLpentLnAOpStep66R2Aux1 d M N P)) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv d.dual (A ⊗ d.dual) d.dual))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) d.dual)) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A d.dual) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) = (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv d.dual (A ⊗ d.dual) d.dual))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) d.dual)) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A d.dual) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) := by
    rw [CastConj.comp_comp_congr_tail (bR21.choose)]
    try simp only [Category.assoc]
  simp only [kR111Step2, kR112Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 14 (refine CastConj.whiskerLeft _ ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep66
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('E6', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 14 common layers peeled, the prefix region of 4/4 letters merged). -/
theorem castSq_rcLpentLnAOpStep66_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR111Step3 d M N P).hom (RcLSideALeaf.kR112Step3 d M N P).hom := by
  have bR31 : IsCastIso ((tpRcLpentLnAOpStep66R3Aux1 d M N P)) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv d.dual (A ⊗ d.dual) d.dual))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) d.dual)) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A d.dual) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) = (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv d.dual (A ⊗ d.dual) d.dual))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) d.dual)) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A d.dual) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) := by
    rw [CastConj.comp_comp_congr_tail (bR31.choose)]
    try simp only [Category.assoc]
  simp only [kR111Step3, kR112Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 14 (refine CastConj.whiskerLeft _ ?_)
  iterate 3 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep66
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLpentLnAOpStep66`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep66 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep66 d M N P).hom ≫ (RcLSideALeaf.kR112C d M N P).hom = (RcLSideALeaf.kR111C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep66 d M N P) := by
  simp only [kR111C, kR112C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR111C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep66_isCast d M N P) (CastConj.comp (castSq_rcLpentLnAOpStep66_head1 d M N P) (CastConj.comp (castSq_rcLpentLnAOpStep66_head2 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLpentLnAOpStep66_head3 d M N P) (IsCast.comp (kR112Step4_isCast d M N P) (kR112Step5_isCast d M N P))) (IsCast.comp (kR111Step4_isCast d M N P) (IsCast.comp (kR111Step5_isCast d M N P) (kR111Step6_isCast d M N P))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
