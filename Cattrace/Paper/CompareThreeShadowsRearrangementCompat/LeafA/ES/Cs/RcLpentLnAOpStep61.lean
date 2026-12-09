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
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep61` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR106` (κ of the word before) and `kR107` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLpentLnAOpStep61_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep61 d M N P) := by
  unfold rcLpentLnAOpStep61
  kit_closure

/-- The split block's cells re-elaborated at κ(w)'s end word: the step's hexagon split of `b` into `ba, bb` (the step's own text), then κ(w′)'s two crossing moves `ba` past `E6`, `ba` past `Ed` (the texts of `kR107Step3`, `kR107Step5`). -/
private noncomputable def rcLpentLnAOpStep61_aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR106Word3 d M N P ≅ RcLSideALeaf.kR107Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((rcLpentLnAOpAux17 d M N P) ≪≫ ((rcLpentLnAOpAux16 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) (whiskerRightIso ((hexRVar₁ A A (d.dual ⊗ d.dual)).symm) ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A))))).symm) _ ≪≫ α_ _ _ _))))))))))))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((kR107Aux1 d M N P)) _ ≪≫ α_ _ _ _)))))))))))))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((kR107Aux2 d M N P)) _ ≪≫ α_ _ _ _)))))))))))))))

/-- The block's cells are casts (kit): the hexagon split (`isCast_hexRVar₁`), the braid past the sinks (`Word.transport`). -/
private theorem rcLpentLnAOpStep61_aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep61_aux1 d M N P) := by
  unfold rcLpentLnAOpStep61_aux1
  kit_closure

/-- The end bridge failed: replayed=False; transpose: ('not the same events', ['Cc', 'C1', 'E8', 'Eb', 'M', 'N', 'P', 'jE8', 'bp', 'jC1', 'C5', ; minbridge: genuine blocks differ after un-jumping: [((3, 4), (5, 8, 7, 6)), ((4,), (9, 10)), ((5,), (; two-leg: two-leg bridge impossible either way: no engine jump creates the cros -/
theorem castEnd_rcLpentLnAOpStep61 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR106Word3 d M N P = RcLSideALeaf.kR107Word5 d M N P := by
  exact (rcLpentLnAOpStep61_aux2 d M N P).choose

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep61R1HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≅ ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A))))) :=
  rebr (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep61R1HAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ (((assocInv A A (d.dual ⊗ d.dual)) ≫ (((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ ((assoc A A (d.dual ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (braid A (d.dual ⊗ d.dual))) ≫ (assocInv A (d.dual ⊗ d.dual) A))))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A))))) ≅ ((((assocInv A A (d.dual ⊗ d.dual)) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ (assoc A A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A)))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep61R2HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≅ ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A))))) :=
  rebr (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep61R2HAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ (((assocInv A A (d.dual ⊗ d.dual)) ≫ (((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ ((assoc A A (d.dual ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (braid A (d.dual ⊗ d.dual))) ≫ (assocInv A (d.dual ⊗ d.dual) A))))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A))))) ≅ ((((assocInv A A (d.dual ⊗ d.dual)) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ (assoc A A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A)))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))

syntax "cc_rcLpentLnAOpStep61" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLpentLnAOpStep61) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLpentLnAOpStep61)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep61)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep61)
      | (apply Cattrace.CastConj.merge_W; cc_rcLpentLnAOpStep61)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLpentLnAOpStep61; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLpentLnAOpStep61; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLpentLnAOpStep61; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLpentLnAOpStep61; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLpentLnAOpStep61)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLpentLnAOpStep61)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLpentLnAOpStep61)
      | (apply Cattrace.CastConj.comp_right; cc_rcLpentLnAOpStep61))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('C2', 'C5')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 10 common layers peeled). -/
theorem castSq_rcLpentLnAOpStep61_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR106Step1 d M N P).hom (RcLSideALeaf.kR107Step1 d M N P).hom := by
  have bR1a1 : IsCastIso ((tpRcLpentLnAOpStep61R1HAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) (whiskerRightIso (hexRVar₁ A A (d.dual ⊗ d.dual)) ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≪≫ (tpRcLpentLnAOpStep61R1HAAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ lunit (d.dual ⊗ d.dual)))) ≫ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ lunit (d.dual ⊗ d.dual)))) ≫ (((assocInv A A (d.dual ⊗ d.dual)) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ (assoc A A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev := by
    rw [CastConj.comp_congr_tail_jump (bR1a1.choose)]
    try simp only [Category.assoc]
  simp only [kR106Step1, kR107Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 10 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep61
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ca', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 16 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcLpentLnAOpStep61_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR106Step2 d M N P).hom (RcLSideALeaf.kR107Step2 d M N P).hom := by
  have bR2a1 : IsCastIso ((tpRcLpentLnAOpStep61R2HAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) (whiskerRightIso (hexRVar₁ A A (d.dual ⊗ d.dual)) ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≪≫ (tpRcLpentLnAOpStep61R2HAAux2 d M N P)) := by
    kit_closure
  have hP : ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) = (((assocInv A A (d.dual ⊗ d.dual)) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ (assoc A A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A))) := by
    rw [bR2a1.choose]
    try simp only [Category.assoc]
  simp only [kR106Step2, kR107Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 16 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep61
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLpentLnAOpStep61`** (engine kind `unmerge_r_7`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep61 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep61 d M N P).hom ≫ (RcLSideALeaf.kR107C d M N P).hom = (RcLSideALeaf.kR106C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep61 d M N P) := by
  simp only [kR106C, kR107C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR106C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep61_isCast d M N P) (CastConj.comp (castSq_rcLpentLnAOpStep61_head1 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLpentLnAOpStep61_head2 d M N P) (IsCast.comp (kR107Step3_isCast d M N P) (IsCast.comp (kR107Step4_isCast d M N P) (kR107Step5_isCast d M N P)))) (kR106Step3_isCast d M N P)))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
