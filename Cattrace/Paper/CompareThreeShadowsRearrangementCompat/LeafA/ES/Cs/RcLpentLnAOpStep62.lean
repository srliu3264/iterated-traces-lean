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
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep62` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR107` (κ of the word before) and `kR108` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLpentLnAOpStep62_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep62 d M N P) := by
  unfold rcLpentLnAOpStep62
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLpentLnAOpStep62MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR107Word5 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLpentLnAOpStep62MAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual)) ≫ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≅ ((𝟙 (A ⊗ (d.dual ⊗ d.dual))) ≫ (((assocInv A d.dual d.dual) ≫ (((braid A d.dual) ⊗ₘ 𝟙 d.dual) ≫ ((assoc d.dual A d.dual) ≫ ((𝟙 d.dual ⊗ₘ (braid A d.dual)) ≫ (assocInv d.dual d.dual A))))) ≫ (assoc d.dual d.dual A))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLpentLnAOpStep62MAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A)) ≅ ((𝟙 (A ⊗ (d.dual ⊗ d.dual))) ≫ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A))) :=
  rebr (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))

/-- The word after step 1: `Cc, C1, E8, Eb, M, N, P, jE8, bp, jC1, C5, X1, C2, c1, ba, Ed, E6, bba, bbb, Ex, Ca`. -/
abbrev ceRcLpentLnAOpStep62MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))))) ≫ (assocInv d.dual A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ lunit (d.dual ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 1: hexagon split of `bb` at `ebA*`. -/
noncomputable def ceRcLpentLnAOpStep62MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLpentLnAOpStep62MAWord0 d M N P ≅ ceRcLpentLnAOpStep62MAWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A ((ceRcLpentLnAOpStep62MAAux2 d M N P) ≪≫ ((ceRcLpentLnAOpStep62MAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ d.dual))) (whiskerRightIso ((hexRVar₁ A d.dual d.dual).symm) (assoc d.dual d.dual A))).symm)) _ ≪≫ α_ _ _ _))))))))))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLpentLnAOpStep62MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLpentLnAOpStep62MAStep1 d M N P) := by
  unfold ceRcLpentLnAOpStep62MAStep1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLpentLnAOpStep62 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR107Word5 d M N P = RcLSideALeaf.kR108Word5 d M N P := by
  have e := (ceRcLpentLnAOpStep62MAStep1_isCast d M N P).choose
  simp only [ceRcLpentLnAOpStep62MAWord0, ceRcLpentLnAOpStep62MAWord1, kR107Word5, kR108Word5, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep62R1HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A))) ≅ ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (braid A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) :=
  rebr (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep62R1HAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (((braid A d.dual) ⊗ₘ 𝟙 d.dual) ≫ ((assoc d.dual A d.dual) ≫ ((𝟙 d.dual ⊗ₘ (braid A d.dual)) ≫ (assocInv d.dual d.dual A)))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≅ ((𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep62R2HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A))) ≅ ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (braid A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) :=
  rebr (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep62R2HAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (((braid A d.dual) ⊗ₘ 𝟙 d.dual) ≫ ((assoc d.dual A d.dual) ≫ ((𝟙 d.dual ⊗ₘ (braid A d.dual)) ≫ (assocInv d.dual d.dual A)))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≅ ((𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual)))))

syntax "cc_rcLpentLnAOpStep62" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLpentLnAOpStep62) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLpentLnAOpStep62)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep62)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep62)
      | (apply Cattrace.CastConj.merge_W; cc_rcLpentLnAOpStep62)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLpentLnAOpStep62; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLpentLnAOpStep62; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLpentLnAOpStep62; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLpentLnAOpStep62; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLpentLnAOpStep62)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLpentLnAOpStep62)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLpentLnAOpStep62)
      | (apply Cattrace.CastConj.comp_right; cc_rcLpentLnAOpStep62))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('C2', 'C5')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 10 common layers peeled). -/
theorem castSq_rcLpentLnAOpStep62_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR107Step1 d M N P).hom (RcLSideALeaf.kR108Step1 d M N P).hom := by
  have bR1a1 : IsCastIso ((tpRcLpentLnAOpStep62R1HAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) (whiskerRightIso (tlIso A (hexRVar₁ A d.dual d.dual)) (𝟙 A ⊗ₘ (assoc d.dual d.dual A))) ≪≫ (tpRcLpentLnAOpStep62R1HAAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ lunit (d.dual ⊗ d.dual)))) ≫ (((assocInv A A (d.dual ⊗ d.dual)) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ (assoc A A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ lunit (d.dual ⊗ d.dual)))) ≫ (((assocInv A A (d.dual ⊗ d.dual)) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ (assoc A A (d.dual ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev := by
    rw [CastConj.comp_congr_tail_jump (bR1a1.choose)]
    try simp only [Category.assoc]
  simp only [kR107Step1, kR108Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 10 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep62
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ca', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 17 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcLpentLnAOpStep62_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR107Step2 d M N P).hom (RcLSideALeaf.kR108Step2 d M N P).hom := by
  have bR2a1 : IsCastIso ((tpRcLpentLnAOpStep62R2HAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) (whiskerRightIso (tlIso A (hexRVar₁ A d.dual d.dual)) (𝟙 A ⊗ₘ (assoc d.dual d.dual A))) ≪≫ (tpRcLpentLnAOpStep62R2HAAux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ ((braid A (d.dual ⊗ d.dual)) ≫ (assoc d.dual d.dual A))) = (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) := by
    rw [bR2a1.choose]
    try simp only [Category.assoc]
  simp only [kR107Step2, kR108Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 17 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep62
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLpentLnAOpStep62`** (engine kind `unmerge_r_9`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep62 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep62 d M N P).hom ≫ (RcLSideALeaf.kR108C d M N P).hom = (RcLSideALeaf.kR107C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep62 d M N P) := by
  simp only [kR107C, kR108C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR107C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep62_isCast d M N P) (CastConj.comp (castSq_rcLpentLnAOpStep62_head1 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLpentLnAOpStep62_head2 d M N P) (IsCast.comp (kR108Step3_isCast d M N P) (IsCast.comp (kR108Step4_isCast d M N P) (kR108Step5_isCast d M N P)))) (IsCast.comp (kR107Step3_isCast d M N P) (IsCast.comp (kR107Step4_isCast d M N P) (kR107Step5_isCast d M N P)))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
