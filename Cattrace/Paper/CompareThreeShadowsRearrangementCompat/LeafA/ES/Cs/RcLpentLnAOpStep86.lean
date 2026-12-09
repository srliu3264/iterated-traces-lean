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

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep86` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR131` (κ of the word before) and `kR132` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLpentLnAOpStep86_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep86 d M N P) := by
  unfold rcLpentLnAOpStep86
  kit_closure

/-! ### The end bridge: the step's move (`HRm`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLpentLnAOpStep86Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR131Word2 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLpentLnAOpStep86Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≅ (((𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((((assocInv A A d.dual) ≫ (((braid A A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A A d.dual) ≫ ((𝟙 A ⊗ₘ (braid A d.dual)) ≫ (assocInv A d.dual A))))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerR (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))))

/-- The word after step 1: `Cc, C1, E8, Eb, M, N, P, jE8, bp, jC1, X1, c1a+c1ba, C5, c1bb, C2, ba+bbaa, bbab, bbb, x1, x2, x3, Ex, Ed, E6, Ca`. -/
abbrev ceRcLpentLnAOpStep86Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))))) ≫ (assocInv d.dual A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (((𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 1: hexagon merge of `ba`, `bbaa`. -/
noncomputable def ceRcLpentLnAOpStep86Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLpentLnAOpStep86Word0 d M N P ≅ ceRcLpentLnAOpStep86Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcLpentLnAOpStep86Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (whiskerRightIso (trWhisk (hexRVar₁ A A d.dual).symm (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((assoc (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) _))))))))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLpentLnAOpStep86Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLpentLnAOpStep86Step1 d M N P) := by
  unfold ceRcLpentLnAOpStep86Step1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLpentLnAOpStep86 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR131Word2 d M N P = RcLSideALeaf.kR132Word2 d M N P := by
  have e := (ceRcLpentLnAOpStep86Step1_isCast d M N P).choose
  simp only [ceRcLpentLnAOpStep86Word0, ceRcLpentLnAOpStep86Word1, kR131Word2, kR132Word2, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLpentLnAOpStep86R1HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((((assocInv A A d.dual) ≫ (((braid A A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A A d.dual) ≫ ((𝟙 A ⊗ₘ (braid A d.dual)) ≫ (assocInv A d.dual A))))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≅ ((((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerR (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))

syntax "cc_rcLpentLnAOpStep86" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLpentLnAOpStep86) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLpentLnAOpStep86)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep86)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep86)
      | (apply Cattrace.CastConj.merge_W; cc_rcLpentLnAOpStep86)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLpentLnAOpStep86; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLpentLnAOpStep86; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLpentLnAOpStep86; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLpentLnAOpStep86; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLpentLnAOpStep86)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLpentLnAOpStep86)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLpentLnAOpStep86)
      | (apply Cattrace.CastConj.comp_right; cc_rcLpentLnAOpStep86))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('C2', 'C5')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 13 common layers peeled). -/
theorem castSq_rcLpentLnAOpStep86_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR131Step1 d M N P).hom (RcLSideALeaf.kR132Step1 d M N P).hom := by
  have bR1b1 : IsCastIso (whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (whiskerRightIso (trIso (hexRVar₁ A A d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ((assoc (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≪≫ (tpRcLpentLnAOpStep86R1HBAux1 d M N P)) := by
    kit_closure
  have hS : (((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual = (((𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR1b1.choose)]
    try simp only [Category.assoc]
  simp only [kR131Step1, kR132Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 13 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLpentLnAOpStep86
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLpentLnAOpStep86`** (engine kind `HRm`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep86 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep86 d M N P).hom ≫ (RcLSideALeaf.kR132C d M N P).hom = (RcLSideALeaf.kR131C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep86 d M N P) := by
  simp only [kR131C, kR132C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR131C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep86_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLpentLnAOpStep86_head1 d M N P) (kR132Step2_isCast d M N P)) (kR131Step2_isCast d M N P))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
