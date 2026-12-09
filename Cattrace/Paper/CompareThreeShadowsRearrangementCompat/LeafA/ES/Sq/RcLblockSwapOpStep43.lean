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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkHexInvTwoDown
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep43` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR42` (κ of the word before) and `kR43` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (`C2`, `M`) at the intermediate words of κ(w) = `kR42`, each a 2-cell `kR42Word_j ⟶ kR43Word_j`; it meets its undo (`kR43Step20`) and cancels. -/

/-- The carried swap (`C2`, `M`) at `kR42Word1`. -/
noncomputable def rcLblockSwapOpStep43_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word1 d M N P ≅ RcLSideALeaf.kR43Word1 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (P ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≪≫ α_ _ _ _)))))

/-- The carried swap (`C2`, `M`) at `kR42Word2`. -/
noncomputable def rcLblockSwapOpStep43_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word2 d M N P ≅ RcLSideALeaf.kR43Word2 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (P ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≪≫ α_ _ _ _)))))

/-- The carried swap (`C2`, `M`) at `kR42Word3`. -/
noncomputable def rcLblockSwapOpStep43_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word3 d M N P ≅ RcLSideALeaf.kR43Word3 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (P ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≪≫ α_ _ _ _)))))

/-- The carried swap (`C2`, `M`) at `kR42Word4`. -/
noncomputable def rcLblockSwapOpStep43_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word4 d M N P ≅ RcLSideALeaf.kR43Word4 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (P ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≪≫ α_ _ _ _)))))

/-- The carried swap (`C2`, `M`) at `kR42Word5`. -/
noncomputable def rcLblockSwapOpStep43_aux_S5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word5 d M N P ≅ RcLSideALeaf.kR43Word5 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (P ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≪≫ α_ _ _ _)))))

/-- The carried swap (`C2`, `M`) at `kR42Word7`. -/
noncomputable def rcLblockSwapOpStep43_aux_S7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word7 d M N P ≅ RcLSideALeaf.kR43Word7 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (P ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (whiskerLeftIso (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word8`. -/
noncomputable def rcLblockSwapOpStep43_aux_S8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word8 d M N P ≅ RcLSideALeaf.kR43Word8 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (P ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word9`. -/
noncomputable def rcLblockSwapOpStep43_aux_S9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word9 d M N P ≅ RcLSideALeaf.kR43Word9 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word10`. -/
noncomputable def rcLblockSwapOpStep43_aux_S10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word10 d M N P ≅ RcLSideALeaf.kR43Word10 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word11`. -/
noncomputable def rcLblockSwapOpStep43_aux_S11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word11 d M N P ≅ RcLSideALeaf.kR43Word11 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word12`. -/
noncomputable def rcLblockSwapOpStep43_aux_S12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word12 d M N P ≅ RcLSideALeaf.kR43Word12 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word13`. -/
noncomputable def rcLblockSwapOpStep43_aux_S13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word13 d M N P ≅ RcLSideALeaf.kR43Word13 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.coev))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word14`. -/
noncomputable def rcLblockSwapOpStep43_aux_S14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word14 d M N P ≅ RcLSideALeaf.kR43Word14 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word15`. -/
noncomputable def rcLblockSwapOpStep43_aux_S15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word15 d M N P ≅ RcLSideALeaf.kR43Word15 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≪≫ α_ _ _ _))))))

/-- The carried swap (`C2`, `M`) at `kR42Word17`. -/
noncomputable def rcLblockSwapOpStep43_aux_S17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word17 d M N P ≅ RcLSideALeaf.kR43Word17 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`C2`, `M`) at `kR42Word18`. -/
noncomputable def rcLblockSwapOpStep43_aux_S18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word18 d M N P ≅ RcLSideALeaf.kR43Word18 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`C2`, `M`) at `kR42Word19`. -/
noncomputable def rcLblockSwapOpStep43_aux_S19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR42Word19 d M N P ≅ RcLSideALeaf.kR43Word19 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≪≫ α_ _ _ _)))))))

/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('C2', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('P', 'Cc'), ('E8', 'Cc'), ('P', 'C1'), ('E8', 'C1'), ('E6', 'Eb'), ('C2', 'C5'), ('M', 'C5'), ('P', 'C5'), ('P', 'M'), ('Ca', 'N'), ('E6', 'N'), ('C2', 'Eb'), ('C2', 'N'), ('P', 'Eb'), ('M', 'Eb'), ('P', 'N')], the side [('M', 'C2'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('C2', 'Cc'), ('C1', 'Cc'), ('P', 'Cc'), ('E8', 'Cc'), ('P', 'C1'), ('E8', 'C1'), ('E6', 'Eb'), ('M', 'C5'), ('C2', 'C5'), ('P', 'C5'), ('C2', 'M'), ('P', 'M'), ('Ca', 'N'), ('E6', 'N'), ('C2', 'Eb'), ('C2', 'N'), ('P', 'Eb'), ('M', 'Eb'), ('P', 'N')]. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep43 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep43 d M N P).hom ≫ (RcLSideALeaf.kR43C d M N P).hom = (RcLSideALeaf.kR42C d M N P).hom := by
  have eA1 : RcLSideALeaf.kR43Aux1 d M N P = RcLSideALeaf.kR42Aux1 d M N P := rfl
  have eA2 : RcLSideALeaf.kR43Aux2 d M N P = RcLSideALeaf.kR42Aux2 d M N P := rfl
  have eA3 : RcLSideALeaf.kR43Aux3 d M N P = RcLSideALeaf.kR42Aux3 d M N P := rfl
  have eA4 : RcLSideALeaf.kR43Aux4 d M N P = RcLSideALeaf.kR42Aux4 d M N P := rfl
  have eA5 : RcLSideALeaf.kR43Aux5 d M N P = RcLSideALeaf.kR42Aux5 d M N P := rfl
  have eA6 : RcLSideALeaf.kR43Aux6 d M N P = RcLSideALeaf.kR42Aux6 d M N P := rfl
  have far1 : (rcLblockSwapOpStep43 d M N P).hom ≫ (RcLSideALeaf.kR43Step1 d M N P).hom = (RcLSideALeaf.kR42Step1 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S1 d M N P).hom := by
    simp only [rcLblockSwapOpStep43, rcLblockSwapOpStep43_aux_S1, RcLSideALeaf.kR42Step1, RcLSideALeaf.kR43Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z))))) (sigma_far_comm (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))) ≫ (α_ _ _ _).hom)))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far2 : (rcLblockSwapOpStep43_aux_S1 d M N P).hom ≫ (RcLSideALeaf.kR43Step2 d M N P).hom = (RcLSideALeaf.kR42Step2 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S2 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S1, rcLblockSwapOpStep43_aux_S2, RcLSideALeaf.kR42Step2, RcLSideALeaf.kR43Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z))))) (sigma_far_comm (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))) ≫ (α_ _ _ _).hom))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far3 : (rcLblockSwapOpStep43_aux_S2 d M N P).hom ≫ (RcLSideALeaf.kR43Step3 d M N P).hom = (RcLSideALeaf.kR42Step3 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S3 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S2, rcLblockSwapOpStep43_aux_S3, RcLSideALeaf.kR42Step3, RcLSideALeaf.kR43Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z))))) (sigma_far_comm (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far4 : (rcLblockSwapOpStep43_aux_S3 d M N P).hom ≫ (RcLSideALeaf.kR43Step4 d M N P).hom = (RcLSideALeaf.kR42Step4 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S4 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S3, rcLblockSwapOpStep43_aux_S4, RcLSideALeaf.kR42Step4, RcLSideALeaf.kR43Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z))))) (sigma_far_comm (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far5 : (rcLblockSwapOpStep43_aux_S4 d M N P).hom ≫ (RcLSideALeaf.kR43Step5 d M N P).hom = (RcLSideALeaf.kR42Step5 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S5 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S4, rcLblockSwapOpStep43_aux_S5, RcLSideALeaf.kR42Step5, RcLSideALeaf.kR43Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z))))) (sigma_far_comm (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)) (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have hex6 : (RcLSideALeaf.kR42Step6 d M N P).hom ≫ (RcLSideALeaf.kR42Step7 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S7 d M N P).hom = (rcLblockSwapOpStep43_aux_S5 d M N P).hom ≫ (RcLSideALeaf.kR43Step6 d M N P).hom ≫ (RcLSideALeaf.kR43Step7 d M N P).hom := by
    have H := swap_rest_of (srcBottomPast_swap d.coev (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))
    simp only [rcLblockSwapOpStep43_aux_S5, rcLblockSwapOpStep43_aux_S7, RcLSideALeaf.kR42Step6, RcLSideALeaf.kR42Step7, RcLSideALeaf.kR43Step6, RcLSideALeaf.kR43Step7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    try simp only [Category.assoc]
    try simp only [Category.assoc] at H
    exact congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z))))) H.symm
  have far8 : (rcLblockSwapOpStep43_aux_S7 d M N P).hom ≫ (RcLSideALeaf.kR43Step8 d M N P).hom = (RcLSideALeaf.kR42Step8 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S8 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S7, rcLblockSwapOpStep43_aux_S8, RcLSideALeaf.kR42Step8, RcLSideALeaf.kR43Step8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far9 : (rcLblockSwapOpStep43_aux_S8 d M N P).hom ≫ (RcLSideALeaf.kR43Step9 d M N P).hom = (RcLSideALeaf.kR42Step9 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S9 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S8, rcLblockSwapOpStep43_aux_S9, RcLSideALeaf.kR42Step9, RcLSideALeaf.kR43Step9, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (P ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far10 : (rcLblockSwapOpStep43_aux_S9 d M N P).hom ≫ (RcLSideALeaf.kR43Step10 d M N P).hom = (RcLSideALeaf.kR42Step10 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S10 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S9, rcLblockSwapOpStep43_aux_S10, RcLSideALeaf.kR42Step10, RcLSideALeaf.kR43Step10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far11 : (rcLblockSwapOpStep43_aux_S10 d M N P).hom ≫ (RcLSideALeaf.kR43Step11 d M N P).hom = (RcLSideALeaf.kR42Step11 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S11 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S10, rcLblockSwapOpStep43_aux_S11, RcLSideALeaf.kR42Step11, RcLSideALeaf.kR43Step11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far12 : (rcLblockSwapOpStep43_aux_S11 d M N P).hom ≫ (RcLSideALeaf.kR43Step12 d M N P).hom = (RcLSideALeaf.kR42Step12 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S12 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S11, rcLblockSwapOpStep43_aux_S12, RcLSideALeaf.kR42Step12, RcLSideALeaf.kR43Step12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ (z)))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual ((blockInterchange P (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))).symm))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far13 : (rcLblockSwapOpStep43_aux_S12 d M N P).hom ≫ (RcLSideALeaf.kR43Step13 d M N P).hom = (RcLSideALeaf.kR42Step13 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S13 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S12, rcLblockSwapOpStep43_aux_S13, RcLSideALeaf.kR42Step13, RcLSideALeaf.kR43Step13, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [eA1]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ (z))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.coev) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.coev).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev) (RcLSideALeaf.kR42Aux1 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.coev).symm (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far14 : (rcLblockSwapOpStep43_aux_S13 d M N P).hom ≫ (RcLSideALeaf.kR43Step14 d M N P).hom = (RcLSideALeaf.kR42Step14 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S14 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S13, rcLblockSwapOpStep43_aux_S14, RcLSideALeaf.kR42Step14, RcLSideALeaf.kR43Step14, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm ((tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far15 : (rcLblockSwapOpStep43_aux_S14 d M N P).hom ≫ (RcLSideALeaf.kR43Step15 d M N P).hom = (RcLSideALeaf.kR42Step15 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S15 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S14, rcLblockSwapOpStep43_aux_S15, RcLSideALeaf.kR42Step15, RcLSideALeaf.kR43Step15, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have hex16 : (RcLSideALeaf.kR42Step16 d M N P).hom ≫ (RcLSideALeaf.kR42Step17 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S17 d M N P).hom = (rcLblockSwapOpStep43_aux_S15 d M N P).hom ≫ (RcLSideALeaf.kR43Step16 d M N P).hom ≫ (RcLSideALeaf.kR43Step17 d M N P).hom := by
    have H := sigma_hexagon_sink_rest_inv_two_down A d.dual d.coevDual (srcBottomPast d.coev (M ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))
    try simp only [tlComp₂₂_symm, Iso.symm_hom, Iso.symm_inv] at H
    have H2 : (RcLSideALeaf.kR43Step16 d M N P).inv ≫ (rcLblockSwapOpStep43_aux_S15 d M N P).inv ≫ (RcLSideALeaf.kR42Step16 d M N P).hom = (RcLSideALeaf.kR43Step17 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S17 d M N P).inv ≫ (RcLSideALeaf.kR42Step17 d M N P).inv := by
      simp only [rcLblockSwapOpStep43_aux_S15, rcLblockSwapOpStep43_aux_S17, RcLSideALeaf.kR42Step16, RcLSideALeaf.kR42Step17, RcLSideALeaf.kR43Step16, RcLSideALeaf.kR43Step17, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, tlComp₂₂_symm]
      try simp only [← Bicategory.whiskerLeft_comp]
      try simp only [Category.assoc]
      try simp only [Category.assoc] at H
      exact congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))) ◁ (z)))))) H
    have H3 := congrArg (fun z => (rcLblockSwapOpStep43_aux_S15 d M N P).hom ≫ (RcLSideALeaf.kR43Step16 d M N P).hom ≫ z ≫ (RcLSideALeaf.kR42Step17 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S17 d M N P).hom) H2
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id] using H3
  have far18 : (rcLblockSwapOpStep43_aux_S17 d M N P).hom ≫ (RcLSideALeaf.kR43Step18 d M N P).hom = (RcLSideALeaf.kR42Step18 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S18 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S17, rcLblockSwapOpStep43_aux_S18, RcLSideALeaf.kR42Step18, RcLSideALeaf.kR43Step18, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))).symm))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far19 : (rcLblockSwapOpStep43_aux_S18 d M N P).hom ≫ (RcLSideALeaf.kR43Step19 d M N P).hom = (RcLSideALeaf.kR42Step19 d M N P).hom ≫ (rcLblockSwapOpStep43_aux_S19 d M N P).hom := by
    simp only [rcLblockSwapOpStep43_aux_S18, rcLblockSwapOpStep43_aux_S19, RcLSideALeaf.kR42Step19, RcLSideALeaf.kR43Step19, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [eA2]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)))) ◁ (z)))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual ((RcLSideALeaf.kR42Aux2 d M N P).symm))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have canc : (rcLblockSwapOpStep43_aux_S19 d M N P).hom ≫ (RcLSideALeaf.kR43Step20 d M N P).hom = 𝟙 _ := by
    simp only [rcLblockSwapOpStep43_aux_S19, RcLSideALeaf.kR43Step20, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    simp only [tlComp₂₂_symm, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Bicategory.hom_inv_whiskerRight_assoc, Bicategory.inv_hom_whiskerRight_assoc, Bicategory.hom_inv_whiskerRight, Bicategory.inv_hom_whiskerRight, Bicategory.whiskerLeft_hom_inv_assoc, Bicategory.whiskerLeft_inv_hom_assoc, Bicategory.whiskerLeft_hom_inv, Bicategory.whiskerLeft_inv_hom, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  have e21 : (RcLSideALeaf.kR43Step21 d M N P).hom = (RcLSideALeaf.kR42Step20 d M N P).hom := rfl
  have e22 : (RcLSideALeaf.kR43Step22 d M N P).hom = (RcLSideALeaf.kR42Step21 d M N P).hom := rfl
  have e23 : (RcLSideALeaf.kR43Step23 d M N P).hom = (RcLSideALeaf.kR42Step22 d M N P).hom := rfl
  have e24 : (RcLSideALeaf.kR43Step24 d M N P).hom = (RcLSideALeaf.kR42Step23 d M N P).hom := rfl
  have e25 : (RcLSideALeaf.kR43Step25 d M N P).hom = (RcLSideALeaf.kR42Step24 d M N P).hom := rfl
  have e26 : (RcLSideALeaf.kR43Step26 d M N P).hom = (RcLSideALeaf.kR42Step25 d M N P).hom := rfl
  have e27 : (RcLSideALeaf.kR43Step27 d M N P).hom = (RcLSideALeaf.kR42Step26 d M N P).hom := rfl
  have e28 : (RcLSideALeaf.kR43Step28 d M N P).hom = (RcLSideALeaf.kR42Step27 d M N P).hom := rfl
  have e29 : (RcLSideALeaf.kR43Step29 d M N P).hom = (RcLSideALeaf.kR42Step28 d M N P).hom := rfl
  have e30 : (RcLSideALeaf.kR43Step30 d M N P).hom = (RcLSideALeaf.kR42Step29 d M N P).hom := rfl
  have e31 : (RcLSideALeaf.kR43Step31 d M N P).hom = (RcLSideALeaf.kR42Step30 d M N P).hom := rfl
  have e32 : (RcLSideALeaf.kR43Step32 d M N P).hom = (RcLSideALeaf.kR42Step31 d M N P).hom := rfl
  simp only [RcLSideALeaf.kR42C, RcLSideALeaf.kR43C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [reassoc_of% far4]
  rw [reassoc_of% far5]
  rw [← reassoc_of% hex6]
  rw [reassoc_of% far8]
  rw [reassoc_of% far9]
  rw [reassoc_of% far10]
  rw [reassoc_of% far11]
  rw [reassoc_of% far12]
  rw [reassoc_of% far13]
  rw [reassoc_of% far14]
  rw [reassoc_of% far15]
  rw [← reassoc_of% hex16]
  rw [reassoc_of% far18]
  rw [reassoc_of% far19]
  rw [reassoc_of% canc]
  rw [e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
