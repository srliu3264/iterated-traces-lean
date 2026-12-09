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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.TopInsertHexRows
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep44` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR43` (κ of the word before) and `kR44` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (`C2`, `C1`) at the intermediate words of κ(w) = `kR43`, each a 2-cell `kR43Word_j ⟶ kR44Word_j`; it meets its undo (`kR44Step12`) and cancels. -/

/-- The carried swap (`C2`, `C1`) at `kR43Word1`. -/
noncomputable def rcLblockSwapOpStep44_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word1 d M N P ⟶ RcLSideALeaf.kR44Word1 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (((α_ _ _ _).inv ≫ (sinkSrcSwapBelow d.coevDual d.coev).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (`C2`, `C1`) at `kR43Word2`. -/
noncomputable def rcLblockSwapOpStep44_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word2 d M N P ⟶ RcLSideALeaf.kR44Word2 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (((α_ _ _ _).inv ≫ (sinkSrcSwapBelow d.coevDual d.coev).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (`C2`, `C1`) at `kR43Word3`. -/
noncomputable def rcLblockSwapOpStep44_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word3 d M N P ⟶ RcLSideALeaf.kR44Word3 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (((α_ _ _ _).inv ≫ (sinkSrcSwapBelow d.coevDual d.coev).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (`C2`, `C1`) at `kR43Word4`. -/
noncomputable def rcLblockSwapOpStep44_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word4 d M N P ⟶ RcLSideALeaf.kR44Word4 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (((α_ _ _ _).inv ≫ (sinkSrcSwapBelow d.coevDual d.coev).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (`C2`, `C1`) at `kR43Word5`. -/
noncomputable def rcLblockSwapOpStep44_aux_S5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word5 d M N P ⟶ RcLSideALeaf.kR44Word5 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (((α_ _ _ _).inv ≫ (sinkSrcSwapBelow d.coevDual d.coev).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (`C2`, `C1`) at `kR43Word6`. -/
noncomputable def rcLblockSwapOpStep44_aux_S6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word6 d M N P ⟶ RcLSideALeaf.kR44Word6 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (((α_ _ _ _).inv ≫ (sinkSrcSwapBelow d.coevDual d.coev).inv ▷ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (`C2`, `C1`) at `kR43Word8`. -/
noncomputable def rcLblockSwapOpStep44_aux_S8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word8 d M N P ⟶ RcLSideALeaf.kR44Word8 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (srcTopPast d.coevDual d.coev))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))))

/-- The carried swap (`C2`, `C1`) at `kR43Word9`. -/
noncomputable def rcLblockSwapOpStep44_aux_S9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word9 d M N P ⟶ RcLSideALeaf.kR44Word9 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (srcTopPast d.coevDual d.coev))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))))

/-- The carried swap (`C2`, `C1`) at `kR43Word10`. -/
noncomputable def rcLblockSwapOpStep44_aux_S10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word10 d M N P ⟶ RcLSideALeaf.kR44Word10 d M N P :=
  d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (srcTopPast d.coevDual d.coev))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))))

/-- The carried swap (`C2`, `C1`) at `kR43Word11`. -/
noncomputable def rcLblockSwapOpStep44_aux_S11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR43Word11 d M N P ⟶ RcLSideALeaf.kR44Word11 d M N P :=
  d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (srcTopPast d.coevDual d.coev))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))))

/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('C2', 'Cc'), ('C1', 'Cc'), ('P', 'Cc'), ('E8', 'Cc'), ('P', 'C1'), ('E8', 'C1'), ('E6', 'Eb'), ('M', 'C5'), ('C2', 'C5'), ('P', 'C5'), ('C2', 'M'), ('P', 'M'), ('Ca', 'N'), ('E6', 'N'), ('C2', 'Eb'), ('C2', 'N'), ('P', 'Eb'), ('M', 'Eb'), ('P', 'N')], the side [('C1', 'C2'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('C2', 'Cc'), ('P', 'Cc'), ('E8', 'Cc'), ('C2', 'C1'), ('P', 'C1'), ('E8', 'C1'), ('E6', 'Eb'), ('M', 'C5'), ('C2', 'C5'), ('P', 'C5'), ('C2', 'M'), ('P', 'M'), ('Ca', 'N'), ('E6', 'N'), ('C2', 'Eb'), ('C2', 'N'), ('P', 'Eb'), ('M', 'Eb'), ('P', 'N')]. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep44 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep44 d M N P).hom ≫ (RcLSideALeaf.kR44C d M N P).hom = (RcLSideALeaf.kR43C d M N P).hom := by
  have eA1 : RcLSideALeaf.kR44Aux1 d M N P = RcLSideALeaf.kR43Aux1 d M N P := rfl
  have eA2 : RcLSideALeaf.kR44Aux2 d M N P = RcLSideALeaf.kR43Aux2 d M N P := rfl
  have eA3 : RcLSideALeaf.kR44Aux3 d M N P = RcLSideALeaf.kR43Aux3 d M N P := rfl
  have eA4 : RcLSideALeaf.kR44Aux4 d M N P = RcLSideALeaf.kR43Aux4 d M N P := rfl
  have eA5 : RcLSideALeaf.kR44Aux5 d M N P = RcLSideALeaf.kR43Aux5 d M N P := rfl
  have eA6 : RcLSideALeaf.kR44Aux6 d M N P = RcLSideALeaf.kR43Aux6 d M N P := rfl
  have far1 : (rcLblockSwapOpStep44 d M N P).hom ≫ (RcLSideALeaf.kR44Step1 d M N P).hom = (RcLSideALeaf.kR43Step1 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S1 d M N P := by
    simp only [rcLblockSwapOpStep44, rcLblockSwapOpStep44_aux_S1, RcLSideALeaf.kR43Step1, RcLSideALeaf.kR44Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) (sigma_far_comm ((sinkSrcSwapBelow d.coevDual d.coev).symm) ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))) ≫ (α_ _ _ _).hom))))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far2 : rcLblockSwapOpStep44_aux_S1 d M N P ≫ (RcLSideALeaf.kR44Step2 d M N P).hom = (RcLSideALeaf.kR43Step2 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S2 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S1, rcLblockSwapOpStep44_aux_S2, RcLSideALeaf.kR43Step2, RcLSideALeaf.kR44Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) (sigma_far_comm ((sinkSrcSwapBelow d.coevDual d.coev).symm) ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))) ≫ (α_ _ _ _).hom)))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far3 : rcLblockSwapOpStep44_aux_S2 d M N P ≫ (RcLSideALeaf.kR44Step3 d M N P).hom = (RcLSideALeaf.kR43Step3 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S3 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S2, rcLblockSwapOpStep44_aux_S3, RcLSideALeaf.kR43Step3, RcLSideALeaf.kR44Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) (sigma_far_comm ((sinkSrcSwapBelow d.coevDual d.coev).symm) ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far4 : rcLblockSwapOpStep44_aux_S3 d M N P ≫ (RcLSideALeaf.kR44Step4 d M N P).hom = (RcLSideALeaf.kR43Step4 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S4 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S3, rcLblockSwapOpStep44_aux_S4, RcLSideALeaf.kR43Step4, RcLSideALeaf.kR44Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) (sigma_far_comm ((sinkSrcSwapBelow d.coevDual d.coev).symm) ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far5 : rcLblockSwapOpStep44_aux_S4 d M N P ≫ (RcLSideALeaf.kR44Step5 d M N P).hom = (RcLSideALeaf.kR43Step5 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S5 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S4, rcLblockSwapOpStep44_aux_S5, RcLSideALeaf.kR43Step5, RcLSideALeaf.kR44Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) (sigma_far_comm ((sinkSrcSwapBelow d.coevDual d.coev).symm) ((M ⊗ₘ 𝟙 d.dual) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far6 : rcLblockSwapOpStep44_aux_S5 d M N P ≫ (RcLSideALeaf.kR44Step6 d M N P).hom = (RcLSideALeaf.kR43Step6 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S6 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S5, rcLblockSwapOpStep44_aux_S6, RcLSideALeaf.kR43Step6, RcLSideALeaf.kR44Step6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) (sigma_far_comm ((sinkSrcSwapBelow d.coevDual d.coev).symm) (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have hex7 : (RcLSideALeaf.kR43Step7 d M N P).hom ≫ (RcLSideALeaf.kR43Step8 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S8 d M N P = rcLblockSwapOpStep44_aux_S6 d M N P ≫ (RcLSideALeaf.kR44Step7 d M N P).hom ≫ (RcLSideALeaf.kR44Step8 d M N P).hom := by
    have H := sigma_hexagon_src_sinkTop d.coevDual d.coev d.coev ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))
    try simp only [tlComp₂₂_symm, Iso.symm_hom, Iso.symm_inv] at H
    simp only [rcLblockSwapOpStep44_aux_S6, rcLblockSwapOpStep44_aux_S8, RcLSideALeaf.kR43Step7, RcLSideALeaf.kR43Step8, RcLSideALeaf.kR44Step7, RcLSideALeaf.kR44Step8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, tlComp₂₂_symm, Iso.symm_inv]
    try simp only [← Bicategory.whiskerLeft_comp]
    try simp only [Category.assoc]
    try simp only [Category.assoc] at H
    exact congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ (z)))) H
  have far9 : rcLblockSwapOpStep44_aux_S8 d M N P ≫ (RcLSideALeaf.kR44Step9 d M N P).hom = (RcLSideALeaf.kR43Step9 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S9 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S8, rcLblockSwapOpStep44_aux_S9, RcLSideALeaf.kR43Step9, RcLSideALeaf.kR44Step9, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (P ⊗ₘ 𝟙 d.dual)) (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (srcTopPast d.coevDual d.coev))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far10 : rcLblockSwapOpStep44_aux_S9 d M N P ≫ (RcLSideALeaf.kR44Step10 d M N P).hom = (RcLSideALeaf.kR43Step10 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S10 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S9, rcLblockSwapOpStep44_aux_S10, RcLSideALeaf.kR43Step10, RcLSideALeaf.kR44Step10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (srcTopPast d.coevDual d.coev))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far11 : rcLblockSwapOpStep44_aux_S10 d M N P ≫ (RcLSideALeaf.kR44Step11 d M N P).hom = (RcLSideALeaf.kR43Step11 d M N P).hom ≫ rcLblockSwapOpStep44_aux_S11 d M N P := by
    simp only [rcLblockSwapOpStep44_aux_S10, rcLblockSwapOpStep44_aux_S11, RcLSideALeaf.kR43Step11, RcLSideALeaf.kR44Step11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (srcTopPast d.coevDual d.coev))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have canc : rcLblockSwapOpStep44_aux_S11 d M N P ≫ (RcLSideALeaf.kR44Step12 d M N P).hom = 𝟙 _ := by
    simp only [rcLblockSwapOpStep44_aux_S11, RcLSideALeaf.kR44Step12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    simp only [tlComp₂₂_symm, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Bicategory.hom_inv_whiskerRight_assoc, Bicategory.inv_hom_whiskerRight_assoc, Bicategory.hom_inv_whiskerRight, Bicategory.inv_hom_whiskerRight, Bicategory.whiskerLeft_hom_inv_assoc, Bicategory.whiskerLeft_inv_hom_assoc, Bicategory.whiskerLeft_hom_inv, Bicategory.whiskerLeft_inv_hom, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  have e13 : (RcLSideALeaf.kR44Step13 d M N P).hom = (RcLSideALeaf.kR43Step12 d M N P).hom := rfl
  have e14 : (RcLSideALeaf.kR44Step14 d M N P).hom = (RcLSideALeaf.kR43Step13 d M N P).hom := rfl
  have e15 : (RcLSideALeaf.kR44Step15 d M N P).hom = (RcLSideALeaf.kR43Step14 d M N P).hom := rfl
  have e16 : (RcLSideALeaf.kR44Step16 d M N P).hom = (RcLSideALeaf.kR43Step15 d M N P).hom := rfl
  have e17 : (RcLSideALeaf.kR44Step17 d M N P).hom = (RcLSideALeaf.kR43Step16 d M N P).hom := rfl
  have e18 : (RcLSideALeaf.kR44Step18 d M N P).hom = (RcLSideALeaf.kR43Step17 d M N P).hom := rfl
  have e19 : (RcLSideALeaf.kR44Step19 d M N P).hom = (RcLSideALeaf.kR43Step18 d M N P).hom := rfl
  have e20 : (RcLSideALeaf.kR44Step20 d M N P).hom = (RcLSideALeaf.kR43Step19 d M N P).hom := rfl
  have e21 : (RcLSideALeaf.kR44Step21 d M N P).hom = (RcLSideALeaf.kR43Step20 d M N P).hom := rfl
  have e22 : (RcLSideALeaf.kR44Step22 d M N P).hom = (RcLSideALeaf.kR43Step21 d M N P).hom := rfl
  have e23 : (RcLSideALeaf.kR44Step23 d M N P).hom = (RcLSideALeaf.kR43Step22 d M N P).hom := rfl
  have e24 : (RcLSideALeaf.kR44Step24 d M N P).hom = (RcLSideALeaf.kR43Step23 d M N P).hom := rfl
  have e25 : (RcLSideALeaf.kR44Step25 d M N P).hom = (RcLSideALeaf.kR43Step24 d M N P).hom := rfl
  have e26 : (RcLSideALeaf.kR44Step26 d M N P).hom = (RcLSideALeaf.kR43Step25 d M N P).hom := rfl
  have e27 : (RcLSideALeaf.kR44Step27 d M N P).hom = (RcLSideALeaf.kR43Step26 d M N P).hom := rfl
  have e28 : (RcLSideALeaf.kR44Step28 d M N P).hom = (RcLSideALeaf.kR43Step27 d M N P).hom := rfl
  have e29 : (RcLSideALeaf.kR44Step29 d M N P).hom = (RcLSideALeaf.kR43Step28 d M N P).hom := rfl
  have e30 : (RcLSideALeaf.kR44Step30 d M N P).hom = (RcLSideALeaf.kR43Step29 d M N P).hom := rfl
  have e31 : (RcLSideALeaf.kR44Step31 d M N P).hom = (RcLSideALeaf.kR43Step30 d M N P).hom := rfl
  have e32 : (RcLSideALeaf.kR44Step32 d M N P).hom = (RcLSideALeaf.kR43Step31 d M N P).hom := rfl
  have e33 : (RcLSideALeaf.kR44Step33 d M N P).hom = (RcLSideALeaf.kR43Step32 d M N P).hom := rfl
  simp only [RcLSideALeaf.kR43C, RcLSideALeaf.kR44C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [reassoc_of% far4]
  rw [reassoc_of% far5]
  rw [reassoc_of% far6]
  rw [← reassoc_of% hex7]
  rw [reassoc_of% far9]
  rw [reassoc_of% far10]
  rw [reassoc_of% far11]
  rw [reassoc_of% canc]
  rw [e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
