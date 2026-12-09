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
# rcL_sideA_leaf: the κ-square of the cast step `rcLg1sAOpStep15` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL14` (κ of the word before) and `kL15` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLg1sAOpStep15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sAOpStep15 d M N P) := by
  unfold rcLg1sAOpStep15
  kit_closure

/-! ### The end bridge: the step's move (`HRm`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLg1sAOpStep15Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL14Word18 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLg1sAOpStep15Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- The word after step 1: `Cc, C1, E8, cross_C1_u5+cross_C1_u8, C5, Eb, M, N, P, E6, Ca, Ed, b, bp, Ex, C2`. -/
abbrev ceRcLg1sAOpStep15Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 1: hexagon merge of `cross_C1_u5`, `cross_C1_u8`. -/
noncomputable def ceRcLg1sAOpStep15Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sAOpStep15Word0 d M N P ≅ ceRcLg1sAOpStep15Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ d.dual (tlComp₂₁ A ((ceRcLg1sAOpStep15Aux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso ((hexRVar₁ (A ⊗ d.dual) A d.dual).symm) (assoc A d.dual (A ⊗ d.dual)))))) _))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sAOpStep15Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sAOpStep15Step1 d M N P) := by
  unfold ceRcLg1sAOpStep15Step1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLg1sAOpStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL14Word18 d M N P = RcLSideALeaf.kL15Word17 d M N P := by
  have e := (ceRcLg1sAOpStep15Step1_isCast d M N P).choose
  simp only [ceRcLg1sAOpStep15Word0, ceRcLg1sAOpStep15Word1, kL14Word18, kL15Word17, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R1HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R2HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R3HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R4HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R5HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R6HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R7HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R8HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R9HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) :=
  rebr (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R9HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R10HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) :=
  rebr (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R10HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R11HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) :=
  rebr (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R11HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R12HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) :=
  rebr (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLg1sAOpStep15R12HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))))

syntax "cc_rcLg1sAOpStep15" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sAOpStep15) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sAOpStep15)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sAOpStep15)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sAOpStep15)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sAOpStep15)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sAOpStep15; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sAOpStep15; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sAOpStep15; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sAOpStep15; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sAOpStep15)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sAOpStep15)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sAOpStep15)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sAOpStep15))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ex', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 10/9 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step1 d M N P).hom (RcLSideALeaf.kL15Step1 d M N P).hom := by
  have bR1b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R1HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) := by
    rw [CastConj.comp_congr_tail_jump (bR1b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step1, kL15Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 9 (apply CastConj.merge_W)
  iterate 8 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ed', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 8/7 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step3 d M N P).hom (RcLSideALeaf.kL15Step3 d M N P).hom := by
  have bR2b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R2HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) := by
    rw [CastConj.comp_congr_tail_jump (bR2b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step3, kL15Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 7 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('Ca', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 7/6 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step4 d M N P).hom (RcLSideALeaf.kL15Step4 d M N P).hom := by
  have bR3b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R3HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (bR3b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step4, kL15Step4, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 6 (apply CastConj.merge_W)
  iterate 5 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('E6', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 6/5 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step5 d M N P).hom (RcLSideALeaf.kL15Step5 d M N P).hom := by
  have bR4b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R4HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) := by
    rw [CastConj.comp_congr_tail_jump (bR4b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step5, kL15Step5, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('N', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 5/4 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step6 d M N P).hom (RcLSideALeaf.kL15Step6 d M N P).hom := by
  have bR5b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R5HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) := by
    rw [CastConj.comp_congr_tail_jump (bR5b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step6, kL15Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('M', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 4/3 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step7 d M N P).hom (RcLSideALeaf.kL15Step7 d M N P).hom := by
  have bR6b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R6HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (bR6b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step7, kL15Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 3 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Eb', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 3/2 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step8 d M N P).hom (RcLSideALeaf.kL15Step8 d M N P).hom := by
  have bR7b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R7HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) := by
    rw [CastConj.comp_congr_tail_jump (bR7b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step8, kL15Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_8 of κ(w) against Σ_8 of the side: the same swap `('C5', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 2 common layers peeled, the prefix region of 2/1 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step9 d M N P).hom (RcLSideALeaf.kL15Step9 d M N P).hom := by
  have bR8b1 : IsCastIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcLg1sAOpStep15R8HBAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) = ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
    rw [bR8b1.choose]
    try simp only [Category.assoc]
  simp only [kL14Step9, kL15Step9, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('Ex', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 3 common layers peeled, the prefix region of 10/9 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step13 d M N P).hom (RcLSideALeaf.kL15Step12 d M N P).hom := by
  have bR9b1 : IsCastIso ((tpRcLg1sAOpStep15R9HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) (whiskerRightIso (tlIso d.dual (tlIso A (hexRVar₁ (A ⊗ d.dual) A d.dual))) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) ≪≫ (tpRcLg1sAOpStep15R9HBAux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) := by
    rw [CastConj.comp_congr_tail_jump (bR9b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step13, kL15Step12, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 9 (apply CastConj.merge_W)
  iterate 8 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_10 of κ(w) against Σ_10 of the side: the same swap `('Ed', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 3 common layers peeled, the prefix region of 8/7 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step15 d M N P).hom (RcLSideALeaf.kL15Step14 d M N P).hom := by
  have bR10b1 : IsCastIso ((tpRcLg1sAOpStep15R10HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) (whiskerRightIso (tlIso d.dual (tlIso A (hexRVar₁ (A ⊗ d.dual) A d.dual))) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) ≪≫ (tpRcLg1sAOpStep15R10HBAux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (bR10b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step15, kL15Step14, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 7 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('Ca', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 3 common layers peeled, the prefix region of 7/6 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step16 d M N P).hom (RcLSideALeaf.kL15Step15 d M N P).hom := by
  have bR11b1 : IsCastIso ((tpRcLg1sAOpStep15R11HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) (whiskerRightIso (tlIso d.dual (tlIso A (hexRVar₁ (A ⊗ d.dual) A d.dual))) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) ≪≫ (tpRcLg1sAOpStep15R11HBAux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) := by
    rw [CastConj.comp_congr_tail_jump (bR11b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step16, kL15Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 6 (apply CastConj.merge_W)
  iterate 5 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('E6', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 3 common layers peeled, the prefix region of 6/5 letters merged). -/
theorem castSq_rcLg1sAOpStep15_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL14Step17 d M N P).hom (RcLSideALeaf.kL15Step16 d M N P).hom := by
  have bR12b1 : IsCastIso ((tpRcLg1sAOpStep15R12HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) (whiskerRightIso (tlIso d.dual (tlIso A (hexRVar₁ (A ⊗ d.dual) A d.dual))) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) ≪≫ (tpRcLg1sAOpStep15R12HBAux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) := by
    rw [CastConj.comp_congr_tail_jump (bR12b1.choose)]
    try simp only [Category.assoc]
  simp only [kL14Step17, kL15Step16, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep15
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLg1sAOpStep15`** (engine kind `HRm`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sAOpStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep15 d M N P).hom ≫ (RcLSideALeaf.kL15C d M N P).hom = (RcLSideALeaf.kL14C d M N P).hom ≫ eqToHom (castEnd_rcLg1sAOpStep15 d M N P) := by
  simp only [kL14C, kL15C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL14C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sAOpStep15_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head1 d M N P) (CastConj.cast_left (kL14Step2_isCast d M N P) (CastConj.comp_left (kL15Step2_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head2 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head3 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head4 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head5 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head6 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head7 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head8 d M N P) (CastConj.cast_left (kL14Step10_isCast d M N P) (CastConj.cast_left (kL14Step11_isCast d M N P) (CastConj.cast_left (kL14Step12_isCast d M N P) (CastConj.comp_left (kL15Step10_isCast d M N P) (CastConj.comp_left (kL15Step11_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head9 d M N P) (CastConj.cast_left (kL14Step14_isCast d M N P) (CastConj.comp_left (kL15Step13_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head10 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep15_head11 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLg1sAOpStep15_head12 d M N P) (kL15Step17_isCast d M N P)) (kL14Step18_isCast d M N P))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
