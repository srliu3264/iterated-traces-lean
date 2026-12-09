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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts3
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep41` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL75` (κ of the word before) and `kL76` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep41` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts3): cited, not restated. -/

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLbrAslotStep41MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL75Word4 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLbrAslotStep41MAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual)) ≫ (𝟙 A ⊗ₘ (braid A d.dual))) ≅ ((𝟙 (A ⊗ (A ⊗ d.dual))) ≫ (((assocInv A A d.dual) ≫ (((braid A A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A A d.dual) ≫ ((𝟙 A ⊗ₘ (braid A d.dual)) ≫ (assocInv A d.dual A))))) ≫ (assoc A d.dual A))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLbrAslotStep41MAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A)) ≅ ((𝟙 (A ⊗ (A ⊗ d.dual))) ≫ ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A))) :=
  rebr (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))

/-- The word after step 1: `Cc, C1, E8, Eb, C5, M, N, P, cross_E8_o3, cross_C5_u6, cross_C5_u7, beta1, beta2, beta4, beta3, ba, E6, Ca, bba, bbb, bp, Ex, Ed, C2`. -/
abbrev ceRcLbrAslotStep41MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assocInv (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ≫ (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 1: hexagon split of `bb` at `nA`. -/
noncomputable def ceRcLbrAslotStep41MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLbrAslotStep41MAWord0 d M N P ≅ ceRcLbrAslotStep41MAWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((ceRcLbrAslotStep41MAAux2 d M N P) ≪≫ ((ceRcLbrAslotStep41MAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (A ⊗ d.dual))) (whiskerRightIso ((hexRVar₁ A A d.dual).symm) (assoc A d.dual A))).symm)))) _ ≪≫ α_ _ _ _)))))))))))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLbrAslotStep41MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLbrAslotStep41MAStep1 d M N P) := by
  unfold ceRcLbrAslotStep41MAStep1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLbrAslotStep41 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL75Word4 d M N P = RcLSideALeaf.kL76Word4 d M N P := by
  have e := (ceRcLbrAslotStep41MAStep1_isCast d M N P).choose
  simp only [ceRcLbrAslotStep41MAWord0, ceRcLbrAslotStep41MAWord1, kL75Word4, kL76Word4, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLbrAslotStep41R1HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A))))) ≅ ((𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A (A ⊗ d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) :=
  rebr (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLbrAslotStep41R1HAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A A d.dual) ≫ (((braid A A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A A d.dual) ≫ ((𝟙 A ⊗ₘ (braid A d.dual)) ≫ (assocInv A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual)))))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual)))))))

syntax "cc_rcLbrAslotStep41" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLbrAslotStep41) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLbrAslotStep41)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLbrAslotStep41)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLbrAslotStep41)
      | (apply Cattrace.CastConj.merge_W; cc_rcLbrAslotStep41)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLbrAslotStep41; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLbrAslotStep41; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLbrAslotStep41; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLbrAslotStep41; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLbrAslotStep41)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLbrAslotStep41)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLbrAslotStep41)
      | (apply Cattrace.CastConj.comp_right; cc_rcLbrAslotStep41))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ed', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 18 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcLbrAslotStep41_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL75Step2 d M N P).hom (RcLSideALeaf.kL76Step2 d M N P).hom := by
  have bR1a1 : IsCastIso ((tpRcLbrAslotStep41R1HAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) (whiskerRightIso (tlIso d.dual (tlIso A (tlIso d.dual (hexRVar₁ A A d.dual)))) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≪≫ (tpRcLbrAslotStep41R1HAAux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) := by
    rw [bR1a1.choose]
    try simp only [Category.assoc]
  simp only [kL75Step2, kL76Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 18 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLbrAslotStep41
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLbrAslotStep41`** (engine kind `unmerge_r_10`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep41 d M N P).hom ≫ (RcLSideALeaf.kL76C d M N P).hom = (RcLSideALeaf.kL75C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep41 d M N P) := by
  simp only [kL75C, kL76C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL75C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep41 d M N P) (CastConj.cast_left (kL75Step1_isCast d M N P) (CastConj.comp_left (kL76Step1_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLbrAslotStep41_head1 d M N P) (IsCast.comp (kL76Step3_isCast d M N P) (kL76Step4_isCast d M N P))) (IsCast.comp (kL75Step3_isCast d M N P) (kL75Step4_isCast d M N P)))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
