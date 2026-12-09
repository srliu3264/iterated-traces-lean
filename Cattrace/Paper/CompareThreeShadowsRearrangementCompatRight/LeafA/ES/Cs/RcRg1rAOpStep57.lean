import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarPartner

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRg1rAOpStep57` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL56` (κ of the word before) and `kL57` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcRg1rAOpStep57_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rAOpStep57 d M N P) := by
  unfold rcRg1rAOpStep57
  kit_closure

/-! ### The end bridge: the step's move (`slide_overTop`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (2 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcRg1rAOpStep57Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL56Word12 d M N P

/-- The word after step 1: `Cc, E8, Eb, C1, M, N, P, beta1, s8a, Ey, b, bp, s8b, jEb, t1, C7, cross_Ed_slide, Ed, Ca, E6s, C2`. -/
abbrev ceRcRg1rAOpStep57Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 1: (B5) the sink `Ed` slides over the top strand `eyA*`. -/
noncomputable def ceRcRg1rAOpStep57Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcRg1rAOpStep57Word0 d M N P ≅ ceRcRg1rAOpStep57Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ A (tlComp₁₂ d.dual (slideOverTop d.ev d.dual)))))) _ ≪≫ α_ _ _ _)))))))))))))))))

/-- The word after step 2: `Cc, E8, Eb, C1, M, N, P, beta1, s8a, Ey, b, bp, s8b, jEb, t1, cross_Ed_slide, C7, Ed, Ca, E6s, C2`. -/
abbrev ceRcRg1rAOpStep57Word2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 2: `cross_Ed_slide` past `C7`. -/
noncomputable def ceRcRg1rAOpStep57Step2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcRg1rAOpStep57Word1 d M N P ≅ ceRcRg1rAOpStep57Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)))))))).symm) _ ≪≫ α_ _ _ _))))))))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcRg1rAOpStep57Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcRg1rAOpStep57Step1 d M N P) := by
  unfold ceRcRg1rAOpStep57Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcRg1rAOpStep57Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcRg1rAOpStep57Step2 d M N P) := by
  unfold ceRcRg1rAOpStep57Step2
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcRg1rAOpStep57 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kL56Word12 d M N P = RcRSideALeaf.kL57Word13 d M N P := by
  have e := (ceRcRg1rAOpStep57Step1_isCast d M N P).choose.trans ((ceRcRg1rAOpStep57Step2_isCast d M N P).choose)
  simp only [ceRcRg1rAOpStep57Word0, ceRcRg1rAOpStep57Word1, ceRcRg1rAOpStep57Word2, kL56Word12, kL57Word13, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

syntax "cc_rcRg1rAOpStep57" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcRg1rAOpStep57) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcRg1rAOpStep57)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep57)
      | (apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep57)
      | (apply Cattrace.CastConj.merge_W; cc_rcRg1rAOpStep57)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcRg1rAOpStep57; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcRg1rAOpStep57; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcRg1rAOpStep57; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcRg1rAOpStep57; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcRg1rAOpStep57)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcRg1rAOpStep57)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcRg1rAOpStep57)
      | (apply Cattrace.CastConj.comp_right; cc_rcRg1rAOpStep57))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('E6s', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 10 common layers peeled). -/
theorem castSq_rcRg1rAOpStep57_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL56Step1 d M N P).hom (RcRSideALeaf.kL57Step1 d M N P).hom := by
  have bR11 : IsCastIso (slideOverTop d.ev d.dual) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (bR11.choose))))))]
  simp only [kL56Step1, kL57Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 10 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep57
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('C1', 'Eb')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 2 common layers peeled). -/
theorem castSq_rcRg1rAOpStep57_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL56Step3 d M N P).hom (RcRSideALeaf.kL57Step3 d M N P).hom := by
  have bR21 : IsCastIso (slideOverTop d.ev d.dual) := by
    kit_closure
  have hS : (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (bR21.choose))))))]
  simp only [kL56Step3, kL57Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep57
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_3: KIND-DIFF head — the same swap `('E6s', 'Ed')` spelled by different bricks (κ(w): sink/sink/above, side: sink/sinktop/above): a DEPTH head for a source/sink (`star_core_g` with the source/sink as g₁, BraidSlide §7 rows `heq_srcEmptyPast_*`/`heq_srcBottomPast_*`), not a region transposition (('a jump at the pair', 'tpRcRg1rAOpStep57R3', 0, 16, 15); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcRg1rAOpStep57_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL56Step8 d M N P).hom (RcRSideALeaf.kL57Step9 d M N P).hom := by
  have hslide : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← sinkLetter_eq_slide]
  have hc : IsCastIso (blockInterchange d.ev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))) := by kit_closure
  have K := star_partner_sink_symm [A, d.dual, A] d.ev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)))) hslide hc (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)))))) (heq_id_id_tensorHom d.dual A _).symm
  simp only [nestComp₂₂, nestHom] at K
  unfold kL56Step8 kL57Step9
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 15 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact (CastConj.splice_left _ K.symm).symm

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('E6s', 'Ca')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 15 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcRg1rAOpStep57_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL56Step9 d M N P).hom (RcRSideALeaf.kL57Step10 d M N P).hom := by
  have bR41 : IsCastIso (slideOverTop d.ev d.dual) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))))) := by
    rw [CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (bR41.choose)))))))]
    try simp only [Category.assoc]
  simp only [kL56Step9, kL57Step10, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 15 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep57
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('E6s', 'C7')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 15 common layers peeled, the prefix region of 2/3 letters merged). -/
theorem castSq_rcRg1rAOpStep57_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL56Step10 d M N P).hom (RcRSideALeaf.kL57Step11 d M N P).hom := by
  have bR51 : IsCastIso (slideOverTop d.ev d.dual) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (bR51.choose))))))))]
    try simp only [Category.assoc]
  simp only [kL56Step10, kL57Step11, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 15 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep57
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('Ca', 'C7')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 15 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcRg1rAOpStep57_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL56Step11 d M N P).hom (RcRSideALeaf.kL57Step12 d M N P).hom := by
  have bR61 : IsCastIso (slideOverTop d.ev d.dual) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))))) := by
    rw [CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (bR61.choose)))))))]
    try simp only [Category.assoc]
  simp only [kL56Step11, kL57Step12, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 15 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep57
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_7: KIND-DIFF head — the same swap `('Ed', 'C7')` spelled by different bricks (κ(w): sink/sink/below, side: sinktop/sink/below): a DEPTH head for a source/sink (`star_core_g` with the source/sink as g₁, BraidSlide §7 rows `heq_srcEmptyPast_*`/`heq_srcBottomPast_*`), not a region transposition (('a jump at the pair', 'tpRcRg1rAOpStep57R7', 0, 15, 15); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcRg1rAOpStep57_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL56Step12 d M N P).hom (RcRSideALeaf.kL57Step13 d M N P).hom := by
  have hslide : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, ← sinkLetter_eq_slide]
  have hc : IsCastIso (blockInterchange d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual)))))))) := by kit_closure
  have K := star_partner_sink [] d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))) hslide hc (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))))) (heq_id_id_tensorHom A d.dual _).symm
  simp only [nestComp₂₂, nestHom] at K
  unfold kL56Step12 kL57Step13
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 15 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact (CastConj.splice_left _ K.symm).symm

/-- **κ-square of the cast step `rcRg1rAOpStep57`** (engine kind `slide_overTop`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRg1rAOpStep57 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep57 d M N P).hom ≫ (RcRSideALeaf.kL57C d M N P).hom = (RcRSideALeaf.kL56C d M N P).hom ≫ eqToHom (castEnd_rcRg1rAOpStep57 d M N P) := by
  simp only [kL56C, kL57C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL56C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRg1rAOpStep57_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep57_head1 d M N P) (CastConj.cast_left (kL56Step2_isCast d M N P) (CastConj.comp_left (kL57Step2_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep57_head2 d M N P) (CastConj.cast_left (kL56Step4_isCast d M N P) (CastConj.cast_left (kL56Step5_isCast d M N P) (CastConj.cast_left (kL56Step6_isCast d M N P) (CastConj.cast_left (kL56Step7_isCast d M N P) (CastConj.comp_left (kL57Step4_isCast d M N P) (CastConj.comp_left (kL57Step5_isCast d M N P) (CastConj.comp_left (kL57Step6_isCast d M N P) (CastConj.comp_left (kL57Step7_isCast d M N P) (CastConj.comp_left (kL57Step8_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep57_head3 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep57_head4 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep57_head5 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep57_head6 d M N P) (castSq_rcRg1rAOpStep57_head7 d M N P))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
