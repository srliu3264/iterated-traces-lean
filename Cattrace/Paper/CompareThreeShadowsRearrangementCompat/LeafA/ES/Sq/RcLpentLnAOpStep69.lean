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
# rcL_sideA_leaf: the κ-square of the Σ step `rcLpentLnAOpStep69` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR114` (κ of the word before) and `kR115` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square `rcLpentLnAOpStep69`: the step's own swap at the intermediate words of κ(w) = `kR114`, each a 2-cell
`kR114Word_j ⟶ kR115Word_j`; κ(w′) = `kR115` performs the same Σ-steps in another order (far commutations). -/
/-- The carried swap at `kR114Word1` (letters 20, 21). -/
noncomputable def rcLpentLnAOpStep69_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR114Word1 d M N P ⟶ RcLSideALeaf.kR115Word1 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))))) ≫ (assocInv d.dual A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ ((((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ◁ ((𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ◁ ((((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ◁ ((𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ◁ ((((sinkTopEmptyPast d.coevDual d.ev).symm)).hom)))))))))))))))))))
/-- Far commutation: the carried swap (letters 20, 21) and κ-step 1 (`Step 1: `C5` (inserted above the pair of `C2`) past `C2``, letters 11, 12). -/
theorem rcLpentLnAOpStep69_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep69 d M N P).hom ≫ (RcLSideALeaf.kR115Step1 d M N P).hom = (RcLSideALeaf.kR114Step1 d M N P).hom ≫ rcLpentLnAOpStep69_aux_S1 d M N P := by
  simp only [rcLpentLnAOpStep69, rcLpentLnAOpStep69_aux_S1, RcLSideALeaf.kR114Step1, RcLSideALeaf.kR115Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))))) ≫ (assocInv d.dual A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ ((((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ◁ (z))))))))))) (sigma_far_comm ((tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ◁ ((𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (A ⊗ d.dual)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ◁ ((((assocInv A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc A A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ◁ ((𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ◁ ((((sinkTopEmptyPast d.coevDual d.ev).symm)).hom)))))))))
  simp only [Iso.symm_hom] at T
  exact T.symm

/-- The carried swap at `kR114Word1` is κ(w)'s own step 2. -/
theorem rcLpentLnAOpStep69_aux_eS (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLpentLnAOpStep69_aux_S1 d M N P = (RcLSideALeaf.kR114Step2 d M N P).hom := by
  simp only [rcLpentLnAOpStep69_aux_S1, RcLSideALeaf.kR114Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]

/-- The Σ-sequences differ: κ(w) [('C2', 'C5'), ('Ca', 'Ex'), ('E6', 'Ex'), ('Ed', 'Ex')], the side [('Ca', 'Ex'), ('C2', 'C5'), ('E6', 'Ex'), ('Ed', 'Ex')]. -/
@[reassoc]
theorem kapSq_rcLpentLnAOpStep69 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep69 d M N P).hom ≫ (RcLSideALeaf.kR115C d M N P).hom = (RcLSideALeaf.kR114C d M N P).hom := by
  simp only [RcLSideALeaf.kR114C, RcLSideALeaf.kR115C, Iso.trans_hom]
  have eT2 : (RcLSideALeaf.kR115Step2 d M N P).hom = (RcLSideALeaf.kR114Step3 d M N P).hom := rfl
  have eT3 : (RcLSideALeaf.kR115Step3 d M N P).hom = (RcLSideALeaf.kR114Step4 d M N P).hom := rfl
  have eT4 : (RcLSideALeaf.kR115Step4 d M N P).hom = (RcLSideALeaf.kR114Step5 d M N P).hom := rfl
  rw [reassoc_of% rcLpentLnAOpStep69_aux_far1 d M N P, rcLpentLnAOpStep69_aux_eS]
  rw [eT2, eT3, eT4]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
