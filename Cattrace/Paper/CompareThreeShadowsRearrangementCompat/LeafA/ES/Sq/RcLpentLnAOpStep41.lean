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
# rcL_sideA_leaf: the κ-square of the Σ step `rcLpentLnAOpStep41` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR86` (κ of the word before) and `kR87` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square `rcLpentLnAOpStep41`: the step's own swap at the intermediate words of κ(w) = `kR86`, each a 2-cell
`kR86Word_j ⟶ kR87Word_j`; κ(w′) = `kR87` performs the same Σ-steps in another order (far commutations). -/
/-- The carried swap at `kR86Word1` (letters 7, 8). -/
noncomputable def rcLpentLnAOpStep41_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR86Word1 d M N P ⟶ RcLSideALeaf.kR87Word1 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ ((𝟙 A ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))))) ≫ (assocInv d.dual A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ (((α_ _ _ _).inv ≫ ((blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))))))).hom ▷ ((((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))))))) ≫ (α_ _ _ _).hom)))))))
/-- Far commutation: the carried swap (letters 7, 8) and κ-step 1 (`Step 1: `C5` (inserted above the pair of `C2`) past `C2``, letters 10, 11). -/
theorem rcLpentLnAOpStep41_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep41 d M N P).hom ≫ (RcLSideALeaf.kR87Step1 d M N P).hom = (RcLSideALeaf.kR86Step1 d M N P).hom ≫ rcLpentLnAOpStep41_aux_S1 d M N P := by
  simp only [rcLpentLnAOpStep41, rcLpentLnAOpStep41_aux_S1, RcLSideALeaf.kR86Step1, RcLSideALeaf.kR87Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ ((𝟙 A ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))))) ≫ (assocInv d.dual A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((d.dual ⊗ A) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ (z))))))) (sigma_far_comm ((blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))))))) ((((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))) ≫ (α_ _ _ _).hom))))
  exact T

/-- The carried swap at `kR86Word1` is κ(w)'s own step 2. -/
theorem rcLpentLnAOpStep41_aux_eS (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLpentLnAOpStep41_aux_S1 d M N P = (RcLSideALeaf.kR86Step2 d M N P).hom := by
  simp only [rcLpentLnAOpStep41_aux_S1, RcLSideALeaf.kR86Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]

/-- The Σ-sequences differ: κ(w) [('C2', 'C5'), ('P', 'M'), ('Ca', 'N'), ('E6', 'N'), ('C2', 'N')], the side [('P', 'M'), ('C2', 'C5'), ('Ca', 'N'), ('E6', 'N'), ('C2', 'N')]. -/
@[reassoc]
theorem kapSq_rcLpentLnAOpStep41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep41 d M N P).hom ≫ (RcLSideALeaf.kR87C d M N P).hom = (RcLSideALeaf.kR86C d M N P).hom := by
  simp only [RcLSideALeaf.kR86C, RcLSideALeaf.kR87C, Iso.trans_hom]
  have eT2 : (RcLSideALeaf.kR87Step2 d M N P).hom = (RcLSideALeaf.kR86Step3 d M N P).hom := rfl
  have eT3 : (RcLSideALeaf.kR87Step3 d M N P).hom = (RcLSideALeaf.kR86Step4 d M N P).hom := rfl
  have eT4 : (RcLSideALeaf.kR87Step4 d M N P).hom = (RcLSideALeaf.kR86Step5 d M N P).hom := rfl
  have eT5 : (RcLSideALeaf.kR87Step5 d M N P).hom = (RcLSideALeaf.kR86Step6 d M N P).hom := rfl
  have eT6 : (RcLSideALeaf.kR87Step6 d M N P).hom = (RcLSideALeaf.kR86Step7 d M N P).hom := rfl
  have eT7 : (RcLSideALeaf.kR87Step7 d M N P).hom = (RcLSideALeaf.kR86Step8 d M N P).hom := rfl
  have eT8 : (RcLSideALeaf.kR87Step8 d M N P).hom = (RcLSideALeaf.kR86Step9 d M N P).hom := rfl
  have eT9 : (RcLSideALeaf.kR87Step9 d M N P).hom = (RcLSideALeaf.kR86Step10 d M N P).hom := rfl
  have eT10 : (RcLSideALeaf.kR87Step10 d M N P).hom = (RcLSideALeaf.kR86Step11 d M N P).hom := rfl
  have eT11 : (RcLSideALeaf.kR87Step11 d M N P).hom = (RcLSideALeaf.kR86Step12 d M N P).hom := rfl
  rw [reassoc_of% rcLpentLnAOpStep41_aux_far1 d M N P, rcLpentLnAOpStep41_aux_eS]
  rw [eT2, eT3, eT4, eT5, eT6, eT7, eT8, eT9, eT10, eT11]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
