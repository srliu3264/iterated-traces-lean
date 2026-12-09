import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideB_leaf: the κ-square of the Σ step `rcLpentLnBOpInv3` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR177` (κ of the word before) and `kR178` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! The carried swap of the hand square: the step's own swap (`Eb`, `Ex`) at the intermediate words of κ(w) = `kR177`, each a 2-cell `kR177Word_j ⟶ kR178Word_j`; it meets its undo (`kR178Step2`) and cancels. -/

/-- The carried swap (`Eb`, `Ex`) at `kR177Word1`. -/
noncomputable def rcLpentLnBOpStep3_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideBLeaf.kR177Word1 d M N P ≅ RcLSideBLeaf.kR178Word1 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) (whiskerLeftIso (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)))).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual)))))))))) ≪≫ α_ _ _ _)))))

/-- The Σ-sequences differ: κ(w) [('M', 'E8'), ('M', 'Eb'), ('C2', 'C5'), ('P', 'C5'), ('Ed', 'C5'), ('Ex', 'N'), ('Ed', 'P'), ('Ex', 'C5'), ('Ex', 'P')], the side [('Eb', 'Ex'), ('M', 'E8'), ('Ex', 'Eb'), ('M', 'Eb'), ('C2', 'C5'), ('P', 'C5'), ('Ed', 'C5'), ('Ex', 'N'), ('Ed', 'P'), ('Ex', 'C5'), ('Ex', 'P')]. -/
@[reassoc]
theorem kapSq_rcLpentLnBOpInv3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcLpentLnBOpStep3 d M N P).symm).hom ≫ (RcLSideBLeaf.kR178C d M N P).hom = (RcLSideBLeaf.kR177C d M N P).hom := by
  have eA1 : RcLSideBLeaf.kR178Aux1 d M N P = RcLSideBLeaf.kR177Aux1 d M N P := rfl
  have eA2 : RcLSideBLeaf.kR178Aux2 d M N P = RcLSideBLeaf.kR177Aux2 d M N P := rfl
  have eA3 : RcLSideBLeaf.kR178Aux3 d M N P = RcLSideBLeaf.kR177Aux3 d M N P := rfl
  have eA4 : RcLSideBLeaf.kR178Aux4 d M N P = RcLSideBLeaf.kR177Aux4 d M N P := rfl
  have far1 : ((rcLpentLnBOpStep3 d M N P).symm).hom ≫ (RcLSideBLeaf.kR178Step1 d M N P).hom = (RcLSideBLeaf.kR177Step1 d M N P).hom ≫ (rcLpentLnBOpStep3_aux_S1 d M N P).hom := by
    simp only [rcLpentLnBOpStep3, rcLpentLnBOpStep3_aux_S1, RcLSideBLeaf.kR177Step1, RcLSideBLeaf.kR178Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (z))) (sigma_far_comm ((blockInterchange M (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))).symm) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)))).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual)))))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom] at T
    try simp only [Category.assoc] at T
    try simp only [Category.assoc]
    exact T.symm
  have canc : (rcLpentLnBOpStep3_aux_S1 d M N P).hom ≫ (RcLSideBLeaf.kR178Step2 d M N P).hom = 𝟙 _ := by
    simp only [rcLpentLnBOpStep3_aux_S1, RcLSideBLeaf.kR178Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    simp only [tlComp₂₂_symm, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Bicategory.hom_inv_whiskerRight_assoc, Bicategory.whiskerLeft_id]
  have e3 : (RcLSideBLeaf.kR178Step3 d M N P).hom = (RcLSideBLeaf.kR177Step2 d M N P).hom := rfl
  have e4 : (RcLSideBLeaf.kR178Step4 d M N P).hom = (RcLSideBLeaf.kR177Step3 d M N P).hom := rfl
  have e5 : (RcLSideBLeaf.kR178Step5 d M N P).hom = (RcLSideBLeaf.kR177Step4 d M N P).hom := rfl
  have e6 : (RcLSideBLeaf.kR178Step6 d M N P).hom = (RcLSideBLeaf.kR177Step5 d M N P).hom := rfl
  have e7 : (RcLSideBLeaf.kR178Step7 d M N P).hom = (RcLSideBLeaf.kR177Step6 d M N P).hom := rfl
  have e8 : (RcLSideBLeaf.kR178Step8 d M N P).hom = (RcLSideBLeaf.kR177Step7 d M N P).hom := rfl
  have e9 : (RcLSideBLeaf.kR178Step9 d M N P).hom = (RcLSideBLeaf.kR177Step8 d M N P).hom := rfl
  have e10 : (RcLSideBLeaf.kR178Step10 d M N P).hom = (RcLSideBLeaf.kR177Step9 d M N P).hom := rfl
  have e11 : (RcLSideBLeaf.kR178Step11 d M N P).hom = (RcLSideBLeaf.kR177Step10 d M N P).hom := rfl
  have e12 : (RcLSideBLeaf.kR178Step12 d M N P).hom = (RcLSideBLeaf.kR177Step11 d M N P).hom := rfl
  have e13 : (RcLSideBLeaf.kR178Step13 d M N P).hom = (RcLSideBLeaf.kR177Step12 d M N P).hom := rfl
  have e14 : (RcLSideBLeaf.kR178Step14 d M N P).hom = (RcLSideBLeaf.kR177Step13 d M N P).hom := rfl
  have e15 : (RcLSideBLeaf.kR178Step15 d M N P).hom = (RcLSideBLeaf.kR177Step14 d M N P).hom := rfl
  simp only [RcLSideBLeaf.kR177C, RcLSideBLeaf.kR178C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% canc]
  rw [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
