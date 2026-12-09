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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideB_leaf: the κ-square of the Σ step `rcLg1sBOpStep57` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR56` (κ of the word before) and `kR57` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (`E6`, `Ed`) at the intermediate words of κ(w) = `kR56`, each a 2-cell `kR56Word_j ⟶ kR57Word_j`; it meets its undo (`kR57Step3`) and cancels. -/

/-- The carried swap (`E6`, `Ed`) at `kR56Word2`. -/
noncomputable def rcLg1sBOpStep57_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideBLeaf.kR56Word2 d M N P ≅ RcLSideBLeaf.kR57Word2 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) (whiskerLeftIso (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) ((𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual)) ≪≫ α_ _ _ _)))))))))))

/-- The Σ-sequences differ: κ(w) [('ZPC2', 'Ed'), ('ZPC2', 'E6')], the side [('Ed', 'E6'), ('ZPC2', 'E6'), ('ZPC2', 'Ed'), ('E6', 'Ed')]. -/
@[reassoc]
theorem kapSq_rcLg1sBOpStep57 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep57 d M N P).hom ≫ (RcLSideBLeaf.kR57C d M N P).hom = (RcLSideBLeaf.kR56C d M N P).hom := by
  have hex1 : (RcLSideBLeaf.kR56Step1 d M N P).hom ≫ (RcLSideBLeaf.kR56Step2 d M N P).hom ≫ (rcLg1sBOpStep57_aux_S2 d M N P).hom = (rcLg1sBOpStep57 d M N P).hom ≫ (RcLSideBLeaf.kR57Step1 d M N P).hom ≫ (RcLSideBLeaf.kR57Step2 d M N P).hom := by
    have H := sigma_hexagon_sink_under₁ A d.ev ((sinkBottomPast (((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).symm) (d.coevDual)
    simp only [rcLg1sBOpStep57, rcLg1sBOpStep57_aux_S2, RcLSideBLeaf.kR56Step1, RcLSideBLeaf.kR56Step2, RcLSideBLeaf.kR57Step1, RcLSideBLeaf.kR57Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    try simp only [Category.assoc]
    exact congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ (z))))))))))) H
  have canc : (rcLg1sBOpStep57_aux_S2 d M N P).hom ≫ (RcLSideBLeaf.kR57Step3 d M N P).hom = 𝟙 _ := by
    simp only [rcLg1sBOpStep57_aux_S2, RcLSideBLeaf.kR57Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    simp only [tlComp₂₂_symm, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Bicategory.hom_inv_whiskerRight_assoc, Bicategory.whiskerLeft_id]
  simp only [RcLSideBLeaf.kR56C, RcLSideBLeaf.kR57C, Iso.trans_hom]
  rw [← reassoc_of% hex1]
  rw [canc, Category.comp_id]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
