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
import Cattrace.Bicategory.Monoidal.SlotUnitForms.WalkNormal
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep5` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR4` (κ of the word before) and `kR5` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (E8 N) at the intermediate words of κ(w) = `kR4`, each a 2-cell `kR4Word_j ⟶ kR5Word_j`; after the last reordered pair it is κ(w)'s own step `kR4Step9`. -/

/-- The carried swap (E8 N) at `kR4Word2`. -/
noncomputable def rcLblockSwapOpStep5_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR4Word2 d M N P ⟶ RcLSideALeaf.kR5Word2 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))

/-- The carried swap (E8 N) at `kR4Word3`. -/
noncomputable def rcLblockSwapOpStep5_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR4Word3 d M N P ⟶ RcLSideALeaf.kR5Word3 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))

/-- The carried swap (E8 N) at `kR4Word4`. -/
noncomputable def rcLblockSwapOpStep5_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR4Word4 d M N P ⟶ RcLSideALeaf.kR5Word4 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))

/-- The carried swap (E8 N) at `kR4Word5`. -/
noncomputable def rcLblockSwapOpStep5_aux_S5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR4Word5 d M N P ⟶ RcLSideALeaf.kR5Word5 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))

/-- The carried swap (E8 N) at `kR4Word6`. -/
noncomputable def rcLblockSwapOpStep5_aux_S6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR4Word6 d M N P ⟶ RcLSideALeaf.kR5Word6 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))

/-- The carried swap (E8 N) at `kR4Word7`. -/
noncomputable def rcLblockSwapOpStep5_aux_S7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR4Word7 d M N P ⟶ RcLSideALeaf.kR5Word7 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('E8', 'Cc'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('E6', 'E8'), ('C5', 'E8'), ('M', 'E8'), ('E6', 'Eb'), ('M', 'C5'), ('Ca', 'N'), ('E6', 'N'), ('Ex', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('M', 'Eb')], the side [('N', 'E8'), ('N', 'Cc'), ('E8', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('Ca', 'E8'), ('Eb', 'E8'), ('E6', 'E8'), ('C5', 'E8'), ('M', 'E8'), ('E6', 'Eb'), ('M', 'C5'), ('Ca', 'N'), ('E6', 'N'), ('Ex', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('M', 'Eb')]. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep5 d M N P).hom ≫ (RcLSideALeaf.kR5C d M N P).hom = (RcLSideALeaf.kR4C d M N P).hom := by
  have hex1 : (RcLSideALeaf.kR4Step1 d M N P).hom ≫ (RcLSideALeaf.kR4Step2 d M N P).hom ≫ rcLblockSwapOpStep5_aux_S2 d M N P = (rcLblockSwapOpStep5 d M N P).hom ≫ (RcLSideALeaf.kR5Step1 d M N P).hom ≫ (RcLSideALeaf.kR5Step2 d M N P).hom := by
    have H := swap_rest_of_inv (srcBottomPast_swap d.evDual (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual))) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))
    simp only [rcLblockSwapOpStep5, rcLblockSwapOpStep5_aux_S2, RcLSideALeaf.kR4Step1, RcLSideALeaf.kR4Step2, RcLSideALeaf.kR5Step1, RcLSideALeaf.kR5Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    exact congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (z))))))) H
  have far3 : rcLblockSwapOpStep5_aux_S2 d M N P ≫ (RcLSideALeaf.kR5Step3 d M N P).hom = (RcLSideALeaf.kR4Step3 d M N P).hom ≫ rcLblockSwapOpStep5_aux_S3 d M N P := by
    simp only [rcLblockSwapOpStep5_aux_S2, rcLblockSwapOpStep5_aux_S3, RcLSideALeaf.kR4Step3, RcLSideALeaf.kR5Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (z)))))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))
    exact T.symm
  have far4 : rcLblockSwapOpStep5_aux_S3 d M N P ≫ (RcLSideALeaf.kR5Step4 d M N P).hom = (RcLSideALeaf.kR4Step4 d M N P).hom ≫ rcLblockSwapOpStep5_aux_S4 d M N P := by
    simp only [rcLblockSwapOpStep5_aux_S3, rcLblockSwapOpStep5_aux_S4, RcLSideALeaf.kR4Step4, RcLSideALeaf.kR5Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))
    exact T.symm
  have far5 : rcLblockSwapOpStep5_aux_S4 d M N P ≫ (RcLSideALeaf.kR5Step5 d M N P).hom = (RcLSideALeaf.kR4Step5 d M N P).hom ≫ rcLblockSwapOpStep5_aux_S5 d M N P := by
    simp only [rcLblockSwapOpStep5_aux_S4, rcLblockSwapOpStep5_aux_S5, RcLSideALeaf.kR4Step5, RcLSideALeaf.kR5Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))
    exact T.symm
  have far6 : rcLblockSwapOpStep5_aux_S5 d M N P ≫ (RcLSideALeaf.kR5Step6 d M N P).hom = (RcLSideALeaf.kR4Step6 d M N P).hom ≫ rcLblockSwapOpStep5_aux_S6 d M N P := by
    simp only [rcLblockSwapOpStep5_aux_S5, rcLblockSwapOpStep5_aux_S6, RcLSideALeaf.kR4Step6, RcLSideALeaf.kR5Step6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))
    exact T.symm
  have far7 : rcLblockSwapOpStep5_aux_S6 d M N P ≫ (RcLSideALeaf.kR5Step7 d M N P).hom = (RcLSideALeaf.kR4Step7 d M N P).hom ≫ rcLblockSwapOpStep5_aux_S7 d M N P := by
    simp only [rcLblockSwapOpStep5_aux_S6, rcLblockSwapOpStep5_aux_S7, RcLSideALeaf.kR4Step7, RcLSideALeaf.kR5Step7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (M ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))))
    exact T.symm
  have far8 : rcLblockSwapOpStep5_aux_S7 d M N P ≫ (RcLSideALeaf.kR5Step8 d M N P).hom = (RcLSideALeaf.kR4Step8 d M N P).hom ≫ (RcLSideALeaf.kR4Step9 d M N P).hom := by
    simp only [rcLblockSwapOpStep5_aux_S7, RcLSideALeaf.kR4Step9, RcLSideALeaf.kR4Step8, RcLSideALeaf.kR5Step8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))
    exact T.symm
  have e9 : (RcLSideALeaf.kR5Step9 d M N P).hom = (RcLSideALeaf.kR4Step10 d M N P).hom := rfl
  have e10 : (RcLSideALeaf.kR5Step10 d M N P).hom = (RcLSideALeaf.kR4Step11 d M N P).hom := rfl
  have e11 : (RcLSideALeaf.kR5Step11 d M N P).hom = (RcLSideALeaf.kR4Step12 d M N P).hom := rfl
  have e12 : (RcLSideALeaf.kR5Step12 d M N P).hom = (RcLSideALeaf.kR4Step13 d M N P).hom := rfl
  have e13 : (RcLSideALeaf.kR5Step13 d M N P).hom = (RcLSideALeaf.kR4Step14 d M N P).hom := rfl
  have e14 : (RcLSideALeaf.kR5Step14 d M N P).hom = (RcLSideALeaf.kR4Step15 d M N P).hom := rfl
  have e15 : (RcLSideALeaf.kR5Step15 d M N P).hom = (RcLSideALeaf.kR4Step16 d M N P).hom := rfl
  have e16 : (RcLSideALeaf.kR5Step16 d M N P).hom = (RcLSideALeaf.kR4Step17 d M N P).hom := rfl
  have e17 : (RcLSideALeaf.kR5Step17 d M N P).hom = (RcLSideALeaf.kR4Step18 d M N P).hom := rfl
  have e18 : (RcLSideALeaf.kR5Step18 d M N P).hom = (RcLSideALeaf.kR4Step19 d M N P).hom := rfl
  have e19 : (RcLSideALeaf.kR5Step19 d M N P).hom = (RcLSideALeaf.kR4Step20 d M N P).hom := rfl
  have e20 : (RcLSideALeaf.kR5Step20 d M N P).hom = (RcLSideALeaf.kR4Step21 d M N P).hom := rfl
  have e21 : (RcLSideALeaf.kR5Step21 d M N P).hom = (RcLSideALeaf.kR4Step22 d M N P).hom := rfl
  have e22 : (RcLSideALeaf.kR5Step22 d M N P).hom = (RcLSideALeaf.kR4Step23 d M N P).hom := rfl
  have e23 : (RcLSideALeaf.kR5Step23 d M N P).hom = (RcLSideALeaf.kR4Step24 d M N P).hom := rfl
  have e24 : (RcLSideALeaf.kR5Step24 d M N P).hom = (RcLSideALeaf.kR4Step25 d M N P).hom := rfl
  have e25 : (RcLSideALeaf.kR5Step25 d M N P).hom = (RcLSideALeaf.kR4Step26 d M N P).hom := rfl
  simp only [RcLSideALeaf.kR4C, RcLSideALeaf.kR5C, Iso.trans_hom]
  rw [← reassoc_of% hex1]
  rw [reassoc_of% far3]
  rw [reassoc_of% far4]
  rw [reassoc_of% far5]
  rw [reassoc_of% far6]
  rw [reassoc_of% far7]
  rw [reassoc_of% far8]
  rw [e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
