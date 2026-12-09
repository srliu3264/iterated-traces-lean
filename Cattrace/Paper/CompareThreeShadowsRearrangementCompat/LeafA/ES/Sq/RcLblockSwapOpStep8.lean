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
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep8` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR7` (κ of the word before) and `kR8` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (E8 E6) at the intermediate words of κ(w) = `kR7`, each a 2-cell `kR7Word_j ⟶ kR8Word_j`; after the last reordered pair it is κ(w)'s own step `kR7Step9`. -/

/-- The carried swap (E8 E6) at `kR7Word1`. -/
noncomputable def rcLblockSwapOpStep8_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR7Word1 d M N P ⟶ RcLSideALeaf.kR8Word1 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (E8 E6) at `kR7Word2`. -/
noncomputable def rcLblockSwapOpStep8_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR7Word2 d M N P ⟶ RcLSideALeaf.kR8Word2 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (E8 E6) at `kR7Word3`. -/
noncomputable def rcLblockSwapOpStep8_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR7Word3 d M N P ⟶ RcLSideALeaf.kR8Word3 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))) ≫ (α_ _ _ _).hom))))

/-- The carried swap (E8 E6) at `kR7Word5`. -/
noncomputable def rcLblockSwapOpStep8_aux_S5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR7Word5 d M N P ⟶ RcLSideALeaf.kR8Word5 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom)))))

/-- The carried swap (E8 E6) at `kR7Word6`. -/
noncomputable def rcLblockSwapOpStep8_aux_S6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR7Word6 d M N P ⟶ RcLSideALeaf.kR8Word6 d M N P :=
  d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom)))))

/-- The carried swap (E8 E6) at `kR7Word7`. -/
noncomputable def rcLblockSwapOpStep8_aux_S7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR7Word7 d M N P ⟶ RcLSideALeaf.kR8Word7 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom)))))

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E8', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('E6', 'E8'), ('C5', 'E8'), ('M', 'E8'), ('E6', 'Eb'), ('M', 'C5'), ('Ca', 'N'), ('E6', 'N'), ('Ex', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('M', 'Eb')], the side [('E6', 'E8'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('E8', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('C5', 'E8'), ('M', 'E8'), ('E6', 'Eb'), ('M', 'C5'), ('Ca', 'N'), ('E6', 'N'), ('Ex', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('M', 'Eb')]. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep8 d M N P).hom ≫ (RcLSideALeaf.kR8C d M N P).hom = (RcLSideALeaf.kR7C d M N P).hom := by
  have far1 : (rcLblockSwapOpStep8 d M N P).hom ≫ (RcLSideALeaf.kR8Step1 d M N P).hom = (RcLSideALeaf.kR7Step1 d M N P).hom ≫ rcLblockSwapOpStep8_aux_S1 d M N P := by
    simp only [rcLblockSwapOpStep8, rcLblockSwapOpStep8_aux_S1, RcLSideALeaf.kR7Step1, RcLSideALeaf.kR8Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))
    exact T
  have far2 : rcLblockSwapOpStep8_aux_S1 d M N P ≫ (RcLSideALeaf.kR8Step2 d M N P).hom = (RcLSideALeaf.kR7Step2 d M N P).hom ≫ rcLblockSwapOpStep8_aux_S2 d M N P := by
    simp only [rcLblockSwapOpStep8_aux_S1, rcLblockSwapOpStep8_aux_S2, RcLSideALeaf.kR7Step2, RcLSideALeaf.kR8Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom))))
    exact T
  have far3 : rcLblockSwapOpStep8_aux_S2 d M N P ≫ (RcLSideALeaf.kR8Step3 d M N P).hom = (RcLSideALeaf.kR7Step3 d M N P).hom ≫ rcLblockSwapOpStep8_aux_S3 d M N P := by
    simp only [rcLblockSwapOpStep8_aux_S2, rcLblockSwapOpStep8_aux_S3, RcLSideALeaf.kR7Step3, RcLSideALeaf.kR8Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))) ≫ (α_ _ _ _).hom)))
    exact T
  have hex4 : (RcLSideALeaf.kR7Step4 d M N P).hom ≫ (RcLSideALeaf.kR7Step5 d M N P).hom ≫ rcLblockSwapOpStep8_aux_S5 d M N P = rcLblockSwapOpStep8_aux_S3 d M N P ≫ (RcLSideALeaf.kR8Step4 d M N P).hom ≫ (RcLSideALeaf.kR8Step5 d M N P).hom := by
    have H := swap_rest_of_inv (srcBottomPast_swap d.evDual (srcBottomPast d.coev (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))
    simp only [rcLblockSwapOpStep8_aux_S3, rcLblockSwapOpStep8_aux_S5, RcLSideALeaf.kR7Step4, RcLSideALeaf.kR7Step5, RcLSideALeaf.kR8Step4, RcLSideALeaf.kR8Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    exact congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (z)))) H
  have far6 : rcLblockSwapOpStep8_aux_S5 d M N P ≫ (RcLSideALeaf.kR8Step6 d M N P).hom = (RcLSideALeaf.kR7Step6 d M N P).hom ≫ rcLblockSwapOpStep8_aux_S6 d M N P := by
    simp only [rcLblockSwapOpStep8_aux_S5, rcLblockSwapOpStep8_aux_S6, RcLSideALeaf.kR7Step6, RcLSideALeaf.kR8Step6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom)))
    exact T.symm
  have far7 : rcLblockSwapOpStep8_aux_S6 d M N P ≫ (RcLSideALeaf.kR8Step7 d M N P).hom = (RcLSideALeaf.kR7Step7 d M N P).hom ≫ rcLblockSwapOpStep8_aux_S7 d M N P := by
    simp only [rcLblockSwapOpStep8_aux_S6, rcLblockSwapOpStep8_aux_S7, RcLSideALeaf.kR7Step7, RcLSideALeaf.kR8Step7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (M ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom))))
    exact T.symm
  have far8 : rcLblockSwapOpStep8_aux_S7 d M N P ≫ (RcLSideALeaf.kR8Step8 d M N P).hom = (RcLSideALeaf.kR7Step8 d M N P).hom ≫ (RcLSideALeaf.kR7Step9 d M N P).hom := by
    simp only [rcLblockSwapOpStep8_aux_S7, RcLSideALeaf.kR7Step9, RcLSideALeaf.kR7Step8, RcLSideALeaf.kR8Step8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom)))))
    exact T.symm
  have e9 : (RcLSideALeaf.kR8Step9 d M N P).hom = (RcLSideALeaf.kR7Step10 d M N P).hom := rfl
  have e10 : (RcLSideALeaf.kR8Step10 d M N P).hom = (RcLSideALeaf.kR7Step11 d M N P).hom := rfl
  have e11 : (RcLSideALeaf.kR8Step11 d M N P).hom = (RcLSideALeaf.kR7Step12 d M N P).hom := rfl
  have e12 : (RcLSideALeaf.kR8Step12 d M N P).hom = (RcLSideALeaf.kR7Step13 d M N P).hom := rfl
  have e13 : (RcLSideALeaf.kR8Step13 d M N P).hom = (RcLSideALeaf.kR7Step14 d M N P).hom := rfl
  have e14 : (RcLSideALeaf.kR8Step14 d M N P).hom = (RcLSideALeaf.kR7Step15 d M N P).hom := rfl
  have e15 : (RcLSideALeaf.kR8Step15 d M N P).hom = (RcLSideALeaf.kR7Step16 d M N P).hom := rfl
  have e16 : (RcLSideALeaf.kR8Step16 d M N P).hom = (RcLSideALeaf.kR7Step17 d M N P).hom := rfl
  have e17 : (RcLSideALeaf.kR8Step17 d M N P).hom = (RcLSideALeaf.kR7Step18 d M N P).hom := rfl
  have e18 : (RcLSideALeaf.kR8Step18 d M N P).hom = (RcLSideALeaf.kR7Step19 d M N P).hom := rfl
  have e19 : (RcLSideALeaf.kR8Step19 d M N P).hom = (RcLSideALeaf.kR7Step20 d M N P).hom := rfl
  have e20 : (RcLSideALeaf.kR8Step20 d M N P).hom = (RcLSideALeaf.kR7Step21 d M N P).hom := rfl
  have e21 : (RcLSideALeaf.kR8Step21 d M N P).hom = (RcLSideALeaf.kR7Step22 d M N P).hom := rfl
  have e22 : (RcLSideALeaf.kR8Step22 d M N P).hom = (RcLSideALeaf.kR7Step23 d M N P).hom := rfl
  simp only [RcLSideALeaf.kR7C, RcLSideALeaf.kR8C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [← reassoc_of% hex4]
  rw [reassoc_of% far6]
  rw [reassoc_of% far7]
  rw [reassoc_of% far8]
  rw [e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
