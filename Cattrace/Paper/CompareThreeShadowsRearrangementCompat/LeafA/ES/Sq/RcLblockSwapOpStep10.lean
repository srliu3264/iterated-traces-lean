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
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep10` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR9` (κ of the word before) and `kR10` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (E8 M) at the intermediate words of κ(w) = `kR9`, each a 2-cell `kR9Word_j ⟶ kR10Word_j`; after the last reordered pair it is κ(w)'s own step `kR9Step9`. -/

/-- The carried swap (E8 M) at `kR9Word1`. -/
noncomputable def rcLblockSwapOpStep10_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR9Word1 d M N P ⟶ RcLSideALeaf.kR10Word1 d M N P :=
  d.coev ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))))) ≫ (α_ _ _ _).hom))

/-- The carried swap (E8 M) at `kR9Word2`. -/
noncomputable def rcLblockSwapOpStep10_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR9Word2 d M N P ⟶ RcLSideALeaf.kR10Word2 d M N P :=
  d.coev ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))))) ≫ (α_ _ _ _).hom))

/-- The carried swap (E8 M) at `kR9Word3`. -/
noncomputable def rcLblockSwapOpStep10_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR9Word3 d M N P ⟶ RcLSideALeaf.kR10Word3 d M N P :=
  d.coev ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))))) ≫ (α_ _ _ _).hom))

/-- The carried swap (E8 M) at `kR9Word4`. -/
noncomputable def rcLblockSwapOpStep10_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR9Word4 d M N P ⟶ RcLSideALeaf.kR10Word4 d M N P :=
  d.coev ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))))) ≫ (α_ _ _ _).hom))

/-- The carried swap (E8 M) at `kR9Word5`. -/
noncomputable def rcLblockSwapOpStep10_aux_S5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR9Word5 d M N P ⟶ RcLSideALeaf.kR10Word5 d M N P :=
  d.coev ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))))) ≫ (α_ _ _ _).hom))

/-- The carried swap (E8 M) at `kR9Word7`. -/
noncomputable def rcLblockSwapOpStep10_aux_S7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideALeaf.kR9Word7 d M N P ⟶ RcLSideALeaf.kR10Word7 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))))) ≫ (α_ _ _ _).hom)))

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('E8', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('M', 'E8'), ('E6', 'Eb'), ('M', 'C5'), ('Ca', 'N'), ('E6', 'N'), ('Ex', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('M', 'Eb')], the side [('M', 'E8'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('C5', 'Cc'), ('M', 'Cc'), ('E8', 'Cc'), ('C1', 'Cc'), ('E6', 'Eb'), ('M', 'C5'), ('Ca', 'N'), ('E6', 'N'), ('Ex', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('M', 'Eb')]. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep10 d M N P).hom ≫ (RcLSideALeaf.kR10C d M N P).hom = (RcLSideALeaf.kR9C d M N P).hom := by
  have far1 : (rcLblockSwapOpStep10 d M N P).hom ≫ (RcLSideALeaf.kR10Step1 d M N P).hom = (RcLSideALeaf.kR9Step1 d M N P).hom ≫ rcLblockSwapOpStep10_aux_S1 d M N P := by
    simp only [rcLblockSwapOpStep10, rcLblockSwapOpStep10_aux_S1, RcLSideALeaf.kR9Step1, RcLSideALeaf.kR10Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))))
    exact T
  have far2 : rcLblockSwapOpStep10_aux_S1 d M N P ≫ (RcLSideALeaf.kR10Step2 d M N P).hom = (RcLSideALeaf.kR9Step2 d M N P).hom ≫ rcLblockSwapOpStep10_aux_S2 d M N P := by
    simp only [rcLblockSwapOpStep10_aux_S1, rcLblockSwapOpStep10_aux_S2, RcLSideALeaf.kR9Step2, RcLSideALeaf.kR10Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom))))))
    exact T
  have far3 : rcLblockSwapOpStep10_aux_S2 d M N P ≫ (RcLSideALeaf.kR10Step3 d M N P).hom = (RcLSideALeaf.kR9Step3 d M N P).hom ≫ rcLblockSwapOpStep10_aux_S3 d M N P := by
    simp only [rcLblockSwapOpStep10_aux_S2, rcLblockSwapOpStep10_aux_S3, RcLSideALeaf.kR9Step3, RcLSideALeaf.kR10Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))) ≫ (α_ _ _ _).hom)))))
    exact T
  have far4 : rcLblockSwapOpStep10_aux_S3 d M N P ≫ (RcLSideALeaf.kR10Step4 d M N P).hom = (RcLSideALeaf.kR9Step4 d M N P).hom ≫ rcLblockSwapOpStep10_aux_S4 d M N P := by
    simp only [rcLblockSwapOpStep10_aux_S3, rcLblockSwapOpStep10_aux_S4, RcLSideALeaf.kR9Step4, RcLSideALeaf.kR10Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom))))
    exact T
  have far5 : rcLblockSwapOpStep10_aux_S4 d M N P ≫ (RcLSideALeaf.kR10Step5 d M N P).hom = (RcLSideALeaf.kR9Step5 d M N P).hom ≫ rcLblockSwapOpStep10_aux_S5 d M N P := by
    simp only [rcLblockSwapOpStep10_aux_S4, rcLblockSwapOpStep10_aux_S5, RcLSideALeaf.kR9Step5, RcLSideALeaf.kR10Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual)) (((α_ _ _ _).inv ≫ (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))) ≫ (α_ _ _ _).hom)))
    exact T
  have hex6 : (RcLSideALeaf.kR9Step6 d M N P).hom ≫ (RcLSideALeaf.kR9Step7 d M N P).hom ≫ rcLblockSwapOpStep10_aux_S7 d M N P = rcLblockSwapOpStep10_aux_S5 d M N P ≫ (RcLSideALeaf.kR10Step6 d M N P).hom ≫ (RcLSideALeaf.kR10Step7 d M N P).hom := by
    have H := swap_rest_of_inv (srcBottomPast_swap d.evDual (srcBottomPast d.coev (M ⊗ₘ 𝟙 d.dual))) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))))
    simp only [rcLblockSwapOpStep10_aux_S5, rcLblockSwapOpStep10_aux_S7, RcLSideALeaf.kR9Step6, RcLSideALeaf.kR9Step7, RcLSideALeaf.kR10Step6, RcLSideALeaf.kR10Step7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    exact congrArg (fun z => d.coev ◁ (z)) H
  have far8 : rcLblockSwapOpStep10_aux_S7 d M N P ≫ (RcLSideALeaf.kR10Step8 d M N P).hom = (RcLSideALeaf.kR9Step8 d M N P).hom ≫ (RcLSideALeaf.kR9Step9 d M N P).hom := by
    simp only [rcLblockSwapOpStep10_aux_S7, RcLSideALeaf.kR9Step9, RcLSideALeaf.kR9Step8, RcLSideALeaf.kR10Step8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.coev) (((α_ _ _ _).inv ≫ (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ ((braid d.dual A) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))))) ≫ (α_ _ _ _).hom)))
    exact T.symm
  have e9 : (RcLSideALeaf.kR10Step9 d M N P).hom = (RcLSideALeaf.kR9Step10 d M N P).hom := rfl
  have e10 : (RcLSideALeaf.kR10Step10 d M N P).hom = (RcLSideALeaf.kR9Step11 d M N P).hom := rfl
  have e11 : (RcLSideALeaf.kR10Step11 d M N P).hom = (RcLSideALeaf.kR9Step12 d M N P).hom := rfl
  have e12 : (RcLSideALeaf.kR10Step12 d M N P).hom = (RcLSideALeaf.kR9Step13 d M N P).hom := rfl
  have e13 : (RcLSideALeaf.kR10Step13 d M N P).hom = (RcLSideALeaf.kR9Step14 d M N P).hom := rfl
  have e14 : (RcLSideALeaf.kR10Step14 d M N P).hom = (RcLSideALeaf.kR9Step15 d M N P).hom := rfl
  have e15 : (RcLSideALeaf.kR10Step15 d M N P).hom = (RcLSideALeaf.kR9Step16 d M N P).hom := rfl
  have e16 : (RcLSideALeaf.kR10Step16 d M N P).hom = (RcLSideALeaf.kR9Step17 d M N P).hom := rfl
  have e17 : (RcLSideALeaf.kR10Step17 d M N P).hom = (RcLSideALeaf.kR9Step18 d M N P).hom := rfl
  have e18 : (RcLSideALeaf.kR10Step18 d M N P).hom = (RcLSideALeaf.kR9Step19 d M N P).hom := rfl
  have e19 : (RcLSideALeaf.kR10Step19 d M N P).hom = (RcLSideALeaf.kR9Step20 d M N P).hom := rfl
  have e20 : (RcLSideALeaf.kR10Step20 d M N P).hom = (RcLSideALeaf.kR9Step21 d M N P).hom := rfl
  simp only [RcLSideALeaf.kR9C, RcLSideALeaf.kR10C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [reassoc_of% far4]
  rw [reassoc_of% far5]
  rw [← reassoc_of% hex6]
  rw [reassoc_of% far8]
  rw [e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
