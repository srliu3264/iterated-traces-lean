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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLg1sBOpStep5` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR4` (κ of the word before) and `kR5` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square `rcLg1sBOpStep5`: the step's own swap at the intermediate words of κ(w) = `kR4`, each a 2-cell
`kR4Word_j ⟶ kR5Word_j`; κ(w′) = `kR5` performs the same Σ-steps in another order (far commutations, one hexagon). -/
/-- The carried swap at `kR4Word2` (letters 6, 7). -/
noncomputable def rcLg1sBOpStep5_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideBLeaf.kR4Word2 d M N P ⟶ RcLSideBLeaf.kR5Word2 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))) ◁ ((𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm))))).hom ▷ ((𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual))))))))))))) ≫ (α_ _ _ _).hom))))))
/-- The carried swap at `kR4Word3` (letters 6, 7). -/
noncomputable def rcLg1sBOpStep5_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideBLeaf.kR4Word3 d M N P ⟶ RcLSideBLeaf.kR5Word3 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))) ◁ ((𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ d.dual))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm))))).hom ▷ ((𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual))))))))))))) ≫ (α_ _ _ _).hom))))))
/-- The carried swap at `kR4Word4` (letters 6, 7). -/
noncomputable def rcLg1sBOpStep5_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcLSideBLeaf.kR4Word4 d M N P ⟶ RcLSideBLeaf.kR5Word4 d M N P :=
  d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm))))).hom ▷ ((𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual))))))))))))) ≫ (α_ _ _ _).hom))))))
/-- The hexagon of the three events at letters 5–7: the carried swap and the two κ-steps 1, 2 of both runs. -/
theorem rcLg1sBOpStep5_aux_hex1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep5 d M N P).hom ≫ (RcLSideBLeaf.kR5Step1 d M N P).hom ≫ (RcLSideBLeaf.kR5Step2 d M N P).hom = (RcLSideBLeaf.kR4Step1 d M N P).hom ≫ (RcLSideBLeaf.kR4Step2 d M N P).hom ≫ rcLg1sBOpStep5_aux_S2 d M N P := by
  have H := sigma_hexagon_src_under₁ A d.evDual ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm) ((𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual)))))))))))))
  simp only [tlComp₂₂_symm, Iso.symm_hom] at H
  simp only [rcLg1sBOpStep5, rcLg1sBOpStep5_aux_S2, RcLSideBLeaf.kR4Step1, RcLSideBLeaf.kR4Step2, RcLSideBLeaf.kR5Step1, RcLSideBLeaf.kR5Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlComp₂₂_symm, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))) ◁ ((𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ◁ (z))))) H

/-- Far commutation: the carried swap (letters 6, 7) and κ-step 3 (`Step 3: `E8` past `b``, letters 4, 5). -/
theorem rcLg1sBOpStep5_aux_far3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpStep5_aux_S2 d M N P ≫ (RcLSideBLeaf.kR5Step3 d M N P).hom = (RcLSideBLeaf.kR4Step3 d M N P).hom ≫ rcLg1sBOpStep5_aux_S3 d M N P := by
  simp only [rcLg1sBOpStep5_aux_S2, rcLg1sBOpStep5_aux_S3, RcLSideBLeaf.kR4Step3, RcLSideBLeaf.kR5Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))) ◁ (z)))) (sigma_far_comm ((tlComp₂₂ A (srcBottomPast d.evDual (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))))) (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm))))).hom ▷ ((𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual))))))))))))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Far commutation: the carried swap (letters 6, 7) and κ-step 4 (`Step 4: `E8` past `b4``, letters 3, 4). -/
theorem rcLg1sBOpStep5_aux_far4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpStep5_aux_S3 d M N P ≫ (RcLSideBLeaf.kR5Step4 d M N P).hom = (RcLSideBLeaf.kR4Step4 d M N P).hom ≫ rcLg1sBOpStep5_aux_S4 d M N P := by
  simp only [rcLg1sBOpStep5_aux_S3, rcLg1sBOpStep5_aux_S4, RcLSideBLeaf.kR4Step4, RcLSideBLeaf.kR5Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (z))) (sigma_far_comm ((tlComp₂₂ A (srcBottomPast d.evDual (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))))) ◁ (((α_ _ _ _).inv ≫ ((tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm))))).hom ▷ ((𝟙 A ⊗ₘ (((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.coevDual))))))))))))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- The carried swap at `kR4Word4` is κ(w)'s own step 5. -/
theorem rcLg1sBOpStep5_aux_eS (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLg1sBOpStep5_aux_S4 d M N P = (RcLSideBLeaf.kR4Step5 d M N P).hom := by
  simp only [rcLg1sBOpStep5_aux_S4, RcLSideBLeaf.kR4Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]

/-- The Σ-sequences differ: κ(w) [('Eb', 'E8'), ('Ex', 'E8'), ('Ex', 'Eb'), ('C2', 'C5'), ('P', 'C5'), ('Ed', 'C5'), ('N', 'C5'), ('M', 'C5'), ('Ex', 'C5'), ('Ex', 'M'), ('Ex', 'N'), ('Ed', 'P'), ('Ex', 'P')], the side [('Ex', 'Eb'), ('Ex', 'E8'), ('Eb', 'E8'), ('C2', 'C5'), ('P', 'C5'), ('Ed', 'C5'), ('N', 'C5'), ('M', 'C5'), ('Ex', 'C5'), ('Ex', 'M'), ('Ex', 'N'), ('Ed', 'P'), ('Ex', 'P')]. -/
@[reassoc]
theorem kapSq_rcLg1sBOpStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep5 d M N P).hom ≫ (RcLSideBLeaf.kR5C d M N P).hom = (RcLSideBLeaf.kR4C d M N P).hom := by
  simp only [RcLSideBLeaf.kR4C, RcLSideBLeaf.kR5C, Iso.trans_hom]
  have eT5 : (RcLSideBLeaf.kR5Step5 d M N P).hom = (RcLSideBLeaf.kR4Step6 d M N P).hom := rfl
  have eT6 : (RcLSideBLeaf.kR5Step6 d M N P).hom = (RcLSideBLeaf.kR4Step7 d M N P).hom := rfl
  have eT7 : (RcLSideBLeaf.kR5Step7 d M N P).hom = (RcLSideBLeaf.kR4Step8 d M N P).hom := rfl
  have eT8 : (RcLSideBLeaf.kR5Step8 d M N P).hom = (RcLSideBLeaf.kR4Step9 d M N P).hom := rfl
  have eT9 : (RcLSideBLeaf.kR5Step9 d M N P).hom = (RcLSideBLeaf.kR4Step10 d M N P).hom := rfl
  have eT10 : (RcLSideBLeaf.kR5Step10 d M N P).hom = (RcLSideBLeaf.kR4Step11 d M N P).hom := rfl
  have eT11 : (RcLSideBLeaf.kR5Step11 d M N P).hom = (RcLSideBLeaf.kR4Step12 d M N P).hom := rfl
  have eT12 : (RcLSideBLeaf.kR5Step12 d M N P).hom = (RcLSideBLeaf.kR4Step13 d M N P).hom := rfl
  have eT13 : (RcLSideBLeaf.kR5Step13 d M N P).hom = (RcLSideBLeaf.kR4Step14 d M N P).hom := rfl
  have eT14 : (RcLSideBLeaf.kR5Step14 d M N P).hom = (RcLSideBLeaf.kR4Step15 d M N P).hom := rfl
  have eT15 : (RcLSideBLeaf.kR5Step15 d M N P).hom = (RcLSideBLeaf.kR4Step16 d M N P).hom := rfl
  have eT16 : (RcLSideBLeaf.kR5Step16 d M N P).hom = (RcLSideBLeaf.kR4Step17 d M N P).hom := rfl
  have eT17 : (RcLSideBLeaf.kR5Step17 d M N P).hom = (RcLSideBLeaf.kR4Step18 d M N P).hom := rfl
  have eT18 : (RcLSideBLeaf.kR5Step18 d M N P).hom = (RcLSideBLeaf.kR4Step19 d M N P).hom := rfl
  have eT19 : (RcLSideBLeaf.kR5Step19 d M N P).hom = (RcLSideBLeaf.kR4Step20 d M N P).hom := rfl
  have eT20 : (RcLSideBLeaf.kR5Step20 d M N P).hom = (RcLSideBLeaf.kR4Step21 d M N P).hom := rfl
  have eT21 : (RcLSideBLeaf.kR5Step21 d M N P).hom = (RcLSideBLeaf.kR4Step22 d M N P).hom := rfl
  have eT22 : (RcLSideBLeaf.kR5Step22 d M N P).hom = (RcLSideBLeaf.kR4Step23 d M N P).hom := rfl
  have eT23 : (RcLSideBLeaf.kR5Step23 d M N P).hom = (RcLSideBLeaf.kR4Step24 d M N P).hom := rfl
  have eT24 : (RcLSideBLeaf.kR5Step24 d M N P).hom = (RcLSideBLeaf.kR4Step25 d M N P).hom := rfl
  have eT25 : (RcLSideBLeaf.kR5Step25 d M N P).hom = (RcLSideBLeaf.kR4Step26 d M N P).hom := rfl
  have eT26 : (RcLSideBLeaf.kR5Step26 d M N P).hom = (RcLSideBLeaf.kR4Step27 d M N P).hom := rfl
  have eT27 : (RcLSideBLeaf.kR5Step27 d M N P).hom = (RcLSideBLeaf.kR4Step28 d M N P).hom := rfl
  have eT28 : (RcLSideBLeaf.kR5Step28 d M N P).hom = (RcLSideBLeaf.kR4Step29 d M N P).hom := rfl
  have eT29 : (RcLSideBLeaf.kR5Step29 d M N P).hom = (RcLSideBLeaf.kR4Step30 d M N P).hom := rfl
  have eT30 : (RcLSideBLeaf.kR5Step30 d M N P).hom = (RcLSideBLeaf.kR4Step31 d M N P).hom := rfl
  have eT31 : (RcLSideBLeaf.kR5Step31 d M N P).hom = (RcLSideBLeaf.kR4Step32 d M N P).hom := rfl
  have eT32 : (RcLSideBLeaf.kR5Step32 d M N P).hom = (RcLSideBLeaf.kR4Step33 d M N P).hom := rfl
  have eT33 : (RcLSideBLeaf.kR5Step33 d M N P).hom = (RcLSideBLeaf.kR4Step34 d M N P).hom := rfl
  have eT34 : (RcLSideBLeaf.kR5Step34 d M N P).hom = (RcLSideBLeaf.kR4Step35 d M N P).hom := rfl
  have eT35 : (RcLSideBLeaf.kR5Step35 d M N P).hom = (RcLSideBLeaf.kR4Step36 d M N P).hom := rfl
  have eT36 : (RcLSideBLeaf.kR5Step36 d M N P).hom = (RcLSideBLeaf.kR4Step37 d M N P).hom := rfl
  have eT37 : (RcLSideBLeaf.kR5Step37 d M N P).hom = (RcLSideBLeaf.kR4Step38 d M N P).hom := rfl
  have eT38 : (RcLSideBLeaf.kR5Step38 d M N P).hom = (RcLSideBLeaf.kR4Step39 d M N P).hom := rfl
  have eT39 : (RcLSideBLeaf.kR5Step39 d M N P).hom = (RcLSideBLeaf.kR4Step40 d M N P).hom := rfl
  have eT40 : (RcLSideBLeaf.kR5Step40 d M N P).hom = (RcLSideBLeaf.kR4Step41 d M N P).hom := rfl
  have eT41 : (RcLSideBLeaf.kR5Step41 d M N P).hom = (RcLSideBLeaf.kR4Step42 d M N P).hom := rfl
  have eT42 : (RcLSideBLeaf.kR5Step42 d M N P).hom = (RcLSideBLeaf.kR4Step43 d M N P).hom := rfl
  have eT43 : (RcLSideBLeaf.kR5Step43 d M N P).hom = (RcLSideBLeaf.kR4Step44 d M N P).hom := rfl
  have eT44 : (RcLSideBLeaf.kR5Step44 d M N P).hom = (RcLSideBLeaf.kR4Step45 d M N P).hom := rfl
  have eT45 : (RcLSideBLeaf.kR5Step45 d M N P).hom = (RcLSideBLeaf.kR4Step46 d M N P).hom := rfl
  have eT46 : (RcLSideBLeaf.kR5Step46 d M N P).hom = (RcLSideBLeaf.kR4Step47 d M N P).hom := rfl
  rw [reassoc_of% rcLg1sBOpStep5_aux_hex1 d M N P, reassoc_of% rcLg1sBOpStep5_aux_far3 d M N P, reassoc_of% rcLg1sBOpStep5_aux_far4 d M N P, rcLg1sBOpStep5_aux_eS]
  rw [eT5, eT6, eT7, eT8, eT9, eT10, eT11, eT12, eT13, eT14, eT15, eT16, eT17, eT18, eT19, eT20, eT21, eT22, eT23, eT24, eT25, eT26, eT27, eT28, eT29, eT30, eT31, eT32, eT33, eT34, eT35, eT36, eT37, eT38, eT39, eT40, eT41, eT42, eT43, eT44, eT45, eT46]


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
