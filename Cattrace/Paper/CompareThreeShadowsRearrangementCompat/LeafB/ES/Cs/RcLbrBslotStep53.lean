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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts8
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep53` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR124` (κ of the word before) and `kR125` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep53` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts8): cited, not restated. -/

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLbrBslotStep53MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR124Word4 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLbrBslotStep53MAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual)) ≫ (𝟙 A ⊗ₘ (braid A d.dual))) ≅ ((𝟙 (A ⊗ (A ⊗ d.dual))) ≫ (((assocInv A A d.dual) ≫ (((braid A A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A A d.dual) ≫ ((𝟙 A ⊗ₘ (braid A d.dual)) ≫ (assocInv A d.dual A))))) ≫ (assoc A d.dual A))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcLbrBslotStep53MAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A)) ≅ ((𝟙 (A ⊗ (A ⊗ d.dual))) ≫ ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A))) :=
  rebr (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))

/-- The word after step 1: `Cc, C1, E8, Eb, C5, M, N, P, cross_E8_o3, cross_C5_u6, cross_C5_u7, G1, G2a, G2b, s2, s3, s4, s5, s6, s7, s8, ba, E6, Ca, bba, bbb, bp, Ex, Ed, C2`. -/
abbrev ceRcLbrBslotStep53MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assocInv (A ⊗ d.dual) A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc A (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ≫ (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 1: hexagon split of `bb` at `nA`. -/
noncomputable def ceRcLbrBslotStep53MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLbrBslotStep53MAWord0 d M N P ≅ ceRcLbrBslotStep53MAWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((ceRcLbrBslotStep53MAAux2 d M N P) ≪≫ ((ceRcLbrBslotStep53MAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (A ⊗ d.dual))) (whiskerRightIso ((hexRVar₁ A A d.dual).symm) (assoc A d.dual A))).symm)))) _ ≪≫ α_ _ _ _)))))))))))))))))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLbrBslotStep53MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLbrBslotStep53MAStep1 d M N P) := by
  unfold ceRcLbrBslotStep53MAStep1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLbrBslotStep53 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR124Word4 d M N P = RcLSideBLeaf.kR125Word4 d M N P := by
  have e := (ceRcLbrBslotStep53MAStep1_isCast d M N P).choose
  simp only [ceRcLbrBslotStep53MAWord0, ceRcLbrBslotStep53MAWord1, kR124Word4, kR125Word4, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLbrBslotStep53R1HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A))))) ≅ ((𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A (A ⊗ d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) :=
  rebr (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcLbrBslotStep53R1HAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A A d.dual) ≫ (((braid A A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A A d.dual) ≫ ((𝟙 A ⊗ₘ (braid A d.dual)) ≫ (assocInv A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) ≅ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual)))))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom A)) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual)))))))

syntax "cc_rcLbrBslotStep53" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLbrBslotStep53) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLbrBslotStep53)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLbrBslotStep53)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLbrBslotStep53)
      | (apply Cattrace.CastConj.merge_W; cc_rcLbrBslotStep53)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLbrBslotStep53; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLbrBslotStep53; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLbrBslotStep53; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLbrBslotStep53; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLbrBslotStep53)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLbrBslotStep53)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLbrBslotStep53)
      | (apply Cattrace.CastConj.comp_right; cc_rcLbrBslotStep53))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ed', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 24 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcLbrBslotStep53_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR124Step2 d M N P).hom (RcLSideBLeaf.kR125Step2 d M N P).hom := by
  have bR1a1 : IsCastIso ((tpRcLbrBslotStep53R1HAAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) (whiskerRightIso (tlIso d.dual (tlIso A (tlIso d.dual (hexRVar₁ A A d.dual)))) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≪≫ (tpRcLbrBslotStep53R1HAAux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((braid A (A ⊗ d.dual)) ≫ (assoc A d.dual A))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A A d.dual) ≫ ((braid A A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A A d.dual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) := by
    rw [bR1a1.choose]
    try simp only [Category.assoc]
  simp only [kR124Step2, kR125Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 24 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLbrBslotStep53
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLbrBslotStep53`** (engine kind `unmerge_r_10`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep53 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep53 d M N P).hom ≫ (RcLSideBLeaf.kR125C d M N P).hom = (RcLSideBLeaf.kR124C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep53 d M N P) := by
  simp only [kR124C, kR125C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR124C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep53 d M N P) (CastConj.cast_left (kR124Step1_isCast d M N P) (CastConj.comp_left (kR125Step1_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLbrBslotStep53_head1 d M N P) (IsCast.comp (kR125Step3_isCast d M N P) (kR125Step4_isCast d M N P))) (IsCast.comp (kR124Step3_isCast d M N P) (kR124Step4_isCast d M N P)))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
