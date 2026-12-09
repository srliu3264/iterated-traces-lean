import Cattrace.Paper.CompareThreeShadowsPentagonRightBraid
import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Frames
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.E
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R10
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R11
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R12
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R13
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R14
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R15
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R16
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R17
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R18
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R19
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R20
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R21
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R22
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R23
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R24
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R25
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R26
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R27
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R28
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R3
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R5
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R6
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R7
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R8
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R9
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Words
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.WholeCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P35
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcrRES: the κ-square of the cast step `rcl14M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL19` (κ of the word before) and `kL20` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcl14M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl14M4 d M N P) := by
  unfold rcl14M4
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl14M4MBWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL20Word19 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl14M4MBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl14M4MBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- The word after step 1: `E8, Ey, Eb, Cc, M, N, P, sya, Ed, Ca, mida, bs2a, bs2b, b, E6, C2`. -/
abbrev ceRcl14M4MBWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: hexagon split of `bs2` at `ccA`. -/
noncomputable def ceRcl14M4MBStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl14M4MBWord0 d M N P ≅ ceRcl14M4MBWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((ceRcl14M4MBAux2 d M N P) ≪≫ ((ceRcl14M4MBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso ((hexRVar₁ (A ⊗ d.dual) A d.dual).symm) (assoc A d.dual (A ⊗ d.dual)))).symm) _ ≪≫ α_ _ _ _))))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl14M4MBStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl14M4MBStep1 d M N P) := by
  unfold ceRcl14M4MBStep1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcl14M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL19Word20 d M N P = RcrRES.kL20Word19 d M N P := by
  have e := ((ceRcl14M4MBStep1_isCast d M N P).choose).symm
  simp only [ceRcl14M4MBWord0, ceRcl14M4MBWord1, kL19Word20, kL20Word19, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R1HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R1HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R2HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R2HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R3HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R3HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R4HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R4HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R5HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R5HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R6HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R6HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R7HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R7HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R8HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R8HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R9HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R9HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R10HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R10HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R11HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R11HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R12HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R12HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R13HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl14M4R13HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ (((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

syntax "cc_rcl14M4" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcl14M4) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcl14M4)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcl14M4)
      | (apply Cattrace.CastConj.merge_θ; cc_rcl14M4)
      | (apply Cattrace.CastConj.merge_W; cc_rcl14M4)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcl14M4; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcl14M4; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcl14M4; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcl14M4; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcl14M4)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcl14M4)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcl14M4)
      | (apply Cattrace.CastConj.comp_right; cc_rcl14M4))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ey', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 0 common layers peeled). -/
theorem castSq_rcl14M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step1 d M N P).hom (RcrRES.kL20Step1 d M N P).hom := by
  have bR1b1 : IsCastIso ((tpRcl14M4R1HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R1HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_congr_tail_jump (bR1b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step1, kL20Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('C2', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 10 common layers peeled, the prefix region of 2/1 letters merged). -/
theorem castSq_rcl14M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step2 d M N P).hom (RcrRES.kL20Step2 d M N P).hom := by
  have bR2b1 : IsCastIso ((tpRcl14M4R2HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R2HBAux2 d M N P)) := by
    kit_closure
  have hP : ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) = (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) := by
    rw [bR2b1.choose]
    try simp only [Category.assoc]
  simp only [kL19Step2, kL20Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 10 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('C2', 'E6')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 11 common layers peeled, the prefix region of 3/2 letters merged). -/
theorem castSq_rcl14M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step8 d M N P).hom (RcrRES.kL20Step7 d M N P).hom := by
  have bR3b1 : IsCastIso ((tpRcl14M4R3HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R3HBAux2 d M N P)) := by
    kit_closure
  have hP : ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) = (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) := by
    rw [CastConj.comp_congr_tail_jump (bR3b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step8, kL20Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 11 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('N', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 4 common layers peeled). -/
theorem castSq_rcl14M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step9 d M N P).hom (RcrRES.kL20Step8 d M N P).hom := by
  have bR4b1 : IsCastIso ((tpRcl14M4R4HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R4HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR4b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step9, kL20Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('Ca', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 3 common layers peeled). -/
theorem castSq_rcl14M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step10 d M N P).hom (RcrRES.kL20Step9 d M N P).hom := by
  have bR5b1 : IsCastIso ((tpRcl14M4R5HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R5HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR5b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step10, kL20Step9, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('P', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl14M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step11 d M N P).hom (RcrRES.kL20Step10 d M N P).hom := by
  have bR6b1 : IsCastIso ((tpRcl14M4R6HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R6HBAux2 d M N P)) := by
    kit_closure
  have hS : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR6b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step11, kL20Step10, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Ed', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 6 common layers peeled). -/
theorem castSq_rcl14M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step12 d M N P).hom (RcrRES.kL20Step11 d M N P).hom := by
  have bR7b1 : IsCastIso ((tpRcl14M4R7HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R7HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR7b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step12, kL20Step11, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_8 of κ(w) against Σ_8 of the side: the same swap `('N', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 5 common layers peeled). -/
theorem castSq_rcl14M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step13 d M N P).hom (RcrRES.kL20Step12 d M N P).hom := by
  have bR8b1 : IsCastIso ((tpRcl14M4R8HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R8HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR8b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step13, kL20Step12, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('Ca', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 4 common layers peeled). -/
theorem castSq_rcl14M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step14 d M N P).hom (RcrRES.kL20Step13 d M N P).hom := by
  have bR9b1 : IsCastIso ((tpRcl14M4R9HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R9HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR9b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step14, kL20Step13, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_10 of κ(w) against Σ_10 of the side: the same swap `('Ca', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 5 common layers peeled). -/
theorem castSq_rcl14M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step15 d M N P).hom (RcrRES.kL20Step14 d M N P).hom := by
  have bR10b1 : IsCastIso ((tpRcl14M4R10HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R10HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR10b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step15, kL20Step14, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('Ed', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl14M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step16 d M N P).hom (RcrRES.kL20Step15 d M N P).hom := by
  have bR11b1 : IsCastIso ((tpRcl14M4R11HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R11HBAux2 d M N P)) := by
    kit_closure
  have hS : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR11b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step16, kL20Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('Ca', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 6 common layers peeled). -/
theorem castSq_rcl14M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step17 d M N P).hom (RcrRES.kL20Step16 d M N P).hom := by
  have bR12b1 : IsCastIso ((tpRcl14M4R12HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R12HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR12b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step17, kL20Step16, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_13 of κ(w) against Σ_13 of the side: the same swap `('Ca', 'Ed')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl14M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL19Step18 d M N P).hom (RcrRES.kL20Step17 d M N P).hom := by
  have bR13b1 : IsCastIso ((tpRcl14M4R13HBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexRVar₁ (A ⊗ d.dual) A d.dual) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (tpRcl14M4R13HBAux2 d M N P)) := by
    kit_closure
  have hS : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR13b1.choose)]
    try simp only [Category.assoc]
  simp only [kL19Step18, kL20Step17, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl14M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcl14M4`** (engine kind `HRm`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl14M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl14M4 d M N P).hom ≫ (RcrRES.kL20C d M N P).hom = (RcrRES.kL19C d M N P).hom ≫ eqToHom (castEnd_rcl14M4 d M N P) := by
  simp only [kL19C, kL20C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL19C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl14M4_isCast d M N P) (CastConj.comp (castSq_rcl14M4_head1 d M N P) (CastConj.comp (castSq_rcl14M4_head2 d M N P) (CastConj.cast_left (kL19Step3_isCast d M N P) (CastConj.cast_left (kL19Step4_isCast d M N P) (CastConj.cast_left (kL19Step5_isCast d M N P) (CastConj.cast_left (kL19Step6_isCast d M N P) (CastConj.cast_left (kL19Step7_isCast d M N P) (CastConj.comp_left (kL20Step3_isCast d M N P) (CastConj.comp_left (kL20Step4_isCast d M N P) (CastConj.comp_left (kL20Step5_isCast d M N P) (CastConj.comp_left (kL20Step6_isCast d M N P) (CastConj.comp (castSq_rcl14M4_head3 d M N P) (CastConj.comp (castSq_rcl14M4_head4 d M N P) (CastConj.comp (castSq_rcl14M4_head5 d M N P) (CastConj.comp (castSq_rcl14M4_head6 d M N P) (CastConj.comp (castSq_rcl14M4_head7 d M N P) (CastConj.comp (castSq_rcl14M4_head8 d M N P) (CastConj.comp (castSq_rcl14M4_head9 d M N P) (CastConj.comp (castSq_rcl14M4_head10 d M N P) (CastConj.comp (castSq_rcl14M4_head11 d M N P) (CastConj.comp (castSq_rcl14M4_head12 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcl14M4_head13 d M N P) (IsCast.comp (kL20Step18_isCast d M N P) (kL20Step19_isCast d M N P))) (IsCast.comp (kL19Step19_isCast d M N P) (kL19Step20_isCast d M N P))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
