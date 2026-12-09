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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# rcrRES: the κ-square of the cast step `rcl8M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL13` (κ of the word before) and `kL14` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl8M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl8M4 d M N P) := by
  unfold rcl8M4
  kit_closure

/-! ### The end bridge: the step's move (`HSm`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (1 cast steps, two legs through the union word) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl8M4Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL13Word20 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl8M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- The word after step 1: `E8, Ey, Eb, Cc, M, N, P, bsa, Ed, Ca, bsb+cyca, cycb, b, E6, C2`. -/
abbrev ceRcl8M4Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid (d.dual ⊗ (d.dual ⊗ A)) A) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: hexagon merge of `bsb`, `cyca`. -/
noncomputable def ceRcl8M4Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl8M4Word0 d M N P ≅ ceRcl8M4Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcl8M4Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) (whiskerRightIso ((hexSVar₁ d.dual (d.dual ⊗ A) A).symm) (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) _)))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl8M4Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl8M4Step1 d M N P) := by
  unfold ceRcl8M4Step1
  kit_closure

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl8M4TAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid (d.dual ⊗ (d.dual ⊗ A)) A) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl8M4TBWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcl8M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL13Word20 d M N P = RcrRES.kL14Word19 d M N P := by
  have e := (ceRcl8M4Step1_isCast d M N P).choose
  simp only [ceRcl8M4Word0, ceRcl8M4Word1, ceRcl8M4TAWord0, ceRcl8M4TBWord0, kL13Word20, kL14Word19, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- The hexagon-merge letter equation of the step: `bsb ≫ cyca = mid` as 1-cells (the bridge's bookkeeping cell `ceRcl8M4Aux1` followed
by the hexagon `hexSVar₁` is a cast; the two κ-runs' words differ by exactly this region, so every head is the same Σ-cell in the two
contexts). -/
theorem rcl8M4_aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) = ((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A) := by
  have e := (show IsCastIso ((ceRcl8M4Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) (whiskerRightIso ((hexSVar₁ d.dual (d.dual ⊗ A) A).symm) (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) by kit_closure).choose
  simp only [Category.assoc, Category.comp_id] at e ⊢
  exact e

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Ey', 'E8', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'bsa', 'bsb', 'cyca', 'cycb', 'C2', 'M', 'b', 'E6; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step1 d M N P).hom (RcrRES.kL14Step1 d M N P).hom := by
  unfold RcrRES.kL13Step1 RcrRES.kL14Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'bsa', 'bsb', 'cyca', 'cycb', 'C2', 'M', 'b', 'E6; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step2 d M N P).hom (RcrRES.kL14Step2 d M N P).hom := by
  unfold RcrRES.kL13Step2 RcrRES.kL14Step2
  simp only [Bicategory.whiskerLeftIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  apply CastConj.merge_W
  exact CastConj.whiskerLeft_congr (rcl8M4_aux1 d M N P) (CastConj.refl _)

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'M', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'C2', 'E6; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step8 d M N P).hom (RcrRES.kL14Step7 d M N P).hom := by
  unfold RcrRES.kL13Step8 RcrRES.kL14Step7
  simp only [Bicategory.whiskerLeftIso_hom]
  iterate 10 (refine CastConj.whiskerLeft_congr rfl ?_)
  apply CastConj.merge_W
  exact CastConj.whiskerLeft_congr (rcl8M4_aux1 d M N P) (CastConj.refl _)

/-- Σ_4: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'M', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step9 d M N P).hom (RcrRES.kL14Step8 d M N P).hom := by
  unfold RcrRES.kL13Step9 RcrRES.kL14Step8
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_5: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'Cc', 'N', 'Ed', 'P', 'M', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step10 d M N P).hom (RcrRES.kL14Step9 d M N P).hom := by
  unfold RcrRES.kL13Step10 RcrRES.kL14Step9
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_6: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'Ed', 'P', 'M', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step11 d M N P).hom (RcrRES.kL14Step10 d M N P).hom := by
  unfold RcrRES.kL13Step11 RcrRES.kL14Step10
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_7: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'Ed', 'M', 'P', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step12 d M N P).hom (RcrRES.kL14Step11 d M N P).hom := by
  unfold RcrRES.kL13Step12 RcrRES.kL14Step11
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.comp_left ?_ (CastConj.comp_right (CastConj.whiskerRight_eq ?_ (CastConj.comp_left ?_ (CastConj.comp_right (CastConj.refl _) ?_)).symm) ?_)
  · kit_closure
  · simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]
  · kit_closure
  · kit_closure
  · kit_closure

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'M', 'Ed', 'P', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step13 d M N P).hom (RcrRES.kL14Step12 d M N P).hom := by
  unfold RcrRES.kL13Step13 RcrRES.kL14Step12
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_9: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'M', 'N', 'Ed', 'P', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step14 d M N P).hom (RcrRES.kL14Step13 d M N P).hom := by
  unfold RcrRES.kL13Step14 RcrRES.kL14Step13
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_10: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'Ca', 'N', 'Ed', 'P', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step15 d M N P).hom (RcrRES.kL14Step14 d M N P).hom := by
  unfold RcrRES.kL13Step15 RcrRES.kL14Step14
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_11: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'Ca', 'Ed', 'P', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step16 d M N P).hom (RcrRES.kL14Step15 d M N P).hom := by
  unfold RcrRES.kL13Step16 RcrRES.kL14Step15
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_12: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'Ca', 'P', 'Ed', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step17 d M N P).hom (RcrRES.kL14Step16 d M N P).hom := by
  unfold RcrRES.kL13Step17 RcrRES.kL14Step16
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- Σ_13: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'P', 'Ca', 'Ed', 'bsa', 'bsb', 'cyca', 'cycb', 'b', 'E6', 'C2; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl8M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL13Step18 d M N P).hom (RcrRES.kL14Step17 d M N P).hom := by
  unfold RcrRES.kL13Step18 RcrRES.kL14Step17
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (rcl8M4_aux1 d M N P)]) (CastConj.refl _)

/-- **κ-square of the cast step `rcl8M4`** (engine kind `HSm`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl8M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl8M4 d M N P).hom ≫ (RcrRES.kL14C d M N P).hom = (RcrRES.kL13C d M N P).hom ≫ eqToHom (castEnd_rcl8M4 d M N P) := by
  simp only [kL13C, kL14C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL13C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl8M4_isCast d M N P) (CastConj.comp (castSq_rcl8M4_head1 d M N P) (CastConj.comp (castSq_rcl8M4_head2 d M N P) (CastConj.cast_left (kL13Step3_isCast d M N P) (CastConj.cast_left (kL13Step4_isCast d M N P) (CastConj.cast_left (kL13Step5_isCast d M N P) (CastConj.cast_left (kL13Step6_isCast d M N P) (CastConj.cast_left (kL13Step7_isCast d M N P) (CastConj.comp_left (kL14Step3_isCast d M N P) (CastConj.comp_left (kL14Step4_isCast d M N P) (CastConj.comp_left (kL14Step5_isCast d M N P) (CastConj.comp_left (kL14Step6_isCast d M N P) (CastConj.comp (castSq_rcl8M4_head3 d M N P) (CastConj.comp (castSq_rcl8M4_head4 d M N P) (CastConj.comp (castSq_rcl8M4_head5 d M N P) (CastConj.comp (castSq_rcl8M4_head6 d M N P) (CastConj.comp (castSq_rcl8M4_head7 d M N P) (CastConj.comp (castSq_rcl8M4_head8 d M N P) (CastConj.comp (castSq_rcl8M4_head9 d M N P) (CastConj.comp (castSq_rcl8M4_head10 d M N P) (CastConj.comp (castSq_rcl8M4_head11 d M N P) (CastConj.comp (castSq_rcl8M4_head12 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcl8M4_head13 d M N P) (IsCast.comp (kL14Step18_isCast d M N P) (kL14Step19_isCast d M N P))) (IsCast.comp (kL13Step19_isCast d M N P) (kL13Step20_isCast d M N P))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
