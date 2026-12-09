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
# rcrRES: the κ-square of the cast step `rcl6M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL11` (κ of the word before) and `kL12` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl6M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl6M4 d M N P) := by
  unfold rcl6M4
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (3 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl6M4MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL11Word16 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl6M4MAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) ≅ ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- The word after step 1: `E8, Ey, Eb, Cc, M, N, P, Ed, Ca, bsa, bsb, cyc, b, E6, C2`. -/
abbrev ceRcl6M4MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: hexagon split of `bs` at `eyA*`. -/
noncomputable def ceRcl6M4MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl6M4MAWord0 d M N P ≅ ceRcl6M4MAWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (((ceRcl6M4MAAux1 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso ((hexRVar₁ (d.dual ⊗ A) d.dual A).symm) (assoc d.dual A (d.dual ⊗ A)))).symm) _ ≪≫ α_ _ _ _))))))))))

/-- A bookkeeping cell of step 2 (`Word.transport`). -/
noncomputable def ceRcl6M4MAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A))))) ≅ (((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ A)))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ A)))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))))) :=
  Word.transport ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))))))

/-- The word after step 2: `E8, Ey, Eb, Cc, M, N, P, Ed, bsa, Ca, bsb, cyc, b, E6, C2`. -/
abbrev ceRcl6M4MAWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ A)))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 2: `bsa` past `Ca`. -/
noncomputable def ceRcl6M4MAStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl6M4MAWord1 d M N P ≅ ceRcl6M4MAWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcl6M4MAAux2 d M N P)) _ ≪≫ α_ _ _ _)))))))))

/-- A bookkeeping cell of step 3 (`Word.transport`). -/
noncomputable def ceRcl6M4MAAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ A)))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ A))))))) ≅ (((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))))))) :=
  Word.transport ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))))))

/-- The word after step 3: `E8, Ey, Eb, Cc, M, N, P, bsa, Ed, Ca, bsb, cyc, b, E6, C2`. -/
abbrev ceRcl6M4MAWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (d.dual ⊗ A) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((assoc d.dual (d.dual ⊗ A) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 3: `bsa` past `Ed`. -/
noncomputable def ceRcl6M4MAStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl6M4MAWord2 d M N P ≅ ceRcl6M4MAWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcl6M4MAAux3 d M N P)) _ ≪≫ α_ _ _ _))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl6M4MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl6M4MAStep1 d M N P) := by
  unfold ceRcl6M4MAStep1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl6M4MAStep2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl6M4MAStep2 d M N P) := by
  unfold ceRcl6M4MAStep2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl6M4MAStep3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl6M4MAStep3 d M N P) := by
  unfold ceRcl6M4MAStep3
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcl6M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL11Word16 d M N P = RcrRES.kL12Word19 d M N P := by
  have e := (ceRcl6M4MAStep1_isCast d M N P).choose.trans ((ceRcl6M4MAStep2_isCast d M N P).choose.trans ((ceRcl6M4MAStep3_isCast d M N P).choose))
  simp only [ceRcl6M4MAWord0, ceRcl6M4MAWord1, ceRcl6M4MAWord2, ceRcl6M4MAWord3, kL11Word16, kL12Word19, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R1HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R2HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R3HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R4HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R5HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R6HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R7HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R8HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R9HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R10HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R11HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R12HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl6M4R13HAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

syntax "cc_rcl6M4" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcl6M4) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcl6M4)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcl6M4)
      | (apply Cattrace.CastConj.merge_θ; cc_rcl6M4)
      | (apply Cattrace.CastConj.merge_W; cc_rcl6M4)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcl6M4; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcl6M4; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcl6M4; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcl6M4; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcl6M4)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcl6M4)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcl6M4)
      | (apply Cattrace.CastConj.comp_right; cc_rcl6M4))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ey', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 0 common layers peeled). -/
theorem castSq_rcl6M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step1 d M N P).hom (RcrRES.kL12Step1 d M N P).hom := by
  have bR1a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R1HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_congr_tail_jump (bR1a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step1, kL12Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('C2', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 8 common layers peeled, the prefix region of 2/3 letters merged). -/
theorem castSq_rcl6M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step2 d M N P).hom (RcrRES.kL12Step2 d M N P).hom := by
  have bR2a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R2HAAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) = ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) := by
    rw [CastConj.comp_congr_tail_jump (bR2a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step2, kL12Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('C2', 'E6')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 9 common layers peeled, the prefix region of 3/4 letters merged). -/
theorem castSq_rcl6M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step6 d M N P).hom (RcrRES.kL12Step7 d M N P).hom := by
  have bR3a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R3HAAux1 d M N P)) := by
    kit_closure
  have hP : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) = ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) := by
    rw [CastConj.comp_congr_tail_jump (bR3a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step6, kL12Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('N', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 4 common layers peeled). -/
theorem castSq_rcl6M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step7 d M N P).hom (RcrRES.kL12Step8 d M N P).hom := by
  have bR4a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R4HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR4a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step7, kL12Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('Ca', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 3 common layers peeled). -/
theorem castSq_rcl6M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step8 d M N P).hom (RcrRES.kL12Step9 d M N P).hom := by
  have bR5a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R5HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR5a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step8, kL12Step9, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('P', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl6M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step9 d M N P).hom (RcrRES.kL12Step10 d M N P).hom := by
  have bR6a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R6HAAux1 d M N P)) := by
    kit_closure
  have hS : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR6a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step9, kL12Step10, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Ed', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 6 common layers peeled). -/
theorem castSq_rcl6M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step10 d M N P).hom (RcrRES.kL12Step11 d M N P).hom := by
  have bR7a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R7HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR7a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step10, kL12Step11, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_8 of κ(w) against Σ_8 of the side: the same swap `('N', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 5 common layers peeled). -/
theorem castSq_rcl6M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step11 d M N P).hom (RcrRES.kL12Step12 d M N P).hom := by
  have bR8a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R8HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR8a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step11, kL12Step12, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('Ca', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 4 common layers peeled). -/
theorem castSq_rcl6M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step12 d M N P).hom (RcrRES.kL12Step13 d M N P).hom := by
  have bR9a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R9HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR9a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step12, kL12Step13, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_10 of κ(w) against Σ_10 of the side: the same swap `('Ca', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 5 common layers peeled). -/
theorem castSq_rcl6M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step13 d M N P).hom (RcrRES.kL12Step14 d M N P).hom := by
  have bR10a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R10HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR10a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step13, kL12Step14, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('Ed', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl6M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step14 d M N P).hom (RcrRES.kL12Step15 d M N P).hom := by
  have bR11a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R11HAAux1 d M N P)) := by
    kit_closure
  have hS : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR11a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step14, kL12Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('Ca', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 6 common layers peeled). -/
theorem castSq_rcl6M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step15 d M N P).hom (RcrRES.kL12Step16 d M N P).hom := by
  have bR12a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R12HAAux1 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR12a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step15, kL12Step16, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_13 of κ(w) against Σ_13 of the side: the same swap `('Ca', 'Ed')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl6M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL11Step16 d M N P).hom (RcrRES.kL12Step17 d M N P).hom := by
  have bR13a1 : IsCastIso (whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (tpRcl6M4R13HAAux1 d M N P)) := by
    kit_closure
  have hS : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR13a1.choose)]
    try simp only [Category.assoc]
  simp only [kL11Step16, kL12Step17, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl6M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcl6M4`** (engine kind `HR`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl6M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl6M4 d M N P).hom ≫ (RcrRES.kL12C d M N P).hom = (RcrRES.kL11C d M N P).hom ≫ eqToHom (castEnd_rcl6M4 d M N P) := by
  simp only [kL11C, kL12C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL11C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl6M4_isCast d M N P) (CastConj.comp (castSq_rcl6M4_head1 d M N P) (CastConj.comp (castSq_rcl6M4_head2 d M N P) (CastConj.cast_left (kL11Step3_isCast d M N P) (CastConj.cast_left (kL11Step4_isCast d M N P) (CastConj.cast_left (kL11Step5_isCast d M N P) (CastConj.comp_left (kL12Step3_isCast d M N P) (CastConj.comp_left (kL12Step4_isCast d M N P) (CastConj.comp_left (kL12Step5_isCast d M N P) (CastConj.comp_left (kL12Step6_isCast d M N P) (CastConj.comp (castSq_rcl6M4_head3 d M N P) (CastConj.comp (castSq_rcl6M4_head4 d M N P) (CastConj.comp (castSq_rcl6M4_head5 d M N P) (CastConj.comp (castSq_rcl6M4_head6 d M N P) (CastConj.comp (castSq_rcl6M4_head7 d M N P) (CastConj.comp (castSq_rcl6M4_head8 d M N P) (CastConj.comp (castSq_rcl6M4_head9 d M N P) (CastConj.comp (castSq_rcl6M4_head10 d M N P) (CastConj.comp (castSq_rcl6M4_head11 d M N P) (CastConj.comp (castSq_rcl6M4_head12 d M N P) (CastConj.comp_right (castSq_rcl6M4_head13 d M N P) (IsCast.comp (kL12Step18_isCast d M N P) (kL12Step19_isCast d M N P))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
