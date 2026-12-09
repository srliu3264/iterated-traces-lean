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
# rcrRES: the κ-square of the cast step `rcl15M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL20` (κ of the word before) and `kL21` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl15M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl15M4 d M N P) := by
  unfold rcl15M4
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (5 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl15M4MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL20Word19 d M N P

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def ceRcl15M4MAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))))))) :=
  Word.transport ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))))

/-- The word after step 1: `E8, Ey, Eb, Cc, M, N, P, Ed, sya, Ca, mida, bs2, b, E6, C2`. -/
abbrev ceRcl15M4MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: `Ed` past `sya`. -/
noncomputable def ceRcl15M4MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl15M4MAWord0 d M N P ≅ ceRcl15M4MAWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcl15M4MAAux1 d M N P).symm) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of step 2 (`Word.transport`). -/
noncomputable def ceRcl15M4MAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))))) :=
  Word.transport ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))))

/-- The word after step 2: `E8, Ey, Eb, Cc, M, N, P, Ed, Ca, sya, mida, bs2, b, E6, C2`. -/
abbrev ceRcl15M4MAWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 2: `Ca` past `sya`. -/
noncomputable def ceRcl15M4MAStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl15M4MAWord1 d M N P ≅ ceRcl15M4MAWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcl15M4MAAux2 d M N P).symm) _ ≪≫ α_ _ _ _)))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl15M4MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl15M4MAStep1 d M N P) := by
  unfold ceRcl15M4MAStep1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl15M4MAStep2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl15M4MAStep2 d M N P) := by
  unfold ceRcl15M4MAStep2
  kit_closure

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl15M4MBWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL21Word16 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl15M4MBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) ≅ ((𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A d.dual (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ (braid d.dual (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ A) d.dual))))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl15M4MBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))

/-- The word after step 1: `E8, Ey, Eb, Cc, M, N, P, Ed, Ca, cyc2a, cyc2b, bs2, b, E6, C2`. -/
abbrev ceRcl15M4MBWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: hexagon split of `cyc2` at `pA`. -/
noncomputable def ceRcl15M4MBStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl15M4MBWord0 d M N P ≅ ceRcl15M4MBWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((ceRcl15M4MBAux2 d M N P) ≪≫ ((ceRcl15M4MBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) (whiskerRightIso ((hexRVar₁ d.dual A (d.dual ⊗ A)).symm) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))).symm) _ ≪≫ α_ _ _ _))))))))))

/-- A bookkeeping cell of step 2 (`rebr`). -/
noncomputable def ceRcl15M4MBAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A)) ≫ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≅ ((𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ (((assocInv d.dual d.dual A) ≫ (((braid d.dual d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual d.dual A) ≫ ((𝟙 d.dual ⊗ₘ (braid d.dual A)) ≫ (assocInv d.dual A d.dual))))) ≫ (assoc d.dual A d.dual))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))

/-- A bookkeeping cell of step 2 (`rebr`). -/
noncomputable def ceRcl15M4MBAux4 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)) ≅ ((𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))

/-- The word after step 2: `E8, Ey, Eb, Cc, M, N, P, Ed, Ca, cyc2a, cyc2ba, cyc2bb, bs2, b, E6, C2`. -/
abbrev ceRcl15M4MBWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 2: hexagon split of `cyc2b` at `eyA*`. -/
noncomputable def ceRcl15M4MBStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl15M4MBWord1 d M N P ≅ ceRcl15M4MBWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A ((ceRcl15M4MBAux4 d M N P) ≪≫ ((ceRcl15M4MBAux3 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (d.dual ⊗ A))) (whiskerRightIso ((hexRVar₁ d.dual d.dual A).symm) (assoc d.dual A d.dual))).symm)) _ ≪≫ α_ _ _ _)))))))))))

/-- A bookkeeping cell of step 3 (`rebr`). -/
noncomputable def ceRcl15M4MBAux5 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((((assocInv d.dual A d.dual) ≫ (((braid d.dual A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A d.dual d.dual) ≫ ((𝟙 A ⊗ₘ (braid d.dual d.dual)) ≫ (assocInv A d.dual d.dual))))) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- The word after step 3: `E8, Ey, Eb, Cc, M, N, P, Ed, Ca, cyc2a+cyc2ba, cyc2bb, bs2, b, E6, C2`. -/
abbrev ceRcl15M4MBWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 3: hexagon merge of `cyc2a`, `cyc2ba`. -/
noncomputable def ceRcl15M4MBStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl15M4MBWord2 d M N P ≅ ceRcl15M4MBWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcl15M4MBAux5 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) (whiskerRightIso (trWhisk (hexRVar₁ d.dual A d.dual).symm A) ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A))))) _))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl15M4MBStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl15M4MBStep1 d M N P) := by
  unfold ceRcl15M4MBStep1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl15M4MBStep2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl15M4MBStep2 d M N P) := by
  unfold ceRcl15M4MBStep2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl15M4MBStep3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl15M4MBStep3 d M N P) := by
  unfold ceRcl15M4MBStep3
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcl15M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL20Word19 d M N P = RcrRES.kL21Word16 d M N P := by
  have eA := (ceRcl15M4MAStep1_isCast d M N P).choose.trans ((ceRcl15M4MAStep2_isCast d M N P).choose)
  have eB := (ceRcl15M4MBStep1_isCast d M N P).choose.trans ((ceRcl15M4MBStep2_isCast d M N P).choose.trans ((ceRcl15M4MBStep3_isCast d M N P).choose))
  simp only [ceRcl15M4MAWord0, ceRcl15M4MAWord1, ceRcl15M4MAWord2, ceRcl15M4MBWord0, ceRcl15M4MBWord1, ceRcl15M4MBWord2, ceRcl15M4MBWord3, kL20Word19, kL21Word16, Category.assoc] at eA eB ⊢
  exact eA.trans eB.symm

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R1HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R1HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R2HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R2HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R3HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R3HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R4HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R4HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R5HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R5HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R6HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R6HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R7HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R7HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R8HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R8HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R9HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R9HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R10HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R10HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R11HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R11HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R12HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R12HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R13HBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ ((braid d.dual ((A ⊗ d.dual) ⊗ A)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- A bookkeeping cell of a transposition (`rebr`). -/
noncomputable def tpRcl15M4R13HBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (((assocInv d.dual (A ⊗ d.dual) A) ≫ (((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid d.dual A)) ≫ (assocInv (A ⊗ d.dual) A d.dual))))) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))))

syntax "cc_rcl15M4" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcl15M4) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcl15M4)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcl15M4)
      | (apply Cattrace.CastConj.merge_θ; cc_rcl15M4)
      | (apply Cattrace.CastConj.merge_W; cc_rcl15M4)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcl15M4; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcl15M4; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcl15M4; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcl15M4; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcl15M4)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcl15M4)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcl15M4)
      | (apply Cattrace.CastConj.comp_right; cc_rcl15M4))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ey', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 0 common layers peeled). -/
theorem castSq_rcl15M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step1 d M N P).hom (RcrRES.kL21Step1 d M N P).hom := by
  have bR1b1 : IsCastIso ((tpRcl15M4R1HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R1HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_congr_tail_jump (bR1b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step1, kL21Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('C2', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 8 common layers peeled, the prefix region of 3/2 letters merged). -/
theorem castSq_rcl15M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step2 d M N P).hom (RcrRES.kL21Step2 d M N P).hom := by
  have bR2b1 : IsCastIso ((tpRcl15M4R2HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R2HBAux2 d M N P)) := by
    kit_closure
  have hP : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) = ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) := by
    rw [CastConj.comp_congr_tail_jump (bR2b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step2, kL21Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('C2', 'E6')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 9 common layers peeled, the prefix region of 4/3 letters merged). -/
theorem castSq_rcl15M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step7 d M N P).hom (RcrRES.kL21Step6 d M N P).hom := by
  have bR3b1 : IsCastIso ((tpRcl15M4R3HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R3HBAux2 d M N P)) := by
    kit_closure
  have hP : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) = ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) := by
    rw [CastConj.comp_congr_tail_jump (bR3b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step7, kL21Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft _ ?_)
  iterate 3 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('N', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 4 common layers peeled). -/
theorem castSq_rcl15M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step8 d M N P).hom (RcrRES.kL21Step7 d M N P).hom := by
  have bR4b1 : IsCastIso ((tpRcl15M4R4HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R4HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR4b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step8, kL21Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('Ca', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 3 common layers peeled). -/
theorem castSq_rcl15M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step9 d M N P).hom (RcrRES.kL21Step8 d M N P).hom := by
  have bR5b1 : IsCastIso ((tpRcl15M4R5HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R5HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR5b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step9, kL21Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('P', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl15M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step10 d M N P).hom (RcrRES.kL21Step9 d M N P).hom := by
  have bR6b1 : IsCastIso ((tpRcl15M4R6HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R6HBAux2 d M N P)) := by
    kit_closure
  have hS : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR6b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step10, kL21Step9, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Ed', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 6 common layers peeled). -/
theorem castSq_rcl15M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step11 d M N P).hom (RcrRES.kL21Step10 d M N P).hom := by
  have bR7b1 : IsCastIso ((tpRcl15M4R7HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R7HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR7b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step11, kL21Step10, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_8 of κ(w) against Σ_8 of the side: the same swap `('N', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 5 common layers peeled). -/
theorem castSq_rcl15M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step12 d M N P).hom (RcrRES.kL21Step11 d M N P).hom := by
  have bR8b1 : IsCastIso ((tpRcl15M4R8HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R8HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR8b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step12, kL21Step11, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('Ca', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 4 common layers peeled). -/
theorem castSq_rcl15M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step13 d M N P).hom (RcrRES.kL21Step12 d M N P).hom := by
  have bR9b1 : IsCastIso ((tpRcl15M4R9HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R9HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR9b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step13, kL21Step12, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_10 of κ(w) against Σ_10 of the side: the same swap `('Ca', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 5 common layers peeled). -/
theorem castSq_rcl15M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step14 d M N P).hom (RcrRES.kL21Step13 d M N P).hom := by
  have bR10b1 : IsCastIso ((tpRcl15M4R10HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R10HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR10b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step14, kL21Step13, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('Ed', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl15M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step15 d M N P).hom (RcrRES.kL21Step14 d M N P).hom := by
  have bR11b1 : IsCastIso ((tpRcl15M4R11HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R11HBAux2 d M N P)) := by
    kit_closure
  have hS : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR11b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step15, kL21Step14, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('Ca', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 6 common layers peeled). -/
theorem castSq_rcl15M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step16 d M N P).hom (RcrRES.kL21Step15 d M N P).hom := by
  have bR12b1 : IsCastIso ((tpRcl15M4R12HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R12HBAux2 d M N P)) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR12b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step16, kL21Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_13 of κ(w) against Σ_13 of the side: the same swap `('Ca', 'Ed')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, hexagon splits of the merged crossings) (local route: 7 common layers peeled). -/
theorem castSq_rcl15M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL20Step17 d M N P).hom (RcrRES.kL21Step16 d M N P).hom := by
  have bR13b1 : IsCastIso ((tpRcl15M4R13HBAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) (whiskerRightIso (hexRVar₁ d.dual (A ⊗ d.dual) A) ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (tpRcl15M4R13HBAux2 d M N P)) := by
    kit_closure
  have hS : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_congr_tail_jump (bR13b1.choose)]
    try simp only [Category.assoc]
  simp only [kL20Step17, kL21Step16, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl15M4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcl15M4`** (engine kind `HRm`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl15M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl15M4 d M N P).hom ≫ (RcrRES.kL21C d M N P).hom = (RcrRES.kL20C d M N P).hom ≫ eqToHom (castEnd_rcl15M4 d M N P) := by
  simp only [kL20C, kL21C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL20C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl15M4_isCast d M N P) (CastConj.comp (castSq_rcl15M4_head1 d M N P) (CastConj.comp (castSq_rcl15M4_head2 d M N P) (CastConj.cast_left (kL20Step3_isCast d M N P) (CastConj.cast_left (kL20Step4_isCast d M N P) (CastConj.cast_left (kL20Step5_isCast d M N P) (CastConj.cast_left (kL20Step6_isCast d M N P) (CastConj.comp_left (kL21Step3_isCast d M N P) (CastConj.comp_left (kL21Step4_isCast d M N P) (CastConj.comp_left (kL21Step5_isCast d M N P) (CastConj.comp (castSq_rcl15M4_head3 d M N P) (CastConj.comp (castSq_rcl15M4_head4 d M N P) (CastConj.comp (castSq_rcl15M4_head5 d M N P) (CastConj.comp (castSq_rcl15M4_head6 d M N P) (CastConj.comp (castSq_rcl15M4_head7 d M N P) (CastConj.comp (castSq_rcl15M4_head8 d M N P) (CastConj.comp (castSq_rcl15M4_head9 d M N P) (CastConj.comp (castSq_rcl15M4_head10 d M N P) (CastConj.comp (castSq_rcl15M4_head11 d M N P) (CastConj.comp (castSq_rcl15M4_head12 d M N P) (CastConj.cast_right (castSq_rcl15M4_head13 d M N P) (IsCast.comp (kL20Step18_isCast d M N P) (kL20Step19_isCast d M N P))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
