import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRB16
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part2
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part3
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1Open
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.KC.P20
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL

/-!
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step42` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL41` (κ of the word before) and `kL42` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step42` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-! ### The end bridge: the step's move (`smart_swap`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceG1eRACarry46Step42Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL41Word0 d M N P

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def ceG1eRACarry46Step42Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))))))))))))) ≅ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))))))))) :=
  Word.transport (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B))))) (Word.assocInv (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Obj.atom (none : Option B)))))) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))) (Obj.atom (none : Option B))))) (Word.assocInv (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))) (Obj.atom (none : Option B)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))))) (Obj.atom (none : Option B))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B))) (Word.comp (Word.assoc (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Obj.tensor (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.comp (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))))))))))))

/-- The word after step 1: `Cc, E8, C1, Eb, C5, M, N, P, beta1, beta2, beta4, beta3, E6, Ca, Ed, C7, C2`. -/
abbrev ceG1eRACarry46Step42Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (A ⊗ d.dual)))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: `beta2` past `beta4`. -/
noncomputable def ceG1eRACarry46Step42Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceG1eRACarry46Step42Word0 d M N P ≅ ceG1eRACarry46Step42Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceG1eRACarry46Step42Aux1 d M N P).symm) _ ≪≫ α_ _ _ _))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceG1eRACarry46Step42Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceG1eRACarry46Step42Step1 d M N P) := by
  unfold ceG1eRACarry46Step42Step1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_g1eRACarry46Step42 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL41Word0 d M N P = XrsFrameTransport.kL42Word0 d M N P := by
  have e := (ceG1eRACarry46Step42Step1_isCast d M N P).choose
  simp only [ceG1eRACarry46Step42Word0, ceG1eRACarry46Step42Word1, kL41Word0, kL42Word0, Category.assoc] at e ⊢
  exact e

/-- **κ-square of the cast step `g1eRACarry46Step42`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step42 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step42 d M N P).hom ≫ (XrsFrameTransport.kL42C d M N P).hom = (XrsFrameTransport.kL41C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step42 d M N P) := by
  simp only [kL41C, kL42C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step42 d M N P) ((IsCast.id _))) (IsCast.comp ((IsCast.id _)) (IsCast.eqToHom _))


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
