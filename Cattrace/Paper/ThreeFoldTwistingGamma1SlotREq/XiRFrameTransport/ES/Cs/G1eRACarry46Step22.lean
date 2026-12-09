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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step22` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL21` (κ of the word before) and `kL22` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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


/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step22` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-! ### The end bridge: the step's move (`jump_under`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (4 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceG1eRACarry46Step22Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL21Word4 d M N P

/-- The word after step 1: `Cc, E8, C1, Eb, beta1, C5, cross_C5_u8, M, N, P, jEb, E6, Ca, Ed, C7, C2`. -/
abbrev ceG1eRACarry46Step22Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: `C5` jumps under `ccA*`. -/
noncomputable def ceG1eRACarry46Step22Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceG1eRACarry46Step22Word0 d M N P ≅ ceG1eRACarry46Step22Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpUnderStrand d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.coev)))) _ ≪≫ α_ _ _ _))))))

/-- A bookkeeping cell of step 2 (`Word.transport`). -/
noncomputable def ceG1eRACarry46Step22TAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) :=
  Word.transport ((M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.atom (none : Option B))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))))))

/-- The word after step 2: `Cc, E8, C1, Eb, beta1, C5, M, cross_C5_u8, N, P, jEb, E6, Ca, Ed, C7, C2`. -/
abbrev ceG1eRACarry46Step22Word2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 2: `M` past `cross_C5_u8`. -/
noncomputable def ceG1eRACarry46Step22Step2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceG1eRACarry46Step22Word1 d M N P ≅ ceG1eRACarry46Step22Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((ceG1eRACarry46Step22TAux1 d M N P).symm)))) _ ≪≫ α_ _ _ _)))))))

/-- A bookkeeping cell of step 3 (`Word.transport`). -/
noncomputable def ceG1eRACarry46Step22TAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))))) ≫ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) :=
  Word.transport ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.atom (none : Option B))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))))))

/-- The word after step 3: `Cc, E8, C1, Eb, beta1, C5, M, N, cross_C5_u8, P, jEb, E6, Ca, Ed, C7, C2`. -/
abbrev ceG1eRACarry46Step22Word3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 3: `N` past `cross_C5_u8`. -/
noncomputable def ceG1eRACarry46Step22Step3 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceG1eRACarry46Step22Word2 d M N P ≅ ceG1eRACarry46Step22Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((ceG1eRACarry46Step22TAux2 d M N P).symm)))) _ ≪≫ α_ _ _ _))))))))

/-- The word after step 4: `Cc, E8, C1, Eb, beta1, C5, M, N, P, cross_C5_u8, jEb, E6, Ca, Ed, C7, C2`. -/
abbrev ceG1eRACarry46Step22Word4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 4: `P` past `cross_C5_u8`. -/
noncomputable def ceG1eRACarry46Step22Step4 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceG1eRACarry46Step22Word3 d M N P ≅ ceG1eRACarry46Step22Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) _ ≪≫ α_ _ _ _)))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceG1eRACarry46Step22Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceG1eRACarry46Step22Step1 d M N P) := by
  unfold ceG1eRACarry46Step22Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceG1eRACarry46Step22Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceG1eRACarry46Step22Step2 d M N P) := by
  unfold ceG1eRACarry46Step22Step2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceG1eRACarry46Step22Step3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceG1eRACarry46Step22Step3 d M N P) := by
  unfold ceG1eRACarry46Step22Step3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceG1eRACarry46Step22Step4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceG1eRACarry46Step22Step4 d M N P) := by
  unfold ceG1eRACarry46Step22Step4
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_g1eRACarry46Step22 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL21Word4 d M N P = XrsFrameTransport.kL22Word8 d M N P := by
  have e := (ceG1eRACarry46Step22Step1_isCast d M N P).choose.trans ((ceG1eRACarry46Step22Step2_isCast d M N P).choose.trans ((ceG1eRACarry46Step22Step3_isCast d M N P).choose.trans ((ceG1eRACarry46Step22Step4_isCast d M N P).choose)))
  simp only [ceG1eRACarry46Step22Word0, ceG1eRACarry46Step22Word1, ceG1eRACarry46Step22Word2, ceG1eRACarry46Step22Word3, ceG1eRACarry46Step22Word4, kL21Word4, kL22Word8, Category.assoc] at e ⊢
  exact e

syntax "cc_g1eRACarry46Step22" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_g1eRACarry46Step22) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_g1eRACarry46Step22)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_g1eRACarry46Step22)
      | (apply Cattrace.CastConj.merge_θ; cc_g1eRACarry46Step22)
      | (apply Cattrace.CastConj.merge_W; cc_g1eRACarry46Step22)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_g1eRACarry46Step22; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_g1eRACarry46Step22; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_g1eRACarry46Step22; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_g1eRACarry46Step22; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_g1eRACarry46Step22)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_g1eRACarry46Step22)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_g1eRACarry46Step22)
      | (apply Cattrace.CastConj.comp_right; cc_g1eRACarry46Step22))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('M', 'Eb')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 4 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_g1eRACarry46Step22_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL21Step2 d M N P).hom (XrsFrameTransport.kL22Step2 d M N P).hom := by
  have bR11 : IsCastIso (jumpUnderStrand d.dual (A ⊗ d.dual) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) := by
    rw [CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR11.choose)))]
  simp only [kL21Step2, kL22Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_g1eRACarry46Step22
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_2: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data per crossing (BraidSlide.md):  -/
theorem castSq_g1eRACarry46Step22_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL21Step3 d M N P).hom (XrsFrameTransport.kL22Step4 d M N P).hom := by
  have h := star_top_src [A, d.dual, A] d.coev d.dual (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))
  have h' := CastConj.inv (W := nestComp₂₂ [A, d.dual, A] (tlComp₂₂ d.dual (srcBottomPast d.coev (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) (e := whiskerRightIso (nestComp₂₂ [A, d.dual, A] (srcBottomPast d.coev (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) (nestHom [A, d.dual, A] ((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))
    (by simpa only [whiskerRightIso_hom] using h)
  simp only [nestComp₂₂, nestHom, whiskerRightIso_inv] at h'
  unfold kL21Step3 kL22Step4
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, MonoidalBicategory.tlComp₂₂_symm]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact splice_after _ _ h'

/-- **κ-square of the cast step `g1eRACarry46Step22`** (engine kind `jump_under`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step22 d M N P).hom ≫ (XrsFrameTransport.kL22C d M N P).hom = (XrsFrameTransport.kL21C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step22 d M N P) := by
  simp only [kL21C, kL22C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL21C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step22 d M N P) (CastConj.cast_left (kL21Step1_isCast d M N P) (CastConj.comp_left (kL22Step1_isCast d M N P) (CastConj.comp (castSq_g1eRACarry46Step22_head1 d M N P) (CastConj.comp_left (kL22Step3_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_g1eRACarry46Step22_head2 d M N P) (IsCast.comp (kL22Step5_isCast d M N P) (IsCast.comp (kL22Step6_isCast d M N P) (IsCast.comp (kL22Step7_isCast d M N P) (kL22Step8_isCast d M N P))))) (kL21Step4_isCast d M N P))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
