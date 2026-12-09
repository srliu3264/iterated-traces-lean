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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step28` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL27` (κ of the word before) and `kL28` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- Hand-class aux (G1 hand I): a letter equation of this step's κ-words, used by its heads and end bridge. -/
theorem g1eRACarry46Step28_aux1 (d : TwoDualizableData A) (R : B) :
    ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R))))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ R)))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ R)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ R)))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ R))))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual R)) ≫ (assocInv d.dual (A ⊗ d.dual) R)))) ≫ (assocInv A d.dual ((d.dual ⊗ (A ⊗ d.dual)) ⊗ R))) ≫ (assocInv (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)) R)) ≫ (((braid (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 R) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) R) ≫ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ R)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ R)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual R)))))))))) = ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual R)) ≫ (assocInv d.dual (A ⊗ d.dual) R))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) R)))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ R))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) R)) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 R) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) R) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ R)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ R)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ R)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual R))))))))))) := by
  simp only [braid_hex (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual)), assoc_eqToHom, assocInv_eqToHom, comp_tensorHom_id, id_tensorHom_comp, tensorHom_id_id_assoc,
    id_tensorHom_id_assoc, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [DualPair.tensorHom_id_cast (braid (A ⊗ d.dual) A) (show ((d.dual ⊗ (A ⊗ d.dual)) ⊗ R) = (d.dual ⊗ (A ⊗ (d.dual ⊗ R))) by simp only [tensorObj_assoc])]
  simp only [Category.assoc, eqToHom_trans_assoc]


/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step28` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-! ### The end bridge: the step's move (`HRm`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceG1eRACarry46Step28Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL27Word16 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceG1eRACarry46Step28Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))) ≫ (𝟙 A ⊗ₘ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))))) ≅ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)))))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))))))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.whiskerR (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))))))))))

/-- The word after step 1: `Cc, E8, C1, Eb, C5, M, N, P, beta1, cross_C5_u5+cross_C5_u6+cross_C5_u7+cross_C5_u8, jEb, E6, Ca, Ed, C7, C2`. -/
abbrev ceG1eRACarry46Step28Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: hexagon merge of `cross_C5_u5`, `cross_C5_u6+cross_C5_u7+cross_C5_u8`. -/
noncomputable def ceG1eRACarry46Step28Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceG1eRACarry46Step28Word0 d M N P ≅ ceG1eRACarry46Step28Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceG1eRACarry46Step28Aux1 d M N P) ≪≫ whiskerLeftIso (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) (whiskerRightIso (trWhisk (hexRVar₁ (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))).symm (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))))))))) _))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceG1eRACarry46Step28Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceG1eRACarry46Step28Step1 d M N P) := by
  unfold ceG1eRACarry46Step28Step1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_g1eRACarry46Step28 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL27Word16 d M N P = XrsFrameTransport.kL28Word12 d M N P := by
  have e := (ceG1eRACarry46Step28Step1_isCast d M N P).choose
  simp only [ceG1eRACarry46Step28Word0, ceG1eRACarry46Step28Word1, kL27Word16, kL28Word12, Category.assoc] at e ⊢
  exact e

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'E8', 'C1', 'C5', 'beta1', 'cross_C5_u5', 'cross_C5_u6+cross_C5_u7+cross_C5_u8', 'M', 'Eb; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_g1eRACarry46Step28_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL27Step3 d M N P).hom (XrsFrameTransport.kL28Step3 d M N P).hom := by
  unfold kL27Step3 kL28Step3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 1 (apply CastConj.merge_W)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.refl _)
  rw [g1eRACarry46Step28_aux1 d (A ⊗ d.dual)]

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'E8', 'C1', 'C5', 'Eb', 'beta1', 'cross_C5_u5', 'cross_C5_u6+cross_C5_u7+cross_C5_u8', 'M; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_g1eRACarry46Step28_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL27Step7 d M N P).hom (XrsFrameTransport.kL28Step6 d M N P).hom := by
  unfold kL27Step7 kL28Step6
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_
  have e := g1eRACarry46Step28_aux1 d (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- **κ-square of the cast step `g1eRACarry46Step28`** (engine kind `HRm`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step28 d M N P).hom ≫ (XrsFrameTransport.kL28C d M N P).hom = (XrsFrameTransport.kL27C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step28 d M N P) := by
  simp only [kL27C, kL28C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL27C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step28 d M N P) (CastConj.cast_left (kL27Step1_isCast d M N P) (CastConj.cast_left (kL27Step2_isCast d M N P) (CastConj.comp_left (kL28Step1_isCast d M N P) (CastConj.comp_left (kL28Step2_isCast d M N P) (CastConj.comp (castSq_g1eRACarry46Step28_head1 d M N P) (CastConj.cast_left (kL27Step4_isCast d M N P) (CastConj.cast_left (kL27Step5_isCast d M N P) (CastConj.cast_left (kL27Step6_isCast d M N P) (CastConj.comp_left (kL28Step4_isCast d M N P) (CastConj.comp_left (kL28Step5_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_g1eRACarry46Step28_head2 d M N P) (IsCast.comp (kL28Step7_isCast d M N P) (IsCast.comp (kL28Step8_isCast d M N P) (IsCast.comp (kL28Step9_isCast d M N P) (IsCast.comp (kL28Step10_isCast d M N P) (IsCast.comp (kL28Step11_isCast d M N P) (kL28Step12_isCast d M N P))))))) (IsCast.comp (kL27Step8_isCast d M N P) (IsCast.comp (kL27Step9_isCast d M N P) (IsCast.comp (kL27Step10_isCast d M N P) (IsCast.comp (kL27Step11_isCast d M N P) (IsCast.comp (kL27Step12_isCast d M N P) (IsCast.comp (kL27Step13_isCast d M N P) (IsCast.comp (kL27Step14_isCast d M N P) (IsCast.comp (kL27Step15_isCast d M N P) (kL27Step16_isCast d M N P))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
