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
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcrRES: the κ-square of the cast step `rcl4PStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL6` (κ of the word before) and `kL7` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl4PStep4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl4PStep4 d M N P) := by
  unfold rcl4PStep4
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcl4PStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL6Word10 d M N P = RcrRES.kL7Word9 d M N P := rfl

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcl4PStep4R1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ N))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (N ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport N (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcl4PStep4R2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ N))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (N ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport N (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcl4PStep4R2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ d.T))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (d.T ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport d.T (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcl4PStep4R3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ N))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (N ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport N (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcl4PStep4R3Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ d.T))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (d.T ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport d.T (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcl4PStep4R4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ N))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (N ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport N (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcl4PStep4R4Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ d.T))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (d.T ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport d.T (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))

syntax "cc_rcl4PStep4" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcl4PStep4) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcl4PStep4)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcl4PStep4)
      | (apply Cattrace.CastConj.merge_θ; cc_rcl4PStep4)
      | (apply Cattrace.CastConj.merge_W; cc_rcl4PStep4)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcl4PStep4; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcl4PStep4; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcl4PStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcl4PStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcl4PStep4)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcl4PStep4)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcl4PStep4)
      | (apply Cattrace.CastConj.comp_right; cc_rcl4PStep4))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ey', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 0 common layers peeled). -/
theorem castSq_rcl4PStep4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL6Step1 d M N P).hom (RcrRES.kL7Step1 d M N P).hom := by
  have bR11 : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcl4PStep4R1Aux1 d M N P).symm) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR11.choose)]
  simp only [kL6Step1, kL7Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  try cc_rcl4PStep4
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('C2', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled, the prefix region of 5/5 letters merged). -/
theorem castSq_rcl4PStep4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL6Step2 d M N P).hom (RcrRES.kL7Step3 d M N P).hom := by
  have bR21 : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcl4PStep4R2Aux1 d M N P).symm) := by
    kit_closure
  have bR22 : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcl4PStep4R2Aux2 d M N P).symm) := by
    kit_closure
  have hP : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) := by
    rw [CastConj.comp_comp_congr_tail (bR21.choose), CastConj.comp_comp_congr_tail (bR22.choose)]
    try simp only [Category.assoc]
  simp only [kL6Step2, kL7Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl4PStep4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('C2', 'E6')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled, the prefix region of 7/7 letters merged). -/
theorem castSq_rcl4PStep4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL6Step5 d M N P).hom (RcrRES.kL7Step6 d M N P).hom := by
  have bR31 : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcl4PStep4R3Aux1 d M N P).symm) := by
    kit_closure
  have bR32 : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcl4PStep4R3Aux2 d M N P).symm) := by
    kit_closure
  have hP : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) := by
    rw [CastConj.comp_comp_congr_tail (bR31.choose), CastConj.comp_comp_congr_tail (bR32.choose)]
    try simp only [Category.assoc]
  simp only [kL6Step5, kL7Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 6 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl4PStep4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('P', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled, the prefix region of 3/3 letters merged). -/
theorem castSq_rcl4PStep4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL6Step6 d M N P).hom (RcrRES.kL7Step7 d M N P).hom := by
  have bR41 : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcl4PStep4R4Aux1 d M N P).symm) := by
    kit_closure
  have bR42 : IsCastIso (whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcl4PStep4R4Aux2 d M N P).symm) := by
    kit_closure
  have hP : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
    rw [CastConj.comp_comp_congr_tail (bR41.choose), bR42.choose]
    try simp only [Category.assoc]
  simp only [kL6Step6, kL7Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcl4PStep4
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcl4PStep4`** (engine kind `box_across_cross`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl4PStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl4PStep4 d M N P).hom ≫ (RcrRES.kL7C d M N P).hom = (RcrRES.kL6C d M N P).hom ≫ eqToHom (castEnd_rcl4PStep4 d M N P) := by
  simp only [kL6C, kL7C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL6C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl4PStep4_isCast d M N P) (CastConj.comp (castSq_rcl4PStep4_head1 d M N P) (CastConj.comp_left (kL7Step2_isCast d M N P) (CastConj.comp (castSq_rcl4PStep4_head2 d M N P) (CastConj.cast_left (kL6Step3_isCast d M N P) (CastConj.cast_left (kL6Step4_isCast d M N P) (CastConj.comp_left (kL7Step4_isCast d M N P) (CastConj.comp_left (kL7Step5_isCast d M N P) (CastConj.comp (castSq_rcl4PStep4_head3 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcl4PStep4_head4 d M N P) (IsCast.comp (kL7Step8_isCast d M N P) (kL7Step9_isCast d M N P))) (IsCast.comp (kL6Step7_isCast d M N P) (IsCast.comp (kL6Step8_isCast d M N P) (IsCast.comp (kL6Step9_isCast d M N P) (kL6Step10_isCast d M N P)))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
