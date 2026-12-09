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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# rcrRES: the κ-square of the Σ step `rcgStep104` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR125` (κ of the word before) and `kR126` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcgStep104" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcgStep104) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcgStep104)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcgStep104)
      | (apply Cattrace.CastConj.merge_θ; cc_rcgStep104)
      | (apply Cattrace.CastConj.merge_W; cc_rcgStep104)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcgStep104; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcgStep104; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcgStep104; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcgStep104; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcgStep104)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcgStep104)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcgStep104)
      | (apply Cattrace.CastConj.comp_right; cc_rcgStep104))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcgStep104CAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))) ≫ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))) ≅ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.atom (some A))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.atom (some A))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some A))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.atom (some A))))))))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('Cc', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 0 common layers peeled, assoc_spelling₂' on the pair). -/
theorem castSq_rcgStep104_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcgStep104 d M N P).hom (RcrRES.kR126Step2 d M N P).inv := by
  have bC1 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, A)).symm)))) ≪≫ (tpRcgStep104CAux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))))) := by
    kit_closure
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bC1.choose)))]
  simp only [rcgStep104, kR126Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcgStep104
  all_goals first
      | exact CastConj.refl _
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcgStep104`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 1 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcgStep104 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep104 d M N P).hom ≫ (RcrRES.kR126C d M N P).hom = (RcrRES.kR125C d M N P).hom := by
  simp only [kR125C, kR126C, Iso.trans_hom]
  have hc : IsCast ((rcgStep104 d M N P).hom ≫ (kR126Step1 d M N P).hom ≫ (kR126Step2 d M N P).hom) := by simpa only [Category.assoc] using IsCast.of_cancel ((castSq_rcgStep104_cancel d M N P)) (kR126Step1_isCast d M N P)
  exact IsCast.ext (by simpa only [Category.assoc] using IsCast.comp hc (IsCast.comp (kR126Step3_isCast d M N P) (IsCast.comp (kR126Step4_isCast d M N P) (kR126Step5_isCast d M N P)))) (IsCast.comp (kR125Step1_isCast d M N P) (IsCast.comp (kR125Step2_isCast d M N P) (IsCast.comp (kR125Step3_isCast d M N P) (kR125Step4_isCast d M N P))))


end

end RcrRES

end TwoDualizableData

end Cattrace
