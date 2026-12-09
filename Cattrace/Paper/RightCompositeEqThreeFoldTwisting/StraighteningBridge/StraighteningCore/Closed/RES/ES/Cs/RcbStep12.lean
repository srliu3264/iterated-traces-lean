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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# rcrRES: the κ-square of the cast step `rcbStep12` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR11` (κ of the word before) and `kR12` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcbStep12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcbStep12 d M N P) := by
  unfold rcbStep12
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcbStep12Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR11Word21 d M N P

/-- The word after step 1: `Cc, E8, Ey, bp, Eb, M, N, P, cycb, Ca, Ed, b, E6, C2`. -/
abbrev ceRcbStep12Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- Step 1: `cycb` past `Ca`. -/
noncomputable def ceRcbStep12Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcbStep12Word0 d M N P ≅ ceRcbStep12Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))).symm))) _ ≪≫ α_ _ _ _)))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcbStep12Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcbStep12Step1 d M N P) := by
  unfold ceRcbStep12Step1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcbStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR11Word21 d M N P = RcrRES.kR12Word21 d M N P := by
  have e := (ceRcbStep12Step1_isCast d M N P).choose
  simp only [ceRcbStep12Word0, ceRcbStep12Word1, kR11Word21, kR12Word21, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

syntax "cc_rcbStep12" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcbStep12) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcbStep12)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcbStep12)
      | (apply Cattrace.CastConj.merge_θ; cc_rcbStep12)
      | (apply Cattrace.CastConj.merge_W; cc_rcbStep12)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcbStep12; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcbStep12; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcbStep12; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcbStep12; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcbStep12)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcbStep12)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcbStep12)
      | (apply Cattrace.CastConj.comp_right; cc_rcbStep12))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ey', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 0 common layers peeled). -/
theorem castSq_rcbStep12_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step2 d M N P).hom (RcrRES.kR12Step2 d M N P).hom := by
  have bR11 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev = (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR11.choose)).symm)]
  simp only [kR11Step2, kR12Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('C2', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 7 common layers peeled, the prefix region of 3/3 letters merged). -/
theorem castSq_rcbStep12_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step3 d M N P).hom (RcrRES.kR12Step3 d M N P).hom := by
  have bR21 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR21.choose)).symm)]
    try simp only [Category.assoc]
  simp only [kR11Step3, kR12Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('C2', 'E6')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 7 common layers peeled, the prefix region of 5/5 letters merged). -/
theorem castSq_rcbStep12_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step5 d M N P).hom (RcrRES.kR12Step5 d M N P).hom := by
  have bR31 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR31.choose)).symm)]
    try simp only [Category.assoc]
  simp only [kR11Step5, kR12Step5, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('N', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 5 common layers peeled). -/
theorem castSq_rcbStep12_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step6 d M N P).hom (RcrRES.kR12Step6 d M N P).hom := by
  have bR41 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR41.choose)).symm)]
  simp only [kR11Step6, kR12Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('Ca', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 4 common layers peeled). -/
theorem castSq_rcbStep12_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step7 d M N P).hom (RcrRES.kR12Step7 d M N P).hom := by
  have bR51 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR51.choose)).symm)]
  simp only [kR11Step7, kR12Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('Eb', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled). -/
theorem castSq_rcbStep12_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step8 d M N P).hom (RcrRES.kR12Step8 d M N P).hom := by
  have bR61 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR61.choose)).symm)]
  simp only [kR11Step8, kR12Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Ey', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 1 common layers peeled). -/
theorem castSq_rcbStep12_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step10 d M N P).hom (RcrRES.kR12Step10 d M N P).hom := by
  have bR71 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR71.choose)).symm)]
  simp only [kR11Step10, kR12Step10, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 1 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_8 of κ(w) against Σ_8 of the side: the same swap `('E8', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 0 common layers peeled). -/
theorem castSq_rcbStep12_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step11 d M N P).hom (RcrRES.kR12Step11 d M N P).hom := by
  have bR81 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR81.choose)).symm)]
  simp only [kR11Step11, kR12Step11, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('P', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 7 common layers peeled, the prefix region of 2/2 letters merged). -/
theorem castSq_rcbStep12_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step12 d M N P).hom (RcrRES.kR12Step12 d M N P).hom := by
  have bR91 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) := by
    rw [(CastConj.tlComp₂₂_src_eq_tgt A (bR91.choose)).symm]
    try simp only [Category.assoc]
  simp only [kR11Step12, kR12Step12, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_10: EQUAL head — the engine could not spell the region transpositions (('a transposition straddles the pair', 'tpRcbStep12R10', 0, 8, 7); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcbStep12_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step14 d M N P).hom (RcrRES.kR12Step13 d M N P).hom := by
  have hslide : (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) = ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual))) :=
    (show IsCastIso (sinkBottomPast d.ev (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) by kit_closure).choose.symm
  have hc₁ : IsCastIso (blockInterchange M ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))) := by kit_closure
  have hc₂ : IsCastIso (blockInterchange M (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) := by kit_closure
  have star := star_bottom [] M ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))) (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual))) hslide hc₁ hc₂
    (blockInterchange M (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))).symm rfl rfl HEq.rfl HEq.rfl (heq_of_eq (blockInterchange_inv_eq_interchanger_hom M (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))))
    (blockInterchange M (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))).symm rfl rfl HEq.rfl HEq.rfl (heq_of_eq (blockInterchange_inv_eq_interchanger_hom M (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))) HEq.rfl ((𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) HEq.rfl
  simp only [nestComp₂₂, nestHom] at star
  have star' := CastConj.inv (W := whiskerRightIso (blockInterchange M (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))).symm ((𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))
    (e := whiskerLeftIso ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))) (blockInterchange M (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))).symm) (by simpa only [whiskerRightIso_hom, whiskerLeftIso_hom] using star)
  simp only [whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv] at star'
  unfold kR11Step14 kR12Step13
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact (splice_cross _ _ _ star'.symm).symm

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('N', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 6 common layers peeled). -/
theorem castSq_rcbStep12_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step15 d M N P).hom (RcrRES.kR12Step15 d M N P).hom := by
  have bR111 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR111.choose)).symm)]
  simp only [kR11Step15, kR12Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('Ca', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 5 common layers peeled). -/
theorem castSq_rcbStep12_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step16 d M N P).hom (RcrRES.kR12Step16 d M N P).hom := by
  have bR121 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR121.choose)).symm)]
  simp only [kR11Step16, kR12Step16, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_13 of κ(w) against Σ_13 of the side: the same swap `('Ca', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 6 common layers peeled). -/
theorem castSq_rcbStep12_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step17 d M N P).hom (RcrRES.kR12Step17 d M N P).hom := by
  have bR131 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR131.choose)).symm)]
  simp only [kR11Step17, kR12Step17, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_14: KIND-DIFF head — the same swap `('Ed', 'P')` spelled by different bricks (κ(w): sink/box/above, side: sink/box/inside): a DEPTH head for a source/sink (`star_core_g` with the source/sink as g₁, BraidSlide §7 rows `heq_srcEmptyPast_*`/`heq_srcBottomPast_*`), not a region transposition (('a transposition straddles the pair', 'tpRcbStep12R14', 0, 8, 9); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcbStep12_head14 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step19 d M N P).hom (RcrRES.kR12Step18 d M N P).hom := by
  have hslide : (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) = (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)) := by
    have h := braid_natural_id_fst (X := d.dual) (𝟙 d.dual ⊗ₘ P)
    simp only [Category.assoc]
    rw [reassoc_of% h]
    simp only [id_tensorHom_id_assoc, assoc_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hc : IsCastIso (blockInterchange d.ev (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) := by kit_closure
  have star := star_bottom [A] d.ev (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)) hslide hc hc
    (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))).symm (tensorObj_assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))).symm (unit_tensorObj (d.dual ⊗ (d.dual ⊗ A))).symm
    (heq_sink_src d.ev (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))).symm (heq_sink_tgt d.ev (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))).symm (heq_sinkBottomPast_inv d.ev (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)))
    (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm (tensorObj_assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))).symm (unit_tensorObj (d.dual ⊗ (A ⊗ d.dual))).symm
    (heq_sink_src d.ev (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm (heq_sink_tgt d.ev (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm (heq_sinkBottomPast_inv d.ev (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))
    ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) (heq_id_id_tensorHom d.dual A _).symm (((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) (heq_unit_tensorHom _)
  simp only [nestComp₂₂, nestHom, Iso.symm_hom, MonoidalBicategory.tlComp₂₂_symm] at star
  unfold kR11Step19 kR12Step18
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, MonoidalBicategory.tlComp₂₂_symm]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact (splice_cross _ _ _ star.symm).symm

set_option maxHeartbeats 1000000 in
/-- Σ_15 of κ(w) against Σ_15 of the side: the same swap `('Ca', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 7 common layers peeled). -/
theorem castSq_rcbStep12_head15 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR11Step20 d M N P).hom (RcrRES.kR12Step20 d M N P).hom := by
  have bR151 : IsCastIso (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ (assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR151.choose)).symm)]
  simp only [kR11Step20, kR12Step20, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcbStep12
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcbStep12`** (engine kind `sigma`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcbStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep12 d M N P).hom ≫ (RcrRES.kR12C d M N P).hom = (RcrRES.kR11C d M N P).hom ≫ eqToHom (castEnd_rcbStep12 d M N P) := by
  simp only [kR11C, kR12C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR11C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcbStep12_isCast d M N P) (CastConj.cast_left (kR11Step1_isCast d M N P) (CastConj.comp_left (kR12Step1_isCast d M N P) (CastConj.comp (castSq_rcbStep12_head1 d M N P) (CastConj.comp (castSq_rcbStep12_head2 d M N P) (CastConj.cast_left (kR11Step4_isCast d M N P) (CastConj.comp_left (kR12Step4_isCast d M N P) (CastConj.comp (castSq_rcbStep12_head3 d M N P) (CastConj.comp (castSq_rcbStep12_head4 d M N P) (CastConj.comp (castSq_rcbStep12_head5 d M N P) (CastConj.comp (castSq_rcbStep12_head6 d M N P) (CastConj.cast_left (kR11Step9_isCast d M N P) (CastConj.comp_left (kR12Step9_isCast d M N P) (CastConj.comp (castSq_rcbStep12_head7 d M N P) (CastConj.comp (castSq_rcbStep12_head8 d M N P) (CastConj.comp (castSq_rcbStep12_head9 d M N P) (CastConj.cast_left (kR11Step13_isCast d M N P) (CastConj.comp (castSq_rcbStep12_head10 d M N P) (CastConj.comp_left (kR12Step14_isCast d M N P) (CastConj.comp (castSq_rcbStep12_head11 d M N P) (CastConj.comp (castSq_rcbStep12_head12 d M N P) (CastConj.comp (castSq_rcbStep12_head13 d M N P) (CastConj.cast_left (kR11Step18_isCast d M N P) (CastConj.comp (castSq_rcbStep12_head14 d M N P) (CastConj.comp_left (kR12Step19_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcbStep12_head15 d M N P) (kR12Step21_isCast d M N P)) (kR11Step21_isCast d M N P))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
