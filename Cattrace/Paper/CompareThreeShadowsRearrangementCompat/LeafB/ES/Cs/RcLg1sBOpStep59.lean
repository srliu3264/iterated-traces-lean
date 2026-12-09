import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep59` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR58` (κ of the word before) and `kR59` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLg1sBOpStep59_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sBOpStep59 d M N P) := by
  unfold rcLg1sBOpStep59
  kit_closure

/-! ### The end bridge: the step's move (`slide_overT`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (2 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLg1sBOpStep59Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR58Word2 d M N P

/-- The word after step 1: `Cc, C1, Eb, C5, M, N, G1, G2a, G2b, s2, Ed, cross_E6_slide, E6, ZPC2, Ca`. -/
abbrev ceRcLg1sBOpStep59Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ d.dual))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ lunit (d.dual ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 1: (B5) the sink `E6` slides over `ccA`. -/
noncomputable def ceRcLg1sBOpStep59Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sBOpStep59Word0 d M N P ≅ ceRcLg1sBOpStep59Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (slideOverT d.ev A (d.dual ⊗ d.dual))) _ ≪≫ α_ _ _ _))))))))))))

/-- A bookkeeping cell of step 2 (`Word.transport`). -/
noncomputable def ceRcLg1sBOpStep59TAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ d.dual))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ d.dual)))))) ≅ (((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B))) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))))))

/-- The word after step 2: `Cc, C1, Eb, C5, M, N, G1, G2a, G2b, s2, cross_E6_slide, Ed, E6, ZPC2, Ca`. -/
abbrev ceRcLg1sBOpStep59Word2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual)) ≫ lunit (d.dual ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (((braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 2: `cross_E6_slide` past `Ed`. -/
noncomputable def ceRcLg1sBOpStep59Step2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sBOpStep59Word1 d M N P ≅ ceRcLg1sBOpStep59Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((ceRcLg1sBOpStep59TAux1 d M N P))) _ ≪≫ α_ _ _ _)))))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sBOpStep59Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sBOpStep59Step1 d M N P) := by
  unfold ceRcLg1sBOpStep59Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sBOpStep59Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sBOpStep59Step2 d M N P) := by
  unfold ceRcLg1sBOpStep59Step2
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLg1sBOpStep59 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR58Word2 d M N P = RcLSideBLeaf.kR59Word2 d M N P := by
  have e := (ceRcLg1sBOpStep59Step1_isCast d M N P).choose.trans ((ceRcLg1sBOpStep59Step2_isCast d M N P).choose)
  simp only [ceRcLg1sBOpStep59Word0, ceRcLg1sBOpStep59Word1, ceRcLg1sBOpStep59Word2, kR58Word2, kR59Word2, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

syntax "cc_rcLg1sBOpStep59" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sBOpStep59) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sBOpStep59)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep59)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep59)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sBOpStep59)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sBOpStep59; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sBOpStep59; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sBOpStep59; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sBOpStep59; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sBOpStep59)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sBOpStep59)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sBOpStep59)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sBOpStep59))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('ZPC2', 'Ed')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 10 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcLg1sBOpStep59_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR58Step1 d M N P).hom (RcLSideBLeaf.kR59Step1 d M N P).hom := by
  have bR11 : IsCastIso (slideOverT d.ev A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ lunit (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) = (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) := by
    rw [CastConj.tlComp₁₂_src_eq_tgt A (bR11.choose)]
    try simp only [Category.assoc]
  simp only [kR58Step1, kR59Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 10 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sBOpStep59
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_2: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data per crossing (BraidSlide.md):  -/
theorem castSq_rcLg1sBOpStep59_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR58Step2 d M N P).hom (RcLSideBLeaf.kR59Step2 d M N P).hom := by
  have h := sink_under_strand [A] d.ev A (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))
  simp only [nestComp₂₂, nestHom, nestObj] at h
  rw [← Bicategory.whiskerLeftIso_hom] at h
  have h' := CastConj.inv h
  simp only [Bicategory.whiskerLeftIso_inv] at h'
  simp only [kR58Step2, kR59Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    MonoidalBicategory.tlComp₂₂_symm]
  iterate 10 (refine CastConj.whiskerLeft _ ?_)
  exact CastConj.inner_lift _ _ h'

/-- **κ-square of the cast step `rcLg1sBOpStep59`** (engine kind `slide_overT`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep59 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep59 d M N P).hom ≫ (RcLSideBLeaf.kR59C d M N P).hom = (RcLSideBLeaf.kR58C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep59 d M N P) := by
  simp only [kR58C, kR59C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR58C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sBOpStep59_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep59_head1 d M N P) (castSq_rcLg1sBOpStep59_head2 d M N P))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
