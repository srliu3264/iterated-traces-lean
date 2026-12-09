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
# rcrRES: the κ-square of the cast step `rcl28M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL45` (κ of the word before) and `kL46` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl28M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl28M4 d M N P) := by
  unfold rcl28M4
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (1 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcl28M4ZbaWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL45Word10 d M N P

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl28M4ZbaAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((((braid d.dual A) ≫ (braid A d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of step 1 (`rebr`). -/
noncomputable def ceRcl28M4ZbaAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- The word after step 1: `E8, Eb, P, Tstar, Cc, M, N, Ca, Ed, E6`. -/
abbrev ceRcl28M4ZbaWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 1: syllepsis (NU): `bp`, `b` cancel. -/
noncomputable def ceRcl28M4ZbaStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcl28M4ZbaWord0 d M N P ≅ ceRcl28M4ZbaWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcl28M4ZbaAux1 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (trIso (syllepsis d.dual A) (d.dual ⊗ A)) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (ceRcl28M4ZbaAux2 d M N P)) _ ≪≫ λ_ _)))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcl28M4ZbaStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcl28M4ZbaStep1 d M N P) := by
  unfold ceRcl28M4ZbaStep1
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcl28M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL45Word10 d M N P = RcrRES.kL46Word8 d M N P := by
  have e := (ceRcl28M4ZbaStep1_isCast d M N P).choose
  simp only [ceRcl28M4ZbaWord0, ceRcl28M4ZbaWord1, kL45Word10, kL46Word8, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'P', 'Tstar', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'M', 'bp', 'b', 'E6'], ['E8', 'P', 'Tstar', 'E; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step1 d M N P).hom (RcrRES.kL46Step1 d M N P).hom := by
  unfold RcrRES.kL45Step1 RcrRES.kL46Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'P', 'Tstar', 'Eb', 'Ca', 'Cc', 'N', 'Ed', 'M', 'bp', 'b', 'E6'], ['E8', 'P', 'Tstar', 'E; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step2 d M N P).hom (RcrRES.kL46Step2 d M N P).hom := by
  unfold RcrRES.kL45Step2 RcrRES.kL46Step2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'P', 'Tstar', 'Eb', 'Cc', 'Ca', 'N', 'Ed', 'M', 'bp', 'b', 'E6'], ['E8', 'P', 'Tstar', 'E; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step3 d M N P).hom (RcrRES.kL46Step3 d M N P).hom := by
  unfold RcrRES.kL45Step3 RcrRES.kL46Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- Σ_4: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'P', 'Eb', 'Tstar', 'Cc', 'Ca', 'N', 'Ed', 'M', 'bp', 'b', 'E6'], ['E8', 'P', 'Eb', 'Tsta; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step4 d M N P).hom (RcrRES.kL46Step4 d M N P).hom := by
  unfold RcrRES.kL45Step4 RcrRES.kL46Step4
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 1 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- Σ_5: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Eb', 'P', 'Tstar', 'Cc', 'Ca', 'N', 'Ed', 'M', 'bp', 'b', 'E6'], ['E8', 'Eb', 'P', 'Tsta; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step5 d M N P).hom (RcrRES.kL46Step5 d M N P).hom := by
  unfold RcrRES.kL45Step5 RcrRES.kL46Step5
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- Σ_6: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Eb', 'P', 'Tstar', 'Cc', 'Ca', 'N', 'M', 'Ed', 'bp', 'b', 'E6'], ['E8', 'Eb', 'P', 'Tsta; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step6 d M N P).hom (RcrRES.kL46Step6 d M N P).hom := by
  unfold RcrRES.kL45Step6 RcrRES.kL46Step6
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- Σ_7: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Eb', 'P', 'Tstar', 'Cc', 'Ca', 'M', 'N', 'Ed', 'bp', 'b', 'E6'], ['E8', 'Eb', 'P', 'Tsta; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step7 d M N P).hom (RcrRES.kL46Step7 d M N P).hom := by
  unfold RcrRES.kL45Step7 RcrRES.kL46Step7
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Eb', 'P', 'Tstar', 'Cc', 'M', 'Ca', 'N', 'Ed', 'bp', 'b', 'E6'], ['E8', 'Eb', 'P', 'Tsta; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl28M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL45Step8 d M N P).hom (RcrRES.kL46Step8 d M N P).hom := by
  unfold RcrRES.kL45Step8 RcrRES.kL46Step8
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by rw [reassoc_of% (braid_braid_eq_id d.dual A)]) (CastConj.refl _)

/-- **κ-square of the cast step `rcl28M4`** (engine kind `NU`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl28M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl28M4 d M N P).hom ≫ (RcrRES.kL46C d M N P).hom = (RcrRES.kL45C d M N P).hom ≫ eqToHom (castEnd_rcl28M4 d M N P) := by
  simp only [kL45C, kL46C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL45C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl28M4_isCast d M N P) (CastConj.comp (castSq_rcl28M4_head1 d M N P) (CastConj.comp (castSq_rcl28M4_head2 d M N P) (CastConj.comp (castSq_rcl28M4_head3 d M N P) (CastConj.comp (castSq_rcl28M4_head4 d M N P) (CastConj.comp (castSq_rcl28M4_head5 d M N P) (CastConj.comp (castSq_rcl28M4_head6 d M N P) (CastConj.comp (castSq_rcl28M4_head7 d M N P) (CastConj.cast_right (castSq_rcl28M4_head8 d M N P) (IsCast.comp (kL45Step9_isCast d M N P) (kL45Step10_isCast d M N P))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
