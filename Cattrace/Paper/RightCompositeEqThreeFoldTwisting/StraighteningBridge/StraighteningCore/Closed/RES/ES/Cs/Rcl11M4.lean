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

/-!
# rcrRES: the κ-square of the cast step `rcl11M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL16` (κ of the word before) and `kL17` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl11M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl11M4 d M N P) := by
  unfold rcl11M4
  kit_closure

/-- The same-strand double jump of `kL17`'s words (the block `sya` moving `d.dual` past `A ⊗ d.dual` and the block `syb` moving it back,
with their associators) is the identity: `braid_braid_eq_id` and the associator cancellations, in reassoc form with a quantified tail `Z`
and the trailing object `T` generic (the three spellings of the run). -/
theorem rcl11M4_aux1 (d : TwoDualizableData A) (T : B) {Y : B} (Z : d.dual ⊗ (A ⊗ (d.dual ⊗ T)) ⟶ Y) :
    (𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T ≫ (braid d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 T) ≫
      assoc (A ⊗ d.dual) d.dual T ≫ assoc A d.dual (d.dual ⊗ T) ≫ assocInv A d.dual (d.dual ⊗ T) ≫ assocInv (A ⊗ d.dual) d.dual T ≫
      (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 T) ≫ assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T) ≫ Z = Z := by
  rw [← Category.assoc (assoc A d.dual (d.dual ⊗ T)) (assocInv A d.dual (d.dual ⊗ T)), assoc_comp_assocInv, Category.id_comp,
    ← Category.assoc (assoc (A ⊗ d.dual) d.dual T) (assocInv (A ⊗ d.dual) d.dual T), assoc_comp_assocInv, Category.id_comp,
    ← Category.assoc (braid d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 T) (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 T), ← comp_tensorHom_id, braid_braid_eq_id,
    id_tensorHom_id, Category.id_comp,
    ← Category.assoc (assocInv d.dual (A ⊗ d.dual) T) (assoc d.dual (A ⊗ d.dual) T), assocInv_comp_assoc, Category.id_comp,
    ← Category.assoc (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (𝟙 d.dual ⊗ₘ assoc A d.dual T), ← id_tensorHom_comp, assocInv_comp_assoc,
    id_tensorHom_id, Category.id_comp]

/-- The end bridge failed: replayed=False; transpose: no engine move creates the crossing sya ((6,), (7, 11)) on ['E8', 'Ey', 'Eb', 'Cc', 'M', '; minbridge: genuine blocks differ after un-jumping: [((5,), (6,)), ((6, 7, 11), (5,))] vs [((5,), (6,); two-leg: two-leg bridge impossible either way: no engine move creates the cros -/
theorem castEnd_rcl11M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL16Word15 d M N P = RcrRES.kL17Word21 d M N P := by
  dsimp only [kL16Word15, kL17Word21]
  simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Ey', 'E8', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'sya', 'syb', 'mid', 'C2', 'M', 'b', 'E6'], ['Ey'; two-leg: two-leg bridge impossible either way: crossings overlap: mid sya (a b). -/
theorem castSq_rcl11M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step1 d M N P).hom (RcrRES.kL17Step1 d M N P).hom := by
  unfold kL16Step1 kL17Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  refine CastConj.assoc_spelling' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'sya', 'syb', 'mid', 'C2', 'M', 'b', 'E6'], ['E8'; two-leg: two-leg bridge impossible either way: crossings overlap: mid sya (a b). -/
theorem castSq_rcl11M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step2 d M N P).hom (RcrRES.kL17Step2 d M N P).hom := by
  unfold kL16Step2 kL17Step2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_congr ?_ ?_
  · simp only [Category.assoc, rcl11M4_aux1]
  · exact CastConj.refl _

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'M', 'sya', 'syb', 'mid', 'b', 'C2', 'E6'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step5 d M N P).hom (RcrRES.kL17Step7 d M N P).hom := by
  unfold kL16Step5 kL17Step7
  simp only [Bicategory.whiskerLeftIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_congr ?_ ?_
  · simp only [Category.assoc, rcl11M4_aux1]
  · exact CastConj.refl _

/-- Σ_4: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'M', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step6 d M N P).hom (RcrRES.kL17Step8 d M N P).hom := by
  unfold kL16Step6 kL17Step8
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_5: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'Cc', 'N', 'Ed', 'P', 'M', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step7 d M N P).hom (RcrRES.kL17Step9 d M N P).hom := by
  unfold kL16Step7 kL17Step9
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_6: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'Ed', 'P', 'M', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step8 d M N P).hom (RcrRES.kL17Step10 d M N P).hom := by
  unfold kL16Step8 kL17Step10
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_7: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'Ed', 'M', 'P', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step9 d M N P).hom (RcrRES.kL17Step11 d M N P).hom := by
  unfold kL16Step9 kL17Step11
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'M', 'Ed', 'P', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step10 d M N P).hom (RcrRES.kL17Step12 d M N P).hom := by
  unfold kL16Step10 kL17Step12
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_9: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'M', 'N', 'Ed', 'P', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step11 d M N P).hom (RcrRES.kL17Step13 d M N P).hom := by
  unfold kL16Step11 kL17Step13
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_10: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'Ca', 'N', 'Ed', 'P', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step12 d M N P).hom (RcrRES.kL17Step14 d M N P).hom := by
  unfold kL16Step12 kL17Step14
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_11: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'Ca', 'Ed', 'P', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step13 d M N P).hom (RcrRES.kL17Step15 d M N P).hom := by
  unfold kL16Step13 kL17Step15
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_12: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'Ca', 'P', 'Ed', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step14 d M N P).hom (RcrRES.kL17Step16 d M N P).hom := by
  unfold kL16Step14 kL17Step16
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- Σ_13: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'P', 'Ca', 'Ed', 'sya', 'syb', 'mid', 'b', 'E6', 'C2'], ['E8'; two-leg: two-leg bridge impossible either way: no engine move creates the cros). -/
theorem castSq_rcl11M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL16Step15 d M N P).hom (RcrRES.kL17Step17 d M N P).hom := by
  unfold kL16Step15 kL17Step17
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling' ?_ ?_
  · exact CastConj.refl _
  · simp only [Category.assoc, rcl11M4_aux1]

/-- **κ-square of the cast step `rcl11M4`** (engine kind `NU⁻¹`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl11M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl11M4 d M N P).hom ≫ (RcrRES.kL17C d M N P).hom = (RcrRES.kL16C d M N P).hom ≫ eqToHom (castEnd_rcl11M4 d M N P) := by
  simp only [kL16C, kL17C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL16C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl11M4_isCast d M N P) (CastConj.comp (castSq_rcl11M4_head1 d M N P) (CastConj.comp (castSq_rcl11M4_head2 d M N P) (CastConj.cast_left (kL16Step3_isCast d M N P) (CastConj.cast_left (kL16Step4_isCast d M N P) (CastConj.comp_left (kL17Step3_isCast d M N P) (CastConj.comp_left (kL17Step4_isCast d M N P) (CastConj.comp_left (kL17Step5_isCast d M N P) (CastConj.comp_left (kL17Step6_isCast d M N P) (CastConj.comp (castSq_rcl11M4_head3 d M N P) (CastConj.comp (castSq_rcl11M4_head4 d M N P) (CastConj.comp (castSq_rcl11M4_head5 d M N P) (CastConj.comp (castSq_rcl11M4_head6 d M N P) (CastConj.comp (castSq_rcl11M4_head7 d M N P) (CastConj.comp (castSq_rcl11M4_head8 d M N P) (CastConj.comp (castSq_rcl11M4_head9 d M N P) (CastConj.comp (castSq_rcl11M4_head10 d M N P) (CastConj.comp (castSq_rcl11M4_head11 d M N P) (CastConj.comp (castSq_rcl11M4_head12 d M N P) (CastConj.comp_right (castSq_rcl11M4_head13 d M N P) (IsCast.comp (kL17Step18_isCast d M N P) (IsCast.comp (kL17Step19_isCast d M N P) (IsCast.comp (kL17Step20_isCast d M N P) (kL17Step21_isCast d M N P)))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
