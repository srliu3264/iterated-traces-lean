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
# rcrRES: the κ-square of the cast step `rcl12M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL17` (κ of the word before) and `kL18` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl12M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl12M4 d M N P) := by
  unfold rcl12M4
  kit_closure

/-- The braid-relation region of the step, flattened and with a tail: `syb ≫ mid ≫ X` (run kL17) is `mid ≫ syb ≫ X` (run kL18) —
`braid_natural_id_snd` for `f = assocInv A d.dual d.dual ≫ braid (A ⊗ d.dual) d.dual` (the crossing of the bundle `(A ⊗ d.dual)` with `d.dual`) read
backwards, the associators being casts. The two κ-runs' words differ by exactly this region, so every head is the same Σ-cell in the two contexts. -/
theorem rcl12M4_aux1 (d : TwoDualizableData A) {Z : B} (X : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ Z) :
    (assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ (assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ X = (𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ X := by
  rw [← reassoc_of% (braid_natural_id_snd (assocInv A d.dual d.dual ≫ braid (A ⊗ d.dual) d.dual))]
  simp only [comp_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- The same region equation as two letters each, as the words spell them (`rcl12M4_aux1` with the empty tail). -/
theorem rcl12M4_aux2 (d : TwoDualizableData A) :
    ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) = (((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) := by
  simpa only [Category.assoc, Category.comp_id] using rcl12M4_aux1 d (𝟙 _)

/-- The end bridge failed: replayed=False; transpose: crossings overlap: syb mid (a braid relation, not a cast); minbridge: ; two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7; braid legs: block: ("braid_run: the necklace braid part differs from braidnorm's normal form", [(0,  -/
theorem castEnd_rcl12M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL17Word21 d M N P = RcrRES.kL18Word19 d M N P := by
  have e6 := (show IsCastIso (RcrRES.kL17Aux6 d M N P) by unfold RcrRES.kL17Aux6; kit_closure).choose
  have e8 := (show IsCastIso (RcrRES.kL17Aux8 d M N P) by unfold RcrRES.kL17Aux8; kit_closure).choose
  simp only [Category.assoc] at e6 e8
  simp only [RcrRES.kL17Word21, RcrRES.kL18Word19, Category.assoc]
  rw [← reassoc_of% e8, ← reassoc_of% e6, rcl12M4_aux1 d]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['Ey', 'E8',; hex: hex t). -/
theorem castSq_rcl12M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step1 d M N P).hom (RcrRES.kL18Step1 d M N P).hom := by
  unfold RcrRES.kL17Step1 RcrRES.kL18Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step2 d M N P).hom (RcrRES.kL18Step2 d M N P).hom := by
  unfold RcrRES.kL17Step2 RcrRES.kL18Step2
  simp only [Bicategory.whiskerLeftIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  apply CastConj.merge_W
  apply CastConj.merge_θ
  exact CastConj.whiskerLeft_congr (rcl12M4_aux2 d) (CastConj.refl _)

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step7 d M N P).hom (RcrRES.kL18Step7 d M N P).hom := by
  unfold RcrRES.kL17Step7 RcrRES.kL18Step7
  simp only [Bicategory.whiskerLeftIso_hom]
  iterate 10 (refine CastConj.whiskerLeft_congr rfl ?_)
  apply CastConj.merge_W
  apply CastConj.merge_θ
  exact CastConj.whiskerLeft_congr (rcl12M4_aux2 d) (CastConj.refl _)

/-- Σ_4: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step8 d M N P).hom (RcrRES.kL18Step8 d M N P).hom := by
  unfold RcrRES.kL17Step8 RcrRES.kL18Step8
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_5: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step9 d M N P).hom (RcrRES.kL18Step9 d M N P).hom := by
  unfold RcrRES.kL17Step9 RcrRES.kL18Step9
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_6: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step10 d M N P).hom (RcrRES.kL18Step10 d M N P).hom := by
  unfold RcrRES.kL17Step10 RcrRES.kL18Step10
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_7: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step11 d M N P).hom (RcrRES.kL18Step11 d M N P).hom := by
  unfold RcrRES.kL17Step11 RcrRES.kL18Step11
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.comp_left ?_ (CastConj.comp_right (CastConj.whiskerRight_eq ?_ (CastConj.comp_left ?_ (CastConj.comp_right (CastConj.refl _) ?_)).symm) ?_)
  · kit_closure
  · simp only [Category.assoc]; rw [rcl12M4_aux1 d]
  · kit_closure
  · kit_closure
  · kit_closure

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step12 d M N P).hom (RcrRES.kL18Step12 d M N P).hom := by
  unfold RcrRES.kL17Step12 RcrRES.kL18Step12
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_9: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step13 d M N P).hom (RcrRES.kL18Step13 d M N P).hom := by
  unfold RcrRES.kL17Step13 RcrRES.kL18Step13
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_10: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step14 d M N P).hom (RcrRES.kL18Step14 d M N P).hom := by
  unfold RcrRES.kL17Step14 RcrRES.kL18Step14
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_11: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step15 d M N P).hom (RcrRES.kL18Step15 d M N P).hom := by
  unfold RcrRES.kL17Step15 RcrRES.kL18Step15
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_12: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step16 d M N P).hom (RcrRES.kL18Step16 d M N P).hom := by
  unfold RcrRES.kL17Step16 RcrRES.kL18Step16
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- Σ_13: EQUAL head — the engine could not spell the region transpositions (crossings overlap: mid syb (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((6, 7, 11), (5,)))] on ['E8', 'Ey',; hex: hex t). -/
theorem castSq_rcl12M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL17Step17 d M N P).hom (RcrRES.kL18Step17 d M N P).hom := by
  unfold RcrRES.kL17Step17 RcrRES.kL18Step17
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_right (by simp only [Category.assoc]; rw [rcl12M4_aux1 d]) (CastConj.refl _)

/-- **κ-square of the cast step `rcl12M4`** (engine kind `NBl`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl12M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl12M4 d M N P).hom ≫ (RcrRES.kL18C d M N P).hom = (RcrRES.kL17C d M N P).hom ≫ eqToHom (castEnd_rcl12M4 d M N P) := by
  simp only [kL17C, kL18C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL17C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl12M4_isCast d M N P) (CastConj.comp (castSq_rcl12M4_head1 d M N P) (CastConj.comp (castSq_rcl12M4_head2 d M N P) (CastConj.cast_left (kL17Step3_isCast d M N P) (CastConj.cast_left (kL17Step4_isCast d M N P) (CastConj.cast_left (kL17Step5_isCast d M N P) (CastConj.cast_left (kL17Step6_isCast d M N P) (CastConj.comp_left (kL18Step3_isCast d M N P) (CastConj.comp_left (kL18Step4_isCast d M N P) (CastConj.comp_left (kL18Step5_isCast d M N P) (CastConj.comp_left (kL18Step6_isCast d M N P) (CastConj.comp (castSq_rcl12M4_head3 d M N P) (CastConj.comp (castSq_rcl12M4_head4 d M N P) (CastConj.comp (castSq_rcl12M4_head5 d M N P) (CastConj.comp (castSq_rcl12M4_head6 d M N P) (CastConj.comp (castSq_rcl12M4_head7 d M N P) (CastConj.comp (castSq_rcl12M4_head8 d M N P) (CastConj.comp (castSq_rcl12M4_head9 d M N P) (CastConj.comp (castSq_rcl12M4_head10 d M N P) (CastConj.comp (castSq_rcl12M4_head11 d M N P) (CastConj.comp (castSq_rcl12M4_head12 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcl12M4_head13 d M N P) (IsCast.comp (kL18Step18_isCast d M N P) (kL18Step19_isCast d M N P))) (IsCast.comp (kL17Step18_isCast d M N P) (IsCast.comp (kL17Step19_isCast d M N P) (IsCast.comp (kL17Step20_isCast d M N P) (kL17Step21_isCast d M N P)))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
