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
# rcrRES: the κ-square of the cast step `rcl10M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL15` (κ of the word before) and `kL16` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcl10M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl10M4 d M N P) := by
  unfold rcl10M4
  kit_closure

/-- Hand aux (ac25): the region `bsa ≫ cycb` of run `kL15` (the braid `(d.dual ⊗ A)` past `d.dual` and back, on any third strand `X`) is the
identity 1-cell, in the flattened reassoc form with a quantified tail `T`, so that `simp only [Category.assoc, rcl10M4_aux1]` closes every tail
equation of the heads and the end words. Proof: the associator letters are casts (`assoc_eqToHom`, `assocInv_eqToHom`, Gray monoid), the two
braid letters cancel by the syllepsis axiom `braid_braid_eq_id` (`SyllepticMonoidalBicategoryStruct`), whiskered with `comp_tensorHom_id`. -/
theorem rcl10M4_aux1 (d : TwoDualizableData A) (X : B) {Z : B} (T : d.dual ⊗ (A ⊗ (d.dual ⊗ X)) ⟶ Z) :
    assocInv d.dual A (d.dual ⊗ X) ≫ assocInv (d.dual ⊗ A) d.dual X ≫ (braid (d.dual ⊗ A) d.dual ⊗ₘ 𝟙 X) ≫ assoc d.dual (d.dual ⊗ A) X ≫
      (𝟙 d.dual ⊗ₘ assoc d.dual A X) ≫ (𝟙 d.dual ⊗ₘ assocInv d.dual A X) ≫ assocInv d.dual (d.dual ⊗ A) X ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 X) ≫
      assoc (d.dual ⊗ A) d.dual X ≫ assoc d.dual A (d.dual ⊗ X) ≫ T = T := by
  have h : (braid (d.dual ⊗ A) d.dual ⊗ₘ 𝟙 X) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 X) = 𝟙 _ := by
    rw [← comp_tensorHom_id, braid_braid_eq_id, id_tensorHom_id]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, reassoc_of% h]

/-- The end bridge failed: replayed=False; transpose: ('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'P', 'bsa', 'cycb', 'Ed', 'Ca',; minbridge: genuine blocks differ after un-jumping: [((5,), (6,)), ((6, 7), (11,)), ((6, 7, 11), (5,)); two-leg: two-leg bridge impossible either way: no engine jump creates the cros -/
theorem castEnd_rcl10M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL15Word21 d M N P = RcrRES.kL16Word15 d M N P := by
  unfold RcrRES.kL15Word21 RcrRES.kL16Word15
  simp only [Category.assoc, rcl10M4_aux1]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Ey', 'E8', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'bsa', 'cycb', 'mid', 'C2', 'M', 'b', 'E6'], ['Ey; two-leg: two-leg bridge impossible either way: ('not disjoint', 'P', 'bsa'); h). -/
theorem castSq_rcl10M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step1 d M N P).hom (RcrRES.kL16Step1 d M N P).hom := by
  unfold RcrRES.kL15Step1 RcrRES.kL16Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'bsa', 'cycb', 'mid', 'C2', 'M', 'b', 'E6'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step2 d M N P).hom (RcrRES.kL16Step2 d M N P).hom := by
  unfold RcrRES.kL15Step2 RcrRES.kL16Step2
  simp only [Bicategory.whiskerLeftIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.merge_W (CastConj.merge_W (CastConj.whiskerLeft_congr (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)))

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'M', 'bsa', 'cycb', 'mid', 'b', 'C2', 'E6'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step7 d M N P).hom (RcrRES.kL16Step5 d M N P).hom := by
  unfold RcrRES.kL15Step7 RcrRES.kL16Step5
  simp only [Bicategory.whiskerLeftIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.merge_W (CastConj.merge_W (CastConj.whiskerLeft_congr (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)))

/-- Σ_4: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'N', 'Cc', 'Ed', 'P', 'M', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step8 d M N P).hom (RcrRES.kL16Step6 d M N P).hom := by
  unfold RcrRES.kL15Step8 RcrRES.kL16Step6
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_5: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Ca', 'Cc', 'N', 'Ed', 'P', 'M', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step9 d M N P).hom (RcrRES.kL16Step7 d M N P).hom := by
  unfold RcrRES.kL15Step9 RcrRES.kL16Step7
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_6: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'Ed', 'P', 'M', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step10 d M N P).hom (RcrRES.kL16Step8 d M N P).hom := by
  unfold RcrRES.kL15Step10 RcrRES.kL16Step8
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_7: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'Ed', 'M', 'P', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step11 d M N P).hom (RcrRES.kL16Step9 d M N P).hom := by
  unfold RcrRES.kL15Step11 RcrRES.kL16Step9
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'N', 'M', 'Ed', 'P', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step12 d M N P).hom (RcrRES.kL16Step10 d M N P).hom := by
  unfold RcrRES.kL15Step12 RcrRES.kL16Step10
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_9: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'Ca', 'M', 'N', 'Ed', 'P', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step13 d M N P).hom (RcrRES.kL16Step11 d M N P).hom := by
  unfold RcrRES.kL15Step13 RcrRES.kL16Step11
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_10: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'Ca', 'N', 'Ed', 'P', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step14 d M N P).hom (RcrRES.kL16Step12 d M N P).hom := by
  unfold RcrRES.kL15Step14 RcrRES.kL16Step12
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_11: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'Ca', 'Ed', 'P', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step15 d M N P).hom (RcrRES.kL16Step13 d M N P).hom := by
  unfold RcrRES.kL15Step15 RcrRES.kL16Step13
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_12: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'Ca', 'P', 'Ed', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step16 d M N P).hom (RcrRES.kL16Step14 d M N P).hom := by
  unfold RcrRES.kL15Step16 RcrRES.kL16Step14
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- Σ_13: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['E8', 'Ey', 'Eb', 'Cc', 'M', 'N', 'P', 'Ca', 'Ed', 'bsa', 'cycb', 'mid', 'b', 'E6', 'C2'], ['E8; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_rcl10M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL15Step17 d M N P).hom (RcrRES.kL16Step15 d M N P).hom := by
  unfold RcrRES.kL15Step17 RcrRES.kL16Step15
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  repeat (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.splice_eq_left (by simp only [Category.assoc, rcl10M4_aux1]) (CastConj.refl _)

/-- **κ-square of the cast step `rcl10M4`** (engine kind `NU`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl10M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl10M4 d M N P).hom ≫ (RcrRES.kL16C d M N P).hom = (RcrRES.kL15C d M N P).hom ≫ eqToHom (castEnd_rcl10M4 d M N P) := by
  simp only [kL15C, kL16C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL15C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl10M4_isCast d M N P) (CastConj.comp (castSq_rcl10M4_head1 d M N P) (CastConj.comp (castSq_rcl10M4_head2 d M N P) (CastConj.cast_left (kL15Step3_isCast d M N P) (CastConj.cast_left (kL15Step4_isCast d M N P) (CastConj.cast_left (kL15Step5_isCast d M N P) (CastConj.cast_left (kL15Step6_isCast d M N P) (CastConj.comp_left (kL16Step3_isCast d M N P) (CastConj.comp_left (kL16Step4_isCast d M N P) (CastConj.comp (castSq_rcl10M4_head3 d M N P) (CastConj.comp (castSq_rcl10M4_head4 d M N P) (CastConj.comp (castSq_rcl10M4_head5 d M N P) (CastConj.comp (castSq_rcl10M4_head6 d M N P) (CastConj.comp (castSq_rcl10M4_head7 d M N P) (CastConj.comp (castSq_rcl10M4_head8 d M N P) (CastConj.comp (castSq_rcl10M4_head9 d M N P) (CastConj.comp (castSq_rcl10M4_head10 d M N P) (CastConj.comp (castSq_rcl10M4_head11 d M N P) (CastConj.comp (castSq_rcl10M4_head12 d M N P) (CastConj.cast_right (castSq_rcl10M4_head13 d M N P) (IsCast.comp (kL15Step18_isCast d M N P) (IsCast.comp (kL15Step19_isCast d M N P) (IsCast.comp (kL15Step20_isCast d M N P) (kL15Step21_isCast d M N P)))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
