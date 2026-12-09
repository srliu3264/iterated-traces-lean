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
# rcrRES: the κ-square of the cast step `rcl9M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL14` (κ of the word before) and `kL15` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- `rcl9M4_aux1`: the braid relation of the region `mid cycb` of the step `rcl9M4` in its two spellings (κ(w) = `kL14`:
`b_{D⊗(D⊗A),A} ⊙ (U_A ⊗ (b_{D,D⊗A} ⊙ a))`; the side = `kL15`: `(b_{D,D⊗A} ⊗ U_A) ⊙ a ⊙ a ⊙ (U_D ⊗ a^•) ⊙ a^• ⊙ b_{D⊗(A⊗D),A}`, D = d.dual):
equal 1-cells by the naturality `braid_natural_id_snd` (QS.2: `braidNat f (𝟙 Y)` is a cast) and the associator casts; reassoc form
with a quantified tail `X`, for `simp`. -/
theorem rcl9M4_aux1 (d : TwoDualizableData A) {Z : B} (X : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ Z) :
    braid (d.dual ⊗ (d.dual ⊗ A)) A ≫ (𝟙 A ⊗ₘ (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≫ X =
      (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫ assoc d.dual A (d.dual ⊗ A) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ assocInv d.dual (A ⊗ d.dual) A ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A ≫ X := by
  rw [← Category.assoc, ← braid_natural_id_snd (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)]
  simp only [comp_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc,
    eqToHom_trans_assoc]

/-- `rcl9M4_aux2`: `rcl9M4_aux1` without the tail (the region closing a composite). -/
theorem rcl9M4_aux2 (d : TwoDualizableData A) :
    braid (d.dual ⊗ (d.dual ⊗ A)) A ≫ (𝟙 A ⊗ₘ (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) =
      (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫ assoc d.dual A (d.dual ⊗ A) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ assocInv d.dual (A ⊗ d.dual) A ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A := by
  simpa only [Category.comp_id] using rcl9M4_aux1 d (𝟙 _)

/-- `rcl9M4_aux3`: the braid block `(b_{D,D⊗A} ⊗ U_Y)` of `kL15`'s early `mid` (with its four associator casts) passes a letter
`g : Y ⟶ Y'` acting on the strands below the three top strands `D, D, A`: the interchange with a braiding is a cast (QS.3,
`isCast_blockInterchange_braid_fst`) and the associators are natural casts (`tensorHom_assoc_comp_assoc(Inv)`); tail `X` quantified. -/
theorem rcl9M4_aux3 (d : TwoDualizableData A) {Y Y' : B} (g : Y ⟶ Y') {Z : B} (X : d.dual ⊗ (A ⊗ (d.dual ⊗ Y')) ⟶ Z) :
    (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ g))) ≫ (𝟙 d.dual ⊗ₘ assocInv d.dual A Y') ≫ assocInv d.dual (d.dual ⊗ A) Y' ≫
        (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 Y') ≫ assoc (d.dual ⊗ A) d.dual Y' ≫ assoc d.dual A (d.dual ⊗ Y') ≫ X =
      (𝟙 d.dual ⊗ₘ assocInv d.dual A Y) ≫ assocInv d.dual (d.dual ⊗ A) Y ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 Y) ≫
        assoc (d.dual ⊗ A) d.dual Y ≫ assoc d.dual A (d.dual ⊗ Y) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ g))) ≫ X := by
  have e1 : (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ g))) ≫ (𝟙 d.dual ⊗ₘ assocInv d.dual A Y') =
      (𝟙 d.dual ⊗ₘ assocInv d.dual A Y) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ g)) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, tensorHom_assoc_comp_assocInv]
  have e2 : (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ g)) ≫ assocInv d.dual (d.dual ⊗ A) Y' =
      assocInv d.dual (d.dual ⊗ A) Y ≫ ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ⊗ₘ g) :=
    tensorHom_assoc_comp_assocInv _ _ _
  have e3 : ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ⊗ₘ g) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 Y') =
      (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 Y) ≫ (𝟙 ((d.dual ⊗ A) ⊗ d.dual) ⊗ₘ g) := by
    rw [id_tensorHom_id, id_tensorHom_id]
    exact (isCast_blockInterchange_braid_fst g).choose
  have e4 : (𝟙 ((d.dual ⊗ A) ⊗ d.dual) ⊗ₘ g) ≫ assoc (d.dual ⊗ A) d.dual Y' =
      assoc (d.dual ⊗ A) d.dual Y ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ g)) := by
    rw [← id_tensorHom_id (d.dual ⊗ A) d.dual]
    exact tensorHom_assoc_comp_assoc _ _ _
  have e5 : (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ g)) ≫ assoc d.dual A (d.dual ⊗ Y') =
      assoc d.dual A (d.dual ⊗ Y) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ g))) := by
    rw [← id_tensorHom_id d.dual A]
    exact tensorHom_assoc_comp_assoc _ _ _
  rw [reassoc_of% e1, reassoc_of% e2, reassoc_of% e3, reassoc_of% e4, reassoc_of% e5]

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcl9M4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcl9M4 d M N P) := by
  unfold rcl9M4
  kit_closure

/-- The end bridge failed: replayed=False; transpose: crossings overlap: mid cycb (a braid relation, not a cast); minbridge: ; two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, ; braid legs: block: ("braid_run: the necklace braid part differs from braidnorm's normal form", [(0, -/
theorem castEnd_rcl9M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL14Word19 d M N P = RcrRES.kL15Word21 d M N P := by
  dsimp only [kL14Word19, kL15Word21]
  simp only [Category.assoc, rcl9M4_aux1, rcl9M4_aux3]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['Ey', 'E8',; hex: hex ). -/
theorem castSq_rcl9M4_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step1 d M N P).hom (RcrRES.kL15Step1 d M N P).hom := by
  simp only [kL14Step1, kL15Step1, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  cast_conj
  all_goals simp only [Category.assoc, rcl9M4_aux1]

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step2 d M N P).hom (RcrRES.kL15Step2 d M N P).hom := by
  simp only [kL14Step2, kL15Step2, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  cast_conj
  all_goals simp only [Category.assoc, rcl9M4_aux2]

/-- Σ_3: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step7 d M N P).hom (RcrRES.kL15Step7 d M N P).hom := by
  simp only [kL14Step7, kL15Step7, Bicategory.whiskerLeftIso_hom]
  cast_conj
  all_goals simp only [Category.assoc, rcl9M4_aux2]

/-- Σ_4: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step8 d M N P).hom (RcrRES.kL15Step8 d M N P).hom := by
  simp only [kL14Step8, kL15Step8, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  repeat (apply CastConj.whiskerLeft_congr; swap)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  all_goals first
    | rfl
    | (simp only [Category.assoc, rcl9M4_aux1])

/-- Σ_5: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step9 d M N P).hom (RcrRES.kL15Step9 d M N P).hom := by
  simp only [kL14Step9, kL15Step9, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  repeat (apply CastConj.whiskerLeft_congr; swap)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  all_goals first
    | rfl
    | (simp only [Category.assoc, rcl9M4_aux1])

/-- Σ_6: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step10 d M N P).hom (RcrRES.kL15Step10 d M N P).hom := by
  simp only [kL14Step10, kL15Step10, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  cast_conj
  all_goals simp only [Category.assoc, rcl9M4_aux1]

/-- Σ_7: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step11 d M N P).hom (RcrRES.kL15Step11 d M N P).hom := by
  simp only [kL14Step11, kL15Step11, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  repeat (apply CastConj.whiskerLeft_congr; swap)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  all_goals first
    | rfl
    | (simp only [Category.assoc, rcl9M4_aux1])

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step12 d M N P).hom (RcrRES.kL15Step12 d M N P).hom := by
  simp only [kL14Step12, kL15Step12, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  cast_conj
  all_goals simp only [Category.assoc, rcl9M4_aux1]

/-- Σ_9: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step13 d M N P).hom (RcrRES.kL15Step13 d M N P).hom := by
  simp only [kL14Step13, kL15Step13, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  repeat (apply CastConj.whiskerLeft_congr; swap)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  all_goals first
    | rfl
    | (simp only [Category.assoc, rcl9M4_aux1])

/-- Σ_10: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step14 d M N P).hom (RcrRES.kL15Step14 d M N P).hom := by
  simp only [kL14Step14, kL15Step14, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  repeat (apply CastConj.whiskerLeft_congr; swap)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  all_goals first
    | rfl
    | (simp only [Category.assoc, rcl9M4_aux1])

/-- Σ_11: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step15 d M N P).hom (RcrRES.kL15Step15 d M N P).hom := by
  simp only [kL14Step15, kL15Step15, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  repeat (apply CastConj.whiskerLeft_congr; swap)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  all_goals first
    | rfl
    | (simp only [Category.assoc, rcl9M4_aux1])

/-- Σ_12: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step16 d M N P).hom (RcrRES.kL15Step16 d M N P).hom := by
  simp only [kL14Step16, kL15Step16, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  repeat (apply CastConj.whiskerLeft_congr; swap)
  refine CastConj.assoc_spelling₂' ?_ ?_
  · exact CastConj.refl _
  all_goals first
    | rfl
    | (simp only [Category.assoc, rcl9M4_aux1])

/-- Σ_13: EQUAL head — the engine could not spell the region transpositions (crossings overlap: cycb mid (a braid relation, not a cast); two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('mid', ((11, 6, 7), (5,)))] on ['E8', 'Ey',; hex: hex ). -/
theorem castSq_rcl9M4_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kL14Step17 d M N P).hom (RcrRES.kL15Step17 d M N P).hom := by
  simp only [kL14Step17, kL15Step17, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom]
  cast_conj
  all_goals simp only [Category.assoc, rcl9M4_aux1]

/-- **κ-square of the cast step `rcl9M4`** (engine kind `NBl⁻¹`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcl9M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl9M4 d M N P).hom ≫ (RcrRES.kL15C d M N P).hom = (RcrRES.kL14C d M N P).hom ≫ eqToHom (castEnd_rcl9M4 d M N P) := by
  simp only [kL14C, kL15C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL14C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcl9M4_isCast d M N P) (CastConj.comp (castSq_rcl9M4_head1 d M N P) (CastConj.comp (castSq_rcl9M4_head2 d M N P) (CastConj.cast_left (kL14Step3_isCast d M N P) (CastConj.cast_left (kL14Step4_isCast d M N P) (CastConj.cast_left (kL14Step5_isCast d M N P) (CastConj.cast_left (kL14Step6_isCast d M N P) (CastConj.comp_left (kL15Step3_isCast d M N P) (CastConj.comp_left (kL15Step4_isCast d M N P) (CastConj.comp_left (kL15Step5_isCast d M N P) (CastConj.comp_left (kL15Step6_isCast d M N P) (CastConj.comp (castSq_rcl9M4_head3 d M N P) (CastConj.comp (castSq_rcl9M4_head4 d M N P) (CastConj.comp (castSq_rcl9M4_head5 d M N P) (CastConj.comp (castSq_rcl9M4_head6 d M N P) (CastConj.comp (castSq_rcl9M4_head7 d M N P) (CastConj.comp (castSq_rcl9M4_head8 d M N P) (CastConj.comp (castSq_rcl9M4_head9 d M N P) (CastConj.comp (castSq_rcl9M4_head10 d M N P) (CastConj.comp (castSq_rcl9M4_head11 d M N P) (CastConj.comp (castSq_rcl9M4_head12 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcl9M4_head13 d M N P) (IsCast.comp (kL15Step18_isCast d M N P) (IsCast.comp (kL15Step19_isCast d M N P) (IsCast.comp (kL15Step20_isCast d M N P) (kL15Step21_isCast d M N P))))) (IsCast.comp (kL14Step18_isCast d M N P) (kL14Step19_isCast d M N P)))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
