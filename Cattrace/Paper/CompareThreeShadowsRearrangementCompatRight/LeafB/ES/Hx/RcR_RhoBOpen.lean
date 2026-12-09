import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts6
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.K.P63
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P33
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideB_leaf: the bridged κ-square of the cast step `rcR_RhoBOpen` (G3's LEFT_HOLDER for G4; BRIDGE_SPECS_rcR_sideB_leaf.md,
G3_rcR_sideB_hex_bridges.md)

The step cancels the two crossing pairs `c1 b` and `bp c2` around the sink `E6` (the opened F-slot). κ(w) = `kL0` (30 steps) sorts the word
with the crossings still in it: the same fifteen Σ-letters as κ(w′) = `kL1` (21 steps), the crossing steps as casts, and ONE more letter at the
end, `Ed` past `E6s` (step 30), so the two end words `kL0Word30`, `kL1Word21` hold the sinks `Ed`, `E6` in opposite order (castEnd FALSE).
The bridge undoes that letter (`(kL0Step30).symm`, the Σ-interchanger of the two sinks) and cancels the crossing pairs (`rhb_hW`, the
syllepsis cancellation `isCast_rcR_crossCancel` under the strands): `kL0Word29 = kL1Word21` as 1-cells. The hex is a κ-square in the
emitter's shape (`square_of_castConj` with `W := κ(w′)`): every Σ-step of `kL0` is cast-conjugate to its partner in `kL1` (the same brick,
the prefixes and rests differing by the cancelling crossings), the crossing steps are casts (KC), and `kL0Step30` cancels against the bridge.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ### The step is a cast; the crossing pairs cancel as 1-cells -/

set_option maxHeartbeats 1000000 in
/-- The step `rcR_RhoBOpen` (two syllepsis cancellations) is a cast (kit). -/
theorem rhb_step_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_RhoBOpen d M N P) := by
  unfold rcR_RhoBOpen
  kit_closure

/-- The 1-cell equation of the syllepsis cancellation `rcR_crossCancel` (`isCast_rcR_crossCancel`): a crossing pair is the identity. -/
theorem rhb_crossCancel_eq (y₁ y₂ T : B) :
    (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T)) ≫ (((assocInv y₂ y₁ T) ≫ ((braid y₂ y₁) ⊗ₘ 𝟙 T)) ≫ (assoc y₁ y₂ T)) =
      𝟙 (y₁ ⊗ (y₂ ⊗ T)) :=
  (isCast_rcR_crossCancel y₁ y₂ T).choose

/-- A crossing pair under one strand cancels. -/
theorem rhb_cancel1 (X y₁ y₂ T : B) :
    (𝟙 X ⊗ₘ (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T))) ≫
      (𝟙 X ⊗ₘ (((assocInv y₂ y₁ T) ≫ ((braid y₂ y₁) ⊗ₘ 𝟙 T)) ≫ (assoc y₁ y₂ T))) = 𝟙 (X ⊗ (y₁ ⊗ (y₂ ⊗ T))) := by
  rw [← id_tensorHom_comp, rhb_crossCancel_eq, id_tensorHom_id]

/-- A crossing pair under three strands cancels. -/
theorem rhb_cancel3 (X₁ X₂ X₃ y₁ y₂ T : B) :
    (𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ (𝟙 X₃ ⊗ₘ (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T))))) ≫
      (𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ (𝟙 X₃ ⊗ₘ (((assocInv y₂ y₁ T) ≫ ((braid y₂ y₁) ⊗ₘ 𝟙 T)) ≫ (assoc y₁ y₂ T))))) =
      𝟙 (X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (y₁ ⊗ (y₂ ⊗ T))))) := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, rhb_crossCancel_eq]
  simp only [id_tensorHom_id]

/-- `rhb_cancel1` with the composites spelled right-nested (the form `simp only [Category.assoc]` leaves). -/
theorem rhb_cancel1' (X y₁ y₂ T : B) :
    (𝟙 X ⊗ₘ (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T))) ≫
      (𝟙 X ⊗ₘ (assocInv y₂ y₁ T ≫ ((braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))) = 𝟙 (X ⊗ (y₁ ⊗ (y₂ ⊗ T))) := by
  simpa only [Category.assoc] using rhb_cancel1 X y₁ y₂ T

theorem rhb_cancel1_assoc' (X y₁ y₂ T : B) {Z : B} (g : X ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ Z) :
    (𝟙 X ⊗ₘ (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T))) ≫
      ((𝟙 X ⊗ₘ (assocInv y₂ y₁ T ≫ ((braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))) ≫ g) = g := by
  rw [← Category.assoc, rhb_cancel1', Category.id_comp]

theorem rhb_cancel3' (X₁ X₂ X₃ y₁ y₂ T : B) :
    (𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ (𝟙 X₃ ⊗ₘ (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T))))) ≫
      (𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ (𝟙 X₃ ⊗ₘ (assocInv y₂ y₁ T ≫ ((braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))))) =
      𝟙 (X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (y₁ ⊗ (y₂ ⊗ T))))) := by
  simpa only [Category.assoc] using rhb_cancel3 X₁ X₂ X₃ y₁ y₂ T

theorem rhb_cancel3_assoc' (X₁ X₂ X₃ y₁ y₂ T : B) {Z : B} (g : X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) ⟶ Z) :
    (𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ (𝟙 X₃ ⊗ₘ (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T))))) ≫
      ((𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ (𝟙 X₃ ⊗ₘ (assocInv y₂ y₁ T ≫ ((braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))))) ≫ g) = g := by
  rw [← Category.assoc, rhb_cancel3', Category.id_comp]

/-! ### The bridge -/

/-- **The opening cast of the bridge**: `kL0Word29` (the word before `Ed` passes `E6s`, the crossing pairs `c1 b`, `bp c2` still in it) is
`kL1Word21` as a 1-cell: the two pairs cancel (`rhb_cancel1`, `rhb_cancel3`). -/
theorem rhb_hW (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kL0Word29 d M N P = RcRSideBLeaf.kL1Word21 d M N P := by
  unfold kL0Word29 kL1Word21
  simp only [Category.assoc, rhb_cancel1_assoc', rhb_cancel3_assoc']

/-- **The bridge of `rcR_RhoBOpen`**: the Σ-interchanger of the two sinks `Ed`, `E6s` backwards (`kL0Step30` undone), then the opening
casts (the crossing pairs cancel, `rhb_hW`). -/
noncomputable def Bridge_rcR_RhoBOpen (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideBLeaf.kL0Word30 d M N P ≅ RcRSideBLeaf.kL1Word21 d M N P :=
  (RcRSideBLeaf.kL0Step30 d M N P).symm ≪≫ eqToIso (rhb_hW d M N P)

/-! ### The Σ-steps of `kL0` against their partners in `kL1`

Each pair is the same brick at the same place of the word; the prefixes and the rests differ only by the cancelling crossing pairs: merge the
whiskers of both sides, peel the associators (casts), compare the prefixes (`whiskerLeft_congr`) and the rests (`whiskerRight_congr`) as 1-cells. -/

/-- Step 1 of `kL0` (`Ey` past `E6s`) against step 1 of `kL1`. -/
theorem rhb_pair1_1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step1 d M N P).hom (RcRSideBLeaf.kL0Step1 d M N P).hom := by
  unfold kL1Step1 kL0Step1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc, rhb_cancel1', Category.comp_id]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 7 of `kL0` (`Ey` past `N`) against step 5 of `kL1`. -/
theorem rhb_pair7_5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step5 d M N P).hom (RcRSideBLeaf.kL0Step7 d M N P).hom := by
  unfold kL1Step5 kL0Step7
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 8 of `kL0` (`Ey` past `Eb`) against step 6 of `kL1`. -/
theorem rhb_pair8_6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step6 d M N P).hom (RcRSideBLeaf.kL0Step8 d M N P).hom := by
  unfold kL1Step6 kL0Step8
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 9 of `kL0` (`Ey` past `M`) against step 7 of `kL1`. -/
theorem rhb_pair9_7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step7 d M N P).hom (RcRSideBLeaf.kL0Step9 d M N P).hom := by
  unfold kL1Step7 kL0Step9
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 10 of `kL0` (`Ey` past `C1`) against step 8 of `kL1`. -/
theorem rhb_pair10_8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step8 d M N P).hom (RcRSideBLeaf.kL0Step10 d M N P).hom := by
  unfold kL1Step8 kL0Step10
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 11 of `kL0` (`Ey` past `C7`) against step 9 of `kL1`. -/
theorem rhb_pair11_9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step9 d M N P).hom (RcRSideBLeaf.kL0Step11 d M N P).hom := by
  unfold kL1Step9 kL0Step11
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · rfl
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 12 of `kL0` (`Eb` past `M`) against step 10 of `kL1`. -/
theorem rhb_pair12_10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step10 d M N P).hom (RcRSideBLeaf.kL0Step12 d M N P).hom := by
  unfold kL1Step10 kL0Step12
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 13 of `kL0` (`Eb` past `C1`) against step 11 of `kL1`. -/
theorem rhb_pair13_11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step11 d M N P).hom (RcRSideBLeaf.kL0Step13 d M N P).hom := by
  unfold kL1Step11 kL0Step13
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 14 of `kL0` (`Eb` past `C7`) against step 12 of `kL1`. -/
theorem rhb_pair14_12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step12 d M N P).hom (RcRSideBLeaf.kL0Step14 d M N P).hom := by
  unfold kL1Step12 kL0Step14
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 15 of `kL0` (`C1` past `C7`) against step 13 of `kL1`. -/
theorem rhb_pair15_13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step13 d M N P).hom (RcRSideBLeaf.kL0Step15 d M N P).hom := by
  unfold kL1Step13 kL0Step15
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 16 of `kL0` (`M` past `C7`) against step 14 of `kL1`. -/
theorem rhb_pair16_14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step14 d M N P).hom (RcRSideBLeaf.kL0Step16 d M N P).hom := by
  unfold kL1Step14 kL0Step16
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 17 of `kL0` (`N` past `C7`) against step 15 of `kL1`. -/
theorem rhb_pair17_15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step15 d M N P).hom (RcRSideBLeaf.kL0Step17 d M N P).hom := by
  unfold kL1Step15 kL0Step17
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 18 of `kL0` (`P` past `Ed`) against step 16 of `kL1`. -/
theorem rhb_pair18_16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step16 d M N P).hom (RcRSideBLeaf.kL0Step18 d M N P).hom := by
  unfold kL1Step16 kL0Step18
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc, rhb_cancel1', Category.comp_id]
  · simp only [Category.assoc]

/-- Step 21 of `kL0` (`P` past `E6s`) against step 17 of `kL1`. -/
theorem rhb_pair21_17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step17 d M N P).hom (RcRSideBLeaf.kL0Step21 d M N P).hom := by
  unfold kL1Step17 kL0Step21
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc, rhb_cancel1', Category.comp_id]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-- Step 27 of `kL0` (`P` past `C7`) against step 21 of `kL1`. -/
theorem rhb_pair27_21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (RcRSideBLeaf.kL1Step21 d M N P).hom (RcRSideBLeaf.kL0Step27 d M N P).hom := by
  unfold kL1Step21 kL0Step27
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat (refine CastConj.merge_θ ?_)
  repeat (refine CastConj.merge_W ?_)
  refine CastConj.whiskerLeft_congr ?_ (CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
      (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _)))
  · simp only [Category.assoc]
  · simp only [Category.assoc, rhb_cancel1_assoc']

/-! ### The hex -/

/-- **The bridged κ-square of `rcR_RhoBOpen`**: the step followed by κ(w′) is κ(w) followed by the bridge. `square_of_castConj` with
`W := κ(w′)`: the step is a cast, every Σ-step of `kL0` is cast-conjugate to its partner in `kL1` (`rhb_pair*`), the crossing steps of both
runs are casts (KC), `kL0Step30` cancels against the bridge's first factor and the opening cast is absorbed. -/
@[reassoc]
theorem hex_rcR_RhoBOpen (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_RhoBOpen d M N P).hom ≫ (RcRSideBLeaf.kL1C d M N P).hom =
      (RcRSideBLeaf.kL0C d M N P).hom ≫ (Bridge_rcR_RhoBOpen d M N P).hom := by
  simp only [kL0C, kL1C, Bridge_rcR_RhoBOpen, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, Iso.hom_inv_id_assoc]
  refine CastConj.square_of_castConj (CastConj.comp_left (rhb_step_isCast d M N P) (CastConj.refl _)) ?_
  exact CastConj.comp (rhb_pair1_1 d M N P) (CastConj.comp_left (kL0Step2_isCast d M N P) (CastConj.comp_left (kL0Step3_isCast d M N P) (CastConj.comp_left (kL0Step4_isCast d M N P) (CastConj.comp_left (kL0Step5_isCast d M N P) (CastConj.comp_left (kL0Step6_isCast d M N P) (CastConj.cast_left (kL1Step2_isCast d M N P) (CastConj.cast_left (kL1Step3_isCast d M N P) (CastConj.cast_left (kL1Step4_isCast d M N P) (CastConj.comp (rhb_pair7_5 d M N P) (CastConj.comp (rhb_pair8_6 d M N P) (CastConj.comp (rhb_pair9_7 d M N P) (CastConj.comp (rhb_pair10_8 d M N P) (CastConj.comp (rhb_pair11_9 d M N P) (CastConj.comp (rhb_pair12_10 d M N P) (CastConj.comp (rhb_pair13_11 d M N P) (CastConj.comp (rhb_pair14_12 d M N P) (CastConj.comp (rhb_pair15_13 d M N P) (CastConj.comp (rhb_pair16_14 d M N P) (CastConj.comp (rhb_pair17_15 d M N P) (CastConj.comp (rhb_pair18_16 d M N P) (CastConj.comp_left (kL0Step19_isCast d M N P) (CastConj.comp_left (kL0Step20_isCast d M N P) (CastConj.comp (rhb_pair21_17 d M N P) (CastConj.comp_left (kL0Step22_isCast d M N P) (CastConj.comp_left (kL0Step23_isCast d M N P) (CastConj.comp_left (kL0Step24_isCast d M N P) (CastConj.comp_left (kL0Step25_isCast d M N P) (CastConj.comp_left (kL0Step26_isCast d M N P) (CastConj.cast_left (kL1Step18_isCast d M N P) (CastConj.cast_left (kL1Step19_isCast d M N P) (CastConj.cast_left (kL1Step20_isCast d M N P) (CastConj.comp_right (rhb_pair27_21 d M N P) (IsCast.comp (kL0Step28_isCast d M N P) (IsCast.comp (kL0Step29_isCast d M N P) (IsCast.eqToHom _)))))))))))))))))))))))))))))))))))

end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
