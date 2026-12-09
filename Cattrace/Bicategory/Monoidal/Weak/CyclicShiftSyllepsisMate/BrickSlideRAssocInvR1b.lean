import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-Aᵐ (right strand), region 1b: `braid_slideR_assocInv_r1b`

Proof region of the brick `braid_slideR_assocInv_eq_blocks` (BrickSlideRAssocInv.lean; G1 hand BB, 2026-12-02; Stage 3 of the mirror node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; CS's fit of 2026-12-02): the axiom `shuffle_3_1 W Z Y X` read backwards inside the grouped form, then the inverse pairs laid out: `L1⁻¹ L1 [L2 L3 L4 L5] L6 L6⁻¹ [L5⁻¹ L4⁻¹ L3⁻¹]`.
It is the letterwise mirror (objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso₃₃ ↔ tensorRightIso₃₃`; BB's `cs/s3/gm.py`) of LA's region `braid_slide_assoc_r1b`
(BrickSlideAssocR1b, md5 265cb94e), statement and proof, at the same argument list `X Y Z W`: the right strand `X` slides across
`a•_{W,Z,Y}`, and LA's axiom `shuffle_1_3 X Y Z W` becomes `shuffle_3_1 W Z Y X`. Standalone (both sides explicit; the untouched factors wrapped in
`fixedT k` (Cattrace.Bicategory.FixedAtomTag) so that `bicategory` works on the window only); the brick module chains the regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The axiom `shuffle_3_1 W Z Y X` read backwards inside the grouped form, then the inverse pairs laid out: `L1⁻¹ L1 [L2 L3 L4 L5] L6 L6⁻¹ [L5⁻¹ L4⁻¹ L3⁻¹]` — the letterwise mirror of LA's `braid_slide_assoc_r1b X Y Z W` at the same arguments. -/
theorem braid_slideR_assocInv_r1b (X Y Z W : B) :
    (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).hom ⊗≫
      (𝟙 ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ assocInv X W (Z ⊗ Y) ≫ assocInv (X ⊗ W) Z Y) ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ ((hexS W (Z ⊗ Y) X).hom ▷ assocInv (X ⊗ W) Z Y) ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ◁ assocInv W X (Z ⊗ Y) ◁ ((tensorIdRight (braid W X) Z Y).inv ▷ assocInv (X ⊗ W) Z Y ≫ (assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)).hom) ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ◁ ((pentRev W X Z Y).inv ▷ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ⊗≫ (tensorLeftIso₃₃ W (hexS Z Y X)).hom ▷ (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ⊗≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 W ⊗ₘ assocInv Z X Y) ◁ ((assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)).hom ▷ ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 W ⊗ₘ assocInv Z X Y) ◁ assocInv W (Z ⊗ X) Y ◁ (tensorRightIso₃₃ (hexS W Z X) Y).inv ⊗≫ 𝟙 ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ assocInv W (Z ⊗ X) Y ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).hom ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
      ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).hom ≫ assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).hom) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).inv ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      (pentRev W Z Y X).inv ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) =
      (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).hom ⊗≫
      (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).inv ⊗≫
      fixedT 1 (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫ (pentRev W Z Y X).hom ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).hom ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ (assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).inv ≫ (assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).inv) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ assocInv W Z (X ⊗ Y) ≫ assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).inv ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).hom ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
      fixedT 2 (𝟙 _ ⊗≫ ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).hom ≫ assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).hom) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).inv ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ (pentRev W Z Y X).inv ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ assocInv W Z (X ⊗ Y) ≫ assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) := by
  calc _ = (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).hom ⊗≫
        (𝟙 ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ assocInv X W (Z ⊗ Y) ≫ assocInv (X ⊗ W) Z Y) ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).inv ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫ (pentRev W Z Y X).hom ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).hom ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ (assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).inv ≫ (assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).inv) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).inv ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ assocInv W (Z ⊗ X) Y ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
        (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).hom ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
        ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).hom ≫ assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).hom) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
        assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).inv ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
        (pentRev W Z Y X).inv ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
        𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
        (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) := by
        rw [BraidedMonoidalBicategoryWeak.shuffle_3_1 W Z Y X]
    _ = (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).hom ⊗≫
          (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).inv ⊗≫
          fixedT 1 (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫ (pentRev W Z Y X).hom ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).hom ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ (assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).inv ≫ (assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).inv) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ assocInv W Z (X ⊗ Y) ≫ assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).inv ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).hom ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
          fixedT 2 (𝟙 _ ⊗≫ ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).hom ≫ assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).hom) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).inv ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ (pentRev W Z Y X).inv ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ assocInv W Z (X ⊗ Y) ≫ assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
          𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
          (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) := by
        simp only [fixedT_eq 1, fixedT_eq 2]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
