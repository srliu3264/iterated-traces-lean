import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocInvR1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocInvR1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocInvR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocInvR3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocInvR4

/-!
# BRK-Aᵐ: a RIGHT strand slides across an associator = the two block openings (Stay's axiom (3,1) read at the letters)

Generic brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the
unrenamed twin at LA's argument list, beside BrickSlideRightStrand). LA's BRK-A (`braid_slide_assoc_eq_blocks X Y Z W`, BrickSlideAssoc, md5 ed36dce3)
writes the slide `braidNat (𝟙 X) (assoc Y Z W)` of a strand in the FIRST slot as the other eleven faces of Stay's equation (1,3). The mirror node's
strands slide from the right: the cell is `braidNat (assocInv W Z Y) (𝟙 X)`, the face L2 of the class axiom
`BraidedMonoidalBicategoryWeak.shuffle_3_1 W Z Y X` (Weak/Braided.lean), which is the letterwise mirror of `shuffle_1_3 X Y Z W`; so the brick and
LA's five proof regions mirror step for step (objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso₃₃ ↔ tensorRightIso₃₃`; BB's `cs/s3/gm.py`): the regions
`braid_slideR_assocInv_r1a`, `_r1b`, `_r2`, `_r3`, `_r4` (standalone modules), chained here. Binder `[BraidedMonoidalBicategoryWeak B]`; no sylleptic
structure. The slide across `a_{W,Z,Y}` is the mate (`braid_slideR_assoc_eq_mate`, BrickSlideRAssoc).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **BRK-Aᵐ.** The slide of the RIGHT strand `X` across `a•_{W,Z,Y}` — the cell `braidNat (assocInv W Z Y) (𝟙 X)`, the face L2 of Stay's equation (3,1)
at `(W, Z, Y, X)`, in its whiskered position — equals the composite of the equation's other eleven faces: `pentRev X W Z Y`, the block opening
`hexS W (Z ⊗ Y) X`, the `a•`-square at `(b_{W,X}, U_Z, U_Y)` with `tensorIdRight`, `(pentRev W X Z Y)⁻¹`, `U_W ⊗ hexS Z Y X` (`tensorLeftIso₃₃`), the
`a•`-square at `(U_W, b_{Z,X}, U_Y)`, `(hexS W Z X ⊗ U_Y)⁻¹` (`tensorRightIso₃₃`), `pentRev W Z X Y`, the `a•`-square at `(U_W, U_Z, b_{Y,X})` with
`tensorIdLeft`, the block opening `hexS (W ⊗ Z) Y X` inverted, `(pentRev W Z Y X)⁻¹`. The letterwise mirror of LA's `braid_slide_assoc_eq_blocks X Y Z W`
at the same arguments. -/
theorem braid_slideR_assocInv_eq_blocks (X Y Z W : B) :
    (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
      𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) =
      (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ braid (W ⊗ (Z ⊗ Y)) X ◁ (pentRev X W Z Y).hom ⊗≫
      (𝟙 W ⊗ₘ assocInv Z Y X) ◁ ((hexS W (Z ⊗ Y) X).hom ▷ assocInv (X ⊗ W) Z Y) ⊗≫
      (𝟙 W ⊗ₘ assocInv Z Y X) ◁ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ◁ assocInv W X (Z ⊗ Y) ◁ ((tensorIdRight (braid W X) Z Y).inv ▷ assocInv (X ⊗ W) Z Y ≫ (assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)).hom) ⊗≫
      (𝟙 W ⊗ₘ assocInv Z Y X) ◁ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ◁ ((pentRev W X Z Y).inv ▷ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ⊗≫
      (tensorLeftIso₃₃ W (hexS Z Y X)).hom ▷ (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 W ⊗ₘ assocInv Z X Y) ◁ ((assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)).hom ▷ ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y))) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 W ⊗ₘ assocInv Z X Y) ◁ assocInv W (Z ⊗ X) Y ◁ (tensorRightIso₃₃ (hexS W Z X) Y).inv ⊗≫
      (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((pentRev W Z X Y).hom ▷ ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
      ((assocInvNat (𝟙 W) (𝟙 Z) (braid Y X)).hom ≫ assocInv W Z (Y ⊗ X) ◁ (tensorIdLeft W Z (braid Y X)).hom) ▷ (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      assocInv W Z (Y ⊗ X) ◁ ((hexS (W ⊗ Z) Y X).inv ▷ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      (pentRev W Z Y X).inv ▷ (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ⊗≫
      𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) := by
  exact ((((braid_slideR_assocInv_r1a X Y Z W).trans (braid_slideR_assocInv_r1b X Y Z W)).trans (braid_slideR_assocInv_r2 X Y Z W)).trans ((braid_slideR_assocInv_r3 X Y Z W).trans (braid_slideR_assocInv_r4 X Y Z W))).symm

end BraidedMonoidalBicategory
end Cattrace
