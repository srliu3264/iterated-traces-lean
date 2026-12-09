import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedron
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocFree

/-!
# BRK-T (passer form) on the OPENED words

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's `P0_M_B_REGIONS.md` B1.2, the lead's word 18:1xZ: "the E-forms
with every `b_{X,−}` block opened"). `triangleSlideE`/`E'` (`BrickTetrahedronE`) keep the associator slides as the squares `braidNat (𝟙 X) (a / a•)`; here they are
the frame-free BRK-A / BRK-A′ forms `slideAssocFree` / `slideAssocInvFree` (`BrickSlideAssocFree`), so that EVERY cell of the chain opens `X`'s block to its
three crossings: the crossing slides through `slideWhisker*FreeBreen` (`hexR`, the far move `whiskerNat*`, `hexRVar₁`, the Yang–Baxter cell
`breenFramedIsoMirror X _ _`, back), the associator slides through the eleven faces of Stay's (1,3) axiom (`hexR` openings in the two bracketings, pentagonators,
associator naturalities). Elementary content (CS's model), `f` from the right: `YBi(X;Z,W) · F · [frame] · F · YBi(X;Y,W) · [frame] · YBi(X;Y,Z) · F · [frame]`
(`X` passes `b_{Z,W}`, `b_{Y,W}`, `b_{Y,Z}`; the far moves are `X`'s third crossing passing the letter; the frames are the associator slides); `g` from the right:
`F · YBi(X;Y,Z) · [frame] · YBi(X;Y,W) · F · [frame] · F · YBi(X;Z,W) · [frame]`; on the words `YZ·YW·ZW·XW·XZ·XY ↦ XY·XZ·XW·YZ·YW·ZW` and
`ZW·YW·YZ·XW·XZ·XY ↦ XY·XZ·XW·ZW·YW·YZ`, with `θ ⊗ U_X` / `U_X ⊗ θ` the flips `YZ·YW·ZW ↦ ZW·YW·YZ` on the right / left of `X`'s crossings.
The internal close/open pairs of consecutive cells (the `hexRVar₁`/`hexR` closings of one slide against the openings of the next) and the frames are left as
they stand in the cells: cancelling them into a word-level normal form is the frame work of the consuming region (6f5c), done against CS's P1 words.

Proof route (words): `braidNat_triangle_eq_E` with `braidNat_assoc_symm_eq_free` / `braidNat_assocInv_eq_free` rewritten inside (`Iso.symm_symm_eq` for the
forward `a`-slides); the brick from `braidNat_triangle_naturality` with the two opened E-forms. Binder `[SymmetricMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(T-E), source word, opened.** `triangleSlideE` with the associator slides in their frame-free BRK-A/A′ forms. -/
def triangleSlideOpen (X Y Z W : B) :
    (𝟙 X ⊗ₘ (assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y))) ≫ braid X ((W ⊗ Z) ⊗ Y) ≅
      braid X (Y ⊗ (Z ⊗ W)) ≫ ((assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorLeftComp X (assocInv Y Z W) ((braid Y Z ⊗ₘ 𝟙 W) ≫ (assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W))) ((tensorLeftComp X (braid Y Z ⊗ₘ 𝟙 W) ((assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) ((tensorLeftComp X (assoc Z Y W) ((𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W))) ((tensorLeftComp X (𝟙 Z ⊗ₘ braid Y W) ((assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) ((tensorLeftComp X (assocInv Z W Y) ((braid Z W ⊗ₘ 𝟙 Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ (assocInv Z W Y))) (slideWhiskerRightFreeBreen X Z W Y) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) (whiskerRightIso (slideAssocInvFree X Z W Y) (((braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ braid X (Z ⊗ (W ⊗ Y))) (tensorRightComp (assocInv Z W Y) ((braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W))) (whiskerRightIso (slideWhiskerLeftFreeBreen X Z Y W) (((assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ (assoc Z Y W)) ≫ braid X (Z ⊗ (Y ⊗ W))) (tensorRightComp (𝟙 Z ⊗ₘ braid Y W) ((assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) (whiskerRightIso ((slideAssocFree X Z Y W).symm) (((𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ braid X ((Z ⊗ Y) ⊗ W)) (tensorRightComp (assoc Z Y W) ((𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W))) (whiskerRightIso (slideWhiskerRightFreeBreen X Y Z W) (((assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (assocInv Y Z W)) ≫ braid X ((Y ⊗ Z) ⊗ W)) (tensorRightComp (braid Y Z ⊗ₘ 𝟙 W) ((assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    whiskerRightIso (slideAssocInvFree X Y Z W) (((braid Y Z ⊗ₘ 𝟙 W) ≫ (assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (braid X (Y ⊗ (Z ⊗ W))) (tensorRightComp (assocInv Y Z W) ((braid Y Z ⊗ₘ 𝟙 W) ≫ (assoc Z Y W) ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ (assocInv Z W Y) ≫ (braid Z W ⊗ₘ 𝟙 Y)) X) ≪⊗≫
    Iso.refl _

/-- **(T-E), target word, opened.** -/
def triangleSlideOpen' (X Y Z W : B) :
    (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y)) ≫ braid X ((W ⊗ Z) ⊗ Y) ≅
      braid X (Y ⊗ (Z ⊗ W)) ≫ (((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorLeftComp X (𝟙 Y ⊗ₘ braid Z W) ((assocInv Y W Z) ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ((tensorLeftComp X (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z))) ((tensorLeftComp X (braid Y W ⊗ₘ 𝟙 Z) ((assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) ((tensorLeftComp X (assoc W Y Z) ((𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z))) ((tensorLeftComp X (𝟙 W ⊗ₘ braid Y Z) ((assocInv W Z Y))).symm)) (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z)) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) (slideAssocInvFree X W Z Y) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z))) (whiskerRightIso (slideWhiskerLeftFreeBreen X W Y Z) (((assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ (assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z))) (tensorRightComp (𝟙 W ⊗ₘ braid Y Z) ((assocInv W Z Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) (whiskerRightIso ((slideAssocFree X W Y Z).symm) (((𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ braid X ((W ⊗ Y) ⊗ Z)) (tensorRightComp (assoc W Y Z) ((𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z))) (whiskerRightIso (slideWhiskerRightFreeBreen X Y W Z) (((assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ (assocInv Y W Z)) ≫ braid X ((Y ⊗ W) ⊗ Z)) (tensorRightComp (braid Y W ⊗ₘ 𝟙 Z) ((assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) (whiskerRightIso (slideAssocInvFree X Y W Z) (((braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ braid X (Y ⊗ (W ⊗ Z))) (tensorRightComp (assocInv Y W Z) ((braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    whiskerRightIso (slideWhiskerLeftFreeBreen X Y Z W) (((assocInv Y W Z) ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (braid X (Y ⊗ (Z ⊗ W))) (tensorRightComp (𝟙 Y ⊗ₘ braid Z W) ((assocInv Y W Z) ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ (assoc W Y Z) ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ (assocInv W Z Y)) X) ≪⊗≫
    Iso.refl _

/-- `braidNat (𝟙 X) f = triangleSlideOpen X Y Z W`. -/
theorem braidNat_triangle_eq_Open (X Y Z W : B) :
    braidNat (𝟙 X) (assocInv Y Z W ≫ (braid Y Z ⊗ₘ 𝟙 W) ≫ assoc Z Y W ≫ (𝟙 Z ⊗ₘ braid Y W) ≫ assocInv Z W Y ≫ (braid Z W ⊗ₘ 𝟙 Y)) = triangleSlideOpen X Y Z W := by
  rw [braidNat_triangle_eq_E]
  unfold triangleSlideE triangleSlideOpen
  rw [braidNat_assocInv_eq_free X Y Z W, braidNat_assocInv_eq_free X Z W Y,
    ← Iso.symm_symm_eq (braidNat (𝟙 X) (assoc Z Y W)), braidNat_assoc_symm_eq_free X Z Y W]

/-- `braidNat (𝟙 X) g = triangleSlideOpen' X Y Z W`. -/
theorem braidNat_triangle_eq_Open' (X Y Z W : B) :
    braidNat (𝟙 X) ((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) = triangleSlideOpen' X Y Z W := by
  rw [braidNat_triangle_eq_E']
  unfold triangleSlideE' triangleSlideOpen'
  rw [braidNat_assocInv_eq_free X Y W Z, braidNat_assocInv_eq_free X W Z Y,
    ← Iso.symm_symm_eq (braidNat (𝟙 X) (assoc W Y Z)), braidNat_assoc_symm_eq_free X W Y Z]

/-- **BRK-T on the opened words.** -/
theorem braidNat_triangle_naturality_Open (X Y Z W : B) :
    (tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)).hom ▷ braid X ((W ⊗ Z) ⊗ Y) ≫ (triangleSlideOpen' X Y Z W).hom =
      (triangleSlideOpen X Y Z W).hom ≫ braid X (Y ⊗ (Z ⊗ W)) ◁ (tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X).hom := by
  rw [← braidNat_triangle_eq_Open, ← braidNat_triangle_eq_Open']
  exact braidNat_triangle_naturality X Y Z W

end BraidedMonoidalBicategory
end Cattrace
