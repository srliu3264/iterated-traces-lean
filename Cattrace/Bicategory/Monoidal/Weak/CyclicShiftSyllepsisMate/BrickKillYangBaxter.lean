import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR5

/-!
# BRK-K: a kill transferred through a Yang–Baxter (equality of isomorphisms)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's DESIGN57.md §7.6.R2 (II.2), §7.6.P0 "KYB"). Generic in
three opaque strands `X Y Z`. On the crossing word `XY · XZ · YZ · YX` (CS's elementary model: `(X,Y)` = `X` passes `Y`), framed as
`P = a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X) ⊙ a_{Z,Y,X} ⊙ (Z ⊗ b_{Y,X}) ⊙ a•_{Z,X,Y} : X ⊗ (Y ⊗ Z) → (Z ⊗ X) ⊗ Y`,
two reductions to `YZ · XZ` (= `hexSTgt X Y Z = (X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)`) agree:

* LEFT: `YB(X;Y,Z)` on the first three letters — the landed strand-level Yang–Baxter cell `breenFramedIsoMirror X Y Z : XY·XZ·YZ ≅ YZ·XZ·XY`
  (`Weak/SyllepsisYangBaxterMirror`; the cell of `braidNat_snd_eq_viaBreen` and of `Reduce₀`/`Reduce₅`) — then the frame `a•_{Z,Y,X} ⊙ a_{Z,Y,X}` cancelled
  (`assocCounit Z Y X`), the kill `ν_{X,Y}` under `Z ⊗ −` (`whiskerLeftEquivCounit Z (syllepsis X Y)`), the frame `a_{Z,X,Y} ⊙ a•_{Z,X,Y}` cancelled
  (`(assocUnit Z X Y)⁻¹`);
* RIGHT: `YBi(Y;X,Z)` on the last three letters — `(breenFramedIsoMirror Y X Z)⁻¹ : XZ·YZ·YX ≅ YX·YZ·XZ` — then `a_{Y,X,Z} ⊙ a•_{Y,X,Z}` cancelled
  (`(assocUnit Y X Z)⁻¹`), the kill `ν_{X,Y}` under `− ⊗ Z` (`whiskerRightEquivCounit (syllepsis X Y) Z`), `a•_{X,Y,Z} ⊙ a_{X,Y,Z}` cancelled
  (`assocCounit X Y Z`).

Proof route (words): `breenFramedIsoMirror X Y Z` is, by its definition, the first-slot slide `braidNat (b_{X,Y}) (𝟙 Z)` between the closing
`(hexSVarFirst Y X Z)⁻¹` of `XZ·YZ` into `b_{Y⊗X,Z}` and the opening `hexSVarLast X Y Z` of `b_{X⊗Y,Z}` into `YZ·XZ`; `(breenFramedIsoMirror Y X Z)⁻¹` is
`(braidNat (b_{Y,X}) (𝟙 Z))⁻¹` between `(hexSVarLast Y X Z)⁻¹` and `hexSVarFirst X Y Z`. The two closings differ by the frame of `hexS Y X Z` (`varSrcFirst`
with `assocUnit Y X Z` against `varSrcLast` with `assocCounit Z Y X`), the two openings by the frame of `hexS X Y Z`; the frame cells are the ones cancelled
explicitly on the other side, and the two zigzags reduce by the triangle identities of `a ⊣ a•` (`left_triangle_explicit`/`right_triangle_explicit` of
`assocAdj`). What remains is the block-level identity "`(b_{X,Y} ⊗ Z) ⊙ b_{Y⊗X,Z} ⊙ (Z ⊗ b_{Y,X}) ⟶ b_{X⊗Y,Z}` by the slide of `b_{X,Y}` then `Z ⊗ ν` equals
the slide of `b_{Y,X}` backwards then `ν ⊗ Z`": the pseudonaturality of `b` in the first slot at the 2-cell `ν_{X,Y}` — the landed
`braidNat_counit_paste_snd_weak Z (syllepsis X Y)` (`CyclicShiftMirrorSyllepsisMate/Region5t`: `squarePaste (braidNat e' (𝟙 Z)) (braidNat e (𝟙 Z))` closed by
`whiskerLeftEquivCounit Z εe` = `whiskerRightEquivCounit εe Z` closed, from `braidNat_natural εe.hom (𝟙 (𝟙 Z))`, `braidNat_tensorRightComp_hom`,
`braidNat_id_id_hom`). Stated as an equality of ISOMORPHISMS `P ≅ hexSTgt X Y Z` (lead/CS 14:0xZ): its `.hom` is KYB (kill through the Yang–Baxter), its `.inv` is KYB-U (the
un-kill through the Yang–Baxter, read with `ν⁻¹`). No axiom beyond the pseudonaturality of `b`; binder `[SyllepticMonoidalBicategoryStructWeak B]` (the weakest holding `ν`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **BRK-K.** On `XY · XZ · YZ · YX`, `YB(X;Y,Z)` then `ν_{X,Y}` (under `Z ⊗ −`) equals `YBi(Y;X,Z)` then `ν_{X,Y}` (under `− ⊗ Z`), both to
`YZ · XZ = hexSTgt X Y Z`; the associator frames cancelled by the units/counits of `a ⊣ a•` named in the module docstring. -/
theorem braid_kill_through_yangBaxter_eq (X Y Z : B) :
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (breenFramedIsoMirror X Y Z) (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y))
          (whiskerRightIso (assocCounit Z Y X) ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y)
          (whiskerRightIso (whiskerLeftEquivCounit Z (syllepsis X Y)) (assocInv Z X Y)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) (assocUnit Z X Y).symm ≪⊗≫
        Iso.refl _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫
            assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≅
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) =
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) (breenFramedIsoMirror Y X Z).symm ≪⊗≫
        whiskerLeftIso (assocInv X Y Z) (whiskerLeftIso (braid X Y ⊗ₘ 𝟙 Z) (whiskerRightIso (assocUnit Y X Z).symm
          ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)))) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z) (whiskerRightIso (whiskerRightEquivCounit (syllepsis X Y) Z)
          (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ≪⊗≫
        whiskerRightIso (assocCounit X Y Z) ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ≪⊗≫
        Iso.refl _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫
            assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≅
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) := by
  ext
  calc _ = (𝟙 _ ⊗≫
        (breenFramedIsoMirror X Y Z).hom ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
          ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
          ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫
        𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫
            assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ⟶
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := braid_kill_yangBaxter_left_normal X Y Z
    _ = _ := by rw [braid_kill_core_fst]
    _ = (𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (breenFramedIsoMirror Y X Z).inv ⊗≫
        assocInv X Y Z ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ ((assocUnit Y X Z).inv ▷
          ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)))) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷
          (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫
        (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫
        𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫
            assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ⟶
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) := (braid_kill_yangBaxter_right_normal X Y Z).symm
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
