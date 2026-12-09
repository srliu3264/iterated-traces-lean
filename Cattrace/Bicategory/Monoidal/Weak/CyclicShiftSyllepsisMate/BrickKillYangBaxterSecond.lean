import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t

/-!
# BRK-K' (KYB, second chirality): a kill transferred through a Yang–Baxter whose passer is the third strand (statement)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.6.P0 "KYB", fit issue F1 of
`CR_cs/P0_THETA_REGIONS.md`; CS 14:3xZ: needed by the Θ-half three times — HEAD ν_{S',R'}, HEAD ν_{S',S}, TAIL ν_{S',R'}, all with `X = R` — and by
the M-half once). Generic in three opaque strands `X Y Z`. `BrickKillYangBaxter` (LA) is on `XY · XZ · YZ · YX`, where the two killed strands `X`, `Y`
both pass `Z`; here the killed strands `Z`, `Y` are both passed BY `X`: the crossing word `ZY · XY · XZ · YZ` (`(A,B)` = `A` passes `B`), framed as
`P' = (X ⊗ b_{Z,Y}) ⊙ a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X) : X ⊗ (Z ⊗ Y) ⟶ (Z ⊗ Y) ⊗ X`.
Its letters 2–7 are exactly the source of `breenFramedIsoMirror X Y Z`, its letters 1–6 exactly the target of `breenFramedIsoMirror X Z Y`, so unlike
BRK-K no associator units/counits enter. Two reductions to `XZ · XY` framed as `a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y}) ⊙ a•_{Z,Y,X}`
(the target of `hexRVar₁ X Z Y`) agree:
* LEFT: `YB(X;Y,Z)` on letters 2–4 — `(X ⊗ b_{Z,Y}) ◁ breenFramedIsoMirror X Y Z` — then the kill `ν_{Z,Y}` under `X ⊗ −`
  (`whiskerLeftEquivCounit X (syllepsis Z Y)` on the first two letters `(X ⊗ b_{Z,Y}) ⊙ (X ⊗ b_{Y,Z})`);
* RIGHT: `YBi(X;Z,Y)` on letters 1–3 — `(breenFramedIsoMirror X Z Y).symm ▷ (b_{Y,Z} ⊗ X)` — then the kill `ν_{Z,Y}` under `− ⊗ X`
  (`whiskerRightEquivCounit (syllepsis Z Y) X` on the last two letters `(b_{Z,Y} ⊗ X) ⊙ (b_{Y,Z} ⊗ X)`).

Proof route (words; the mirror of LA's for `braid_kill_through_yangBaxter_eq`): by `braidNat_snd_eq_viaBreen X Y Z` and `braidNat_snd_eq_viaBreen X Z Y`
(`Weak/SyllepsisYangBaxterMirror`), `(breenFramedIsoMirror X Y Z)` is `(braidNat (𝟙 X) (braid Y Z))⁻¹` between the opening `hexRVar₁ X Z Y` of `b_{X,Z⊗Y}`
and the closing `(hexRVar₁ X Y Z)⁻¹` into `b_{X,Y⊗Z}`, and `(breenFramedIsoMirror X Z Y).symm` is `braidNat (𝟙 X) (braid Z Y)` between `(hexRVar₁ X Y Z)`
and `(hexRVar₁ X Z Y)⁻¹`; the two sides are therefore `(X ⊗ b_{Z,Y}) ◁ (hexRVar₁ X Y Z ; (braidNat (𝟙 X) (braid Y Z))⁻¹ ; (hexRVar₁ X Z Y)⁻¹)` then the
left kill, against `(hexRVar₁ X Y Z ; braidNat (𝟙 X) (braid Z Y) ; (hexRVar₁ X Z Y)⁻¹) ▷ (b_{Y,Z} ⊗ X)` then the right kill. The common opening
`hexRVar₁ X Y Z` and closing `(hexRVar₁ X Z Y)⁻¹` factor out (naturality of whiskering), and what remains is the second-slot pseudonaturality of `b` at the
2-cell `ν_{Z,Y}`: the landed `braidNat_counit_paste_weak X (syllepsis Z Y)` (`CyclicShiftSyllepsisMate/Region5t`: `squarePaste (braidNat (𝟙 X) e') (braidNat (𝟙 X) e)
; b_{X,Y'} ◁ whiskerRightEquivCounit εe X = whiskerLeftEquivCounit X εe ▷ b_{X,Y'} ; unitors`, with `e = b_{Z,Y}`, `e' = b_{Y,Z}`, `εe = syllepsis Z Y`), after
`squarePaste` is unfolded into the two slides. No axiom beyond the pseudonaturality of `b`; binder `[SyllepticMonoidalBicategoryStructWeak B]`.
Stated as an equality of ISOMORPHISMS `P' ≅ XZ·XY` (as LA's bricks): `.hom` is KYB', `.inv` the un-kill through the Yang–Baxter, read with `ν⁻¹`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- `(breenFramedIsoMirror X Y Z)⁻¹` through `braidNat_snd_eq_viaBreen`: the closing `(hexRVar₁ X Z Y)⁻¹` of `b_{X,Z⊗Y}`'s letters under `X ⊗ b_{Y,Z}`,
the second-slot naturality `b_{(U_X, b_{Y,Z})}`, the opening `hexRVar₁ X Y Z` of `b_{X,Y⊗Z}` before `b_{Y,Z} ⊗ X`. -/
private theorem bfm_inv_eq_RB (X Y Z : B) :
    (breenFramedIsoMirror X Y Z).inv =
      𝟙 _ ⊗≫ (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).inv ⊗≫ (braidNat (𝟙 X) (braid Y Z)).hom ⊗≫
        (hexRVar₁ X Y Z).hom ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫ 𝟙 _ := by
  have h := congrArg Iso.hom (braidNat_snd_eq_viaBreen X Y Z)
  simp only [braidNatSndViaBreen, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
    Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight] at h
  rw [← cancel_epi ((𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).hom),
    ← cancel_mono (assocInv X Y Z ◁ (braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (α_ (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫
      assocInv X Y Z ◁ (braid X Y ⊗ₘ 𝟙 Z) ◁ (α_ (assoc Y X Z) ((𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫
      assocInv X Y Z ◁ (α_ (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫
      (α_ (assocInv X Y Z) ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫
      (hexRVar₁ X Y Z).inv ▷ (braid Y Z ⊗ₘ 𝟙 X))]
  simp only [Category.assoc]
  rw [← h]
  calc _ = 𝟙 _ ⊗≫ (𝟙 X ⊗ₘ braid Y Z) ◁ ((hexRVar₁ X Z Y).hom ≫ (hexRVar₁ X Z Y).inv) ⊗≫ (braidNat (𝟙 X) (braid Y Z)).hom ⊗≫
        ((hexRVar₁ X Y Z).hom ≫ (hexRVar₁ X Y Z).inv) ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
          bicategory
    _ = _ := by
          bicategory

/-- **BRK-K' (second chirality).** On `ZY · XY · XZ · YZ`, `YB(X;Y,Z)` on letters 2–4 then `ν_{Z,Y}` under `X ⊗ −` equals `YBi(X;Z,Y)` on letters 1–3 then
`ν_{Z,Y}` under `− ⊗ X`, both to `XZ · XY` in the frame `a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y}) ⊙ a•_{Z,Y,X}`. Proof in the module
docstring (the second-slot pseudonaturality of `b` at `ν_{Z,Y}`, `braidNat_counit_paste_weak`). -/
theorem braid_kill_through_yangBaxter_second_eq (X Y Z : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 X ⊗ₘ braid Z Y) (breenFramedIsoMirror X Y Z) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit X (syllepsis Z Y))
          (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ≪⊗≫
        Iso.refl _ :
        (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≅
          assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) =
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (breenFramedIsoMirror X Z Y).symm (braid Y Z ⊗ₘ 𝟙 X) ≪⊗≫
        whiskerLeftIso (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)
          (whiskerRightEquivCounit (syllepsis Z Y) X) ≪⊗≫
        Iso.refl _ :
        (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≅
          assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) := by
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right_iso, 
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, 
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, id_whiskerRight]
  rw [← cancel_epi ((𝟙 X ⊗ₘ braid Z Y) ◁ (breenFramedIsoMirror X Y Z).inv)]
  simp only [whiskerLeft_inv_hom_assoc]
  rw [bfm_inv_eq_RB X Y Z, bfm_inv_eq_RB X Z Y]
  have hp := braidNat_counit_paste_weak X (syllepsis Z Y)
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hp
  symm
  calc _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ braid Z Y) ≫ (𝟙 X ⊗ₘ braid Y Z)) ◁ (hexRVar₁ X Z Y).inv ⊗≫
        (𝟙 X ⊗ₘ braid Z Y) ◁ (braidNat (𝟙 X) (braid Y Z)).hom ⊗≫
        ((𝟙 X ⊗ₘ braid Z Y) ◁ ((hexRVar₁ X Y Z).hom ≫ (hexRVar₁ X Y Z).inv)) ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
        (braidNat (𝟙 X) (braid Z Y)).hom ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
        ((hexRVar₁ X Z Y).hom ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ (braid Y Z ⊗ₘ 𝟙 X)) ≫
          (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ◁ (whiskerRightEquivCounit (syllepsis Z Y) X).hom) ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ braid Z Y) ≫ (𝟙 X ⊗ₘ braid Y Z)) ◁ (hexRVar₁ X Z Y).inv ⊗≫
        ((α_ (𝟙 X ⊗ₘ braid Z Y) (𝟙 X ⊗ₘ braid Y Z) (braid X (Z ⊗ Y))).hom ≫ (𝟙 X ⊗ₘ braid Z Y) ◁ (braidNat (𝟙 X) (braid Y Z)).hom ≫
          (α_ (𝟙 X ⊗ₘ braid Z Y) (braid X (Y ⊗ Z)) (braid Y Z ⊗ₘ 𝟙 X)).inv ≫ (braidNat (𝟙 X) (braid Z Y)).hom ▷ (braid Y Z ⊗ₘ 𝟙 X) ≫
          (α_ (braid X (Z ⊗ Y)) (braid Z Y ⊗ₘ 𝟙 X) (braid Y Z ⊗ₘ 𝟙 X)).hom ≫ braid X (Z ⊗ Y) ◁ (whiskerRightEquivCounit (syllepsis Z Y) X).hom) ⊗≫
        (hexRVar₁ X Z Y).hom ▷ 𝟙 ((Z ⊗ Y) ⊗ X) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, ← whisker_exchange]
          bicategory
    _ = 𝟙 _ ⊗≫ (((𝟙 X ⊗ₘ braid Z Y) ≫ (𝟙 X ⊗ₘ braid Y Z)) ◁ (hexRVar₁ X Z Y).inv ≫
          (whiskerLeftEquivCounit X (syllepsis Z Y)).hom ▷ braid X (Z ⊗ Y)) ⊗≫ (hexRVar₁ X Z Y).hom ▷ 𝟙 ((Z ⊗ Y) ⊗ X) ⊗≫ 𝟙 _ := by
          rw [hp]
          bicategory
    _ = 𝟙 _ ⊗≫ (whiskerLeftEquivCounit X (syllepsis Z Y)).hom ▷
          (assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫
        𝟙 (X ⊗ (Z ⊗ Y)) ◁ ((hexRVar₁ X Z Y).inv ≫ (hexRVar₁ X Z Y).hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id, whiskerLeft_id]
          bicategory

end BraidedMonoidalBicategory
end Cattrace
