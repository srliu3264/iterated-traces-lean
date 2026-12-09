import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# Breen's equation solved for the second-slot naturality of the braiding, and the mirrored syllepsis top flip

The MIRROR brick of `Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxter` (DAG node `lem_syllepsis_yang_baxter_weak`; G1 hand BB,
2026-11-17, for region 6 of `lem_cyclic_shift_braiding_syllepsis_compat_mirror`). The mirror dictionary of `def_shadow_functor_either_side`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`, header l. 12-21) sends the FIRST-slot naturality cell `b_{(b_{X,Y}, U_Z)} =
braidNat (braid X Y) (𝟙 Z)` ("the block `X ⊗ Y` over `Z` slides past `b_{X,Y}`") to the SECOND-slot cell `b_{(U_Z, b_{Y,X})} = braidNat (𝟙 Z)
(braid Y X)` (`braidNat f g ↔ braidNat gᵐ fᵐ`, `b_{X,Y} ↔ b_{Y,X}`), so the mirror of `breen_syllepsis_top_flip` needs Breen's equation solved
for the SECOND-slot cell, where `SyllepsisYangBaxter` solves it for the first-slot cell. Stay's Breen equation (`ccb.tex` l. 1793-1940; the
field `breen X Y Z`, `Cattrace.Bicategory.Monoidal.Weak.Braided` l. 454) reads `LEFT = RIGHT` between the framed words
`Yw = a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X)` and
`Zw = (X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y}) ⊙ a•_{Z,Y,X}`, with
`LEFT = (R_1(X,Y,Z)⁻¹ ▷ (b_{Y,Z} ⊗ X)) ; b_{(U_X,b_{Y,Z})}⁻¹ ; ((X ⊗ b_{Y,Z}) ◁ R_1(X,Z,Y))` and
`RIGHT = (a• ◁ (b_{X,Y} ⊗ Z) ◁ S'_1(Y,X,Z)⁻¹) ; (a• ◁ (b_{(b_{X,Y},U_Z)} ▷ a•)) ; (S''_1(X,Y,Z) ▷ ((Z ⊗ b_{X,Y}) ⊙ a•))`.
WHICH SIDE IS SOLVED: the LEFT side, for `b_{(U_X,b_{Y,Z})}`. Unlike the first-slot cell (framed by `a•_{X,Y,Z}`, `a•_{Z,Y,X}` inside RIGHT, so
that `SyllepsisYangBaxter` must cancel the frame by `leftCancelIso`/`rightCancelIso`), the second-slot cell stands UNFRAMED in LEFT between the
two openings `R_1`, so moving the two `R_1` faces across gives it directly: no `EquivalenceCancel` is needed here (the asymmetry of the
dictionary: `whiskerLeft`/`whiskerRight` frames are exchanged, but Breen's equation is one axiom, not a mirror pair).

* `breenFramedIsoMirror X Y Z : Yw ≅ Zw`: Breen's RIGHT route as a 2-isomorphism between the two framed words (`S'_1(Y,X,Z)⁻¹`,
  `b_{(b_{X,Y},U_Z)}` framed by the two `a•`, `S''_1(X,Y,Z)`) — the mirror counterpart of `breenFramedIso` (which is the LEFT route with
  RIGHT's frame-opening faces moved across).
* `braidNatSndViaBreen X Y Z : (X ⊗ b_{Y,Z}) ⊙ b_{X,Z⊗Y} ≅ b_{X,Y⊗Z} ⊙ (b_{Y,Z} ⊗ X)`: the second-slot cell REBUILT from the first-slot
  cell: `(X ⊗ b_{Y,Z}) ◁ R_1(X,Z,Y)`, then `RIGHT⁻¹`, then `R_1(X,Y,Z)⁻¹ ▷ (b_{Y,Z} ⊗ X)` (LEFT's two faces moved across, no frame).
* `braidNat_snd_eq_viaBreen X Y Z` (the node's content, mirrored): `braidNat (𝟙 X) (braid Y Z) = braidNatSndViaBreen X Y Z` — Breen's
  equation rearranged (stated at Breen's own letters: the second-slot cell of `breen X Y Z`).
* `breen_syllepsis_top_flip_mirror X Y Z`: the mirror of `breen_syllepsis_top_flip X Y Z` letter for letter — the modification axiom of
  `ν` at `(b_{Y,X}, U_Z)` (`syllepsis_naturality (braid Y X) (𝟙 Z)`: `ν_{X⊗Y,Z}` after `b_{Y,X} ⊗ Z` equals `ν_{Y⊗X,Z}` before it, through the
  two naturality cells of `b ⊙ b^{sw}`), with the second-slot cell `braidNat (𝟙 Z) (braid Y X)` replaced by `braidNatSndViaBreen Z Y X`:
  every Yang–Baxter realization in it is then FIRST-slot. Mirror instances for `lem_cyclic_shift_braiding_syllepsis_compat_mirror`:
  `(X, Y, Z) = (S, S', R)` and `(R, R', S)` (the mirrors of H1, H2), i.e. Breen at `(R, S', S)` and `(S, R', R)` (PROBE6.md §4).

Conventions as in `Cattrace.Bicategory.Monoidal.Weak.Braided`/`Sylleptic`: composition diagrammatic, `X ⊗ f := 𝟙 X ⊗ₘ f`, `a• = assocInv`;
`≪⊗≫` inserts the associators and unitors of `B`. Edge checks: `X = Y = Z` is a non-trivial instance over weak `B`; quasistrict: casts.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Framed

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- Breen's RIGHT route between the framed words, as a 2-isomorphism: `S'_1(Y,X,Z)⁻¹` closes `a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X)`
into `b_{Y⊗X,Z} ⊙ a•_{Z,Y,X}`, the first-slot naturality `b_{(b_{X,Y},U_Z)}` slides `b_{X,Y} ⊗ Z` past the braiding (framed by the two `a•`), and
`S''_1(X,Y,Z)` opens `a•_{X,Y,Z} ⊙ b_{X⊗Y,Z}` into the first four factors of `Zw`. The mirror counterpart of `breenFramedIso`. -/
def breenFramedIsoMirror (X Y Z : B) :
    assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
        (braid Y Z ⊗ₘ 𝟙 X) ≅
      (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫
        assocInv Z Y X :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) (hexSVarFirst Y X Z).symm ≪⊗≫
    whiskerLeftIso (assocInv X Y Z) (whiskerRightIso (braidNat (braid X Y) (𝟙 Z)) (assocInv Z Y X)) ≪⊗≫
    whiskerRightIso (hexSVarLast X Y Z) ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ≪⊗≫
    Iso.refl _

/-- The second-slot naturality cell `b_{(U_X, b_{Y,Z})} : (X ⊗ b_{Y,Z}) ⊙ b_{X,Z⊗Y} ≅ b_{X,Y⊗Z} ⊙ (b_{Y,Z} ⊗ X)` rebuilt from Breen's right route:
`(X ⊗ b_{Y,Z}) ◁ R_1(X,Z,Y)` opens `b_{X,Z⊗Y}`, `breenFramedIsoMirror⁻¹` is the right route read backwards, `R_1(X,Y,Z)⁻¹ ▷ (b_{Y,Z} ⊗ X)` closes
`b_{X,Y⊗Z}` — the two faces of Breen's left route around the second-slot cell, moved across. No frame to cancel. -/
def braidNatSndViaBreen (X Y Z : B) :
    (𝟙 X ⊗ₘ braid Y Z) ≫ braid X (Z ⊗ Y) ≅ braid X (Y ⊗ Z) ≫ (braid Y Z ⊗ₘ 𝟙 X) :=
  whiskerLeftIso (𝟙 X ⊗ₘ braid Y Z) (hexRVar₁ X Z Y) ≪⊗≫
    (breenFramedIsoMirror X Y Z).symm ≪⊗≫
    whiskerRightIso (hexRVar₁ X Y Z).symm (braid Y Z ⊗ₘ 𝟙 X)

end Framed

section Breen

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- DAG node `lem_syllepsis_yang_baxter_weak`, the content MIRRORED: Breen's equation solved for the second-slot naturality cell,
`braidNat (𝟙 X) (braid Y Z) = braidNatSndViaBreen X Y Z`.

**Proof.** The field `breen X Y Z` (`Weak/Braided.lean` l. 454) reads `LEFT = RIGHT` with
`LEFT = R_1(X,Y,Z)⁻¹ ▷ (b_{Y,Z} ⊗ X) ⊗≫ b_{(U_X,b_{Y,Z})}⁻¹ ⊗≫ (X ⊗ b_{Y,Z}) ◁ R_1(X,Z,Y)` and `RIGHT = (breenFramedIsoMirror X Y Z).hom` up to glue.
Insert the pairs `R_1(X,Y,Z) ; R_1(X,Y,Z)⁻¹` and `R_1(X,Z,Y) ; R_1(X,Z,Y)⁻¹` around `b_{(U_X,b_{Y,Z})}⁻¹` (`Iso.hom_inv_id`), regroup the middle to
`LEFT` by `bicategory`, `rw [breen]`, and unfold `braidNatSndViaBreen`: this is `(braidNatSndViaBreen X Y Z).inv`; then `Iso.inv_eq_inv`. -/
theorem braidNat_snd_eq_viaBreen (X Y Z : B) :
    braidNat (𝟙 X) (braid Y Z) = braidNatSndViaBreen X Y Z := by
  have hb := BraidedMonoidalBicategoryWeak.breen X Y Z
  have hN : (braidNat (𝟙 X) (braid Y Z)).inv = (braidNatSndViaBreen X Y Z).inv := by
    calc (braidNat (𝟙 X) (braid Y Z)).inv
        = 𝟙 _ ⊗≫ ((hexRVar₁ X Y Z).hom ≫ (hexRVar₁ X Y Z).inv) ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
            (braidNat (𝟙 X) (braid Y Z)).inv ⊗≫
            (𝟙 X ⊗ₘ braid Y Z) ◁ ((hexRVar₁ X Z Y).hom ≫ (hexRVar₁ X Z Y).inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (hexRVar₁ X Y Z).hom ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
            (𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
                (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
            (hexRVar₁ X Y Z).inv ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
            (braidNat (𝟙 X) (braid Y Z)).inv ⊗≫
            (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).hom ⊗≫
            𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
                (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫
            (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (hexRVar₁ X Y Z).hom ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
            (𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
                (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
            assocInv X Y Z ◁ (braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst Y X Z).inv ⊗≫
            assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ assocInv Z Y X) ⊗≫
            (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫
            𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
                (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫
            (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).inv ⊗≫ 𝟙 _ := by
          rw [hb]
      _ = _ := by
          simp only [braidNatSndViaBreen, breenFramedIsoMirror, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv,
            whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
  exact Iso.ext ((Iso.inv_eq_inv _ _).1 hN)

end Breen

section TopFlip

open SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The MIRRORED syllepsis top flip (the mirror of `breen_syllepsis_top_flip X Y Z`, letter for letter): the modification axiom of `ν` at the
1-cell `(b_{Y,X}, U_Z)` — `(b_{Y,X} ⊗ Z) ◁ ν_{X⊗Y,Z} ; r° ; l°⁻¹ = (naturality of b ⊙ b^{sw} at (b_{Y,X}, U_Z)) ; ν_{Y⊗X,Z} ▷ (b_{Y,X} ⊗ Z)` — with
the second-slot cell of that naturality (`braidNat (𝟙 Z) (braid Y X)`) replaced by `braidNatSndViaBreen Z Y X`, so that every Yang–Baxter
realization in the identity is a FIRST-slot cell (`b_{(b_{Y,X},U_Z)}`, and the first-slot cell `b_{(b_{Y,X},U_Z)}`-type inside
`braidNatSndViaBreen Z Y X`). `syllepsis_naturality (braid Y X) (𝟙 Z)`
(`Weak/Sylleptic.lean` l. 118) rewritten by `braidNat_snd_eq_viaBreen Z Y X`. -/
theorem breen_syllepsis_top_flip_mirror (X Y Z : B) :
    (braid Y X ⊗ₘ 𝟙 Z) ◁ (syllepsis (X ⊗ Y) Z).hom ≫ (ρ_ (braid Y X ⊗ₘ 𝟙 Z)).hom ≫
        (λ_ (braid Y X ⊗ₘ 𝟙 Z)).inv =
      (compNat (braidNat (braid Y X) (𝟙 Z)) (braidNatSndViaBreen Z Y X)).hom ≫
        (syllepsis (Y ⊗ X) Z).hom ▷ (braid Y X ⊗ₘ 𝟙 Z) := by
  have h := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (braid Y X) (𝟙 Z)
  rw [syllepsisSrcNat, braidNat_snd_eq_viaBreen] at h
  exact h

end TopFlip

end BraidedMonoidalBicategory

end Cattrace
