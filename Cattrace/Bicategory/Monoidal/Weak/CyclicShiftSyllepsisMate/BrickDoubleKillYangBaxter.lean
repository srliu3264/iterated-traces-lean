import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxter
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterSecond

/-!
# BRK-KK₂: two kills through two Yang–Baxters on three strands (the tail of the (S,R') block)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `P0_M_B_REGIONS.md` block B1 as re-ordered on
2026-12-02: this identity replaces the rewrites B1.3, B1.6 and B1.7, read on the three strands that the passer does not touch; statement by LA,
proof on loan). Generic in three opaque strands `X Y Z`. On the crossing word
`XY · XZ · ZX · YX · YZ` (CS's elementary model: `(A,B)` = `A` passes `B`), framed as

`Ω = a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ (Y ⊗ b_{Z,X}) ⊙ a•_{Y,X,Z} ⊙ (b_{Y,X} ⊗ Z) ⊙ a_{X,Y,Z} ⊙ (X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y}
   : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Z) ⊗ Y`

(its last six letters are the target of `breenFramedIsoMirror Y Z X`), two reductions to `YZ`, framed `(X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y}`, agree:

* LEFT (the path through the Yang–Baxters): `YBi(Y;Z,X)` on the last six letters — `(breenFramedIsoMirror Y Z X).symm`, giving
  `XY · XZ · YZ · YX · ZX` — then the LEFT side of BRK-K at `(X, Y, Z)` on the first nine letters (`breenFramedIsoMirror X Y Z`, `assocCounit Z Y X`,
  the kill `ν_{X,Y}` under `Z ⊗ −`, `(assocUnit Z X Y)⁻¹`), then the kill `ν_{X,Z}` under `− ⊗ Y` on `(b_{X,Z} ⊗ Y) ⊙ (b_{Z,X} ⊗ Y)`;
* RIGHT (the two kills where they stand): the kill `ν_{X,Z}` under `Y ⊗ −` on the adjacent letters `(Y ⊗ b_{X,Z}) ⊙ (Y ⊗ b_{Z,X})`, then
  `(assocUnit Y X Z)⁻¹`, the kill `ν_{X,Y}` under `− ⊗ Z`, `assocCounit X Y Z`.

Proof route (words): rewrite the nine-letter block by BRK-K (`braid_kill_through_yangBaxter_eq X Y Z`, LEFT ↦ RIGHT); its RIGHT side begins with
`(breenFramedIsoMirror Y X Z).symm` on the letters 4–9, and its last three cells (`(assocUnit Y X Z)⁻¹`, `ν_{X,Y} ⊗ Z`, `assocCounit X Y Z`) act on the
letters 1–8 only, so the kill `ν_{X,Z} ⊗ Y` on the letters 9–10 commutes in front of them (`whisker_exchange`); now the letters 4–10 carry the RIGHT
side of BRK-K' at `(Y, Z, X)` (`braid_kill_through_yangBaxter_second_eq Y Z X`: `(breenFramedIsoMirror Y X Z).symm ▷ (b_{Z,X} ⊗ Y)` then
`ν_{X,Z}` under `− ⊗ Y`); rewrite it by BRK-K' (RIGHT ↦ LEFT): `(Y ⊗ b_{X,Z}) ◁ breenFramedIsoMirror Y Z X` then `ν_{X,Z}` under `Y ⊗ −`; the
Yang–Baxter cell cancels against the first cell `(breenFramedIsoMirror Y Z X).symm` (`Iso.inv_hom_id`). No axiom beyond those of the two bricks;
binder `[SyllepticMonoidalBicategoryStructWeak B]`.

Use (CS's (B) derivation, P1's tail under `− ⊗ R`): `(X, Y, Z) = (S', S, R')`: `Ω` is `S'×S · S'×R' · R'×S' · S×S' · S×R'`, the letters of
`cyclicShiftOpenWord₀` and of the appended pair that the passer `R` does not meet; `(breenFramedIsoMirror S R' S').symm` is `Y1`; the RIGHT kills are
the kills `r2`, `r5` of `cyclicShiftReduce₀` (`ν_{S',R'}` under `S ⊗ −`, `ν_{S',S}` under `− ⊗ R'`): on the path the LEFT side is
`[Y1 ; θ ; K(S',S) ; K(S',R')]` and the RIGHT side `[K(S',R') ; K(S',S)]`. Transported along `− ⊗ R` by `fstR` (`BrickTransportR3`) every cell takes
the letterwise form the paths carry: `braid_double_kill_through_yangBaxter_eq_tensorRight` (`BrickDoubleKillYangBaxterTransport`, proved from this
statement by the uniform `fstR` proof).

Hints for the proof in Lean. Both sides are `≪⊗≫`-chains on the ten-letter word, so after `ext` and the usual `simp only` (`bicategoricalIsoComp`,
the `BicategoricalCoherence.*_iso` lemmas, `Iso.trans_hom`, `Iso.symm_hom`, `whiskerLeftIso_hom`, `whiskerRightIso_hom`, …) the goal is an equation
of `⊗≫`-blocks. Four steps, each `calc _ = (pinned form) := by bicategory` then one `rw`: (1) the cells 2–5 of the LEFT side, framed by
`(b_{Z,X} ⊗ Y)` on the right, are the LEFT side of BRK-K at `(X, Y, Z)` (use the `.hom` form of `braid_kill_through_yangBaxter_eq X Y Z`, obtained by
`congrArg Iso.hom` and the same `simp only`); (2) one `whisker_exchange` carries the kill `ν_{X,Z} ⊗ Y` in front of the three cells
`(assocUnit Y X Z)⁻¹`, `ν_{X,Y} ⊗ Z`, `assocCounit X Y Z`; (3) `(breenFramedIsoMirror Y X Z).symm ▷ (b_{Z,X} ⊗ Y)` then `ν_{X,Z}` under `− ⊗ Y`,
framed by the first three letters, is the RIGHT side of BRK-K' at `(Y, Z, X)` (`braid_kill_through_yangBaxter_second_eq Y Z X`, `.hom` form, read
right to left); (4) `(breenFramedIsoMirror Y Z X).inv ≫ (breenFramedIsoMirror Y Z X).hom` cancels (`Iso.inv_hom_id`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **BRK-KK₂.** On `XY · XZ · ZX · YX · YZ`: `YBi(Y;Z,X)`, then `YB(X;Y,Z)` with the kill `ν_{X,Y}` (BRK-K's LEFT side), then the kill `ν_{X,Z}`
under `− ⊗ Y`, equals the kill `ν_{X,Z}` under `Y ⊗ −` followed by the kill `ν_{X,Y}` under `− ⊗ Z`, both to `(X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y}`. -/
theorem braid_double_kill_through_yangBaxter_eq (X Y Z : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) (breenFramedIsoMirror Y Z X).symm ≪⊗≫
        whiskerRightIso (breenFramedIsoMirror X Y Z) (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y))
          (whiskerRightIso (assocCounit Z Y X) ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y))) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y)
          (whiskerRightIso (whiskerLeftEquivCounit Z (syllepsis X Y)) (assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y))) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))
          (whiskerRightIso (assocUnit Z X Y).symm (braid Z X ⊗ₘ 𝟙 Y)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) (whiskerRightEquivCounit (syllepsis X Z) Y) ≪⊗≫
        Iso.refl _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫
            (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≅
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) =
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)
          (whiskerRightIso (whiskerLeftEquivCounit Y (syllepsis X Z))
            (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z))
          (whiskerRightIso (assocUnit Y X Z).symm ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z)
          (whiskerRightIso (whiskerRightEquivCounit (syllepsis X Y) Z) (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y)) ≪⊗≫
        whiskerRightIso (assocCounit X Y Z) ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ≪⊗≫
        Iso.refl _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫
            (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≅
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by
  -- (1) BRK-K at `(X, Y, Z)`, hom form: its LEFT side (the cells 2–5) and its RIGHT side
  have hK : (𝟙 _ ⊗≫ (breenFramedIsoMirror X Y Z).hom ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ⊗≫ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁ ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) =
      (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (breenFramedIsoMirror Y X Z).inv ⊗≫ assocInv X Y Z ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)))) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) := by
    have h := congrArg Iso.hom (braid_kill_through_yangBaxter_eq X Y Z)
    calc _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = _ := h
      _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
  -- (3) BRK-K′ at `(Y, Z, X)`, hom form: its LEFT and RIGHT sides on the letters 4–10
  have hK' : (𝟙 _ ⊗≫ (𝟙 Y ⊗ₘ braid X Z) ◁ (breenFramedIsoMirror Y Z X).hom ⊗≫ (whiskerLeftEquivCounit Y (syllepsis X Z)).hom ▷ (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ⊗≫ 𝟙 _ :
        (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ⟶
        assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) =
      (𝟙 _ ⊗≫ (breenFramedIsoMirror Y X Z).inv ▷ (braid Z X ⊗ₘ 𝟙 Y) ⊗≫ (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (syllepsis X Z) Y).hom ⊗≫ 𝟙 _ :
        (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ⟶
        assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by
    have h := congrArg Iso.hom (braid_kill_through_yangBaxter_second_eq Y Z X)
    calc _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = _ := h
      _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
  -- (2) the kill `ν_{X,Z} ⊗ Y` on the letters 9–10 commutes with the last three cells of BRK-K (on the letters 1–8)
  have ex := whisker_exchange (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ assoc X Y Z) ⊗≫ (assocCounit X Y Z).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ⟶
        𝟙 (X ⊗ (Y ⊗ Z)))
      (((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (syllepsis X Z) Y).hom)
  ext
  calc _ = (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (breenFramedIsoMirror Y Z X).inv ⊗≫
        (𝟙 _ ⊗≫ (breenFramedIsoMirror X Y Z).hom ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ⊗≫ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁ ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ▷ (braid Z X ⊗ₘ 𝟙 Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (syllepsis X Z) Y).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (breenFramedIsoMirror Y Z X).inv ⊗≫
        (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (breenFramedIsoMirror Y X Z).inv ⊗≫ assocInv X Y Z ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)))) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ▷ (braid Z X ⊗ₘ 𝟙 Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (syllepsis X Z) Y).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by rw [hK]
    _ = (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (breenFramedIsoMirror Y Z X).inv ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((breenFramedIsoMirror Y X Z).inv ▷ (braid Z X ⊗ₘ 𝟙 Y)) ⊗≫
        ((𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ assoc X Y Z) ⊗≫ (assocCounit X Y Z).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ⟶
        𝟙 (X ⊗ (Y ⊗ Z))) ▷ _ ≫ _ ◁ (((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (syllepsis X Z) Y).hom)) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by bicategory
    _ = (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (breenFramedIsoMirror Y Z X).inv ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((breenFramedIsoMirror Y X Z).inv ▷ (braid Z X ⊗ₘ 𝟙 Y)) ⊗≫
        (_ ◁ (((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (syllepsis X Z) Y).hom) ≫ (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ assoc X Y Z) ⊗≫ (assocCounit X Y Z).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ⟶
        𝟙 (X ⊗ (Y ⊗ Z))) ▷ _) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by rw [← ex]
    _ = (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (breenFramedIsoMirror Y Z X).inv ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (𝟙 _ ⊗≫ (breenFramedIsoMirror Y X Z).inv ▷ (braid Z X ⊗ₘ 𝟙 Y) ⊗≫ (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (whiskerRightEquivCounit (syllepsis X Z) Y).hom ⊗≫ 𝟙 _ :
        (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ⟶
        assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ⊗≫
        (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ assoc X Y Z) ⊗≫ (assocCounit X Y Z).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ⟶
        𝟙 (X ⊗ (Y ⊗ Z))) ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by bicategory
    _ = (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ (breenFramedIsoMirror Y Z X).inv ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (𝟙 _ ⊗≫ (𝟙 Y ⊗ₘ braid X Z) ◁ (breenFramedIsoMirror Y Z X).hom ⊗≫ (whiskerLeftEquivCounit Y (syllepsis X Z)).hom ▷ (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ⊗≫ 𝟙 _ :
        (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ⟶
        assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ⊗≫
        (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ assoc X Y Z) ⊗≫ (assocCounit X Y Z).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ⟶
        𝟙 (X ⊗ (Y ⊗ Z))) ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by rw [← hK']
    -- (4) the Yang–Baxter pair cancels
    _ = (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ◁ ((breenFramedIsoMirror Y Z X).inv ≫ (breenFramedIsoMirror Y Z X).hom) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((whiskerLeftEquivCounit Y (syllepsis X Z)).hom ▷ (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y)) ⊗≫
        (𝟙 _ ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ⊗≫ assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ assoc X Y Z) ⊗≫ (assocCounit X Y Z).hom ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ⟶
        𝟙 (X ⊗ (Y ⊗ Z))) ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ⊗≫ 𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ⟶
        (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) := by bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
