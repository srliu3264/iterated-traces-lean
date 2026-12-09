import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5cSL

/-!
# Region 6f₅c₁W: the B1.1 window of block (B) — BRK-K′ at `(R, S, S')` in the slot `R' ⊗ −`, in the path's own cells

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (M-half, Stage 3 (B), block B1.1): statement by CS (stub 38dd70f8, BRIEF_RB_20261202.md), proof by RB (2026-12-02). `cyclicShiftBWin₁₁Left` is the composite as it stands on the path `P1` once Steps 8, 9 of
`cyclicShiftBHead₁` have been brought before Steps 6, 7 and the kill of Step 10 before the far move of Step 7: the Yang–Baxter cell of
`cyclicShiftBHStep₆` (`tensorLeftIso₆₆ R' (breenFramedIsoMirror R S S')`), then the first three cells of `cyclicShiftBHStep₁₀` (`a` passes `S×S'`, the
kill `whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)`). `cyclicShiftBWin₁₁Right` is what replaces it: `a` passes `S'×S`, then the RIGHT side of
`braid_kill_through_yangBaxter_second_eq_tensorLeft R' R S S'` (`tensorLeftIso₆₆ R' (breenFramedIsoMirror R S' S).symm`, the kill
`whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S' S) R)`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The source of `tensorLeftIso₆₆ R' (breenFramedIsoMirror R S S')`: `R×S · R×S' · S×S'` under `R' ⊗ −`. -/
abbrev cyclicShiftBWin₁₁Yb (R R' S S' : B) : R' ⊗ (R ⊗ (S ⊗ S')) ⟶ R' ⊗ ((S' ⊗ S) ⊗ R) :=
  (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))

/-- The five letters left after the kill: `R×S' · R×S` under `R' ⊗ −` (the target of BRK-K′ at `(R, S, S')` in the slot `R' ⊗ −`). -/
abbrev cyclicShiftBWin₁₁Five (R R' S S' : B) : R' ⊗ (R ⊗ (S' ⊗ S)) ⟶ R' ⊗ ((S' ⊗ S) ⊗ R) :=
  (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫
    (𝟙 R' ⊗ₘ assocInv S' S R)

/-- The window as it stands on the path: Step 6's Yang–Baxter cell, then Step 10's first three cells. -/
def cyclicShiftBWin₁₁Left (R R' S S' : B) :
    (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBWin₁₁Yb R R' S S' ≅
      assoc R' R (S' ⊗ S) ≫ cyclicShiftBWin₁₁Five R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S')) (tensorLeftIso₆₆ R' (breenFramedIsoMirror R S S')) ≪⊗≫
    whiskerLeftIso (𝟙 (R' ⊗ R) ⊗ₘ braid S' S)
      (whiskerRightIso (assocNat (𝟙 R') (𝟙 R) (braid S S')).symm (cyclicShiftBWin₁₁Five R R' S S')) ≪⊗≫
    whiskerLeftIso (𝟙 (R' ⊗ R) ⊗ₘ braid S' S)
      (whiskerRightIso (tensorIdLeft R' R (braid S S')) (assoc R' R (S' ⊗ S) ≫ cyclicShiftBWin₁₁Five R R' S S')) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)) (assoc R' R (S' ⊗ S) ≫ cyclicShiftBWin₁₁Five R R' S S') ≪⊗≫
    Iso.refl _

/-- The window after B1.1: `a` passes `S'×S`, then the RIGHT side of BRK-K′ at `(R, S, S')` in the slot `R' ⊗ −`. -/
def cyclicShiftBWin₁₁Right (R R' S S' : B) :
    (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBWin₁₁Yb R R' S S' ≅
      assoc R' R (S' ⊗ S) ≫ cyclicShiftBWin₁₁Five R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorIdLeft R' R (braid S' S)).symm (assoc R' R (S ⊗ S') ≫ cyclicShiftBWin₁₁Yb R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R') (𝟙 R) (braid S' S)) (cyclicShiftBWin₁₁Yb R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R' R (S' ⊗ S))
      (whiskerRightIso (tensorLeftIso₆₆ R' (breenFramedIsoMirror R S' S).symm) (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ cyclicShiftBWin₁₁Five R R' S S')
      (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S' S) R)) ≪⊗≫
    Iso.refl _

/-- **BRK-K′ in the slot `V ⊗ −` against a block kill** (the window of B1.1, generic in `(V, X, Y, Z)`; the instance is `(R', R, S, S')`). On the word
`((V ⊗ X) ⊗ b_{Z,Y}) ⊙ a_{V,X,Y⊗Z} ⊙ (V ⊗ −)[the six letters of the source of breenFramedIsoMirror X Y Z]`: the Yang–Baxter cell
`tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)`, the letter `V ⊗ (X ⊗ b_{Y,Z})` carried back across `a` (`assocNat⁻¹`, `tensorIdLeft`) and the block kill
`whiskerLeftEquivCounit (V ⊗ X) (syllepsis Z Y)` equal the letter `(V ⊗ X) ⊗ b_{Z,Y}` carried across `a` (`tensorIdLeft⁻¹`, `assocNat`) followed, under
`a_{V,X,Z⊗Y}`, by the RIGHT side of `braid_kill_through_yangBaxter_second_eq_tensorLeft V X Y Z`. Proof: the block kill with its frame cells is the
nested kill under `a` with the frame cells of the other letter (SL-La in its block form, `whiskerLeftEquivCounit_block_assoc_eq`, Region6f5cSL); one
exchange (the Yang–Baxter cell on the six letters after `a` past the two frame cells on the letter before `a`); the brick. -/
theorem kybSecond_tensorLeft_block_window (V X Y Z : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z)) (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)) ≪⊗≫
        whiskerLeftIso (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) (whiskerRightIso (assocNat (𝟙 V) (𝟙 X) (braid Y Z)).symm ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ≪⊗≫
        whiskerLeftIso (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) (whiskerRightIso (tensorIdLeft V X (braid Y Z)) (assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit (V ⊗ X) (syllepsis Z Y)) (assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ≪⊗≫
        Iso.refl _ :
        (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≅
          assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) =
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorIdLeft V X (braid Z Y)).symm (assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
        whiskerRightIso (assocNat (𝟙 V) (𝟙 X) (braid Z Y)) ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
        whiskerLeftIso (assoc V X (Z ⊗ Y)) (whiskerRightIso (tensorLeftIso₆₆ V (breenFramedIsoMirror X Z Y).symm) (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ≪⊗≫
        whiskerLeftIso (assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Z Y) X)) ≪⊗≫
        Iso.refl _ :
        (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≅
          assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) := by
  -- SL-La (block form) at `ε = syllepsis Z Y`, as 2-cells
  have hM := congrArg Iso.hom (MonoidalBicategory.whiskerLeftEquivCounit_block_assoc_eq V X (syllepsis Z Y))
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hM
  have hmid : (𝟙 ((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) ⊗≫
        (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ◁ (assocNat (𝟙 V) (𝟙 X) (braid Y Z)).inv ⊗≫
        (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ◁ ((tensorIdLeft V X (braid Y Z)).hom ▷ assoc V X (Z ⊗ Y)) ⊗≫
        (whiskerLeftEquivCounit (V ⊗ X) (syllepsis Z Y)).hom ▷ assoc V X (Z ⊗ Y) ⊗≫
        𝟙 (assoc V X (Z ⊗ Y)) : (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ⟶ assoc V X (Z ⊗ Y)) =
      𝟙 ((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) ⊗≫
        (tensorIdLeft V X (braid Z Y)).inv ▷ (assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) ⊗≫
        (assocNat (𝟙 V) (𝟙 X) (braid Z Y)).hom ▷ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ⊗≫
        assoc V X (Z ⊗ Y) ◁ (whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ⊗≫
        𝟙 (assoc V X (Z ⊗ Y)) := hM
  -- the brick, as 2-cells
  have hK := congrArg Iso.hom (braid_kill_through_yangBaxter_second_eq_tensorLeft V X Y Z)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hK
  have hbrick : (𝟙 ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
        (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)).hom ⊗≫
        (whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ⊗≫
        𝟙 ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) : (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⟶ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) =
      𝟙 ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
        (tensorLeftIso₆₆ V (breenFramedIsoMirror X Z Y).symm).hom ▷ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ◁ (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ⊗≫
        𝟙 ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) := hK
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z)) ◁ (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)).hom ⊗≫
          (𝟙 ((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) ⊗≫
            (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ◁ (assocNat (𝟙 V) (𝟙 X) (braid Y Z)).inv ⊗≫
            (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ◁ ((tensorIdLeft V X (braid Y Z)).hom ▷ assoc V X (Z ⊗ Y)) ⊗≫
            (whiskerLeftEquivCounit (V ⊗ X) (syllepsis Z Y)).hom ▷ assoc V X (Z ⊗ Y) ⊗≫
            𝟙 (assoc V X (Z ⊗ Y)) : (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ⟶ assoc V X (Z ⊗ Y)) ▷ ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z)) ◁ (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)).hom ⊗≫
          (𝟙 ((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) ⊗≫
            (tensorIdLeft V X (braid Z Y)).inv ▷ (assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z))) ⊗≫
            (assocNat (𝟙 V) (𝟙 X) (braid Z Y)).hom ▷ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ⊗≫
            assoc V X (Z ⊗ Y) ◁ (whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ⊗≫
            𝟙 (assoc V X (Z ⊗ Y))) ▷ ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ⊗≫ 𝟙 _ := by
          rw [hmid]
    _ = 𝟙 _ ⊗≫ (((𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z)) ◁ (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)).hom ≫
            (𝟙 _ ⊗≫ (tensorIdLeft V X (braid Z Y)).inv ▷ assoc V X (Y ⊗ Z) ⊗≫ (assocNat (𝟙 V) (𝟙 X) (braid Z Y)).hom ⊗≫ 𝟙 _ : (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ⟶ assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y))) ▷ ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ⊗≫
          assoc V X (Z ⊗ Y) ◁ ((whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 _ ⊗≫ (tensorIdLeft V X (braid Z Y)).inv ▷ assoc V X (Y ⊗ Z) ⊗≫ (assocNat (𝟙 V) (𝟙 X) (braid Z Y)).hom ⊗≫ 𝟙 _ : (𝟙 (V ⊗ X) ⊗ₘ braid Z Y) ≫ assoc V X (Y ⊗ Z) ⟶ assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y))) ▷ ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ≫
            (assoc V X (Z ⊗ Y) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y))) ◁ (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)).hom) ⊗≫
          assoc V X (Z ⊗ Y) ◁ ((whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (tensorIdLeft V X (braid Z Y)).inv ▷ (assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (assocNat (𝟙 V) (𝟙 X) (braid Z Y)).hom ▷ ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
          assoc V X (Z ⊗ Y) ◁ (𝟙 ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
            (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ◁ (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)).hom ⊗≫
            (whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y))).hom ▷ ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ⊗≫
            𝟙 ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) : (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⟶ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ (tensorIdLeft V X (braid Z Y)).inv ▷ (assoc V X (Y ⊗ Z) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫ (assocNat (𝟙 V) (𝟙 X) (braid Z Y)).hom ▷ ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
          assoc V X (Z ⊗ Y) ◁ (𝟙 ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X))) ⊗≫
            (tensorLeftIso₆₆ V (breenFramedIsoMirror X Z Y).symm).hom ▷ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
            ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ◁ (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Z Y) X)).hom ⊗≫
            𝟙 ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))) ⊗≫ 𝟙 _ := by
          rw [hbrick]
    _ = _ := by
          bicategory

/-- **B1.1, the window.** -/
theorem bWin₁₁_left_eq_right (R R' S S' : B) : cyclicShiftBWin₁₁Left R R' S S' = cyclicShiftBWin₁₁Right R R' S S' := by
  exact kybSecond_tensorLeft_block_window R' R S S'

end BraidedMonoidalBicategory
end Cattrace
