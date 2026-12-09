import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickDoubleKillYangBaxter
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR3

/-!
# BRK-KK₂ transported along `− ⊗ V`: two kills through two Yang–Baxters in a four-strand word

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's re-ordered block B1 of the M half (B): this
identity replaces the rewrites B1.3, B1.6 and B1.7). BRK-KK₂ (`braid_double_kill_through_yangBaxter_eq X Y Z`, `BrickDoubleKillYangBaxter`) is a
three-strand identity on the crossing word `XY · XZ · ZX · YX · YZ`: `YBi(Y;Z,X)`, then `YB(X;Y,Z)` with the kill `ν_{X,Y}` under `Z ⊗ −`, then the
kill `ν_{X,Z}` under `− ⊗ Y`, equals the kill `ν_{X,Z}` under `Y ⊗ −` followed by the kill `ν_{X,Y}` under `− ⊗ Z`. On the path `P1` the fourth
strand `V` is the rightmost tensor factor of every letter (`ℓ ⊗ₘ 𝟙 V`): at `(X, Y, Z) = (S', S, R')`, `V = R`, the left side is the path's
`[Y1 ; θ ; K(S',S) ; K(S',R')]` and the right side `[K(S',R') ; K(S',S)]`. This module is BRK-KK₂ transported along `− ⊗ V`, every cell read letter
by letter, in the forms of the landed transports of `BrickKillYangBaxterTransport`: the Yang–Baxters as `tensorRightIso₆₆ (breenFramedIsoMirror …) V`,
the `a`-counit/unit as `whiskerRightEquivCounit (assocCounit …) V` / `(whiskerRightEquivUnit (assocUnit …) V).symm`, the kills in the nested slot
forms `whiskerRightEquivCounit (whiskerLeftEquivCounit _ (syllepsis _ _)) V`, `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis _ _) _) V`.

**Proof (words; the uniform `fstR` proof of `BrickKillYangBaxterTransport`).** Apply `fun e => (fstR V e).hom` to both sides of
`braid_double_kill_through_yangBaxter_eq X Y Z` (`congrArg`). `fstR V` of a `≪⊗≫`-chain of whiskered cells is the chain of the `fstR`'s of the
cells, whiskered by the transported letters (`fstR_trans`, `fstR_symm`, `fstR_refl`, `fstR_whiskerLeft`, `fstR_whiskerRight`, and for the
coherence cells `fstR_associator`, `fstR_leftUnitor`, `fstR_rightUnitor` with `sobj_comp`, `sobj_letter`, `sobj_id`: all `BrickTransportR3`);
`fstR V` of a six-letter cell is its `tensorRightIso₆₆` (`fstR_six`), of a counit `whiskerRightEquivCounit _ V` (`fstR_counit`: the `a`-counits
and the three kills, the kills being counits of the equivalences `Z ⊗ b`, `b ⊗ Y`, …), of an inverted unit `(whiskerRightEquivUnit _ V).symm`
(`fstR_unit`); `tensorRightIso₆₆_symm` turns `tensorRightIso₆₆ e.symm V` into the inverse. Both sides of the goal, flattened by the same
`simp only`, are then the two sides of the transported equation. Binder `[SyllepticMonoidalBicategoryStructWeak B]`.
Mirror (BB): the letterwise mirror. The `V ⊗ −` twin (`fstL`, `BrickTransportR4`) is not needed by `P1`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **BRK-KK₂ along `− ⊗ V`.** `braid_double_kill_through_yangBaxter_eq X Y Z` with every letter `ℓ ⊗ₘ 𝟙 V` and every cell transported letter by
letter (`tensorRightIso₆₆`, `whiskerRightEquivCounit/Unit`). Proof in the module docstring. -/
theorem braid_double_kill_through_yangBaxter_eq_tensorRight (X Y Z V : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V)) (tensorRightIso₆₆ (breenFramedIsoMirror Y Z X).symm V) ≪⊗≫
        whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror X Y Z) V) ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V)) ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V))
          (whiskerRightIso (whiskerRightEquivCounit (assocCounit Z Y X) V) (((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V))
          (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit Z (syllepsis X Y)) V) ((assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V))
          (whiskerRightIso ((whiskerRightEquivUnit (assocUnit Z X Y) V).symm) (((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V)) (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis X Z) Y) V) ≪⊗≫
        Iso.refl _ :
        (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫
            (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≅
          ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V)) =
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V))
          (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit Y (syllepsis X Z)) V) ((assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V))
          (whiskerRightIso ((whiskerRightEquivUnit (assocUnit Y X Z) V).symm) (((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V))
          (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis X Y) Z) V) ((assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) V) (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V)) ≪⊗≫
        Iso.refl _ :
        (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫
            (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≅
          ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V)) := by
  have h := congrArg (fun e => (fstR V e).hom) (braid_double_kill_through_yangBaxter_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstR_trans, fstR_symm, fstR_refl, fstR_whiskerLeft,
    fstR_whiskerRight, fstR_associator, fstR_leftUnitor, fstR_rightUnitor, sobj_comp, sobj_letter, sobj_id] at h
  simp only [fstR_six, fstR_counit, fstR_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorRightIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

end BraidedMonoidalBicategory
end Cattrace
