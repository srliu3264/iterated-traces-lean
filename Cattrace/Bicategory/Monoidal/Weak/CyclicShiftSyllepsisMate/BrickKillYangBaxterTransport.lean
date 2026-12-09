import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxter
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterSecond
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR4

/-!
# Bricks BRK-K and BRK-K' transported (statements): the kill through a Yang–Baxter in a four-strand word

Statement module (G1 hand SU2, 2026-11-18; Stage 3, CS's §7.6.P0 M-(A) regions A4/A5 and the Θ regions; LA proves, SU2 and CR cite). LA's
BRK-K (`braid_kill_through_yangBaxter_eq X Y Z`) is a three-strand identity: on `XY · XZ · YZ · YX`, `YB(X;Y,Z)` then `ν_{X,Y}` under `Z ⊗ −`
equals `YBi(Y;X,Z)` then `ν_{X,Y}` under `− ⊗ Z`. In the four-strand words of Stage 3 the fourth strand `V` is a tensor factor of every letter:
rightmost (`ℓ ⊗ₘ 𝟙 V`; the M-half's A4 at `(R, S, R')` with `V = S'`) or leftmost (`𝟙 V ⊗ₘ ℓ`; A5 at `(S', S, R')` with `V = R`). The two bricks
are BRK-K transported along `− ⊗ V` and `V ⊗ −`, every cell read letter by letter: the Yang–Baxter as `tensorRightIso₆₆ (breenFramedIsoMirror …) V`
(resp. `tensorLeftIso₆₆ V …`), the `a`-counit/unit as `whiskerRightEquivCounit (assocCounit …) V` / `(whiskerRightEquivUnit (assocUnit …) V).symm`
(resp. `whiskerLeftEquiv…`), the kills as `whiskerRightEquivCounit (whiskerLeftEquivCounit Z (syllepsis X Y)) V` and
`whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis X Y) Z) V` (resp. `whiskerLeftEquivCounit V (…)`) — the nested slot forms that
CR's SL bridges (Region6fT20f/g) relate to the block forms.

**Proof (for LA).** Apply `(tensorFun B).map₂Iso (Iso.prod · (Iso.refl (𝟙 V)))` to both sides of `braid_kill_through_yangBaxter_eq X Y Z`
(`congrArg`); the pseudofunctor's `map₂Iso` of a `≪⊗≫`-chain of whiskered cells is the chain of the `map₂Iso`'s of the cells, each whiskered by
the transported letters, conjugated by the tensorators `mapComp` (`mapComp_hom_whiskerLeft`, `map₂_whiskerRight_mapComp_inv_assoc`, Region6fT20c's
pattern); `tensorRightIso₆₆ e V = tensorRightComp₆ ≪≫ map₂Iso (e ×ₘ refl) ≪≫ tensorRightComp₆⁻¹` and the `whiskerRightEquiv…` cells are `map₂Iso` of
the units between `mapComp`'s by definition; the tensorators between consecutive letters cancel pairwise. `bicategory` for the glue. The left twin
with `Iso.prod (Iso.refl (𝟙 V)) ·`, `tensorLeftIso₆₆`, `whiskerLeftEquiv…`.

**BRK-K' transported** (lead's amendment 17:3xZ; CR's Θ regions H4/H5). RB's BRK-K' (`braid_kill_through_yangBaxter_second_eq X Y Z`,
`BrickKillYangBaxterSecond`) is the second chirality: on `ZY · XY · XZ · YZ`, `YB(X;Y,Z)` on letters 2–7 then `ν_{Z,Y}` under `X ⊗ −` equals
`YBi(X;Z,Y)` on letters 1–6 then `ν_{Z,Y}` under `− ⊗ X`, to `XZ · XY` in the frame `a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y}) ⊙ a•_{Z,Y,X}`;
no associator units enter. The same two transports: along `− ⊗ V` (`braid_kill_through_yangBaxter_second_eq_tensorRight`; Θ's H5 with
`V = R'`, `(X, Y, Z) = (R, S, S')`, the `− ⊗ X` kill in the mid slot form `whiskerRightEquivCounit (whiskerLeftEquivCounit X ν) V`, SL-mid) and along
`V ⊗ −` (`…_tensorLeft`; Θ's H4 with `V = S`, `(X, Y, Z) = (R, R', S')`, the `X ⊗ −` kill nested `whiskerLeftEquivCounit V (whiskerLeftEquivCounit X ν)`,
SL-L). Same proof: `map₂Iso` of `braid_kill_through_yangBaxter_second_eq` along `(· ×ₘ 𝟙 V)` resp. `(𝟙 V ×ₘ ·)`, tensorators cancelling pairwise.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **BRK-K along `− ⊗ V`.** `braid_kill_through_yangBaxter_eq X Y Z` with every letter `ℓ ⊗ₘ 𝟙 V` and every cell transported letter by letter
(`tensorRightIso₆₆`, `whiskerRightEquivCounit/Unit`). Proof in the module docstring. -/
theorem braid_kill_through_yangBaxter_eq_tensorRight (X Y Z V : B) :
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror X Y Z) V)
          ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V)) ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫
            ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V))
          (whiskerRightIso (whiskerRightEquivCounit (assocCounit Z Y X) V) (((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V))
          (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit Z (syllepsis X Y)) V) (assocInv Z X Y ⊗ₘ 𝟙 V)) ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V))
          (whiskerRightEquivUnit (assocUnit Z X Y) V).symm ≪⊗≫
        Iso.refl _ :
        (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫
            (assocInv Y Z X ⊗ₘ 𝟙 V) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫
            (assocInv Z X Y ⊗ₘ 𝟙 V) ≅
          ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V)) =
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V))
          (tensorRightIso₆₆ (breenFramedIsoMirror Y X Z).symm V) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 V) (whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V)
          (whiskerRightIso (whiskerRightEquivUnit (assocUnit Y X Z) V).symm
            (((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫
              ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V)))) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 V) (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis X Y) Z) V)
          ((assoc X Y Z ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V))) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) V)
          (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V)) ≪⊗≫
        Iso.refl _ :
        (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫
            (assocInv Y Z X ⊗ₘ 𝟙 V) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫
            (assocInv Z X Y ⊗ₘ 𝟙 V) ≅
          ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 V) ≫ (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V)) := by
  have h := congrArg (fun e => (fstR V e).hom) (braid_kill_through_yangBaxter_eq X Y Z)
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

/-- **BRK-K along `V ⊗ −`.** `braid_kill_through_yangBaxter_eq X Y Z` with every letter `𝟙 V ⊗ₘ ℓ` and every cell transported letter by letter
(`tensorLeftIso₆₆`, `whiskerLeftEquivCounit/Unit`). Proof in the module docstring. -/
theorem braid_kill_through_yangBaxter_eq_tensorLeft (V X Y Z : B) :
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z))
          ((𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y)) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫
            (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)))
          (whiskerRightIso (whiskerLeftEquivCounit V (assocCounit Z Y X)) ((𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y))) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y))
          (whiskerRightIso (whiskerLeftEquivCounit V (whiskerLeftEquivCounit Z (syllepsis X Y))) (𝟙 V ⊗ₘ assocInv Z X Y)) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)))
          (whiskerLeftEquivUnit V (assocUnit Z X Y)).symm ≪⊗≫
        Iso.refl _ :
        (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫
            (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫
            (𝟙 V ⊗ₘ assocInv Z X Y) ≅
          (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y))) =
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z))
          (tensorLeftIso₆₆ V (breenFramedIsoMirror Y X Z).symm) ≪⊗≫
        whiskerLeftIso (𝟙 V ⊗ₘ assocInv X Y Z) (whiskerLeftIso (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z))
          (whiskerRightIso (whiskerLeftEquivUnit V (assocUnit Y X Z)).symm
            ((𝟙 V ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc X Y Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫
              (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y))))) ≪⊗≫
        whiskerLeftIso (𝟙 V ⊗ₘ assocInv X Y Z) (whiskerRightIso (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis X Y) Z))
          ((𝟙 V ⊗ₘ assoc X Y Z) ≫ (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)))) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit V (assocCounit X Y Z))
          ((𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y))) ≪⊗≫
        Iso.refl _ :
        (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫
            (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫
            (𝟙 V ⊗ₘ assocInv Z X Y) ≅
          (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y))) := by
  have h := congrArg (fun e => (fstL V e).hom) (braid_kill_through_yangBaxter_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstL_trans, fstL_symm, fstL_refl, fstL_whiskerLeft,
    fstL_whiskerRight, fstL_associator, fstL_leftUnitor, fstL_rightUnitor, sobjL_comp, sobjL_letter, sobjL_id] at h
  simp only [fstL_six, fstL_counit, fstL_unit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorLeftIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

/-- **BRK-K' along `− ⊗ V`.** `braid_kill_through_yangBaxter_second_eq X Y Z` with every letter `ℓ ⊗ₘ 𝟙 V` and every cell transported letter by
letter (`tensorRightIso₆₆`, `whiskerRightEquivCounit`): `YB(X;Y,Z)` under `(𝟙 X ⊗ₘ b_{Z,Y}) ⊗ₘ 𝟙 V` then the kill
`whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Z Y)) V` on the first two letters, against `YBi(X;Z,Y)` before `(b_{Y,Z} ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V`
then the kill `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Z Y) X) V` on the last two. Proof in the module docstring. -/
theorem braid_kill_through_yangBaxter_second_eq_tensorRight (X Y Z V : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) (tensorRightIso₆₆ (breenFramedIsoMirror X Y Z) V) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Z Y)) V)
          ((assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V)) ≪⊗≫
        Iso.refl _ :
        ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≫ (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫
            ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫ (assocInv Y Z X ⊗ₘ 𝟙 V) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≅
          (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V)) =
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror X Z Y).symm V) ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≪⊗≫
        whiskerLeftIso ((assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V))
          (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Z Y) X) V) ≪⊗≫
        Iso.refl _ :
        ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≫ (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫
            ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫ (assocInv Y Z X ⊗ₘ 𝟙 V) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≅
          (assocInv X Z Y ⊗ₘ 𝟙 V) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc Z X Y ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 V) ≫ (assocInv Z Y X ⊗ₘ 𝟙 V)) := by
  have h := congrArg (fun e => (fstR V e).hom) (braid_kill_through_yangBaxter_second_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstR_trans, fstR_symm, fstR_refl, fstR_whiskerLeft,
    fstR_whiskerRight, fstR_associator, fstR_leftUnitor, fstR_rightUnitor, sobj_comp, sobj_letter, sobj_id] at h
  simp only [fstR_six, fstR_counit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorRightIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

/-- **BRK-K' along `V ⊗ −`.** `braid_kill_through_yangBaxter_second_eq X Y Z` with every letter `𝟙 V ⊗ₘ ℓ` and every cell transported letter by
letter (`tensorLeftIso₆₆`, `whiskerLeftEquivCounit`): the kills `whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y))` (first two
letters) and `whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Z Y) X)` (last two). Proof in the module docstring. -/
theorem braid_kill_through_yangBaxter_second_eq_tensorLeft (V X Y Z : B) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) (tensorLeftIso₆₆ V (breenFramedIsoMirror X Y Z)) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit V (whiskerLeftEquivCounit X (syllepsis Z Y)))
          ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) ≪⊗≫
        Iso.refl _ :
        (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫
            (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≅
          (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) =
    (Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorLeftIso₆₆ V (breenFramedIsoMirror X Z Y).symm) (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≪⊗≫
        whiskerLeftIso ((𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X))
          (whiskerLeftEquivCounit V (whiskerRightEquivCounit (syllepsis Z Y) X)) ≪⊗≫
        Iso.refl _ :
        (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫
            (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫ (𝟙 V ⊗ₘ assocInv Y Z X) ≫ (𝟙 V ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≅
          (𝟙 V ⊗ₘ assocInv X Z Y) ≫ (𝟙 V ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc Z X Y) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid X Y)) ≫ (𝟙 V ⊗ₘ assocInv Z Y X)) := by
  have h := congrArg (fun e => (fstL V e).hom) (braid_kill_through_yangBaxter_second_eq X Y Z)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, fstL_trans, fstL_symm, fstL_refl, fstL_whiskerLeft,
    fstL_whiskerRight, fstL_associator, fstL_leftUnitor, fstL_rightUnitor, sobjL_comp, sobjL_letter, sobjL_id] at h
  simp only [fstL_six, fstL_counit, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight] at h
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, tensorLeftIso₆₆_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight]
  exact h

end BraidedMonoidalBicategory
end Cattrace
