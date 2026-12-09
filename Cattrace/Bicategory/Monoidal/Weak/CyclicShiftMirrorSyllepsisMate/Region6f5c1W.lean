import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5cSL

/-!
# Region 6f₅c₁W of the MIRROR mate identity: the B1.1 window — BRK-K′ᵐ in its slot, in the path's own cells

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1W` (md5 5fba73b5; DESIGN57.md §7.6.P0 M-(B), block B1). The window cells `cyclicShiftMirrorBWin₁₁Yb/Five/Left/Right`, `kybSecond_tensorLeft_block_window`'s twin and `bWin₁₁Mirror_left_eq_right`, from
`braid_killR_through_yangBaxter_second_eq_tensorRight` (BrickKillRYangBaxterTransport) and SL-Raᵐ `whiskerRightEquivCounit_block_assocInv_eq`
(Region6f5cSLᵐ; its first statement was proved on loan by G3's hand KT).
Letterwise mirror by `BB/cs/s3/gen_region.py` on `gm.py` (as Region6f5a0H1ᵐ: the words between SU2's letterwise `…OpenWord₀Fr/₅Fr`; left and right
contexts exchange).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftBWin₁₁Yb` (lower module Region6f5c1W). -/
abbrev cyclicShiftMirrorBWin₁₁Yb (R R' S S' : B) :
    ((S' ⊗ S) ⊗ R) ⊗ R' ⟶ (R ⊗ (S ⊗ S')) ⊗ R' :=
  (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')

/-- The letterwise mirror of `cyclicShiftBWin₁₁Five` (lower module Region6f5c1W). -/
abbrev cyclicShiftMirrorBWin₁₁Five (R R' S S' : B) :
    ((S ⊗ S') ⊗ R) ⊗ R' ⟶ (R ⊗ (S ⊗ S')) ⊗ R' :=
  (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')

/-- The letterwise mirror of `cyclicShiftBWin₁₁Left` (lower module Region6f5c1W). -/
def cyclicShiftMirrorBWin₁₁Left (R R' S S' : B) :
    (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S' ≅
      assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBWin₁₁Five R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R') (tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R') ≪⊗≫
    whiskerLeftIso (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) (whiskerRightIso (assocInvNat (braid S' S) (𝟙 R) (𝟙 R')).symm (cyclicShiftMirrorBWin₁₁Five R R' S S')) ≪⊗≫
    whiskerLeftIso (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) (whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBWin₁₁Five R R' S S')) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (syllepsis S S') (R ⊗ R')) (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBWin₁₁Five R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBWin₁₁Right` (lower module Region6f5c1W). -/
def cyclicShiftMirrorBWin₁₁Right (R R' S S' : B) :
    (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S' ≅
      assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBWin₁₁Five R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (tensorIdRight (braid S S') R R').symm (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid S S') (𝟙 R) (𝟙 R')) (cyclicShiftMirrorBWin₁₁Yb R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R R') (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S S' R).symm R') ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBWin₁₁Five R R' S S') (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S S')) R') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `kybSecond_tensorLeft_block_window` (lower module Region6f5c1W). -/
theorem kybSecondR_tensorRight_block_window (V X Y Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V) (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V) ≪⊗≫
      whiskerLeftIso (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) (whiskerRightIso (assocInvNat (braid Z Y) (𝟙 X) (𝟙 V)).symm ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V))) ≪⊗≫
      whiskerLeftIso (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) (whiskerRightIso (tensorIdRight (braid Z Y) X V) (assocInv (Y ⊗ Z) X V ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V))) ≪⊗≫
      whiskerRightIso (whiskerRightEquivCounit (syllepsis Y Z) (X ⊗ V)) (assocInv (Y ⊗ Z) X V ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ≪⊗≫
      Iso.refl _ : (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≅
      assocInv (Y ⊗ Z) X V ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorIdRight (braid Y Z) X V).symm (assocInv (Z ⊗ Y) X V ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ≪⊗≫
      whiskerRightIso (assocInvNat (braid Y Z) (𝟙 X) (𝟙 V)) ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ≪⊗≫
      whiskerLeftIso (assocInv (Y ⊗ Z) X V) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR Y Z X).symm V) ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ≪⊗≫
      whiskerLeftIso (assocInv (Y ⊗ Z) X V ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) V) ≪⊗≫
      Iso.refl _ : (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ≅
      assocInv (Y ⊗ Z) X V ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) := by
  have hM := congrArg Iso.hom (MonoidalBicategory.whiskerRightEquivCounit_block_assocInv_eq V X (syllepsis Y Z))
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hM
  have hmid : (𝟙 ((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ⊗≫ (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ◁ (assocInvNat (braid Z Y) (𝟙 X) (𝟙 V)).inv ⊗≫ (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ◁ ((tensorIdRight (braid Z Y) X V).hom ▷ assocInv (Y ⊗ Z) X V) ⊗≫ (whiskerRightEquivCounit (syllepsis Y Z) (X ⊗ V)).hom ▷ assocInv (Y ⊗ Z) X V ⊗≫ 𝟙 (assocInv (Y ⊗ Z) X V) : (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ⟶ assocInv (Y ⊗ Z) X V) = 𝟙 ((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ⊗≫ (tensorIdRight (braid Y Z) X V).inv ▷ (assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ⊗≫ (assocInvNat (braid Y Z) (𝟙 X) (𝟙 V)).hom ▷ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ⊗≫ assocInv (Y ⊗ Z) X V ◁ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) V).hom ⊗≫ 𝟙 (assocInv (Y ⊗ Z) X V) := hM
  have hK := congrArg Iso.hom (braid_killR_through_yangBaxter_second_eq_tensorRight V X Y Z)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hK
  have hbrick : (𝟙 (((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ◁ (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V).hom ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) V).hom ▷ ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ⊗≫ 𝟙 ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) : ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ⟶ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) = 𝟙 (((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫ (tensorRightIso₆₆ (breenFramedIsoMirrorR Y Z X).symm V).hom ▷ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ⊗≫ ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) V).hom ⊗≫ 𝟙 ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) := hK
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V) ◁ (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V).hom ⊗≫
        (𝟙 ((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ⊗≫
        (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ◁ (assocInvNat (braid Z Y) (𝟙 X) (𝟙 V)).inv ⊗≫
        (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ◁ ((tensorIdRight (braid Z Y) X V).hom ▷ assocInv (Y ⊗ Z) X V) ⊗≫
        (whiskerRightEquivCounit (syllepsis Y Z) (X ⊗ V)).hom ▷ assocInv (Y ⊗ Z) X V ⊗≫
        𝟙 (assocInv (Y ⊗ Z) X V) : (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ⟶
        assocInv (Y ⊗ Z) X V) ▷ ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V) ◁ (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V).hom ⊗≫
          (𝟙 ((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ⊗≫
          (tensorIdRight (braid Y Z) X V).inv ▷ (assocInv (Z ⊗ Y) X V ≫ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ⊗≫
          (assocInvNat (braid Y Z) (𝟙 X) (𝟙 V)).hom ▷ ((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ⊗≫
          assocInv (Y ⊗ Z) X V ◁ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) V).hom ⊗≫
          𝟙 (assocInv (Y ⊗ Z) X V)) ▷ ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ⊗≫
          𝟙 _ := by
          rw [hmid]
    _ = 𝟙 _ ⊗≫ (((braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V) ◁ (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V).hom ≫ (𝟙 _ ⊗≫ (tensorIdRight (braid Y Z) X V).inv ▷ assocInv (Z ⊗ Y) X V ⊗≫ (assocInvNat (braid Y Z) (𝟙 X) (𝟙 V)).hom ⊗≫ 𝟙 _ : (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ⟶ assocInv (Y ⊗ Z) X V ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ▷ (((braid Z Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V))) ⊗≫
          assocInv (Y ⊗ Z) X V ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) V).hom ▷ ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V))) ⊗≫
          𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 _ ⊗≫ (tensorIdRight (braid Y Z) X V).inv ▷ assocInv (Z ⊗ Y) X V ⊗≫ (assocInvNat (braid Y Z) (𝟙 X) (𝟙 V)).hom ⊗≫ 𝟙 _ : (braid Y Z ⊗ₘ 𝟙 (X ⊗ V)) ≫ assocInv (Z ⊗ Y) X V ⟶ assocInv (Y ⊗ Z) X V ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ▷ ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ≫ (assocInv (Y ⊗ Z) X V ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V)) ◁ (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V).hom) ⊗≫
          assocInv (Y ⊗ Z) X V ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) V).hom ▷ ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V))) ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (tensorIdRight (braid Y Z) X V).inv ▷ (assocInv (Z ⊗ Y) X V ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫
          (assocInvNat (braid Y Z) (𝟙 X) (𝟙 V)).hom ▷ ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫
          assocInv (Y ⊗ Z) X V ◁ (𝟙 (((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫
          ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ◁ (tensorRightIso₆₆ (breenFramedIsoMirrorR Z Y X) V).hom ⊗≫
          (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis Y Z) X) V).hom ▷ ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ⊗≫
          𝟙 ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) : ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ⟶
          (assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ⊗≫
          𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ (tensorIdRight (braid Y Z) X V).inv ▷ (assocInv (Z ⊗ Y) X V ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫
          (assocInvNat (braid Y Z) (𝟙 X) (𝟙 V)).hom ▷ ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫
          assocInv (Y ⊗ Z) X V ◁ (𝟙 (((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) ≫ (assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V)) ⊗≫
          (tensorRightIso₆₆ (breenFramedIsoMirrorR Y Z X).symm V).hom ▷ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 V) ⊗≫
          ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V)) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) V).hom ⊗≫
          𝟙 ((assoc Y Z X ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid Z X) ⊗ₘ 𝟙 V) ≫ (assocInv Y X Z ⊗ₘ 𝟙 V) ≫ ((braid Y X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc X Y Z ⊗ₘ 𝟙 V))) ⊗≫
          𝟙 _ := by
          rw [hbrick]
    _ = _ := by
          bicategory

/-- The letterwise mirror of `bWin₁₁_left_eq_right` (lower module Region6f5c1W). -/
theorem bWinMirror₁₁_left_eq_right (R R' S S' : B) :
    cyclicShiftMirrorBWin₁₁Left R R' S S' = cyclicShiftMirrorBWin₁₁Right R R' S S' := by
  exact kybSecondR_tensorRight_block_window R' R S S'

end BraidedMonoidalBicategory
end Cattrace

