import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRightStrand
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20a

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20a — the right-strand whisker-slide bricks as isomorphisms, framed and frame-free

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; the mirror of CR's Region6fT20a 73843154; CS's DESIGN57.md
§7.6.P0, fit of 2026-11-18T19:30Z for the right-strand bricks). The mirror node's strands slide from the RIGHT: its letter slides are
`braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)`, `braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)`, elementarised by the bricks `braid_slideR_whiskerRight_eq_hexS`,
`braid_slideR_whiskerLeft_eq_hexS` (BrickSlideRightStrand) in the frame `assocInv Y X S ◁ (− ▷ assocInv S Y' X)`. This module gives, as CR's does for
the left strand, (i) the bricks' right-hand sides as isomorphisms (`slideRWhiskerRightHexS`, `slideRWhiskerLeftHexS`) with the bricks as equalities of
isomorphisms (`slideRWhiskerRight_framed_eq`, `slideRWhiskerLeft_framed_eq`), and (ii) the FRAME-FREE forms
`braidNat (h ⊗ₘ 𝟙 X) (𝟙 S) = slideRWhiskerRightFree S X h`, `braidNat (𝟙 Z ⊗ₘ g) (𝟙 S) = slideRWhiskerLeftFree S g Z`, the frame created and removed by
`(assocUnit Y X S).symm` and `(assocCounit S Y' X).symm`. Every declaration is the letterwise mirror of CR's declaration of the corresponding name
(objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `assocNat ↔ assocInvNat`, `whiskerNatLeft ↔ whiskerNatRight`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`; generator `BB/cs/s3/gen_T20a.py` on the generic mirror `gm.py`), at the same argument list; the two
conjugation lemmas `whiskerLeft_conj_counit_eq` (ThreeBlockCells/SlotMateKit2) and `whiskerRight_conj_unit_eq` (CR's Region6fT20a) are generic in the
adjoint pair and are cited.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The right-hand side of `braid_slideR_whiskerRight_eq_hexS S X h` as an isomorphism: `b_{Y'⊗X,S}` opened by `hexS Y' X S`, the far move of `b_{X,S}` with `h`
(`whiskerNatLeft h (braidNat (𝟙 X) (𝟙 S))`), the bare slide `braidNat h (𝟙 S)` under `− ⊗ X`, closed by `(hexS Y X S)⁻¹`; `assocInvNat` frames.
The letterwise mirror of CR's `slideWhiskerLeftHexR S X h`. -/
def slideRWhiskerRightHexS (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ≅
      assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat h (𝟙 X) (𝟙 S)).symm (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ≪⊗≫
    whiskerLeftIso (h ⊗ₘ (𝟙 X ⊗ₘ 𝟙 S)) (hexS Y' X S) ≪⊗≫
    whiskerRightIso (whiskerNatLeft h (braidNat (𝟙 X) (𝟙 S))) (assocInv Y' S X ≫ (braid Y' S ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (𝟙 Y ⊗ₘ braid X S) (whiskerRightIso (assocInvNat h (𝟙 S) (𝟙 X)) (braid Y' S ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ braid X S) ≫ assocInv Y S X) (whiskerNatRight (braidNat h (𝟙 S)) (𝟙 X)) ≪⊗≫
    whiskerRightIso (hexS Y X S).symm ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ≪⊗≫
    whiskerLeftIso (assocInv Y X S ≫ braid (Y ⊗ X) S) (assocInvNat (𝟙 S) h (𝟙 X)).symm ≪⊗≫
    Iso.refl _

/-- The brick `braid_slideR_whiskerRight_eq_hexS` (BrickSlideRightStrand) as an equality of isomorphisms (mirror of `slideWhiskerLeft_framed_eq`). -/
theorem slideRWhiskerRight_framed_eq (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Y X S) (whiskerRightIso (braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)) (assocInv S Y' X)) ≪⊗≫
      Iso.refl _ : assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ≅
      assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) =
      slideRWhiskerRightHexS S X h := by
  ext
  simp only [slideRWhiskerRightHexS, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact braid_slideR_whiskerRight_eq_hexS S X h

/-- The frame-free elementarised slide of the right strand `S` across `h ⊗ X`: the counit-shaped `(assocUnit Y X S).symm : a ⊙ a• ≅ 𝟙` and the unit-shaped
`(assocCounit S Y' X).symm : 𝟙 ≅ a• ⊙ a` create the brick's frame, `slideRWhiskerRightHexS` acts, the frame is removed (mirror of `slideWhiskerLeftFree`). -/
def slideRWhiskerRightFree (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≅ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit Y X S) (((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S) ≪⊗≫
    whiskerLeftIso (assoc Y X S ≫ assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S) ((assocCounit S Y' X).symm) ≪⊗≫
    whiskerLeftIso (assoc Y X S) (whiskerRightIso (slideRWhiskerRightHexS S X h) (assoc S Y' X)) ≪⊗≫
    whiskerLeftIso (assoc Y X S ≫ assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X))) (assocCounit S Y' X) ≪⊗≫
    whiskerRightIso ((assocUnit Y X S).symm) (braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- **The whisker-right slide of a right strand, frame-free** (mirror of `braidNat_whiskerLeft_eq_free`). -/
theorem braidNatR_whiskerRight_eq_free (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    braidNat (h ⊗ₘ 𝟙 X) (𝟙 S) = slideRWhiskerRightFree S X h := by
  unfold slideRWhiskerRightFree
  rw [← slideRWhiskerRight_framed_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  conv_lhs => rw [whiskerLeft_conj_counit_eq ((assocUnit Y X S).symm) (braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom, whiskerRight_conj_unit_eq ((assocCounit S Y' X).symm) (braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom]
  simp only [Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- The right-hand side of `braid_slideR_whiskerLeft_eq_hexS S g Z` as an isomorphism (mirror of `slideWhiskerRightHexR S g Z`). -/
def slideRWhiskerLeftHexS (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ≅
      assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 Z) g (𝟙 S)).symm (braid (Z ⊗ X') S ≫ assocInv S Z X') ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 S)) (hexS Z X' S) ≪⊗≫
    whiskerRightIso (whiskerNatLeft (𝟙 Z) (braidNat g (𝟙 S))) (assocInv Z S X' ≫ (braid Z S ⊗ₘ 𝟙 X')) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ braid X S) (whiskerRightIso (assocInvNat (𝟙 Z) (𝟙 S) g) (braid Z S ⊗ₘ 𝟙 X')) ≪⊗≫
    whiskerLeftIso ((𝟙 Z ⊗ₘ braid X S) ≫ assocInv Z S X) (whiskerNatRight (braidNat (𝟙 Z) (𝟙 S)) g) ≪⊗≫
    whiskerRightIso (hexS Z X S).symm ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ≪⊗≫
    whiskerLeftIso (assocInv Z X S ≫ braid (Z ⊗ X) S) (assocInvNat (𝟙 S) (𝟙 Z) g).symm ≪⊗≫
    Iso.refl _

/-- The brick `braid_slideR_whiskerLeft_eq_hexS` (BrickSlideRightStrand) as an equality of isomorphisms (mirror of `slideWhiskerRight_framed_eq`). -/
theorem slideRWhiskerLeft_framed_eq (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Z X S) (whiskerRightIso (braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)) (assocInv S Z X')) ≪⊗≫
      Iso.refl _ : assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ≅
      assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') =
      slideRWhiskerLeftHexS S g Z := by
  ext
  simp only [slideRWhiskerLeftHexS, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact braid_slideR_whiskerLeft_eq_hexS S g Z

/-- The frame-free elementarised slide of the right strand `S` across `Z ⊗ g` (mirror of `slideWhiskerRightFree`). -/
def slideRWhiskerLeftFree (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≅ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit Z X S) (((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S) ≪⊗≫
    whiskerLeftIso (assoc Z X S ≫ assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S) ((assocCounit S Z X').symm) ≪⊗≫
    whiskerLeftIso (assoc Z X S) (whiskerRightIso (slideRWhiskerLeftHexS S g Z) (assoc S Z X')) ≪⊗≫
    whiskerLeftIso (assoc Z X S ≫ assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g))) (assocCounit S Z X') ≪⊗≫
    whiskerRightIso ((assocUnit Z X S).symm) (braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g))) ≪⊗≫
    Iso.refl _

/-- **The whisker-left slide of a right strand, frame-free** (mirror of `braidNat_whiskerRight_eq_free`). -/
theorem braidNatR_whiskerLeft_eq_free (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    braidNat (𝟙 Z ⊗ₘ g) (𝟙 S) = slideRWhiskerLeftFree S g Z := by
  unfold slideRWhiskerLeftFree
  rw [← slideRWhiskerLeft_framed_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  conv_lhs => rw [whiskerLeft_conj_counit_eq ((assocUnit Z X S).symm) (braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom, whiskerRight_conj_unit_eq ((assocCounit S Z X').symm) (braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom]
  simp only [Iso.symm_hom, Iso.symm_inv]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

