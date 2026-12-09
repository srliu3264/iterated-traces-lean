import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerLeft
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2

/-!
# Region 6f, Θ-half, Stage 3, part 20a — the whisker-slide bricks as isomorphisms, framed and frame-free

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.6.P0, `CR_cs/P0_THETA_REGIONS.md` §1 "normal form",
fit issue F2/F4 handled inside the regions). LA's bricks `braid_slide_whiskerLeft_eq_hexR` / `braid_slide_whiskerRight_eq_hexR` (BrickSlideWhiskerLeft/Right)
elementarise the slide of a strand `S` across a whiskered letter `X ⊗ h` / `g ⊗ Z` — the cells of the Θ-chains' `cyclicShiftSlideZMid`/`cyclicShiftSlideVMid`
(`braidNat (𝟙 R) (𝟙 S ⊗ₘ braid R' S')`, `braidNat (𝟙 R) (braid S S' ⊗ₘ 𝟙 R')`, …) — but in the frame `assoc S X Y ◁ (− ▷ assoc X Y' S)`, which the chains do not
have. This module gives (i) the bricks' two sides as isomorphisms (`slideWhiskerLeftHexR`, `slideWhiskerRightHexR`) with the bricks as equalities of isomorphisms
(`slideWhiskerLeft_framed_eq`, `slideWhiskerRight_framed_eq`), and (ii) the FRAME-FREE forms `braidNat (𝟙 S) (𝟙 X ⊗ₘ h) = slideWhiskerLeftFree S X h` and
`braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z) = slideWhiskerRightFree S g Z`, where the frame is created by the counit `assocCounit S X Y` and the unit `assocUnit X Y' S` of
`a ⊣ a•` around the brick and removed again — the two conjugations are the generic `whiskerLeft_conj_counit_eq` (ThreeBlockCells/SlotMateKit2) and its right
twin `whiskerRight_conj_unit_eq` (here), both `whisker_exchange` + a unitor. These are the forms in which the Θ regions (and the mirror) rewrite the letter slides;
`braidNat_snd_eq_viaBreen` then turns the bare slide `braidNat (𝟙 S) h` inside into the Yang–Baxter cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

section Generic
variable {C : Type u} [Bicategory.{w, v} C]

/-- The right twin of `whiskerLeft_conj_counit_eq`: a 2-cell `θ : F ⟶ G` equals its conjugate by a unit `η : 𝟙 b ≅ e ≫ e'` inserted at the end
(`whisker_exchange` and the right unitor). -/
theorem whiskerRight_conj_unit_eq {a b c : C} {e : b ⟶ c} {e' : c ⟶ b} (η : 𝟙 b ≅ e ≫ e') {F G : a ⟶ b} (θ : F ⟶ G) :
    θ = (ρ_ F).inv ≫ F ◁ η.hom ≫ θ ▷ (e ≫ e') ≫ G ◁ η.inv ≫ (ρ_ G).hom := by
  rw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The right-hand side of `braid_slide_whiskerLeft_eq_hexR S X h` as an isomorphism: `b_{S,X⊗Y}` opened by `hexR S X Y'`, the far move of `b_{S,X}` with `h`
(`whiskerNatRight (braidNat (𝟙 S) (𝟙 X)) h`), the bare slide `braidNat (𝟙 S) h` under `X ⊗ −`, closed by `(hexR S X Y)⁻¹`; `assocNat` frames. -/
def slideWhiskerLeftHexR (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ≅
      assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S) (𝟙 X) h).symm (braid S (X ⊗ Y') ≫ assoc X Y' S) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ 𝟙 X) ⊗ₘ h) (hexR S X Y') ≪⊗≫
    whiskerRightIso (whiskerNatRight (braidNat (𝟙 S) (𝟙 X)) h) (assoc X S Y' ≫ (𝟙 X ⊗ₘ braid S Y')) ≪⊗≫
    whiskerLeftIso (braid S X ⊗ₘ 𝟙 Y) (whiskerRightIso (assocNat (𝟙 X) (𝟙 S) h) (𝟙 X ⊗ₘ braid S Y')) ≪⊗≫
    whiskerLeftIso ((braid S X ⊗ₘ 𝟙 Y) ≫ assoc X S Y) (whiskerNatLeft (𝟙 X) (braidNat (𝟙 S) h)) ≪⊗≫
    whiskerRightIso (hexR S X Y).symm (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (assoc S X Y ≫ braid S (X ⊗ Y)) (assocNat (𝟙 X) h (𝟙 S)).symm ≪⊗≫
    Iso.refl _

/-- LA's brick `braid_slide_whiskerLeft_eq_hexR` as an equality of isomorphisms. -/
theorem slideWhiskerLeft_framed_eq (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S X Y) (whiskerRightIso (braidNat (𝟙 S) (𝟙 X ⊗ₘ h)) (assoc X Y' S)) ≪⊗≫ Iso.refl _ :
      assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ≅
        assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) = slideWhiskerLeftHexR S X h := by
  ext
  simp only [slideWhiskerLeftHexR, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact braid_slide_whiskerLeft_eq_hexR S X h

/-- The frame-free elementarised slide of `S` across `X ⊗ h`: the counit `assocCounit S X Y` and the unit `assocUnit X Y' S` create the brick's frame,
`slideWhiskerLeftHexR` acts, the frame is removed. -/
def slideWhiskerLeftFree (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≅ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit S X Y).symm ((𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y')) ≪⊗≫
    whiskerLeftIso (assocInv S X Y ≫ assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y')) (assocUnit X Y' S) ≪⊗≫
    whiskerLeftIso (assocInv S X Y) (whiskerRightIso (slideWhiskerLeftHexR S X h) (assocInv X Y' S)) ≪⊗≫
    whiskerLeftIso (assocInv S X Y ≫ assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S)) (assocUnit X Y' S).symm ≪⊗≫
    whiskerRightIso (assocCounit S X Y) (braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- **The whisker-left slide, frame-free.** -/
theorem braidNat_whiskerLeft_eq_free (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    braidNat (𝟙 S) (𝟙 X ⊗ₘ h) = slideWhiskerLeftFree S X h := by
  unfold slideWhiskerLeftFree
  rw [← slideWhiskerLeft_framed_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  conv_lhs => rw [whiskerLeft_conj_counit_eq (assocCounit S X Y) (braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom,
    whiskerRight_conj_unit_eq (assocUnit X Y' S) (braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom]
  bicategory

/-- The right-hand side of `braid_slide_whiskerRight_eq_hexR S g Z` as an isomorphism. -/
def slideWhiskerRightHexR (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ≅
      assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S) g (𝟙 Z)).symm (braid S (X' ⊗ Z) ≫ assoc X' Z S) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ g) ⊗ₘ 𝟙 Z) (hexR S X' Z) ≪⊗≫
    whiskerRightIso (whiskerNatRight (braidNat (𝟙 S) g) (𝟙 Z)) (assoc X' S Z ≫ (𝟙 X' ⊗ₘ braid S Z)) ≪⊗≫
    whiskerLeftIso (braid S X ⊗ₘ 𝟙 Z) (whiskerRightIso (assocNat g (𝟙 S) (𝟙 Z)) (𝟙 X' ⊗ₘ braid S Z)) ≪⊗≫
    whiskerLeftIso ((braid S X ⊗ₘ 𝟙 Z) ≫ assoc X S Z) (whiskerNatLeft g (braidNat (𝟙 S) (𝟙 Z))) ≪⊗≫
    whiskerRightIso (hexR S X Z).symm (g ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (assoc S X Z ≫ braid S (X ⊗ Z)) (assocNat g (𝟙 Z) (𝟙 S)).symm ≪⊗≫
    Iso.refl _

/-- LA's brick `braid_slide_whiskerRight_eq_hexR` as an equality of isomorphisms. -/
theorem slideWhiskerRight_framed_eq (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S X Z) (whiskerRightIso (braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)) (assoc X' Z S)) ≪⊗≫ Iso.refl _ :
      assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ≅
        assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S) = slideWhiskerRightHexR S g Z := by
  ext
  simp only [slideWhiskerRightHexR, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact braid_slide_whiskerRight_eq_hexR S g Z

/-- The frame-free elementarised slide of `S` across `g ⊗ Z`. -/
def slideWhiskerRightFree (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≅ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit S X Z).symm ((𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assocInv S X Z ≫ assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z)) (assocUnit X' Z S) ≪⊗≫
    whiskerLeftIso (assocInv S X Z) (whiskerRightIso (slideWhiskerRightHexR S g Z) (assocInv X' Z S)) ≪⊗≫
    whiskerLeftIso (assocInv S X Z ≫ assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S)) (assocUnit X' Z S).symm ≪⊗≫
    whiskerRightIso (assocCounit S X Z) (braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- **The whisker-right slide, frame-free.** -/
theorem braidNat_whiskerRight_eq_free (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z) = slideWhiskerRightFree S g Z := by
  unfold slideWhiskerRightFree
  rw [← slideWhiskerRight_framed_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  conv_lhs => rw [whiskerLeft_conj_counit_eq (assocCounit S X Z) (braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)).hom,
    whiskerRight_conj_unit_eq (assocUnit X' Z S) (braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)).hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
