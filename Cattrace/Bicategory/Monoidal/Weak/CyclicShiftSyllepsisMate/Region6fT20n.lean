import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT9
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocFree
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20j
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# Region 6f, Θ-half, Stage 3, part 20n — H3b: the merge `hexR R (S⊗R') S'` of `cyclicShiftThetaLCoreL3` against its split in BRK-A

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` §1 H3). On the segment
`assocInv R (S⊗R') S' ≫ (braid R (S⊗R') ⊗ U) ≫ assoc (S⊗R') R S' ≫ (U ⊗ braid R S') ≫ assocInv (S⊗R') S' R ≫ (assoc S R' S' ⊗ U)`, the head's
`cyclicShiftThetaLCoreL3` (which merges `braid R (S⊗R')` and `braid R S'` into `braid R ((S⊗R')⊗S')` by `hexR R (S⊗R') S'`⁻¹) is followed by the
associator slide in LA's frame-free BRK-A form `slideAssocFree R S R' S'`, whose second face splits `braid R ((S⊗R')⊗S')` again by `hexR R (S⊗R') S'`.
The two cancel, as do the counit `assocCounit R (S⊗R') S'` of `LCoreL3` and its inverse opening `slideAssocFree`; the unit `(assocUnit (S⊗R') S' R)⁻¹`
of `LCoreL3`, the unit insertions of `slideAssocFree` and the pentagonator `π_{S,R',S',R}` (first face) combine, by the triangle identity of the
associator equivalence, into one frame `cyclicShiftThetaH3PentFrame : assocInv (S⊗R') S' R ≫ (assoc S R' S' ⊗ U) ≅ assoc S R' (S'⊗R) ≫ (U ⊗ assocInv R' S' R) ≫
assocInv S (R'⊗S') R` on the suffix. Result: `thetaL3Slide_eq : whiskerRightIso LCoreL3 aR ≪≫ slideAssocFree R S R' S' = cyclicShiftThetaL3Slide`,
the latter being the insertion of `(assocInv R S R' ⊗ U) ≫ (assoc R S R' ⊗ U)` after `assocInv R (S⊗R') S'`, the frame, and BRK-A's faces 3–11 with
`slideAssocFree`'s closing units. Generic: `slideAssocHexR_split`, `slideAssocFree_split` (cuts of LA's chains), `assoc_whiskerLeft_counit_whiskerRight_eq`
(the triangle identity in whiskered form).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Faces 1–2 of `slideAssocHexR`: the pentagonator `π_{Y,Z,W,X}` and the block opening `hexR X (Y⊗Z) W`. -/
def slideAssocHexRHead (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≅
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W ≫ (𝟙 (Y ⊗ Z) ⊗ₘ braid X W) ≫ assoc Y Z (W ⊗ X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W)) (pentagonator Y Z W X) ≪⊗≫
    whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 W) (whiskerRightIso (hexR X (Y ⊗ Z) W) (assoc Y Z (W ⊗ X))) ≪⊗≫
    Iso.refl _

/-- Faces 3–11 of `slideAssocHexR`. -/
def slideAssocHexRTail (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W ≫ (𝟙 (Y ⊗ Z) ⊗ₘ braid X W) ≫ assoc Y Z (W ⊗ X) ≅
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W)
      (whiskerRightIso (tensorIdLeft Y Z (braid X W)).symm (assoc Y Z (W ⊗ X)) ≪≫ assocNat (𝟙 Y) (𝟙 Z) (braid X W)) ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W))
      (whiskerRightIso (pentagonator Y Z X W).symm (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexR X Y Z) W) (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W))
      (whiskerRightIso (assocNat (𝟙 Y) (braid X Z) (𝟙 W)) ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ≪⊗≫
    whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W) (tensorLeftIso₃₃ Y (hexR X Z W)).symm ≪⊗≫
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)
      (whiskerRightIso (pentagonator Y X Z W) ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ≪⊗≫
    whiskerRightIso (assocNat (braid X Y) (𝟙 Z) (𝟙 W) ≪≫ whiskerLeftIso (assoc (X ⊗ Y) Z W) (tensorIdRight (braid X Y) Z W))
      (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    whiskerLeftIso (assoc (X ⊗ Y) Z W) (whiskerRightIso (hexR X Y (Z ⊗ W)).symm (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    whiskerRightIso (pentagonator X Y Z W).symm (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem slideAssocHexR_split (X Y Z W : B) :
    slideAssocHexR X Y Z W = slideAssocHexRHead X Y Z W ≪≫ slideAssocHexRTail X Y Z W := by
  unfold slideAssocHexR slideAssocHexRHead slideAssocHexRTail
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The opening units of `slideAssocFree`. -/
def slideAssocFreePre (X Y Z W : B) :
    braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≅
      assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit X (Y ⊗ Z) W).symm (braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W).symm (assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X)) (assocUnit Y (Z ⊗ W) X) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X)
      (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit Z W X)) (assocInv Y (Z ⊗ W) X)) ≪⊗≫
    Iso.refl _

/-- The closing units of `slideAssocFree`. -/
def slideAssocFreePost (X Y Z W : B) :
    assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≅
      (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X)
      (whiskerRightIso (whiskerLeftEquivUnit Y (assocUnit Z W X)).symm (assocInv Y (Z ⊗ W) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) (assocUnit Y (Z ⊗ W) X).symm ≪⊗≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)))) ≪⊗≫
    whiskerRightIso (assocCounit X (Y ⊗ Z) W) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem slideAssocFree_split (X Y Z W : B) :
    slideAssocFree X Y Z W =
      slideAssocFreePre X Y Z W ≪⊗≫
        whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))
          (whiskerRightIso (slideAssocHexR X Y Z W) ((𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X)) ≪⊗≫
        slideAssocFreePost X Y Z W := by
  unfold slideAssocFree slideAssocFreePre slideAssocFreePost
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The triangle identity of the associator equivalence, solved for `assoc ◁ ε`. -/
theorem assoc_whiskerLeft_counit_eq (X Y Z : B) :
    assoc X Y Z ◁ (assocCounit X Y Z).hom =
      (α_ _ _ _).inv ≫ (assocUnit X Y Z).inv ▷ assoc X Y Z ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [← assocUnit_assocCounit_left X Y Z]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- The triangle identity in whiskered form: the counit under `assoc X Y Z ◁ −` and over `− ▷ W` is the inverse unit over `− ▷ (assoc X Y Z ≫ W)`. -/
theorem assoc_whiskerLeft_counit_whiskerRight_eq (X Y Z : B) {c : B} (W : X ⊗ (Y ⊗ Z) ⟶ c) :
    assoc X Y Z ◁ ((assocCounit X Y Z).hom ▷ W) =
      (𝟙 _ ⊗≫ (assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ W) ⊗≫ 𝟙 _ :
        assoc X Y Z ≫ (assocInv X Y Z ≫ assoc X Y Z) ≫ W ⟶ assoc X Y Z ≫ 𝟙 _ ≫ W) := by
  rw [whisker_assoc_symm, assoc_whiskerLeft_counit_eq]
  bicategory

/-- The frame Ψ' of H3b on the suffix: the units `assocUnit S (R'⊗S') R`, `U ⊗ assocUnit R' S' R`, the pentagonator `π_{S,R',S',R}` under
`assocInv (S⊗R') S' R`, and the counit `assocCounit (S⊗R') S' R`. -/
def cyclicShiftThetaH3PentFrame (R R' S S' : B) :
    assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') S' R) (whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- The core of Ψ': the units and the pentagonator on `(assoc S R' S' ⊗ U)` alone. -/
def cyclicShiftThetaH3PentCore (R R' S S' : B) :
    (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaH3PentFrame_eq_core (R R' S S' : B) :
    cyclicShiftThetaH3PentFrame R R' S S' =
      (whiskerLeftIso (assocInv (S ⊗ R') S' R) (cyclicShiftThetaH3PentCore R R' S S') ≪⊗≫
        whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫ Iso.refl _ :
        assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3PentFrame cyclicShiftThetaH3PentCore
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The zigzag of H3b: `LCoreL3`'s inverse unit on `assoc (S⊗R') S' R ≫ assocInv (S⊗R') S' R`, then the core. -/
def cyclicShiftThetaH3Zig (R R' S S' : B) :
    assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ R') S' R).symm ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaH3Zig_eq₁ (R R' S S' : B) :
    cyclicShiftThetaH3Zig R R' S S' =
      (Iso.refl _ ≪⊗≫
        (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (𝟙 _) (cyclicShiftThetaH3PentCore R R' S S')) ≪⊗≫
        Iso.refl _ : assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3Zig cyclicShiftThetaH3PentCore
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem thetaH3Zig_eq₂ (R R' S S' : B) :
    cyclicShiftThetaH3Zig R R' S S' =
      (Iso.refl _ ≪⊗≫
        (whiskerLeftIso (assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R) (cyclicShiftThetaH3PentCore R R' S S') ≪≫
          whiskerRightIso (assocUnit (S ⊗ R') S' R).symm (assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
        Iso.refl _ : assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  rw [thetaH3Zig_eq₁, ← whiskerIso_exchange_left_right]

/-- **The triangle step of H3b.** The zigzag is Ψ' under `assoc (S⊗R') S' R`. -/
theorem thetaH3Zig_eq_pentFrame (R R' S S' : B) :
    cyclicShiftThetaH3Zig R R' S S' = whiskerLeftIso (assoc (S ⊗ R') S' R) (cyclicShiftThetaH3PentFrame R R' S S') := by
  rw [thetaH3Zig_eq₂, thetaH3PentFrame_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp]
  rw [assoc_whiskerLeft_counit_whiskerRight_eq]
  bicategory

/-! ## The main chain of H3b -/

/-- P₁: `LCoreL3`'s three cells over `(assoc S R' S' ⊗ U)`, the opening units of `slideAssocFree`, BRK-A's faces 1–2. -/
def cyclicShiftThetaH3P₁ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocCounit R (S ⊗ R') S') (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R)) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (braid R ((S ⊗ R') ⊗ S')) (assocUnit (S ⊗ R') S' R).symm) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ R') S').symm (braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    Iso.refl _


/-- P₂: the unit `(assocUnit (S⊗R') S' R)⁻¹` exchanged before the counit `assocCounit R (S⊗R') S'`. -/
def cyclicShiftThetaH3P₂ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) ((assocUnit (S ⊗ R') S' R).symm)) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocCounit R (S ⊗ R') S') (braid R ((S ⊗ R') ⊗ S'))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ R') S').symm (braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    Iso.refl _


/-- P₃: the counit pair cancelled. -/
def cyclicShiftThetaH3P₃ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) ((assocUnit (S ⊗ R') S' R).symm)) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    Iso.refl _


/-- P₄: the insertion of `(assocInv R S R' ⊗ U) ≫ (assoc R S R' ⊗ U)` moved to the front. -/
def cyclicShiftThetaH3P₄ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((hexR R (S ⊗ R') S').symm) (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (whiskerRightIso ((assocUnit (S ⊗ R') S' R).symm) ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    Iso.refl _


/-- P₅: the unit, the unit insertions and the pentagonator gathered as the zigzag. -/
def cyclicShiftThetaH3P₅ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((hexR R (S ⊗ R') S').symm) (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (cyclicShiftThetaH3Zig R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    Iso.refl _


/-- P₆: the zigzag as Ψ' under `assoc (S⊗R') S' R`. -/
def cyclicShiftThetaH3P₆ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((hexR R (S ⊗ R') S').symm) (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (whiskerLeftIso (assoc (S ⊗ R') S' R) (cyclicShiftThetaH3PentFrame R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    Iso.refl _


/-- P₇: Ψ' exchanged before the merge; the merge meets the split. -/
def cyclicShiftThetaH3P₇ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (hexR R (S ⊗ R') S').symm (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪≫ whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    Iso.refl _


/-- P₈: the merge and the split cancelled. -/
def cyclicShiftThetaH3P₈ (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    Iso.refl _



/-- **H3b's result**: the segment chain without the `hexR R (S⊗R') S'` pair and the counit pair. -/
def cyclicShiftThetaL3Slide (R R' S S' : B) :
    (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ (𝟙 R ⊗ₘ assoc S R' S') ≫ braid R (S ⊗ (R' ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTail R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    slideAssocFreePost R S R' S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaL3Slide_eq₁ (R R' S S' : B) :
    whiskerRightIso (cyclicShiftThetaLCoreL3 R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ slideAssocFree R S R' S' =
      (cyclicShiftThetaH3P₁ R R' S S' ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTail R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ slideAssocFreePost R S R' S' ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ (𝟙 R ⊗ₘ assoc S R' S') ≫ braid R (S ⊗ (R' ⊗ S'))) := by
  rw [slideAssocFree_split, slideAssocHexR_split]
  unfold cyclicShiftThetaLCoreL3 slideAssocFreePre slideAssocHexRHead cyclicShiftThetaH3P₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
theorem thetaH3P₁_eq_a (R R' S S' : B) : cyclicShiftThetaH3P₁ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ (whiskerRightIso (assocCounit R (S ⊗ R') S') (braid R ((S ⊗ R') ⊗ S') ≫ (assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (𝟙 _) (whiskerLeftIso (braid R ((S ⊗ R') ⊗ S')) (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm ((assoc S R' S' ⊗ₘ 𝟙 R))))) ≪⊗≫ whiskerRightIso (assocCounit R (S ⊗ R') S').symm (braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
theorem thetaH3P₂_eq_a (R R' S S' : B) : cyclicShiftThetaH3P₂ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ assoc R (S ⊗ R') S') (whiskerLeftIso (braid R ((S ⊗ R') ⊗ S')) (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm ((assoc S R' S' ⊗ₘ 𝟙 R)))) ≪≫ whiskerRightIso (assocCounit R (S ⊗ R') S') (braid R ((S ⊗ R') ⊗ S') ≫ 𝟙 _ ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerRightIso (assocCounit R (S ⊗ R') S').symm (braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


theorem thetaH3P₁_eq₂ (R R' S S' : B) : cyclicShiftThetaH3P₁ R R' S S' = cyclicShiftThetaH3P₂ R R' S S' := by
  rw [thetaH3P₁_eq_a, thetaH3P₂_eq_a, ← whiskerIso_exchange_left_right]

set_option maxHeartbeats 1000000 in
theorem thetaH3P₂_eq_b (R R' S S' : B) : cyclicShiftThetaH3P₂ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) ((assocUnit (S ⊗ R') S' R).symm)) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ (whiskerRightIso (assocCounit R (S ⊗ R') S') (braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ whiskerRightIso (assocCounit R (S ⊗ R') S').symm (braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
theorem thetaH3P₃_eq_b (R R' S S' : B) : cyclicShiftThetaH3P₃ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) ((assocUnit (S ⊗ R') S' R).symm)) ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ (Iso.refl ((assocInv R (S ⊗ R') S' ≫ assoc R (S ⊗ R') S') ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S')
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


theorem thetaH3P₂_eq₃ (R R' S S' : B) : cyclicShiftThetaH3P₂ R R' S S' = cyclicShiftThetaH3P₃ R R' S S' := by
  rw [thetaH3P₂_eq_b, thetaH3P₃_eq_b, whiskerRightIso_self_symm]

set_option maxHeartbeats 1000000 in
theorem thetaH3P₃_eq_c (R R' S S' : B) : cyclicShiftThetaH3P₃ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerLeftIso (𝟙 _) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ whiskerLeftIso (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ Iso.refl _ : (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ 𝟙 _ ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ 𝟙 _ ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
theorem thetaH3P₄_eq_c (R R' S S' : B) : cyclicShiftThetaH3P₄ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫ whiskerLeftIso (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ Iso.refl _ : (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ 𝟙 _ ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (assocUnit S (R' ⊗ S') R) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S')) (pentagonator S R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


theorem thetaH3P₃_eq₄ (R R' S S' : B) : cyclicShiftThetaH3P₃ R R' S S' = cyclicShiftThetaH3P₄ R R' S S' := by
  rw [thetaH3P₃_eq_c, thetaH3P₄_eq_c, whiskerIso_exchange_left_right]

set_option maxHeartbeats 1000000 in
theorem thetaH3P₄_eq₅ (R R' S S' : B) : cyclicShiftThetaH3P₄ R R' S S' = cyclicShiftThetaH3P₅ R R' S S' := by
  unfold cyclicShiftThetaH3P₄ cyclicShiftThetaH3P₅ cyclicShiftThetaH3Zig
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


theorem thetaH3P₅_eq₆ (R R' S S' : B) : cyclicShiftThetaH3P₅ R R' S S' = cyclicShiftThetaH3P₆ R R' S S' := by
  unfold cyclicShiftThetaH3P₅ cyclicShiftThetaH3P₆
  rw [thetaH3Zig_eq_pentFrame]

set_option maxHeartbeats 1000000 in
theorem thetaH3P₆_eq_d (R R' S S' : B) : cyclicShiftThetaH3P₆ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (hexR R (S ⊗ R') S').symm (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (assoc R (S ⊗ R') S' ≫ braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R) (cyclicShiftThetaH3PentFrame R R' S S')) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


set_option maxHeartbeats 1000000 in
theorem thetaH3P₇_eq_d (R R' S S' : B) : cyclicShiftThetaH3P₇ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerLeftIso ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪≫ whiskerRightIso (hexR R (S ⊗ R') S').symm (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso (assoc R S R' ⊗ₘ 𝟙 S') (whiskerRightIso (hexR R (S ⊗ R') S') (assoc S R' (S' ⊗ R)))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


theorem thetaH3P₆_eq₇ (R R' S S' : B) : cyclicShiftThetaH3P₆ R R' S S' = cyclicShiftThetaH3P₇ R R' S S' := by
  rw [thetaH3P₆_eq_d, thetaH3P₇_eq_d, ← whiskerIso_exchange_left_right]

set_option maxHeartbeats 1000000 in
theorem thetaH3P₈_eq_e (R R' S S' : B) : cyclicShiftThetaH3P₈ R R' S S' = (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫ whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (Iso.refl (((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫ Iso.refl _ : (assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) := by
  unfold cyclicShiftThetaH3P₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


theorem thetaH3P₇_eq₈ (R R' S S' : B) : cyclicShiftThetaH3P₇ R R' S S' = cyclicShiftThetaH3P₈ R R' S S' := by
  rw [thetaH3P₈_eq_e]
  unfold cyclicShiftThetaH3P₇
  rw [whiskerRightIso_symm_self]

/-- **H3b.** -/
theorem thetaL3Slide_eq (R R' S S' : B) :
    whiskerRightIso (cyclicShiftThetaLCoreL3 R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R)) ≪≫ slideAssocFree R S R' S' = cyclicShiftThetaL3Slide R R' S S' := by
  rw [thetaL3Slide_eq₁, thetaH3P₁_eq₂, thetaH3P₂_eq₃, thetaH3P₃_eq₄, thetaH3P₄_eq₅, thetaH3P₅_eq₆, thetaH3P₆_eq₇, thetaH3P₇_eq₈]
  unfold cyclicShiftThetaH3P₈ cyclicShiftThetaL3Slide
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
