import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWord
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells

/-!
# BRK-T on words: the two ends of the interface in terms of the generic openings

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md` §3,
step 3 "the closing before the first slide is that of `triangleSlideOpenSrc⁻¹`, the opening after the last that of `triangleSlideOpenTgt`").
CS's interface (`BrickTetrahedronWord`) opens the two block crossings of BRK-T by `hexRVar₁` and its transports; the slide cells of
`BrickStrandSlideCells` are stated between the generic openings `strandBlockOpenL X P Q T` (of `b_{X,(P⊗Q)⊗T}`) and `strandBlockOpenR X P Q T`
(of `b_{X,P⊗(Q⊗T)}`), which are these same two cells. So `triangleSlideOpenSrc X Y Z W` is the unfusion of the six letters of `X ⊗ f` followed by
`strandBlockOpenL X W Z Y` under them, and `triangleSlideOpenTgt X Y Z W` is `strandBlockOpenR X Y Z W` before `g ⊗ X` followed by the unfusion of the
six letters of `g ⊗ X` under the nine letters. Proof (both): unfold; the two sides are `≪⊗≫`-chains of the same cells in the same order
(coherence). Binder `[SymmetricMonoidalBicategoryWeak B]` (the interface's). Mirror (BB): the mirror ends.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The source end of BRK-T on words: the six letters of `X ⊗ f` unfused, then the generic opening `strandBlockOpenL X W Z Y` of `b_{X,(W⊗Z)⊗Y}`. -/
theorem triangleSlideOpenSrc_eq (X Y Z W : B) :
    triangleSlideOpenSrc X Y Z W =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y)).symm
          (braid X ((W ⊗ Z) ⊗ Y)) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)))
          (strandBlockOpenL X W Z Y) ≪⊗≫
        Iso.refl _ := by
  unfold triangleSlideOpenSrc strandBlockOpenL
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

/-- The target end of BRK-T on words: the generic opening `strandBlockOpenR X Y Z W` of `b_{X,Y⊗(Z⊗W)}`, then the six letters of `g ⊗ X` unfused. -/
theorem triangleSlideOpenTgt_eq (X Y Z W : B) :
    triangleSlideOpenTgt X Y Z W =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (strandBlockOpenR X Y Z W)
          ((((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X)) ≪⊗≫
        whiskerLeftIso (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X)
          (tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).symm ≪⊗≫
        Iso.refl _ := by
  unfold triangleSlideOpenTgt strandBlockOpenR
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
