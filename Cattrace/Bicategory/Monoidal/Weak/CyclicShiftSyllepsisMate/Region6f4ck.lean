import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5wR

/-!
# Region 6f₄ck: the kill of `Λ_R` as three counits

Toolkit module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4c, the rewrites of the
normal form of `Λ_R`), generic in the letters. The kill `syllepsisHexSStrandsWR X Y Z W` of `cyclicShiftKillLRest` is a nested counit
(`compCounit₂`) on six letters under `− ⊗ W`; the rewrites A1–A7 move its two syllepses separately, so it is split here into its three
counits, each whiskered into the six-letter word: `ν_{X,Z}` under `(− ⊗ Y) ⊗ W` on the two middle letters, the counit of `a_{X,Z,Y} ⊗ W`
on the letters around them, `ν_{Y,Z}` under `(X ⊗ −) ⊗ W` on the two outer letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The kill `syllepsisHexSStrandsWR X Y Z W` is its three counits in sequence: `ν_{X,Z}` under `(− ⊗ Y) ⊗ W`, the counit of
`a_{X,Z,Y} ⊗ W`, `ν_{Y,Z}` under `(X ⊗ −) ⊗ W`. -/
theorem syllepsisHexSStrandsWR_eq_three (X Y Z W : B) :
    syllepsisHexSStrandsWR X Y Z W =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W))
          (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis X Z) Y) W)
            ((assoc X Z Y ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W))) ≪⊗≫
        whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W)
          (whiskerRightIso (whiskerRightEquivCounit (assocCounit X Z Y) W) ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W)) ≪⊗≫
        whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) W ≪⊗≫
        Iso.refl _ :
        (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ≫
          (((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc X Z Y ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 W)) ≅ 𝟙 ((X ⊗ (Y ⊗ Z)) ⊗ W)) := by
  unfold syllepsisHexSStrandsWR compCounit₂
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
