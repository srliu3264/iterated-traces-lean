import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker

/-!
# Region 6f₅ak: the un-kill of the `P'`-side as three counits

Toolkit module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB2, 2026-12-02; Stage 3, HEAD block, the normal form of the
`P'`-side, Region6f5a), generic in the letters; the twin of Region6f4ck (`syllepsisHexSStrandsWR_eq_three`, the kill of `Λ_R`). The cell
`syllepsisHexRStrandsW W X Y Z` of `cyclicShiftRCoreSuffixA` is a nested counit (`compCounit₂`) on six letters under `W ⊗ −`; the normal
form of the `P'`-side moves its two syllepses separately, so it is split here into its three counits, each whiskered into the six-letter
word: `ν_{X,Z}` under `W ⊗ (Y ⊗ −)` on the two middle letters, the counit of `W ⊗ a•_{Y,X,Z}` (the inverse unit of `a_{Y,X,Z}` under `W ⊗ −`)
on the letters around them, `ν_{X,Y}` under `W ⊗ (− ⊗ Z)` on the two outer letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The cell `syllepsisHexRStrandsW W X Y Z` is its three counits in sequence: `ν_{X,Z}` under `W ⊗ (Y ⊗ −)`, the inverse unit of
`a_{Y,X,Z}` under `W ⊗ −`, `ν_{X,Y}` under `W ⊗ (− ⊗ Z)`. -/
theorem syllepsisHexRStrandsW_eq_three (W X Y Z : B) :
    syllepsisHexRStrandsW W X Y Z =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z))
          (whiskerRightIso (whiskerLeftEquivCounit W (whiskerLeftEquivCounit Y (syllepsis X Z)))
            ((𝟙 W ⊗ₘ assocInv Y X Z) ≫ (𝟙 W ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z)))) ≪⊗≫
        whiskerLeftIso (𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z))
          (whiskerRightIso (whiskerLeftEquivCounit W (assocUnit Y X Z).symm) (𝟙 W ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z))) ≪⊗≫
        whiskerLeftEquivCounit W (whiskerRightEquivCounit (syllepsis X Y) Z) ≪⊗≫
        Iso.refl _ :
        ((𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z))) ≫
          ((𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ (𝟙 W ⊗ₘ assocInv Y X Z) ≫ (𝟙 W ⊗ₘ (braid Y X ⊗ₘ 𝟙 Z))) ≅ 𝟙 (W ⊗ ((X ⊗ Y) ⊗ Z))) := by
  unfold syllepsisHexRStrandsW compCounit₂
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
