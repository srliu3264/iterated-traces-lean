import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fR

/-!
# Region 6f₄f-B: Frame B as two whiskered blocks

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; item (C) `reduce₅_eq_red`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Frame B is the E block on letters 4–10 followed by the pentagon block on letters 1–5. -/
theorem redFrame₅B_eq_blocks (R R' S S' : B) :
    cyclicShiftRedFrame₅B R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftRed₅EBlock R R' S S') (assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
        whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (cyclicShiftRed₅PentBlock R R' S S') ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftRedFrame₅B, cyclicShiftRed₅EBlock, cyclicShiftRed₅PentBlock, bicategoricalIsoComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
