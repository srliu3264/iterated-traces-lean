import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b8h

/-!
# Region 6f₄b₁₀a: the slide block in normal form up to its last associator slide

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`),
generic in the letters `X Y Z W := S R S' R'`. `slideHexSMidNFHead` is the slide block with its four boundaries in normal form, up to the
head of the last associator slide: the opening `O` (`slideC1Head`), the boundary c1 | c4, the first Yang–Baxter, the boundaries c4 | c5 and
c5 | c6, the second Yang–Baxter, the boundary c6 | c7. `slideHexSMidFlat_eq_head_tail`: the slide block is this head followed by the tail of
the last associator slide (`slideC7Tail`), which meets `Y₄` (Region6f4b₉).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The slide block with its four boundaries in normal form, up to the head of the last associator slide. -/
def slideHexSMidNFHead (X Y Z W : B) : (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
    assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫ slideC1Head X Y Z W ≪⊗≫ slideBnd14NF X Y Z W ≪⊗≫ slideC4Yb X Y Z W ≪⊗≫ slideBnd45NF X Y Z W ≪⊗≫
    slideBnd56NF X Y Z W ≪⊗≫ slideC6Yb X Y Z W ≪⊗≫ slideBnd67NF X Y Z W ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The slide block is its normal-form head followed by the tail of the last associator slide. -/
theorem slideHexSMidFlat_eq_head_tail (X Y Z W : B) : slideHexSMidFlat X Y Z W =
    (Iso.refl _ ≪⊗≫ slideHexSMidNFHead X Y Z W ≪⊗≫ slideC7Tail X Y Z W ≪⊗≫ Iso.refl _ :
      ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ hexSTgt Y Z W) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ≫ braid X (W ⊗ (Y ⊗ Z)) ≅
      braid X ((Y ⊗ Z) ⊗ W) ≫ ((assoc Y Z W ⊗ₘ 𝟙 X) ≫ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X)) ≫
        (assoc W Y Z ⊗ₘ 𝟙 X))) := by
  rw [slideHexSMidFlat_regroup₄, slideBnd14_eq_NF, slideBnd45_eq_NF, slideBnd56_eq_NF, slideBnd67_eq_NF]
  unfold slideHexSMidNFHead
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
