import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.TriangleKitLean

/-!
# Region 6f₄b₉k: a frame mate for the boundary between the slide block and `Y₄`

Toolkit module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of
`Λ_R`), generic in a monoidal bicategory. At the end of the slide block the last associator slide removes its own pair
`(a• ⊗ W) (a ⊗ W)` next to a letter `a ⊗ W` of the surrounding word; for the closing hexagon of the slide to meet the opening hexagon of
the kill, the removal must take the word's letter instead:
* `whiskerRightEquivUnit_inv_whiskerRight_eq`: the zigzag of `a ⊗ W ⊣ a• ⊗ W` as a rewrite — the unit inverse removing
  `(a ⊗ W) (a• ⊗ W)` before a trailing `a ⊗ W` is the counit removing `(a• ⊗ W) (a ⊗ W)` after a leading `a ⊗ W` (the whiskered twin of
  `assocUnit_inv_whiskerRight_eq`, BrickSlideBoundaryRAiK).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The zigzag of `a ⊗ W ⊣ a• ⊗ W` as a rewrite: the unit inverse removing `(a ⊗ W) (a• ⊗ W)` before a trailing `a ⊗ W` is the counit
removing `(a• ⊗ W) (a ⊗ W)` after a leading `a ⊗ W`. -/
theorem whiskerRightEquivUnit_inv_whiskerRight_eq (X Y Z W : B) :
    (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W) =
      (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ≫
        (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫ (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv := by
  have zig := zigzag_inv_of_left_triangle (whiskerRightEquivUnit (assocUnit X Y Z) W) (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (whiskerRightEquiv_assoc_left_triangle X Y Z W)
  rw [← zig]; simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

end Cattrace.MonoidalBicategory
