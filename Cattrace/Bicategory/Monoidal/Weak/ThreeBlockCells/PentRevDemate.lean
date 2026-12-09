import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# `pentRev` de-mated (brick L1 of `pentRev_associahedron`, node lem_pentrev_associahedron; statement FROZEN 2026-11-15 by G3 hand UE)

The demate relation of the plan (lean/.sandbox/G3/pentrev_UE/PLAN.md §1): for `θ° : Q• ⟶ P•` and `θ' : P ⟶ Q` between an a-word and its
adjoint inverse, `Dm(θ°, θ')` is `P ◁ θ° ⊗≫ ηP⁻¹ = θ' ▷ Q• ⊗≫ ηQ⁻¹`, with `ηP` the right-nested `compUnit₂` of the letters' units. Here
`θ° = pentRev X Y Z W` (Weak/Basic l.215, `α⁻¹ ≪≫ fullMate (compCounit₂ …) (compUnit₂ …) (pentagonator X Y Z W)`) and `θ' = π⁻¹`:
the one lemma whose five instances are the pentRev faces f3°, f5°, g2°, g4° of the stub and the inner cell of f2°/g1°.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`pentRev` is the demate of `π⁻¹`.** `G ◁ pentRev ⊗≫ ηG⁻¹ = π⁻¹ ▷ F• ⊗≫ ηF⁻¹` for `F = (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W})`,
`G = a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}`, the units of the words the right-nested `compUnit₂` of the letters' units. Proof: `fullMate_whiskerLeft_demate`
(SortBotLevelsCoevUnitTensorPentMirrorAxiom, generic) at `pentRev`'s `fullMate`, with the left triangle of `F` from `compUnit₂_left_triangle` (twice),
`whiskerRightEquiv_left_triangle`, `whiskerLeftEquiv_left_triangle` (SlotUnitForms/Syllepsis) and `assocUnit_assocCounit_left` (AssocEquivTriangles);
the `α⁻¹` of `pentRev` and the bracketing of `F•` are the `⊗≫` glue. Statement FROZEN; proof by UE. -/
theorem pentRev_demate (X Y Z W : B) :
    (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁ (pentRev X Y Z W).hom ⊗≫
        (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).inv =
      (pentagonator X Y Z W).inv ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))).inv := by
  -- the left triangle of the source triple `F = (a ⊗ U_W) ⊙ a ⊙ (U_X ⊗ a)`, letter by letter
  have tri₁ := whiskerRightEquiv_left_triangle (assocUnit X Y Z) (assocCounit X Y Z) (assocUnit_assocCounit_left X Y Z) W
  have tri₃ := whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W) (assocUnit_assocCounit_left Y Z W)
  have tri₂ := compUnit₂_left_triangle (assocUnit X (Y ⊗ Z) W) (assocCounit X (Y ⊗ Z) W)
    (whiskerLeftEquivUnit X (assocUnit Y Z W)) (whiskerLeftEquivCounit X (assocCounit Y Z W))
    (assocUnit_assocCounit_left X (Y ⊗ Z) W) tri₃
  have triF := compUnit₂_left_triangle (whiskerRightEquivUnit (assocUnit X Y Z) W)
    (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))
    (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))) tri₁ tri₂
  -- the full mate de-mated on the left along `G`
  have key := fullMate_whiskerLeft_demate
    (compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) W)
      (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))))
    (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
      (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W))))
    (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))) triF (pentagonator X Y Z W)
  calc _ = (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁
          (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (assocInv X (Y ⊗ Z) W) (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫
        ((assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁
            (fullMate
              (compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) W)
                (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))))
              (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))) (pentagonator X Y Z W)).hom ≫
          (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).inv) := by
        simp only [pentRev, Iso.trans_hom, Iso.symm_hom]
        bicategory
    _ = (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ◁
          (α_ (𝟙 X ⊗ₘ assocInv Y Z W) (assocInv X (Y ⊗ Z) W) (assocInv X Y Z ⊗ₘ 𝟙 W)).inv ≫
        ((pentagonator X Y Z W).inv ▷ (((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫
          (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
            (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))).inv) := by
        rw [key]
    _ = _ := by bicategory

end Cattrace.MonoidalBicategory
