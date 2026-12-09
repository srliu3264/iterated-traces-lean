import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronNat
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronE

/-!
# BRK-T (passer form): the tetrahedron brick

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18; CS's `P0_M_B_REGIONS.md`, block B1.2; needed once, in the M-half's
(B) at `X = R`, `(Y,Z,W) = (S',S,R')`). (T-nat) with both squares in their elementarised forms (T-E), (T-E′): the strand `X` passing the triangle `(Y,Z,W)`
letter by letter (`[YBi(X;Z,W), YBi(X;Y,W), YBi(X;Y,Z)]` with far moves), then the triangle's flip `θ ⊗ U_X`, equals the flip `U_X ⊗ θ` first, then the passage in
the other order. Content: the 2-naturality axiom of the braiding; the E-forms are definitional rewrites. Binder `[SymmetricMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **BRK-T.** (T-nat) in E-forms. -/
theorem braidNat_triangle_naturality_E (X Y Z W : B) :
    (tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)).hom ▷ braid X ((W ⊗ Z) ⊗ Y) ≫ (triangleSlideE' X Y Z W).hom =
      (triangleSlideE X Y Z W).hom ≫ braid X (Y ⊗ (Z ⊗ W)) ◁ (tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X).hom := by
  rw [← braidNat_triangle_eq_E, ← braidNat_triangle_eq_E']
  exact braidNat_triangle_naturality X Y Z W

end BraidedMonoidalBicategory
end Cattrace
