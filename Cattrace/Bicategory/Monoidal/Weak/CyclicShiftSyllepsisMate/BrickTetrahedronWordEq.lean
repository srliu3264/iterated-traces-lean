import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWordF
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWordG

/-!
# BRK-T on words: ROUTE FIRST = ROUTE LAST

The word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md` §1–§3; block B1
of the M half (B), rewrite B1.2). A strand `X` and the Yang–Baxter cell `θ = breenFramedIsoMirror Y Z W` of three other strands: on the fully
opened words (`triangleSlideWordSrc`, `triangleSlideWordTgt`: single crossings only), flipping the triangle under `X ⊗ −` and then passing `X`
across the six letters of `g` (`triangleSlideRouteFirst`, seven moves `[θ, F, YBi(X;Y,Z), YBi(X;Y,W), F, F, YBi(X;Z,W)]` with their frames) equals
passing `X` across the six letters of `f` and then flipping the triangle under `− ⊗ X` (`triangleSlideRouteLast`,
`[YBi(X;Z,W), F, F, YBi(X;Y,W), YBi(X;Y,Z), F, θ]`). Proof: each route is its side of CS's interface (`triangleSlideSideFirst_eq_route`,
BrickTetrahedronWordG; `triangleSlideSideLast_eq_route`, BrickTetrahedronWordF), and the two sides agree by BRK-T between the opened words
(`braidNat_triangle_naturality_word`, BrickTetrahedronWord). Binder `[SymmetricMonoidalBicategoryWeak B]`. Mirror (BB): the mirror brick.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **BRK-T on words.** The two routes of seven moves between the fully opened words agree. -/
theorem braidNat_triangle_word_eq (X Y Z W : B) : triangleSlideRouteFirst X Y Z W = triangleSlideRouteLast X Y Z W := by
  rw [← triangleSlideSideFirst_eq_route, ← triangleSlideSideLast_eq_route]
  exact braidNat_triangle_naturality_word X Y Z W

end BraidedMonoidalBicategory
end Cattrace
