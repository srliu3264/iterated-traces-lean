import Mathlib.CategoryTheory.Iso

/-!
# A commuting square with invertible sides, inverted

One theorem over an arbitrary category, proved, no `sorry`; Mathlib only (proved by SHEAF G4 hand SXC, 2026-12-02).

`Cattrace.ComponentModificationConj.sq_inv`: for isomorphisms `A : X ≅ Y`, `B : Z ≅ W` and morphisms `K : Y ⟶ W`, `N : X ⟶ Z`, the square
`A ; K = N ; B` gives `K ; B⁻¹ = A⁻¹ ; N`.

**The class.** The theorem binds `[Category D]` and nothing else.

**Proof.** One rewriting: `Iso.comp_inv_eq`, `Category.assoc`, `Iso.eq_inv_comp` (Mathlib) and the hypothesis.

**Source.** No document states it. It is stated once for the two abstract modules of the saddle exchange that use it,
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreBoxAbstract` and
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBoxAbstract`: there it turns a modification axiom at invertible cells into
the axiom for the inverses.
-/

universe v u

open CategoryTheory

namespace Cattrace.ComponentModificationConj

/-- A commuting square of morphisms with invertible sides `A`, `B`, inverted: `A ; K = N ; B` gives `K ; B⁻¹ = A⁻¹ ; N`. -/
theorem sq_inv {D : Type u} [Category.{v} D] {X Y Z W : D} (A : X ≅ Y) (B : Z ≅ W) {K : Y ⟶ W} {N : X ⟶ Z}
    (h : A.hom ≫ K = N ≫ B.hom) : K ≫ B.inv = A.inv ≫ N := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]

end Cattrace.ComponentModificationConj
