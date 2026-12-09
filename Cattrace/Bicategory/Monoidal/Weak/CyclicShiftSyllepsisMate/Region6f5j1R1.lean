import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j0

/-!
# Junction JT-1: the route chain on its window

Part module of the junction JT-1, `bJunction₁` (statement G1 hand CS2, Region6f₅j₁; proof G1 hand LA2, 2026-12-02;
`lem_cyclic_shift_braiding_syllepsis_compat`, block B1 of the M half). The chains of Region6f₅j₀ run on a word of twenty-five letters, but
their cells act only on the thirteen letters from `R ⊗ (R' ⊗ b_{S',S})` to `(R' ⊗ b_{S,S'}) ⊗ R`; the five letters of `cyclicShiftBHPre₄'`
in front and the seven letters behind (`(a•_{R',S',S} ⊗ R)`, `(b_{R',S'} ⊗ S) ⊗ R`, `cyclicShiftBHTail`) are context. The moves of the junction
(Region6f5j1M1–M4) are equations of `⊗≫`-blocks on the window; this module carries a chain to its block on the window, whiskered by the
context. Coherence only (the same cells in the same order); it is cut in two so that no coherence call sees all the cells on the long word:
first the chain with its sub-chains as atoms, then the cells on the window.
This module: `bJunction₁_route_frame` — the route `cyclicShiftBJRoute₁` in the frame of the window with the two slide cells
`strandSlideAssocInv R R' S S'`, `strandSlideWhiskerLeft R R' S' S` as atoms (four cells on the twenty-five letters).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The route of JT-1 in the frame of its window**, the two slide cells as atoms. -/
theorem bJunction₁_route_frame (R R' S S' : B) :
    (cyclicShiftBJRoute₁ R R' S S').hom =
      (𝟙 _ ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ ((𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) ⊗≫
            ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((strandSlideAssocInv R R' S S').hom ▷ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (strandSlideWhiskerLeft R R' S' S).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) ⊗≫
            (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit (assocCounit R' S S') R).hom ▷ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S' S)) R).hom) ⊗≫
            𝟙 (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R)) ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        𝟙 _ :
        cyclicShiftBJWord₀ R R' S S' ⟶ cyclicShiftBJWord₁ R R' S S') := by
  unfold cyclicShiftBJRoute₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
