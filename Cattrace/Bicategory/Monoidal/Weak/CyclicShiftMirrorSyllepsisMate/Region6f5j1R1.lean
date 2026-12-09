import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j0

/-!
# Mirror junction JT-1ᵐ: the route chain on its window — the frame

Part module of the mirror junction JT-1ᵐ, `bJunctionMirror₁` (statement G1 hand BB3, Region6f₅j₁ᵐ; proof G1 hand LA2, 2026-12-02;
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`); the letterwise mirror of the lower module of the same name. The chains of
Region6f₅j₀ᵐ run on a word of twenty-five letters, but their cells act only on the thirteen letters from `(b_{S,S'} ⊗ R') ⊗ R` to
`R ⊗ (b_{S',S} ⊗ R')`; the five letters of `cyclicShiftMirrorBHPre₄'` in front and the seven letters behind (`R ⊗ a_{S,S',R'}`,
`R ⊗ (S ⊗ b_{S',R'})`, `cyclicShiftMirrorBHTail`) are context. The moves of the junction (Region6f5j1M1–M4 of this directory) are
equations of `⊗≫`-blocks on the window; this module carries a chain to its block on the window, whiskered by the context. Coherence
only (the same cells in the same order); it is cut so that no coherence call sees all the cells on the long word: first the chain with
its sub-chains as atoms, then the cells on the window.
This module: `bJunctionMirror₁_route_frame` — the route `cyclicShiftMirrorBJRoute₁` in the frame of the window with the two slide cells
`strandRSlideAssoc R R' S S'`, `strandRSlideWhiskerRight R R' S' S` as atoms (four cells on the twenty-five letters).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The route of JT-1ᵐ in the frame of its window**, the two slide cells as atoms. -/
theorem bJunctionMirror₁_route_frame (R R' S S' : B) :
    (cyclicShiftMirrorBJRoute₁ R R' S S').hom =
      (𝟙 _ ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ◁ ((𝟙 (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) ⊗≫
            (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ◁ ((strandRSlideAssoc R R' S S').hom ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (strandRSlideWhiskerRight R R' S' S).hom ▷ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) ⊗≫
            (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ◁ (((whiskerLeftEquivCounit R (assocUnit S' S R').symm)).hom ▷ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R') ◁ ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S S') R')).hom) ⊗≫
            𝟙 (assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R')) ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        𝟙 _ :
        cyclicShiftMirrorBJWord₀ R R' S S' ⟶ cyclicShiftMirrorBJWord₁ R R' S S') := by
  unfold cyclicShiftMirrorBJRoute₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
