import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j0

/-!
# Mirror junction JT-2ᵐ: the route chain on its window — the frame

Part module of the mirror junction JT-2ᵐ, `bJunctionMirror₂` (statement G1 hand BB3, Region6f₅j₂ᵐ; proof G1 hand LA2, 2026-12-02;
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`). The chains of Region6f₅j₀ᵐ run on a word of twenty-one letters, but their cells act
only on the thirteen letters from `(S ⊗ b_{R',S'}) ⊗ R` to `R ⊗ (S ⊗ b_{S',R'})`; the three letters of `cyclicShiftMirrorBHPre₃'` in front and
the five letters of `cyclicShiftMirrorBHTail` behind are context. The moves of the junction (Region6f5j2M1 and the following modules
of this directory) are equations of `⊗≫`-blocks on the window; this module carries a chain to its block on the window, whiskered by
the context. Coherence only (the same cells in the same order); it is cut so that no coherence call sees all the cells on the long
word: first the chain with its sub-chains as atoms, then the cells on the window.
This module: `bJunctionMirror₂_route_frame` — the route `cyclicShiftMirrorBJRoute₂` in the frame of the window with the two slide cells
`strandRSlideAssocInv R R' S' S`, `strandRSlideNWinRight R S' R' S` as atoms (two cells on the twenty-one letters).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The route of JT-2ᵐ in the frame of its window**, the two slide cells as atoms. -/
theorem bJunctionMirror₂_route_frame (R R' S S' : B) :
    (cyclicShiftMirrorBJRoute₂ R R' S S').hom =
      (𝟙 _ ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ◁ ((𝟙 (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ⊗≫
            (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ◁ ((strandRSlideAssocInv R R' S' S).hom ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))) ⊗≫
            (strandRSlideNWinRight R S' R' S).hom ⊗≫
            𝟙 (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S'))) ▷ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        𝟙 _ :
        cyclicShiftMirrorBJWord₁ R R' S S' ⟶ cyclicShiftMirrorBJWord₂ R R' S S') := by
  unfold cyclicShiftMirrorBJRoute₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
