import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j1P1

/-!
# Mirror junction JT-1ᵐ: the path chain on its window — the two sub-chains

Part module of the mirror junction JT-1ᵐ, `bJunctionMirror₁` (statement G1 hand BB3, Region6f₅j₁ᵐ; proof G1 hand LA2, 2026-12-02;
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`); the letterwise mirror of the lower module of the same name. The chains of
Region6f₅j₀ᵐ run on a word of twenty-five letters, but their cells act only on the thirteen letters from `(b_{S,S'} ⊗ R') ⊗ R` to
`R ⊗ (b_{S',S} ⊗ R')`; the five letters of `cyclicShiftMirrorBHPre₄'` in front and the seven letters behind (`R ⊗ a_{S,S',R'}`,
`R ⊗ (S ⊗ b_{S',R'})`, `cyclicShiftMirrorBHTail`) are context. The moves of the junction (Region6f5j1M1–M4 of this directory) are
equations of `⊗≫`-blocks on the window; this module carries a chain to its block on the window, whiskered by the context. Coherence
only (the same cells in the same order); it is cut so that no coherence call sees all the cells on the long word: first the chain with
its sub-chains as atoms, then the cells on the window.
This module: the two long sub-chains of the path on their own letters — `bJunctionMirror₁_nine_flat`: `cyclicShiftMirrorBCNine` is its five cells
on the five letters behind `cyclicShiftMirrorBHPre₄'` (coherence on ten letters); `bJunctionMirror₁_six_flat`: `cyclicShiftMirrorBCSix` is its
twelve cells on the eight letters in front of the seven context letters (coherence on seventeen letters).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftMirrorBCNine` (the frame of the far move in Step 9ᵐ) as its five cells on its five letters, under `cyclicShiftMirrorBHPre₄'`. -/
theorem bJunctionMirror₁_nine_flat (R R' S S' : B) :
    (cyclicShiftMirrorBCNine R R' S S').hom =
      (𝟙 _ ⊗≫ (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ◁ (𝟙 (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) ⊗≫
            (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ◁ ((pentagonator S' S R' R).hom ▷ ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ⊗≫
            (assocNat (braid S S') (𝟙 R') (𝟙 R)).hom ▷ (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) ⊗≫
            (assoc (S ⊗ S') R' R) ◁ ((tensorIdRight (braid S S') R' R).hom ▷ (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ⊗≫
            (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ ((assocNat (𝟙 S') (𝟙 S) (braid R' R)).inv) ⊗≫
            (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ ((tensorIdLeft S' S (braid R' R)).hom ▷ (assoc S' S (R ⊗ R'))) ⊗≫
            𝟙 (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ assoc S' S (R ⊗ R'))) ⊗≫ 𝟙 _ :
        cyclicShiftMirrorBCLeft₈ R R' S S' ≫ cyclicShiftMirrorBCMid R R' S S' ⟶ cyclicShiftMirrorBCLeft₉ R R' S S') := by
  unfold cyclicShiftMirrorBCNine
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `cyclicShiftMirrorBCSix` (the frame cells of Step 6ᵐ) as its twelve cells on its eight letters, in front of the seven context letters. -/
theorem bJunctionMirror₁_six_flat (R R' S S' : B) :
    (cyclicShiftMirrorBCSix R R' S S').hom =
      (𝟙 _ ⊗≫ (𝟙 ((𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) ⊗≫
            ((𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R'))) ◁ ((assocCounit S' (R ⊗ S) R').inv ▷ ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            ((𝟙 S' ⊗ₘ assocInv S R R')) ◁ ((assocInvNat (𝟙 S') (braid S R) (𝟙 R')).hom ▷ (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocCounit S' S (R ⊗ R')).inv ▷ ((𝟙 S' ⊗ₘ assocInv S R R') ≫ assocInv S' (S ⊗ R) R' ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) ⊗≫
            (assocInv S' S (R ⊗ R')) ◁ ((pentVar₂Mirror S' S R R').inv ▷ (((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocCounit S' R S) R').inv ▷ (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) ◁ ((pentagonator S' R S R').hom ▷ (assocInv S' R (S ⊗ R') ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') ◁ ((assocUnit S' R (S ⊗ R')).inv ▷ ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') ◁ ((tensorIdRight (braid S' R) S R').inv ▷ (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) ◁ ((assocNat (braid S' R) (𝟙 S) (𝟙 R')).inv ▷ (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').inv ▷ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') ◁ (((whiskerLeftEquivCounit R (assocUnit S' S R').symm)).hom ▷ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))) ⊗≫
            (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ◁ ((assocNat (𝟙 R) (braid S' S) (𝟙 R')).inv) ⊗≫
            𝟙 (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R')) ▷ ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫ 𝟙 _ :
        cyclicShiftMirrorBCTail₅ R R' S S' ⟶ cyclicShiftMirrorBCTail₆f R R' S S') := by
  unfold cyclicShiftMirrorBCSix
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
