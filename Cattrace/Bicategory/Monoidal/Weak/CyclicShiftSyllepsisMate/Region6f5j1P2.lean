import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j1P1

/-!
# Junction JT-1: the path chain on its window — the cells

Part module of the junction JT-1, `bJunction₁` (statement G1 hand CS2, Region6f₅j₁; proof G1 hand LA2, 2026-12-02;
`lem_cyclic_shift_braiding_syllepsis_compat`, block B1 of the M half). The chains of Region6f₅j₀ run on a word of twenty-five letters, but
their cells act only on the thirteen letters from `R ⊗ (R' ⊗ b_{S',S})` to `(R' ⊗ b_{S,S'}) ⊗ R`; the five letters of `cyclicShiftBHPre₄'`
in front and the seven letters behind (`(a•_{R',S',S} ⊗ R)`, `(b_{R',S'} ⊗ S) ⊗ R`, `cyclicShiftBHTail`) are context. The moves of the junction
(Region6f5j1M1–M4) are equations of `⊗≫`-blocks on the window; this module carries a chain to its block on the window, whiskered by the
context. Coherence only (the same cells in the same order); it is cut in two so that no coherence call sees all the cells on the long word:
first the chain with its sub-chains as atoms, then the cells on the window.
This module: the two long sub-chains of the path on their own letters — `bJunction₁_nine_flat`: `cyclicShiftBCNine` is its five cells on the
five letters behind `cyclicShiftBHPre₄'` (coherence on ten letters); `bJunction₁_six_flat`: `cyclicShiftBCSix` is its twelve cells on the eight
letters in front of the seven context letters (coherence on seventeen letters).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftBCNine` (the frame of the far move in Step 9) as its five cells on its five letters, under `cyclicShiftBHPre₄'`. -/
theorem bJunction₁_nine_flat (R R' S S' : B) :
    (cyclicShiftBCNine R R' S S').hom =
      (𝟙 _ ⊗≫ (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ (𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ⊗≫
            ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((pentRev R R' S S').hom ▷ (((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ⊗≫
            (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).hom ▷ (assocInv (R ⊗ R') S S' ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ⊗≫
            (assocInv R R' (S' ⊗ S)) ◁ ((tensorIdLeft R R' (braid S' S)).hom ▷ (assocInv (R ⊗ R') S S' ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ⊗≫
            (assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ ((assocInvNat (braid R R') (𝟙 S) (𝟙 S')).inv) ⊗≫
            (assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ ((tensorIdRight (braid R R') S S').hom ▷ (assocInv (R' ⊗ R) S S')) ⊗≫
            𝟙 (assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R' ⊗ R) S S')) ⊗≫ 𝟙 _ :
        cyclicShiftBCLeft₈ R R' S S' ≫ cyclicShiftBCMid R R' S S' ⟶ cyclicShiftBCLeft₉ R R' S S') := by
  unfold cyclicShiftBCNine
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `cyclicShiftBCSix` (the frame cells of Step 6) as its twelve cells on its eight letters, in front of the seven context letters. -/
theorem bJunction₁_six_flat (R R' S S' : B) :
    (cyclicShiftBCSix R R' S S').hom =
      (𝟙 _ ⊗≫ (𝟙 ((assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) ⊗≫
            ((assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S')) ◁ ((assocUnit R' (S ⊗ R) S').hom ▷ ((assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            ((assoc R' R S ⊗ₘ 𝟙 S')) ◁ ((assocNat (𝟙 R') (braid R S) (𝟙 S')).hom ▷ (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assocUnit (R' ⊗ R) S S').hom ▷ ((assoc R' R S ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) ⊗≫
            (assoc (R' ⊗ R) S S') ◁ ((pentVar₂ R' R S S').inv ▷ ((𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S'))) ◁ (((whiskerLeftEquivCounit R' (assocUnit S R S').symm)).inv ▷ (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S')) ◁ ((pentRev R' S R S').hom ▷ (assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S')) ◁ ((assocCounit (R' ⊗ S) R S').hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S')) ◁ ((tensorIdLeft R' S (braid R S')).inv ▷ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S')) ◁ ((assocInvNat (𝟙 R') (𝟙 S) (braid R S')).inv ▷ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S'))) ◁ ((pentRev R' S S' R).inv ▷ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) ◁ ((whiskerRightEquivCounit (assocCounit R' S S') R).hom ▷ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ ((assocInvNat (𝟙 R') (braid S S') (𝟙 R)).inv) ⊗≫
            𝟙 (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ assocInv R' (S' ⊗ S) R)) ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫ 𝟙 _ :
        cyclicShiftBCTail₅ R R' S S' ⟶ cyclicShiftBCTail₆f R R' S S') := by
  unfold cyclicShiftBCSix
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
