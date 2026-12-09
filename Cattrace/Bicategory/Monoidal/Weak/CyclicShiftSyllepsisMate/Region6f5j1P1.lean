import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j0

/-!
# Junction JT-1: the path chain on its window — the frame

Part module of the junction JT-1, `bJunction₁` (statement G1 hand CS2, Region6f₅j₁; proof G1 hand LA2, 2026-12-02;
`lem_cyclic_shift_braiding_syllepsis_compat`, block B1 of the M half). The chains of Region6f₅j₀ run on a word of twenty-five letters, but
their cells act only on the thirteen letters from `R ⊗ (R' ⊗ b_{S',S})` to `(R' ⊗ b_{S,S'}) ⊗ R`; the five letters of `cyclicShiftBHPre₄'`
in front and the seven letters behind (`(a•_{R',S',S} ⊗ R)`, `(b_{R',S'} ⊗ S) ⊗ R`, `cyclicShiftBHTail`) are context. The moves of the junction
(Region6f5j1M1–M4) are equations of `⊗≫`-blocks on the window; this module carries a chain to its block on the window, whiskered by the
context. Coherence only (the same cells in the same order); it is cut in two so that no coherence call sees all the cells on the long word:
first the chain with its sub-chains as atoms, then the cells on the window.
This module: `bJunction₁_path_frame` — the path `cyclicShiftBJPath₁` with its two long sub-chains as ATOMS: if `cyclicShiftBCNine` is `n` on its
five letters under `cyclicShiftBHPre₄'` and `cyclicShiftBCSix` is `s` on its eight letters in front of the seven context letters, then the path
is, in the frame of the window, `n`, the far move, `s`, the counit of `a_{R'⊗R,S,S'}` and `cyclicShiftBWin₁₁Right` (five cells on the
twenty-five letters).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The path of JT-1 in the frame of its window**, the sub-chains `cyclicShiftBCNine`, `cyclicShiftBCSix` as atoms `n`, `s` on their own
letters. -/
theorem bJunction₁_path_frame (R R' S S' : B)
    {n : (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ⟶
      assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R' ⊗ R) S S'}
    {s : (assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ⟶
      assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ assocInv R' (S' ⊗ S) R}
    (hn : (cyclicShiftBCNine R R' S S').hom =
      (𝟙 _ ⊗≫ (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ n ⊗≫ 𝟙 _ :
        cyclicShiftBCLeft₈ R R' S S' ≫ cyclicShiftBCMid R R' S S' ⟶ cyclicShiftBCLeft₉ R R' S S'))
    (hs : (cyclicShiftBCSix R R' S S').hom =
      (𝟙 _ ⊗≫ s ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ⊗≫ 𝟙 _ :
        cyclicShiftBCTail₅ R R' S S' ⟶ cyclicShiftBCTail₆f R R' S S')) :
    (cyclicShiftBJPath₁ R R' S S').hom =
      (𝟙 _ ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ ((𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) ⊗≫
            n ▷ ((assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) ⊗≫
            (assocInv R R' (S' ⊗ S)) ◁ ((braidInterchange R S' R' S).inv ▷ (assocInv (R' ⊗ R) S S' ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R))) ⊗≫
            (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assocInv (R' ⊗ R) S S') ◁ (s) ⊗≫
            (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S)) ◁ ((assocCounit (R' ⊗ R) S S').hom ▷ (assoc R' R (S ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ assocInv R' (S' ⊗ S) R)) ⊗≫
            (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((cyclicShiftBWin₁₁Right R R' S S').hom ▷ (assocInv R' (S' ⊗ S) R)) ⊗≫
            𝟙 (assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R)) ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        𝟙 _ :
        cyclicShiftBJWord₀ R R' S S' ⟶ cyclicShiftBJWord₁ R R' S S') := by
  unfold cyclicShiftBJPath₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hn, hs]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
