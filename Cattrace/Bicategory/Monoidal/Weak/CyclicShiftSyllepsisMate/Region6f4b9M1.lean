import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b9k

/-!
# Region 6f₄b₉: the boundary c7 | Y₄ of `Λ_R` — moves 1–4 of 19

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-12-02; Stage 3 M-half (A), Region6f4b, normal form of `Λ_R`):
the boundary c7 | Y₄ between the slide block and `Y₄`. After the slide block of `Λ_R`, the last associator slide (`slideAssocNF S R S' R'`) closes with `(tensorRightIso₃₃ (hexR S R S') R')⁻¹` and
`(hexR S (R ⊗ S') R')⁻¹`; `Y₄` opens with `Φ₂`'s `hexR S (R ⊗ S') R'` and the kill's `tensorRightIso₃₃ (hexR S R S') R'`. The two hexagon pairs
and the counit pair of `a_{S,R⊗S',R'}` cancel after three mate rewrites of the unit frames (W-M2 as the landed window lemma `pentInv_unit_window` of Region6f4b₅b
at `S S' R' R`, W-M3 of Region6f4b₅k, the zigzag of Region6f4b₉k).
This module: a part of the hom-level move chain on the letters the boundary's cells act on. A move is a rewrite of a window of
consecutive cells by a mate, the cancellation of an inverse pair, or the exchange of two groups of cells that act on disjoint letters
(one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `c7f1 … c7f5` are BRK-A's faces 1–5 of the last associator slide (brick letters `S R S' R'`;
`c7f3a c7f3b` the two halves of face 3) and `c7u1 … c7u4` its four unit pairs; `k2Z`, `c7u1`, `c7f2`, `etaK4⁻¹` are the four cells of `Φ₂`
(the unit of `a_{R⊗S',R',S}`, the counit inverse of `a_{S,R⊗S',R'}`, `hexR S (R ⊗ S') R'`, the unit inverse of `a_{S,R⊗S',R'}`); `q1`, `c7f5`,
`kill`, `q1⁻¹` are the four cells of the kill's rest (the unit of `a_{R,S',S} ⊗ R'`, `tensorRightIso₃₃ (hexR S R S') R'`,
`syllepsisHexSStrandsWR R S' S R'`, the unit inverse); `F0y` and `G0y` are the first variations of `π⁻¹_{R,S',R',S}` and `π_{R,S',S,R'}`,
`etaK3` is the unit of `a_{S,R,S'} ⊗ R'`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Moves 1–2 of the boundary c7 | Y₄: `c7u1⁻¹` and `k2Z` are exchanged; `c7u2⁻¹` and `k2Z` are exchanged. -/
theorem cyclicShiftBnd7Y_moves₁ (R R' S S' : B) :
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) =
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := by
  calc _ = 𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ (((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R')) ▷ _ ≫ _ ◁ (assocUnit (R ⊗ S') R' S).hom) ▷ ((assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := by bicategory
    _ = 𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ (((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ▷ _ ≫ _ ◁ (assocUnit (R ⊗ S') R' S).hom) ▷ ((assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [← whisker_exchange]
      bicategory

/-- Moves 3–4 of the boundary c7 | Y₄: `c7u3⁻¹` and `k2Z` are exchanged; `c7u4⁻¹` and `k2Z` are exchanged. -/
theorem cyclicShiftBnd7Y_moves₂ (R R' S S' : B) :
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) =
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := by
  calc _ = 𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ◁ ((whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((_ ◁ (assocUnit R (S' ⊗ R') S).inv ≫ (assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S)) ▷ _)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := by bicategory
    _ = 𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R')) ◁ ((tensorRightIso₃₃ (hexR S R S') R').inv ▷ (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((pentagonator R S' S R').hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((assocNat (𝟙 R) (𝟙 S') (braid S R')).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') ◁ ((tensorIdLeft R S' (braid S R')).hom ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((hexR S (R ⊗ S') R').inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((pentagonator R S' R' S).inv ▷ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) ◁ ((_ ◁ (whiskerLeftEquivUnit R (assocUnit S' R' S)).inv ≫ (assocUnit (R ⊗ S') R' S).hom ▷ ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ▷ _) ▷ (assocInv R (S' ⊗ R') S)) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ◁ ((assocUnit R (S' ⊗ R') S).inv) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((whiskerRightEquivCounit (assocCounit S R S') R').hom ▷ (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').hom ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ◁ ((assocCounit S (R ⊗ S') R').inv ▷ (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((hexR S (R ⊗ S') R').hom ▷ (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        ((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((whiskerRightEquivCounit (assocUnit R S' S).symm R').inv ▷ (assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S))) ⊗≫
        (tensorRightIso₃₃ (hexR S R S') R').hom ▷ ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S)) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
