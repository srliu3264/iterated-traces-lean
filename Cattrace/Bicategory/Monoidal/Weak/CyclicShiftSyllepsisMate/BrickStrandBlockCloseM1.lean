import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryEAM1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAK

/-!
# The closing of an R-open block in path form — moves 1–3 of 6

Part module of the brick `strandBlockCloseR_eq_Path` (BrickStrandBlockClose; G1 hand RB2, 2026-12-02, with SU2's move engine; used by
`lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD block, the normal form of the `P'`-side, Region6f5a), generic in a braided
monoidal bicategory and in the letters `X P Q T`. A strand `X` crosses `P`, `Q`, `T` one by one, in the bracketing `R(X; P, Q, T)` without its last two letters. A path closes the three
crossings into the block crossing `b_{X,P⊗(Q⊗T)}` by its own cells: the hexagon `(tensorLeftIso₃₃ P (hexR X Q T))⁻¹` with the counit of
`P ⊗ a_{X,Q,T}`, the inverse counit of `a_{P,Q⊗T,X}`, the hexagon `(hexR X P (Q ⊗ T))⁻¹` with the counit of `a_{X,P,Q⊗T}` and the inverse unit of
`a_{P,Q⊗T,X}` (the cells of `cyclicShiftRCoreSuffixA`, `cyclicShiftRCoreSuffixBL` in the `P'`-side of the cyclic-shift identity). The same
2-cell is: the inverse counits of `P ⊗ a_{Q,T,X}` and of `a_{P,Q⊗T,X}` inserting the two missing letters of `R(X; P, Q, T)` with their partners,
then the canonical closing `(strandBlockOpenR X P Q T)⁻¹`. A path that closes the block in this way and opens it again by
`strandBlockOpenR X P Q T` (the strand slides do) therefore only inserts the two pairs: the hexagons are never applied.
This module: a part of the hom-level move chain from the strand form (three cells) to the path form (six cells) on the bare window.
A move is the rewrite of a window of consecutive cells (a definition unfolded, a zigzag removed) or the exchange of two groups of
cells that act on disjoint letters (one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `oR` is `strandBlockOpenR X P Q T`, `E1 = (hexRVar₁TensorLeft P X Q T)⁻¹` and
`E2 = (hexRVar₁ X P (Q ⊗ T))⁻¹` its two cells inverted; `c1f7` is the hexagon `(tensorLeftIso₃₃ P (hexR X Q T))⁻¹`, `c1f10` the hexagon
`(hexR X P (Q ⊗ T))⁻¹` (BRK-A's faces 7 and 10 of the slide across `a_{P,Q,T}`, forward); `eY` is the counit of `P ⊗ a_{X,Q,T}`, `eX` the counit
of `a_{X,P,Q⊗T}`, `eT` the counit of `P ⊗ a_{Q,T,X}`, `eB` the counit of `a_{P,Q⊗T,X}`; `c1u3`, `c1u4` are the units of `a_{P,Q⊗T,X}` and of
`P ⊗ a_{Q,T,X}`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The closing `(strandBlockOpenR X P Q T)⁻¹` unfolded (definition and coherence): `(hexRVar₁TensorLeft P X Q T)⁻¹` on the five letters under `P ⊗ −`, then `(hexRVar₁ X P (Q ⊗ T))⁻¹`. -/
theorem strandBlockCloseR_open (X P Q T : B) :
    𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
            (strandBlockOpenR X P Q T).inv ⊗≫
            𝟙 (braid X (P ⊗ (Q ⊗ T))) =
    𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
            (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((hexRVar₁TensorLeft P X Q T).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
            (hexRVar₁ X P (Q ⊗ T)).inv ⊗≫
            𝟙 (braid X (P ⊗ (Q ⊗ T))) := by
  simp only [strandBlockOpenR, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Moves 1–3 of the boundary between the strand form and the path form of the closing: the window `oR⁻¹` is rewritten to `E1 E2` by `strandBlockCloseR_open`; the window `E1` is rewritten to `c1f7 eY c1u4⁻¹` by `slideBoundaryEA_open₁`; the window `E2` is rewritten to `c1f10 eX c1u3⁻¹` by `slideBoundaryEA_open₂`. -/
theorem strandBlockCloseR_moves₁ (X P Q T : B) :
    𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (strandBlockOpenR X P Q T).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) =
    𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T))) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocCounit X P (Q ⊗ T)).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        (braid X (P ⊗ (Q ⊗ T))) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) := by
  calc _ = 𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
            (strandBlockOpenR X P Q T).inv ⊗≫
            𝟙 (braid X (P ⊗ (Q ⊗ T)))) ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) := by bicategory
    _ = 𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((𝟙 ((𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ⊗≫
            (hexRVar₁TensorLeft P X Q T).inv ⊗≫
            𝟙 ((𝟙 P ⊗ₘ braid X (Q ⊗ T)))) ▷ (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (hexRVar₁ X P (Q ⊗ T)).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) := by
      conv_lhs => rw [strandBlockCloseR_open X P Q T]
      bicategory
    _ = 𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T))) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ assocInv P (Q ⊗ T) X) ⊗≫
            (hexRVar₁ X P (Q ⊗ T)).inv ⊗≫
            𝟙 (braid X (P ⊗ (Q ⊗ T)))) ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) := by
      conv_lhs => rw [slideBoundaryEA_open₁ X P Q T]
      bicategory
    _ = _ := by
      conv_lhs => rw [slideBoundaryEA_open₂ X P Q T]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
