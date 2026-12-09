import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryEAM1

/-!
# BRK-B(E|A), the boundary between the closing of an open block and the slide across `a` — moves 7–12 of 16

Part module of the brick BRK-B(E|A), `slideBoundaryEA_eq_NF` (G1 hand RB, 2026-12-02, with SU2's boundary engine; used by
`lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3: the head half of the type-A strand-slide identity and the normal form of the
`P'`-side, Region6f5a), generic in a braided monoidal bicategory and in the letters `X P Q T`. A strand `X` whose block crossing with `P ⊗ (Q ⊗ T)` is OPEN in the bracketing `R(X; P, Q, T)` (the three single crossings with their
associators: `b_{X,P⊗(Q⊗T)}` opened by `hexRVar₁ X P (Q ⊗ T)` and `hexRVar₁TensorLeft P X Q T`) slides across the letter `a_{P,Q,T}`: the landed
slide `braidNat (𝟙 X) (assoc P Q T)` acts on the CLOSED crossing, so the block is first closed (`E`, the inverse of the R-opening) and the slide
(the BRK-A slide in normal form, `slideAssocNF X P Q T`) opens it again: the two closing hexagons are the opening hexagons of the slide (BRK-A's
faces 10 and 7); they cancel, and so do the unit pairs of `a_{P,Q⊗T,X}` and `P ⊗ a_{Q,T,X}`, after two mate rewrites of the unit frames (the two
pentagon variations of BrickSlideBoundaryLAK). The crossings of `X` with `P`, `Q`, `T` are never merged.
This module: a part of the hom-level move chain on the bare window (the letters the boundary's cells act on). A move is a rewrite of a
window of consecutive cells by a mate or by unfolding a definition, the cancellation of an inverse pair, or the exchange of two groups of
cells that act on disjoint letters (one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `E1 = (hexRVar₁TensorLeft P X Q T)⁻¹` and `E2 = (hexRVar₁ X P (Q ⊗ T))⁻¹` are the two cells of the
closing; `c1f6 … c1f11` are BRK-A's faces 6–11 of the slide across `a_{P,Q,T}` (brick letters `X P Q T`; `c1f9a c1f9b` the two halves of face
9) and `c1u1 … c1u4` its four unit insertions; `c1f7` forward is the hexagon `(tensorLeftIso₃₃ P (hexR X Q T))⁻¹` inside `E1` and `c1f10` forward
the hexagon `(hexR X P (Q ⊗ T))⁻¹` inside `E2`; `eY` is the counit of `P ⊗ a_{X,Q,T}`, `eX` the counit of `a_{X,P,Q⊗T}`; `V` is the inverse last
variation of `π⁻¹_{X,P,Q,T}` along `a_{X,P,Q⊗T}`, `Vp` the inverse last variation of `π_{P,X,Q,T}` along `P ⊗ a_{X,Q,T}`; `⁻¹` marks the inverse
cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- Moves 7–9 of the boundary E|A: `c1u4⁻¹` and `c1u4` cancel; `eX` and `c1u1` are exchanged; `eX` and `c1u2` are exchanged. -/
theorem slideBoundaryEA_moves₃ (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T)) ◁ ((assocCounit X P (Q ⊗ T)).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).hom ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((pentagonator X P Q T).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) =
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T)) ◁ ((assocCounit X P (Q ⊗ T)).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((pentagonator X P Q T).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T)) ◁ ((assocCounit X P (Q ⊗ T)).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X) ◁ (((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ≫ (whiskerLeftEquivUnit P (assocUnit Q T X)).hom) ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((pentagonator X P Q T).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (_ ◁ (assocCounit X P (Q ⊗ T)).hom ≫ (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T)) ▷ _) ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((pentagonator X P Q T).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((_ ◁ (assocCounit X P (Q ⊗ T)).hom ≫ (whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T)) ▷ _) ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((pentagonator X P Q T).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

set_option maxHeartbeats 1000000 in
/-- The window `eX c1f11⁻¹`: the counit removing `a•_{X,P,Q⊗T} a_{X,P,Q⊗T}` behind the pentagon's source, then `π_{X,P,Q,T}`, is the inverse of the last variation of `π⁻¹_{X,P,Q,T}` along `a_{X,P,Q⊗T}`, whiskered by that letter (`counit_pentagonator_eq_varSrcLast_inv`, BrickSlideBoundaryLAK). -/
theorem slideBoundaryEA_window₁ (X P Q T : B) :
    𝟙 ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T)) ⊗≫
            ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T)) ◁ ((assocCounit X P (Q ⊗ T)).hom) ⊗≫
            (pentagonator X P Q T).hom ⊗≫
            𝟙 (assoc (X ⊗ P) Q T ≫ assoc X P (Q ⊗ T)) =
    𝟙 ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T)) ⊗≫
            (varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv ▷ (assoc X P (Q ⊗ T)) ⊗≫
            𝟙 (assoc (X ⊗ P) Q T ≫ assoc X P (Q ⊗ T)) := by
  calc _ = 𝟙 ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T)) ⊗≫ ((α_ (pentSrc X P Q T) (assocInv X P (Q ⊗ T)) (assoc X P (Q ⊗ T))).hom ≫ pentSrc X P Q T ◁ (assocCounit X P (Q ⊗ T)).hom ≫ (ρ_ (pentSrc X P Q T)).hom ≫ (pentagonator X P Q T).hom) ⊗≫ 𝟙 (assoc (X ⊗ P) Q T ≫ assoc X P (Q ⊗ T)) := by bicategory
    _ = 𝟙 ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T)) ⊗≫ ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv ▷ assoc X P (Q ⊗ T)) ⊗≫ 𝟙 (assoc (X ⊗ P) Q T ≫ assoc X P (Q ⊗ T)) := by rw [Cattrace.MonoidalBicategory.counit_pentagonator_eq_varSrcLast_inv X P Q T]
    _ = _ := by bicategory

/-- Moves 10–12 of the boundary E|A: the window `eX c1f11⁻¹` is rewritten to `V` by `slideBoundaryEA_window₁`; `c1f10` and `c1u1 c1u2 V` are exchanged; `c1f10` and `c1f10⁻¹` cancel. -/
theorem slideBoundaryEA_moves₄ (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T)) ◁ ((assocCounit X P (Q ⊗ T)).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((pentagonator X P Q T).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) =
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv ▷ ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((𝟙 ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ assoc X P (Q ⊗ T)) ⊗≫
            ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T)) ◁ ((assocCounit X P (Q ⊗ T)).hom) ⊗≫
            (pentagonator X P Q T).hom ⊗≫
            𝟙 (assoc (X ⊗ P) Q T ≫ assoc X P (Q ⊗ T))) ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (_ ◁ (hexR X P (Q ⊗ T)).inv ≫ (𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ⊗≫
            (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T)) ⊗≫
            (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T))) ⊗≫
            (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv) ⊗≫
            𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T)) ▷ _) ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by
      conv_lhs => rw [slideBoundaryEA_window₁ X P Q T]
      bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv ▷ ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ (((hexR X P (Q ⊗ T)).inv ≫ (hexR X P (Q ⊗ T)).hom) ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
