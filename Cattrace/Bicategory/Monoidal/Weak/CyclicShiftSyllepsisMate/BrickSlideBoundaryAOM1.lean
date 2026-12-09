import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5k

/-!
# BRK-B(A|O), the boundary between the slide across `a` and the opening of the block — moves 1–6 of 15

Part module of the brick BRK-B(A|O), `slideBoundaryAO_eq_NF` (G1 hand RB, 2026-12-02, with SU2's boundary engine; used by
`lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3: the tail half of the type-A strand-slide identity), generic in a braided monoidal
bicategory and in the letters `X P Q T`. A strand `X` has slid across the letter `a_{P,Q,T}` (the BRK-A slide in normal form, `slideAssocNF X P Q T`); the slide closes the three
single crossings into the block crossing `b_{X,(P⊗Q)⊗T}`, and the block is then opened again in the bracketing `L(X; P, Q, T)` (`hexRVar₁ X (P ⊗ Q) T`
and `hexRVar₁TensorRight X P Q T`, the L-opening): the two closing hexagons of the slide are the hexagons of the opening (BRK-A's faces 2 and 5);
they cancel, and so do the unit pairs of `a_{X,P⊗Q,T}` and `a_{X,P,Q} ⊗ T`, after two mate rewrites of the unit frames (W-M2, W-M3 of
Region6f4b₅k). The crossings of `X` with `P`, `Q`, `T` are never merged.
This module: a part of the hom-level move chain on the bare window (the letters the boundary's cells act on). A move is a rewrite of a
window of consecutive cells by a mate or by unfolding a definition, the cancellation of an inverse pair, or the exchange of two groups of
cells that act on disjoint letters (one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `O1 = hexRVar₁ X (P ⊗ Q) T` and `O2 = hexRVar₁TensorRight X P Q T` are the two cells of the opening;
`c1f1 … c1f5` are BRK-A's faces 1–5 of the slide across `a_{P,Q,T}` (brick letters `X P Q T`; `c1f3a c1f3b` the two halves of face 3) and
`c1u1 … c1u4` its four unit insertions; `c1f2` forward is the hexagon `hexR X (P ⊗ Q) T` inside `O1` and `c1f5` forward the hexagon
`tensorRightIso₃₃ (hexR X P Q) T` inside `O2`; `kU` is the unit of `a_{P⊗Q,T,X}`, `oU` the unit of `a_{P,Q,X} ⊗ T`; `F0p` is the first variation
of `π⁻¹_{P,Q,T,X}` along `a_{P⊗Q,T,X}`, `G1` the first variation of `π_{P,Q,X,T}` along `a_{P,Q,X} ⊗ T`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The opening `hexRVar₁ X (P ⊗ Q) T` unfolded: the unit of `a_{P⊗Q,T,X}` inserting its pair behind the crossing, the inverse counit of `a_{X,P⊗Q,T}` inserting its pair in front of it, the hexagon `hexR X (P ⊗ Q) T`. -/
theorem slideBoundaryAO_open₁ (X P Q T : B) :
    𝟙 (braid X ((P ⊗ Q) ⊗ T)) ⊗≫
            (hexRVar₁ X (P ⊗ Q) T).hom ⊗≫
            𝟙 (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) =
    𝟙 (braid X ((P ⊗ Q) ⊗ T)) ⊗≫
            (braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom) ⊗≫
            (assocCounit X (P ⊗ Q) T).inv ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X) ⊗≫
            (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
            𝟙 (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by
  simp only [hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The opening `hexRVar₁TensorRight X P Q T` unfolded: the unit of `a_{P,Q,X} ⊗ T` inserting its pair behind the crossing, the inverse counit of `a_{X,P,Q} ⊗ T` inserting its pair in front of it, the hexagon `tensorRightIso₃₃ (hexR X P Q) T`. -/
theorem slideBoundaryAO_open₂ (X P Q T : B) :
    𝟙 ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ⊗≫
            (hexRVar₁TensorRight X P Q T).hom ⊗≫
            𝟙 ((assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) =
    𝟙 ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ⊗≫
            ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom) ⊗≫
            (whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ⊗≫
            ((assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T))) ⊗≫
            𝟙 ((assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) := by
  simp only [hexRVar₁TensorRight, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Moves 1–3 of the boundary A|O: the window `O1` is rewritten to `kU c1u1 c1f2` by `slideBoundaryAO_open₁`; the window `O2` is rewritten to `oU c1u2 c1f5` by `slideBoundaryAO_open₂`; `c1u1⁻¹` and `kU` are exchanged. -/
theorem slideBoundaryAO_moves₁ (X P Q T : B) :
    𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (hexRVar₁ X (P ⊗ Q) T).hom ▷ ((assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexRVar₁TensorRight X P Q T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) =
    𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ ((assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (𝟙 (braid X ((P ⊗ Q) ⊗ T)) ⊗≫
            (hexRVar₁ X (P ⊗ Q) T).hom ⊗≫
            𝟙 (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ▷ ((assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexRVar₁TensorRight X P Q T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ ((assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((𝟙 ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ⊗≫
            (hexRVar₁TensorRight X P Q T).hom ⊗≫
            𝟙 ((assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T))) ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [slideBoundaryAO_open₁ X P Q T]
      bicategory
    _ = 𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        ((assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T)) ▷ _ ≫ _ ◁ (assocUnit (P ⊗ Q) T X).hom) ▷ ((assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [slideBoundaryAO_open₂ X P Q T]
      bicategory
    _ = _ := by
      conv_lhs => rw [← whisker_exchange]
      bicategory

/-- Moves 4–6 of the boundary A|O: `c1u1⁻¹` and `c1u1` cancel; `c1u2⁻¹` and `kU c1f2 oU` are exchanged; `c1u2⁻¹` and `c1u2` cancel. -/
theorem slideBoundaryAO_moves₂ (X P Q T : B) :
    𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ ((assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) =
    𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ ((assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by
  calc _ = 𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ ((assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        ((assocCounit X (P ⊗ Q) T).hom ≫ (assocCounit X (P ⊗ Q) T).inv) ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ (((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ _ ≫ _ ◁ (𝟙 (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ⊗≫
            (assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom) ⊗≫
            (hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X) ⊗≫
            ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
            𝟙 ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X))) ▷ ((assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ (assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P Q X T).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdLeft P Q (braid X T)).hom ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).inv ▷ (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((pentagonator P Q T X).inv ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ ((assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T)) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ (((whiskerRightEquivCounit (assocCounit X P Q) T).hom ≫ (whiskerRightEquivCounit (assocCounit X P Q) T).inv) ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
