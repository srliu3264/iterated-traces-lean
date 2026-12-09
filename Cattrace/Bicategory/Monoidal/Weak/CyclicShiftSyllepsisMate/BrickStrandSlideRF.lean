import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideRM4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells

/-!
# The slide identity of type R: the flat chain and its normal form `strandSlideWhiskerRight`

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's
`BRIEF_LA_20261202.md` §3; slide identity of type R), generic in a symmetric monoidal bicategory and in the letters `X P Q T`. A strand `X` whose block crossing is OPEN — the nine letters `L(X; Q, P, T)` of `BrickStrandSlideCells`: the crossings `X×Q`, `X×P`, `X×T`
with their associators — passes the letter `b_{P,Q} ⊗ T`. With the landed cells this is: close the block (`(hexRVar₁TensorRight X Q P T)⁻¹`,
`(hexRVar₁ X (Q ⊗ P) T)⁻¹`), the right-whiskered Breen slide `slideWhiskerRightFreeBreen X P Q T` (its Yang–Baxter opened by YB-R), open the block
(`hexRVar₁ X (P ⊗ Q) T`, `hexRVar₁TensorRight X P Q T`). The closing hexagons are the slide's own opening hexagons and the slide's closing hexagons are
the opening's: the four hexagon pairs and the six unit/counit pairs cancel after two mate rewrites of the frames (M1 of Region6f4b5k, M1′ of
BrickSlideBoundaryRAiK), and the far move takes its I-form (FM-L, Region6fT20c). What remains is the seven cells of `strandSlideWhiskerRight X P Q T`.
`strandSlideRFlat` is the left side as a flat chain of its twenty-nine cells on the ten-letter window (six cells of the closing, the
seventeen cells of the Breen slide, six cells of the opening); `strandSlideRFlat_hom_eq` is the equation of 2-cells with the seven cells
of `strandSlideWhiskerRight` (24 moves, BrickStrandSlideRM1–M4); `strandSlideRFlat_eq` the equation of isomorphisms.
That the flat chain IS the letter slide between the two openings is `BrickStrandSlideR`.

Names of the cells in the docstrings: `ou2 ou1 oH` are the three cells of `hexRVar₁ X (Q ⊗ P) T` (the unit of `a_{Q⊗P,T,X}`, the counit of
`a_{X,Q⊗P,T}` inverted, the hexagon `hexR X (Q ⊗ P) T`) and `oi2 oi1 oh` those of `hexRVar₁TensorRight X Q P T`; `pu2 e1 pH`, `pi2 pi1 ph` the same
at `(P, Q)`; `f1 … e1⁻¹` are the seventeen cells of the Breen slide `slideWhiskerRightFreeBreen X P Q T` with its Yang–Baxter opened by YB-R
(`f1` its counit frame, the same cell as `e1`; `ou2 … q2⁻¹` its unit frame, `q2` the same cell as `ou2`; `h1 h4 h7` its `a`-squares, `h5` its far
move, `yb` the Yang–Baxter cell `tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T`); `N0`, `N1` are the `a•`-squares
`assocInvNat (𝟙 X) (braid P Q) (𝟙 T)`, `assocInvNat (braid P Q) (𝟙 T) (𝟙 X)`; `tR`, `tR2` the unit constraints `tensorIdRight (braid P Q) X T`,
`tensorIdRight (braid P Q) T X`; `bI` the far move `braidInterchange P X Q T`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The closing of the block `L(X; Q, P, T)`, the Breen slide of `X` across `b_{P,Q} ⊗ T` and the opening of the block `L(X; P, Q, T)`, as a flat
chain of twenty-nine cells on the ten-letter window. -/
def strandSlideRFlat (X P Q T : B) :
    (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≅
    assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T)) (whiskerRightIso ((tensorRightIso₃₃ (hexR X Q P) T).symm) ((assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X Q P) T).symm).symm) ((braid X (Q ⊗ P) ⊗ₘ 𝟙 T) ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (braid X (Q ⊗ P) ⊗ₘ 𝟙 T)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit Q P X) T).symm) (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T) (whiskerRightIso ((hexR X (Q ⊗ P) T).symm) (assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T))) (whiskerRightIso (((assocCounit X (Q ⊗ P) T).symm).symm) (braid X ((Q ⊗ P) ⊗ T) ≫ assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ((assocUnit (Q ⊗ P) T X).symm) ≪⊗≫
    whiskerRightIso ((assocCounit X (P ⊗ Q) T).symm) ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) (assocUnit (Q ⊗ P) T X) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso ((assocNat (𝟙 X) (braid P Q) (𝟙 T)).symm) (braid X ((Q ⊗ P) ⊗ T) ≫ assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T)) (whiskerRightIso (hexR X (Q ⊗ P) T) (assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T) ≫ (braid X (Q ⊗ P) ⊗ₘ 𝟙 T)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit Q P X) T) (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T)) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Q P) T).symm) ((braid X (Q ⊗ P) ⊗ₘ 𝟙 T) ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T)) (whiskerRightIso (tensorRightIso₃₃ (hexR X Q P) T) ((assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T) (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((tensorRightIso₃₃ (hexR X P Q) T).symm) ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso (((whiskerRightEquivCounit (assocCounit X P Q) T).symm).symm) ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit P Q X) T).symm) (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) (whiskerRightIso (assocNat (braid P Q) (𝟙 X) (𝟙 T)) ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) (whiskerRightIso (whiskerNatLeft (braid P Q) (braidNat (𝟙 X) (𝟙 T))) (assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso ((hexR X (P ⊗ Q) T).symm) ((braid P Q ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X)) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) (whiskerRightIso ((assocNat (braid P Q) (𝟙 T) (𝟙 X)).symm) (assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ((assocUnit (Q ⊗ P) T X).symm) ≪⊗≫
    whiskerRightIso (((assocCounit X (P ⊗ Q) T).symm).symm) (braid X ((P ⊗ Q) ⊗ T) ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (braid X ((P ⊗ Q) ⊗ T)) (whiskerRightIso (assocUnit (P ⊗ Q) T X) (((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso ((assocCounit X (P ⊗ Q) T).symm) (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso (hexR X (P ⊗ Q) T) (assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit P Q X) T) (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X P Q) T).symm) ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) (whiskerRightIso (tensorRightIso₃₃ (hexR X P Q) T) ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- **The slide identity of type R, 2-cells.** The flat chain equals the seven cells of `strandSlideWhiskerRight`, both as `⊗≫` blocks on the
window. -/
theorem strandSlideRFlat_hom_eq (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X Q P) T).inv ▷ ((assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T) ◁ ((whiskerRightEquivCounit (assocCounit X Q P) T).hom ▷ ((braid X (Q ⊗ P) ⊗ₘ 𝟙 T) ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (braid X (Q ⊗ P) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit Q P X) T).inv ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T) ◁ ((hexR X (Q ⊗ P) T).inv ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T))) ◁ ((assocCounit X (Q ⊗ P) T).hom ▷ (braid X ((Q ⊗ P) ⊗ T) ≫ assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ◁ ((assocUnit (Q ⊗ P) T X).inv) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ◁ ((assocUnit (Q ⊗ P) T X).hom) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((assocNat (𝟙 X) (braid P Q) (𝟙 T)).inv ▷ (braid X ((Q ⊗ P) ⊗ T) ≫ assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T)) ◁ ((hexR X (Q ⊗ P) T).hom ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T) ≫ (braid X (Q ⊗ P) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit Q P X) T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit (assocCounit X Q P) T).inv ▷ ((braid X (Q ⊗ P) ⊗ₘ 𝟙 T) ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X Q P) T).hom ▷ ((assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).inv ▷ (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerNatLeft (braid P Q) (braidNat (𝟙 X) (𝟙 T))).hom ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).inv ▷ ((braid P Q ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X)) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocNat (braid P Q) (𝟙 T) (𝟙 X)).inv ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (Q ⊗ P) T X).inv) ⊗≫
        (assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ (((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((braidInterchange P X Q T).hom ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid P Q) T X).inv ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid P Q) (𝟙 T) (𝟙 X)).hom) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) :=
  (strandSlideRFlat_moves₁ X P Q T).trans ((strandSlideRFlat_moves₂ X P Q T).trans ((strandSlideRFlat_moves₃ X P Q T).trans ((strandSlideRFlat_moves₄ X P Q T).trans ((strandSlideRFlat_moves₅ X P Q T).trans ((strandSlideRFlat_moves₆ X P Q T).trans ((strandSlideRFlat_moves₇ X P Q T).trans ((strandSlideRFlat_moves₈ X P Q T))))))))

set_option maxHeartbeats 1000000 in
/-- **The slide identity of type R, isomorphisms.** -/
theorem strandSlideRFlat_eq (X P Q T : B) : strandSlideRFlat X P Q T = strandSlideWhiskerRight X P Q T := by
  unfold strandSlideRFlat strandSlideWhiskerRight
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X Q P) T).inv ▷ ((assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T) ◁ ((whiskerRightEquivCounit (assocCounit X Q P) T).hom ▷ ((braid X (Q ⊗ P) ⊗ₘ 𝟙 T) ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (braid X (Q ⊗ P) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit Q P X) T).inv ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T) ◁ ((hexR X (Q ⊗ P) T).inv ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T))) ◁ ((assocCounit X (Q ⊗ P) T).hom ▷ (braid X ((Q ⊗ P) ⊗ T) ≫ assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ◁ ((assocUnit (Q ⊗ P) T X).inv) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ braid X ((Q ⊗ P) ⊗ T)) ◁ ((assocUnit (Q ⊗ P) T X).hom) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((assocNat (𝟙 X) (braid P Q) (𝟙 T)).inv ▷ (braid X ((Q ⊗ P) ⊗ T) ≫ assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T)) ◁ ((hexR X (Q ⊗ P) T).hom ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T) ≫ (braid X (Q ⊗ P) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit Q P X) T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit (assocCounit X Q P) T).inv ▷ ((braid X (Q ⊗ P) ⊗ₘ 𝟙 T) ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ ((𝟙 X ⊗ₘ braid P Q) ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X Q P) T).hom ▷ ((assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).inv ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).hom ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).inv ▷ (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerNatLeft (braid P Q) (braidNat (𝟙 X) (𝟙 T))).hom ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).inv ▷ ((braid P Q ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X)) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocNat (braid P Q) (𝟙 T) (𝟙 X)).inv ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T ≫ braid X ((P ⊗ Q) ⊗ T) ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (Q ⊗ P) T X).inv) ⊗≫
        (assocCounit X (P ⊗ Q) T).hom ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X ((P ⊗ Q) ⊗ T)) ◁ ((assocUnit (P ⊗ Q) T X).hom ▷ (((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ (braid X ((P ⊗ Q) ⊗ T) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((hexR X (P ⊗ Q) T).hom ▷ (assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (braid X (P ⊗ Q) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit (assocUnit P Q X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ ((braid X (P ⊗ Q) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexR X P Q) T).hom ▷ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((braidInterchange P X Q T).hom ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid P Q) T X).inv ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid P Q) (𝟙 T) (𝟙 X)).hom) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) := strandSlideRFlat_hom_eq X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
