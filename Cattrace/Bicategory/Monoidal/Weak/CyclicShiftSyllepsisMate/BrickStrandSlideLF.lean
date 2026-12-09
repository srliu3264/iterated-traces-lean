import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideLM4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR4

/-!
# The slide identity of type L: the flat chain and its normal form `strandSlideWhiskerLeft`

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's
`BRIEF_LA_20261202.md` §3; slide identity of type L), generic in a symmetric monoidal bicategory and in the letters `X T P Q`. A strand `X` whose block crossing is OPEN — the nine letters `R(X; T, Q, P)` of `BrickStrandSlideCells`: the crossings `X×T`, `X×Q`, `X×P`
with their associators — passes the letter `T ⊗ b_{P,Q}`. With the landed cells this is: close the block (`(hexRVar₁TensorLeft T X Q P)⁻¹`,
`(hexRVar₁ X T (Q ⊗ P))⁻¹`), the left-whiskered Breen slide `slideWhiskerLeftFreeBreen X T P Q` (its Yang–Baxter opened by YB-L), open the block
(`hexRVar₁ X T (P ⊗ Q)`, `hexRVar₁TensorLeft T X P Q`). The closing hexagons are the slide's own opening hexagons and the slide's closing hexagons are
the opening's: the four hexagon pairs and the six unit/counit pairs cancel after two mate rewrites of the frames (M1 of Region6f4b5k, M1′ of
BrickSlideBoundaryRAiK), and the far move takes its I-form (FM-R, Region6fT20c). What remains is the seven cells of `strandSlideWhiskerLeft X T P Q`.
`strandSlideLFlat` is the left side as a flat chain of its twenty-nine cells on the ten-letter window (six cells of the closing, the
seventeen cells of the Breen slide, six cells of the opening); `strandSlideLFlat_hom_eq` is the equation of 2-cells with the seven cells
of `strandSlideWhiskerLeft` (24 moves, BrickStrandSlideLM1–M4); `strandSlideLFlat_eq` the equation of isomorphisms.
That the flat chain IS the letter slide between the two openings is `BrickStrandSlideL`.

Names of the cells in the docstrings: `ou2 ou1 oH` are the three cells of `hexRVar₁ X T (Q ⊗ P)` (the unit of `a_{T,Q⊗P,X}`, the counit of
`a_{X,T,Q⊗P}` inverted, the hexagon `hexR X T (Q ⊗ P)`) and `oi2 oi1 oh` those of `hexRVar₁TensorLeft T X Q P`; `pu2 e1 pH`, `pi2 pi1 ph` the same
at `(P, Q)`; `f1 … e1⁻¹` are the seventeen cells of the Breen slide `slideWhiskerLeftFreeBreen X T P Q` with its Yang–Baxter opened by YB-L
(`f1` its counit frame, the same cell as `e1`; `ou2 … q2⁻¹` its unit frame, `q2` the same cell as `ou2`; `j1 j4 j7` its `a`-squares, `j3` its far
move, `ybL` the Yang–Baxter cell `tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q).symm`); `N0`, `N1` are the `a•`-squares
`assocInvNat (𝟙 X) (𝟙 T) (braid P Q)`, `assocInvNat (𝟙 T) (braid P Q) (𝟙 X)`; `tL`, `tL2` the unit constraints `tensorIdLeft X T (braid P Q)`,
`tensorIdLeft T X (braid P Q)`; `bI` the far move `(braidInterchange X P T Q)⁻¹`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The closing of the block `R(X; T, Q, P)`, the Breen slide of `X` across `T ⊗ b_{P,Q}` and the opening of the block `R(X; T, P, Q)`, as a flat
chain of twenty-nine cells on the ten-letter window. -/
def strandSlideLFlat (X T P Q : B) :
    (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≅
    assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P)) (whiskerRightIso ((tensorLeftIso₃₃ T (hexR X Q P)).symm) ((𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P)) (whiskerRightIso (((whiskerLeftEquivCounit T (assocCounit X Q P)).symm).symm) ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P))) (whiskerRightIso ((whiskerLeftEquivUnit T (assocUnit Q P X)).symm) (assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P)) (whiskerRightIso ((hexR X T (Q ⊗ P)).symm) (assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) (whiskerRightIso (((assocCounit X T (Q ⊗ P)).symm).symm) (braid X (T ⊗ (Q ⊗ P)) ≫ assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ((assocUnit T (Q ⊗ P) X).symm) ≪⊗≫
    whiskerRightIso ((assocCounit X T (P ⊗ Q)).symm) ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) (assocUnit T (Q ⊗ P) X) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q)) (whiskerRightIso ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).symm) (braid X (T ⊗ (Q ⊗ P)) ≫ assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ ((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid P Q)) (whiskerRightIso (hexR X T (Q ⊗ P)) (assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 X) (𝟙 T)) (braid P Q)) (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q))) (whiskerRightIso (assocNat (𝟙 T) (𝟙 X) (braid P Q)) ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P))) (whiskerRightIso (whiskerLeftEquivUnit T (assocUnit Q P X)) (assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q))) (whiskerRightIso ((whiskerLeftEquivCounit T (assocCounit X Q P)).symm) ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ (𝟙 T ⊗ₘ assocInv X Q P)) (whiskerRightIso (tensorLeftIso₃₃ T (hexR X Q P)) ((𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) (whiskerRightIso (tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q).symm) (assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q)) (whiskerRightIso ((tensorLeftIso₃₃ T (hexR X P Q)).symm) ((𝟙 T ⊗ₘ assocInv P Q X) ≫ (𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) (whiskerRightIso (((whiskerLeftEquivCounit T (assocCounit X P Q)).symm).symm) ((𝟙 T ⊗ₘ braid X (P ⊗ Q)) ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ (𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ braid X (P ⊗ Q))) (whiskerRightIso ((whiskerLeftEquivUnit T (assocUnit P Q X)).symm) ((𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q)) (whiskerRightIso ((hexR X T (P ⊗ Q)).symm) ((𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ braid X (T ⊗ (P ⊗ Q))) (whiskerRightIso ((assocNat (𝟙 T) (braid P Q) (𝟙 X)).symm) (assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ braid X (T ⊗ (P ⊗ Q)) ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ((assocUnit T (Q ⊗ P) X).symm) ≪⊗≫
    whiskerRightIso (((assocCounit X T (P ⊗ Q)).symm).symm) (braid X (T ⊗ (P ⊗ Q)) ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (braid X (T ⊗ (P ⊗ Q))) (whiskerRightIso (assocUnit T (P ⊗ Q) X) (((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso ((assocCounit X T (P ⊗ Q)).symm) (braid X (T ⊗ (P ⊗ Q)) ≫ assoc T (P ⊗ Q) X ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q)) (whiskerRightIso (hexR X T (P ⊗ Q)) (assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ braid X (P ⊗ Q))) (whiskerRightIso (whiskerLeftEquivUnit T (assocUnit P Q X)) (assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) (whiskerRightIso ((whiskerLeftEquivCounit T (assocCounit X P Q)).symm) ((𝟙 T ⊗ₘ braid X (P ⊗ Q)) ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q)) (whiskerRightIso (tensorLeftIso₃₃ T (hexR X P Q)) ((𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ≪⊗≫
    Iso.refl _

/-- **The slide identity of type L, 2-cells.** The flat chain equals the seven cells of `strandSlideWhiskerLeft`, both as `⊗≫` blocks on the
window. -/
theorem strandSlideLFlat_hom_eq (X T P Q : B) :
    𝟙 ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P)) ◁ ((tensorLeftIso₃₃ T (hexR X Q P)).inv ▷ ((𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P)) ◁ ((whiskerLeftEquivCounit T (assocCounit X Q P)).hom ▷ ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P))) ◁ ((whiskerLeftEquivUnit T (assocUnit Q P X)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P)) ◁ ((hexR X T (Q ⊗ P)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ◁ ((assocCounit X T (Q ⊗ P)).hom ▷ (braid X (T ⊗ (Q ⊗ P)) ≫ assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ◁ ((assocUnit T (Q ⊗ P) X).inv) ⊗≫
        (assocCounit X T (P ⊗ Q)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ◁ ((assocUnit T (Q ⊗ P) X).hom) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).inv ▷ (braid X (T ⊗ (Q ⊗ P)) ≫ assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ ((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid P Q)) ◁ ((hexR X T (Q ⊗ P)).hom ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 T)) (braid P Q)).hom ▷ (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 T) (𝟙 X) (braid P Q)).hom ▷ ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P))) ◁ ((whiskerLeftEquivUnit T (assocUnit Q P X)).hom ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q))) ◁ ((whiskerLeftEquivCounit T (assocCounit X Q P)).inv ▷ ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ (𝟙 T ⊗ₘ assocInv X Q P)) ◁ ((tensorLeftIso₃₃ T (hexR X Q P)).hom ▷ ((𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q)) ◁ ((tensorLeftIso₃₃ T (hexR X P Q)).inv ▷ ((𝟙 T ⊗ₘ assocInv P Q X) ≫ (𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((whiskerLeftEquivCounit T (assocCounit X P Q)).hom ▷ ((𝟙 T ⊗ₘ braid X (P ⊗ Q)) ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ (𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ braid X (P ⊗ Q))) ◁ ((whiskerLeftEquivUnit T (assocUnit P Q X)).inv ▷ ((𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((hexR X T (P ⊗ Q)).inv ▷ ((𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ braid X (T ⊗ (P ⊗ Q))) ◁ ((assocNat (𝟙 T) (braid P Q) (𝟙 X)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ braid X (T ⊗ (P ⊗ Q)) ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (Q ⊗ P) X).inv) ⊗≫
        (assocCounit X T (P ⊗ Q)).hom ▷ (braid X (T ⊗ (P ⊗ Q)) ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X (T ⊗ (P ⊗ Q))) ◁ ((assocUnit T (P ⊗ Q) X).hom ▷ (((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X T (P ⊗ Q)).inv ▷ (braid X (T ⊗ (P ⊗ Q)) ≫ assoc T (P ⊗ Q) X ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((hexR X T (P ⊗ Q)).hom ▷ (assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ braid X (P ⊗ Q))) ◁ ((whiskerLeftEquivUnit T (assocUnit P Q X)).hom ▷ (assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((whiskerLeftEquivCounit T (assocCounit X P Q)).inv ▷ ((𝟙 T ⊗ₘ braid X (P ⊗ Q)) ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q)) ◁ ((tensorLeftIso₃₃ T (hexR X P Q)).hom ▷ ((𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) =
    𝟙 ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X) ⊗≫
        (assocInvNat (𝟙 X) (𝟙 T) (braid P Q)).hom ▷ ((braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((tensorIdLeft X T (braid P Q)).hom ▷ ((braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((braidInterchange X P T Q).inv ▷ (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((tensorIdLeft T X (braid P Q)).inv ▷ (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 T) (𝟙 X) (braid P Q)).hom ▷ ((𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X)) ◁ ((assocInvNat (𝟙 T) (braid P Q) (𝟙 X)).hom) ⊗≫
        𝟙 (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) :=
  (strandSlideLFlat_moves₁ X T P Q).trans ((strandSlideLFlat_moves₂ X T P Q).trans ((strandSlideLFlat_moves₃ X T P Q).trans ((strandSlideLFlat_moves₄ X T P Q).trans ((strandSlideLFlat_moves₅ X T P Q).trans ((strandSlideLFlat_moves₆ X T P Q).trans ((strandSlideLFlat_moves₇ X T P Q).trans ((strandSlideLFlat_moves₈ X T P Q))))))))

set_option maxHeartbeats 1000000 in
/-- **The slide identity of type L, isomorphisms.** -/
theorem strandSlideLFlat_eq (X T P Q : B) : strandSlideLFlat X T P Q = strandSlideWhiskerLeft X T P Q := by
  unfold strandSlideLFlat strandSlideWhiskerLeft
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, tensorLeftIso₆₆_symm, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P)) ◁ ((tensorLeftIso₃₃ T (hexR X Q P)).inv ▷ ((𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P)) ◁ ((whiskerLeftEquivCounit T (assocCounit X Q P)).hom ▷ ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P))) ◁ ((whiskerLeftEquivUnit T (assocUnit Q P X)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P)) ◁ ((hexR X T (Q ⊗ P)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ◁ ((assocCounit X T (Q ⊗ P)).hom ▷ (braid X (T ⊗ (Q ⊗ P)) ≫ assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ◁ ((assocUnit T (Q ⊗ P) X).inv) ⊗≫
        (assocCounit X T (P ⊗ Q)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ braid X (T ⊗ (Q ⊗ P))) ◁ ((assocUnit T (Q ⊗ P) X).hom) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).inv ▷ (braid X (T ⊗ (Q ⊗ P)) ≫ assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ ((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid P Q)) ◁ ((hexR X T (Q ⊗ P)).hom ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((whiskerNatRight (braidNat (𝟙 X) (𝟙 T)) (braid P Q)).hom ▷ (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 T) (𝟙 X) (braid P Q)).hom ▷ ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ (𝟙 T ⊗ₘ braid X (Q ⊗ P))) ◁ ((whiskerLeftEquivUnit T (assocUnit Q P X)).hom ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q))) ◁ ((whiskerLeftEquivCounit T (assocCounit X Q P)).inv ▷ ((𝟙 T ⊗ₘ braid X (Q ⊗ P)) ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ (𝟙 T ⊗ₘ assocInv X Q P)) ◁ ((tensorLeftIso₃₃ T (hexR X Q P)).hom ▷ ((𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q)) ◁ ((tensorLeftIso₃₃ T (hexR X P Q)).inv ▷ ((𝟙 T ⊗ₘ assocInv P Q X) ≫ (𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((whiskerLeftEquivCounit T (assocCounit X P Q)).hom ▷ ((𝟙 T ⊗ₘ braid X (P ⊗ Q)) ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ (𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ braid X (P ⊗ Q))) ◁ ((whiskerLeftEquivUnit T (assocUnit P Q X)).inv ▷ ((𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((hexR X T (P ⊗ Q)).inv ▷ ((𝟙 T ⊗ₘ (braid P Q ⊗ₘ 𝟙 X)) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ braid X (T ⊗ (P ⊗ Q))) ◁ ((assocNat (𝟙 T) (braid P Q) (𝟙 X)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q) ≫ braid X (T ⊗ (P ⊗ Q)) ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (Q ⊗ P) X).inv) ⊗≫
        (assocCounit X T (P ⊗ Q)).hom ▷ (braid X (T ⊗ (P ⊗ Q)) ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X (T ⊗ (P ⊗ Q))) ◁ ((assocUnit T (P ⊗ Q) X).hom ▷ (((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocCounit X T (P ⊗ Q)).inv ▷ (braid X (T ⊗ (P ⊗ Q)) ≫ assoc T (P ⊗ Q) X ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((hexR X T (P ⊗ Q)).hom ▷ (assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ braid X (P ⊗ Q))) ◁ ((whiskerLeftEquivUnit T (assocUnit P Q X)).hom ▷ (assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((whiskerLeftEquivCounit T (assocCounit X P Q)).inv ▷ ((𝟙 T ⊗ₘ braid X (P ⊗ Q)) ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q)) ◁ ((tensorLeftIso₃₃ T (hexR X P Q)).hom ▷ ((𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X))) ⊗≫
        𝟙 (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X) ⊗≫
        (assocInvNat (𝟙 X) (𝟙 T) (braid P Q)).hom ▷ ((braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((tensorIdLeft X T (braid P Q)).hom ▷ ((braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q)) ◁ ((braidInterchange X P T Q).inv ▷ (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((tensorIdLeft T X (braid P Q)).inv ▷ (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 T) (𝟙 X) (braid P Q)).hom ▷ ((𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q)) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q)).inv ▷ (assocInv T (Q ⊗ P) X)) ⊗≫
        (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X)) ◁ ((assocInvNat (𝟙 T) (braid P Q) (𝟙 X)).hom) ⊗≫
        𝟙 (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X)) := strandSlideLFlat_hom_eq X T P Q
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
