import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryEAM3

/-!
# BRK-B(E|A): the boundary between the closing of an open block and the slide across `a`, in normal form

Brick BRK-B(E|A) (G1 hand RB, 2026-12-02, with SU2's boundary engine; used by `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3: the
head half of the type-A strand-slide identity, and the end of the block before the first slide of `cyclicShiftSlideWHexMid` in the normal
form of the `P'`-side, Region6f5a, at the letters `X P Q T = S S' R' R`), generic in a braided monoidal bicategory and in the letters
`X P Q T`, stated on the bare window: the ten letters `(X ⊗ a_{P,Q,T}) ⊙ R(X; P, Q, T)` (the source word of `strandSlideAssoc X P Q T`),
no letter of any surrounding word. A strand `X` whose block crossing with `P ⊗ (Q ⊗ T)` is OPEN in the bracketing `R(X; P, Q, T)` (the three single crossings with their
associators: `b_{X,P⊗(Q⊗T)}` opened by `hexRVar₁ X P (Q ⊗ T)` and `hexRVar₁TensorLeft P X Q T`) slides across the letter `a_{P,Q,T}`: the landed
slide `braidNat (𝟙 X) (assoc P Q T)` acts on the CLOSED crossing, so the block is first closed (`E`, the inverse of the R-opening) and the slide
(the BRK-A slide in normal form, `slideAssocNF X P Q T`) opens it again: the two closing hexagons are the opening hexagons of the slide (BRK-A's
faces 10 and 7); they cancel, and so do the unit pairs of `a_{P,Q⊗T,X}` and `P ⊗ a_{Q,T,X}`, after two mate rewrites of the unit frames (the two
pentagon variations of BrickSlideBoundaryLAK). The crossings of `X` with `P`, `Q`, `T` are never merged.
`slideBoundaryEA` is the boundary as it comes out of the closing and the slide (thirteen cells: `(hexRVar₁TensorLeft P X Q T)⁻¹`,
`(hexRVar₁ X P (Q ⊗ T))⁻¹`, the eleven cells of the BRK-A slide up to face 6); `slideBoundaryEANF` is its normal form (seven cells: the
unit insertions `u1 u2`, the inverse last variation `(varSrcLast (assocUnit X P (Q⊗T)) (pentagonator X P Q T).symm)⁻¹`, BRK-A's faces 9b
9a inverted (`b_{X,P}` across `a`), the inverse last variation of `π_{P,X,Q,T}` along `P ⊗ a_{X,Q,T}`, BRK-A's face 6 inverted (`b_{X,Q}`
across `a`)). `slideBoundaryEA_hom_eq_NF` is the equation of 2-cells (16 moves, BrickSlideBoundaryEAM1–M3),
`slideBoundaryEA_eq_NF` the equation of isomorphisms.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The boundary E|A on its bare window: the closing `(hexRVar₁TensorLeft P X Q T)⁻¹`, `(hexRVar₁ X P (Q ⊗ T))⁻¹` of the open block `R(X; P, Q, T)`, then the head of the slide across `a_{P,Q,T}` (BRK-A's four unit insertions and faces 11–6, inverted). -/
def slideBoundaryEA (X P Q T : B) :
    (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
    assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) (whiskerRightIso ((hexRVar₁TensorLeft P X Q T).symm) (assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T)) ((hexRVar₁ X P (Q ⊗ T)).symm) ≪⊗≫
    whiskerRightIso ((assocCounit X (P ⊗ Q) T).symm) ((𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X P Q) T).symm) (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T))) (assocUnit P (Q ⊗ T) X) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X) (whiskerRightIso (whiskerLeftEquivUnit P (assocUnit Q T X)) (assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) (whiskerRightIso (((pentagonator X P Q T).symm).symm) (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) (whiskerRightIso (((hexR X P (Q ⊗ T)).symm).symm) ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) (whiskerRightIso ((tensorIdRight (braid X P) Q T).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) (whiskerRightIso ((pentagonator P X Q T).symm) ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) (whiskerRightIso (((tensorLeftIso₃₃ P (hexR X Q T)).symm).symm) ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).symm) ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    Iso.refl _

/-- The normal form of the boundary E|A: seven cells, the two hexagon pairs and the two unit pairs cancelled. -/
def slideBoundaryEANF (X P Q T : B) :
    (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
    assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit X (P ⊗ Q) T).symm) ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X P Q) T).symm) (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).symm) ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) (whiskerRightIso ((tensorIdRight (braid X P) Q T).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) (whiskerRightIso ((varSrcLast (whiskerLeftEquivUnit P (assocUnit X Q T)) ((α_ (assoc P X Q ⊗ₘ 𝟙 T) (assoc P (X ⊗ Q) T) (𝟙 P ⊗ₘ assoc X Q T)) ≪≫ pentagonator P X Q T)).symm) ((𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).symm) ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    Iso.refl _

/-- **BRK-B(E|A).** The closing of the open block `R(X; P, Q, T)` followed by the head of the slide across `a_{P,Q,T}` equals its normal form. At the level of 2-cells, both sides as `⊗≫` blocks on the bare window: the form a word cites by a literal `rw` after
one coherence step that frames the window by the word's remaining letters. -/
theorem slideBoundaryEA_hom_eq_NF (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((hexRVar₁TensorLeft P X Q T).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T)) ◁ ((hexRVar₁ X P (Q ⊗ T)).inv) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T))) ◁ ((assocUnit P (Q ⊗ T) X).hom) ⊗≫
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
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv ▷ ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (whiskerLeftEquivUnit P (assocUnit X Q T)) ((α_ (assoc P X Q ⊗ₘ 𝟙 T) (assoc P (X ⊗ Q) T) (𝟙 P ⊗ₘ assoc X Q T)) ≪≫ pentagonator P X Q T)).inv ▷ ((𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) :=
  (slideBoundaryEA_moves₁ X P Q T).trans ((slideBoundaryEA_moves₂ X P Q T).trans ((slideBoundaryEA_moves₃ X P Q T).trans ((slideBoundaryEA_moves₄ X P Q T).trans ((slideBoundaryEA_moves₅ X P Q T).trans ((slideBoundaryEA_moves₆ X P Q T))))))

set_option maxHeartbeats 1000000 in
/-- **BRK-B(E|A).** The closing of the open block `R(X; P, Q, T)` followed by the head of the slide across `a_{P,Q,T}` equals its normal form. -/
theorem slideBoundaryEA_eq_NF (X P Q T : B) : slideBoundaryEA X P Q T = slideBoundaryEANF X P Q T := by
  unfold slideBoundaryEA slideBoundaryEANF
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((hexRVar₁TensorLeft P X Q T).inv ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T)) ◁ ((hexRVar₁ X P (Q ⊗ T)).inv) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T))) ◁ ((assocUnit P (Q ⊗ T) X).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).hom ▷ (assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((pentagonator X P Q T).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((hexR X P (Q ⊗ T)).hom ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((pentagonator P X Q T).inv ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocCounit X (P ⊗ Q) T).inv ▷ ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((whiskerRightEquivCounit (assocCounit X P Q) T).inv ▷ (assoc X (P ⊗ Q) T ≫ (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (assocUnit X P (Q ⊗ T)) (pentagonator X P Q T).symm).inv ▷ ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T) ◁ ((tensorIdRight (braid X P) Q T).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).inv ▷ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T)) ◁ ((varSrcLast (whiskerLeftEquivUnit P (assocUnit X Q T)) ((α_ (assoc P X Q ⊗ₘ 𝟙 T) (assoc P (X ⊗ Q) T) (𝟙 P ⊗ₘ assoc X Q T)) ≪≫ pentagonator P X Q T)).inv ▷ ((𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).inv ▷ ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) := slideBoundaryEA_hom_eq_NF X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
