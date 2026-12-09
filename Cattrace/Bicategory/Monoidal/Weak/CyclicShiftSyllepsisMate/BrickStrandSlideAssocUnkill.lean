import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAssocUnkillM4

/-!
# The un-kill through the type-A strand slide: the nested form is the block form

Brick (G1 hand RB2, 2026-12-02, with SU2's move engine; used by `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD block, the
normal form of the `P'`-side, Region6f5a, at the letters `X P Q T = S S' R' R`), generic in a symmetric monoidal bicategory and in the
letters `X P Q T`, stated on the bare window: the seven letters `(X ⊗ a_{P,Q,T}) ⊙ a•_{X,P,Q⊗T} ⊙ (b_{X,P} ⊗ (Q⊗T)) ⊙ a_{P,X,Q⊗T} ⊙
(P ⊗ a•_{X,Q,T}) ⊙ (P ⊗ (b_{X,Q} ⊗ T)) ⊙ (P ⊗ a_{Q,X,T})`. A strand `X` crosses `P` and `Q`, in the bracketing `R(X; P, Q, T)` up to the letter `P ⊗ a_{Q,X,T}`; its crossing with `T` is created by
an un-kill of the pair `b_{X,T} b_{T,X}` behind that letter, and `X` then slides across `a_{P,Q,T}` (LA's type-A cell `strandSlideAssoc X P Q T`,
after the inverse counits of `P ⊗ a_{Q,T,X}` and `a_{P,Q⊗T,X}` have inserted the last two letters of `R(X; P, Q, T)` with their partners). The
un-kill comes in the nested form `(whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T)))⁻¹` (a strand of
`syllepsisHexRStrandsW`); the slide carries the first letter of the pair back across `a_{P,Q,X⊗T}`. By SL-La in block form the same 2-cell is:
the head of the slide `strandSlideAssocHead X P Q T` (its first ten cells: they do not touch the third crossing), the un-kill in BLOCK form
`(whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T))⁻¹` in front of `a_{P,Q,X⊗T}` — the form in which BRK-N
(`braid_kill_through_interchange_right_eq`) states a kill — the second letter of the pair carried across `a_{P,Q,X⊗T}`
(`(tensorIdLeft P Q (braid T X))⁻¹`, `assocNat (𝟙 P) (𝟙 Q) (braid T X)`), and one pentagon cell, the first variation
`varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm` of `π⁻¹_{P,Q,T,X}` (what remains of the two inserted pairs, `pentVar₂ P Q T X`
and the last unit removal of the slide after two zigzags).
`strandSlideAssocUnkill` is the nested form (four cells), `strandSlideAssocUnkillBlock` the block form (five cells, the first the
ten-cell head `strandSlideAssocHead X P Q T` of BrickStrandSlideAssocUnkillW), both
`… ≅ L(X; P, Q, T) ⊙ (a_{P,Q,T} ⊗ X) ⊙ a_{P,Q⊗T,X} ⊙ (P ⊗ a_{Q,T,X}) ⊙ (P ⊗ (Q ⊗ b_{T,X}))`; `strandSlideAssocUnkill_hom_eq_Block` is the
equation of 2-cells (10 moves, BrickStrandSlideAssocUnkillW, M1–M4), `strandSlideAssocUnkill_eq_Block` the equation
of isomorphisms.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The un-kill of `b_{X,T} b_{T,X}` in nested form behind `P ⊗ a_{Q,X,T}`, the inverse counits of `P ⊗ a_{Q,T,X}` and `a_{P,Q⊗T,X}` completing `R(X; P, Q, T)`, then the type-A slide `strandSlideAssoc X P Q T`. -/
def strandSlideAssocUnkill (X P Q T : B) :
    (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≅
    assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ((whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T))).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) (whiskerRightIso ((whiskerLeftEquivCounit P (assocCounit Q T X)).symm) ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) (whiskerRightIso ((assocCounit P (Q ⊗ T) X).symm) ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ≪⊗≫
    whiskerRightIso (strandSlideAssoc X P Q T) (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) ≪⊗≫
    Iso.refl _

/-- The same in block form: the head `strandSlideAssocHead X P Q T` of the type-A slide, the un-kill `(whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T))⁻¹` in front of `a_{P,Q,X⊗T}`, its second letter across that letter, the pentagon variation `varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm`. -/
def strandSlideAssocUnkillBlock (X P Q T : B) :
    (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≅
    assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)) :=
  Iso.refl _ ≪⊗≫
    strandSlideAssocHead X P Q T ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) (whiskerRightIso ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).symm) (assoc P Q (X ⊗ T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) (whiskerRightIso ((tensorIdLeft P Q (braid T X)).symm) (assoc P Q (X ⊗ T))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) (assocNat (𝟙 P) (𝟙 Q) (braid T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) (whiskerRightIso ((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)) ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ≪⊗≫
    Iso.refl _

/-- **The un-kill through the type-A strand slide.** The nested form equals the block form. At the level of 2-cells, both sides as `⊗≫` blocks on the bare window: the form a word cites by a literal `rw` after
one coherence step that frames the window by the word's remaining letters. -/
theorem strandSlideAssocUnkill_hom_eq_Block (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ◁ ((whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T))).inv) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (strandSlideAssoc X P Q T).hom ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) =
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        (strandSlideAssocHead X P Q T).hom ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ (((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) :=
  (strandSlideAssocUnkill_moves₁ X P Q T).trans ((strandSlideAssocUnkill_moves₂ X P Q T).trans ((strandSlideAssocUnkill_moves₃ X P Q T).trans ((strandSlideAssocUnkill_moves₄ X P Q T))))

set_option maxHeartbeats 1000000 in
/-- **The un-kill through the type-A strand slide.** The nested form equals the block form. -/
theorem strandSlideAssocUnkill_eq_Block (X P Q T : B) : strandSlideAssocUnkill X P Q T = strandSlideAssocUnkillBlock X P Q T := by
  unfold strandSlideAssocUnkill strandSlideAssocUnkillBlock
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ◁ ((whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T))).inv) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (strandSlideAssoc X P Q T).hom ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        (strandSlideAssocHead X P Q T).hom ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ (((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) := strandSlideAssocUnkill_hom_eq_Block X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
