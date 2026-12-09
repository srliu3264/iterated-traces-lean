import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3c

/-!
# Region 6f₃FBa of the MIRROR mate identity: the frame side of brick FBᵐ

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; the mirror of SU2's Region6f3FBa — with a real asymmetry). In the
mirror chain node F is the LEFT-block-first opening at `(R', S, S', R)` (`blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R`), and
B1ᵐ is a units form: the package `cyclicShiftMirrorHalfLToHex` (Region6f2cᵐ) is four unit cancellations and `η⁻¹_{S'⊗R,R',S}`. Hence the frame cells of brick FB —
(A) `Front ≅ a•_{Z,S,R'} ⊙ (a_{R,S',S} ⊗ R')` and (C) `Back ⊙ a_{S,R',Z} ≅ S ⊗ a_{R',R,S'}`, B1's head and tail cells read through a counit/unit (SU2's FB-A, FB-C) — are
PLAIN UNITS in the mirror: (A)ᵐ is the counit `ε_{R',S⊗S',R}` on `Front'`'s last letter `a•_{R',S⊗S',R}` against `WordL'`'s first letter `a_{R',S⊗S',R}`, (C)ᵐ the two units
`η⁻¹_{S',R⊗R',S}` (`WordL'`'s last letter against `Back'`'s first) and `η⁻¹_{S'⊗R,R',S}` (`Back'`'s last letter against the trailing `a•`). Only the middle pentagon survives,
as `(pentRev R' S' R S)⁻¹` (dictionary `pentagonator ↔ pentRev`); the fusion is `tensorRightComp₃ … S` of `WordL'`'s `− ⊗ S` triple (CS's fit check 12:0xZ: FITS Stage 3's
frame vocabulary).

* `cyclicShiftMirrorFPartFrame R R' S S'` — brick FBᵐ's right-hand side; `fPartKZMirror_eq_frame : cyclicShiftMirrorFPartKZ = cyclicShiftMirrorFPartFrame` is proved in
  Region6f3FB (mirror) through Region6f3FBz, Region6f3FBp and the moves of Region6f3FBm.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Brick FBᵐ, right-hand side: the three `− ⊗ S` letters of `WordL'` fused into `hexRTgt R' S' R ⊗ S` (`tensorRightComp₃`; the `R' ⊗ −` triple is already
`R' ⊗ hexRTgt S S' R` in three letters), then frame cells only — (A)ᵐ the counit `ε_{R',S⊗S',R}` on `Front'`'s last letter against `WordL'`'s first,
`pentRev R' S' R S` inverted on `a•_{R',S',R⊗S} ⊙ a•_{R'⊗S',R,S}`, (C)ᵐ the two units `η⁻¹_{S',R⊗R',S}` (`WordL'`'s last letter against `Back'`'s first) and
`η⁻¹_{S'⊗R,R',S}` (`Back'`'s last letter against the trailing `a•`). -/
def cyclicShiftMirrorFPartFrame (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≅
      assoc R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) ≫ assocInv R' (S' ⊗ R) S ≫ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S)
      (whiskerRightIso (tensorRightComp₃ (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S) (assoc S' (R ⊗ R') S ≫ blockBraidBack R' S S' R ≫ assocInv (S' ⊗ R) R' S)) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R))
      (whiskerRightIso (assocCounit R' (S ⊗ S') R) ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ blockBraidBack R' S S' R ≫ assocInv (S' ⊗ R) R' S)) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)))
      (whiskerRightIso (pentRev R' S' R S).symm ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ blockBraidBack R' S S' R ≫ assocInv (S' ⊗ R) R' S)) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit S' (R ⊗ R') S).symm ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S)) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S))
      (assocUnit (S' ⊗ R) R' S).symm ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
