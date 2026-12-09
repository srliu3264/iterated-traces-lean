import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT8
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBaPent
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTFBa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# Region 6fTFBa of the MIRROR mate identity: the frame cells of brick FBΘᵐ

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; pair 3 of the Θᵐ half). The reverse asymmetry with SU2's FBΘ: the lower
chain's B3 is UNITS (HalfL) and FBΘ's frame reads B3's head unit through the kill's counit; the mirror's B3ᵐ is CR's B1 pattern — the MATES `blockBraidFrontHalfRHead R' R S' S`,
`blockBraidHalfRBackTail R' R S' S` — the very cells SU2's FB-A/FB-C handle on the M side, here at the letters `(R', R, S', S)`. So FBΘᵐ's frame is:

* `cyclicShiftMirrorThetaMidFrame` — `(pentVar₃ S' R' S R)⁻¹` read through the counit of `a•_{S',R',S} ⊗ R ⊣ a_{S',R',S} ⊗ R` (the mirror of SU2's `cyclicShiftThetaMidFrame`);
  `pentVar₃_unit_eq_thetaMidFrameMirror` (the FBΘ-0 generic `unit_hom_eq_whiskerLeft_varSrcFirst` with the right zigzag `whiskerLeftEquiv_assocUnit_assocCounit_left_mirror`);
* `killThetaLMirror_unit₁_eq`: `K_Lᵐ`'s cell (1), `(whiskerRightEquivCounit (assocCounit S' R' S) R).symm`, is the unit `whiskerRightEquivUnit (assocCounit S' R' S).symm R`
  (its cell (3) is `whiskerRightEquivUnit (assocUnit R' S S') R` by SU2's `killL_unit_eq R' R S' S`);
* `cyclicShiftMirrorThetaFPartFrame` — brick FBΘᵐ's right-hand side: yΘ2ᵐ's remaining hexagon `(tensorLeftIso₃₃ S' (hexS R' S R))⁻¹`, then frame cells only —
  the middle frame cell, SU2's landed frame cell (A) `cyclicShiftFrontFrame R' R S' S` (B3ᵐ's head mate through `K_Lᵐ`'s unit (3): FB-A `frontHalfRHead_unit_eq_frontFrame R' R S' S`),
  B3ᵐ's tail mate `blockBraidHalfRBackTail R' R S' S` as is (a composite of pentagon variations and unit cells by CR's B1 definition — in the Stage 3 vocabulary, CS 14:5xZ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The Θᵐ middle frame cell: `(pentVar₃ S' R' S R)⁻¹` read through the counit of `a•_{S',R',S} ⊗ R ⊣ a_{S',R',S} ⊗ R` — from
`a_{S'⊗R',S,R} ⊙ a_{S',R',S⊗R} ⊙ (S' ⊗ a•_{R',S,R})` to `(a_{S',R',S} ⊗ R) ⊙ a_{S',Qᵐ,R}` (`Qᵐ = R' ⊗ S`; the mirror of SU2's `cyclicShiftThetaMidFrame`). -/
def cyclicShiftMirrorThetaMidFrame (R R' S S' : B) :
    assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≅ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R :=
  varSrcFirst (whiskerRightEquivCounit (assocUnit S' R' S).symm R) (pentVar₃ S' R' S R).symm

/-- `(pentVar₃ S' R' S R)⁻¹` followed by `K_Lᵐ`'s unit (1) (as the unit `(a•_{S',R',S} ⊙ a_{S',R',S}) ⊗ R`) is the Θᵐ middle frame cell under `a•_{S',R',S} ⊗ R`
(the FBΘ-0 generic `unit_hom_eq_whiskerLeft_varSrcFirst`; the triangle is the right zigzag `whiskerLeftEquiv_assocUnit_assocCounit_left_mirror R S R' S'`). -/
theorem pentVar₃_unit_eq_thetaMidFrameMirror (R R' S S' : B) :
    (pentVar₃ S' R' S R).inv ≫ (λ_ (assoc S' (R' ⊗ S) R)).inv ≫ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ▷ assoc S' (R' ⊗ S) R =
      (assocInv S' R' S ⊗ₘ 𝟙 R) ◁ (cyclicShiftMirrorThetaMidFrame R R' S S').hom ≫
        (α_ (assocInv S' R' S ⊗ₘ 𝟙 R) (assoc S' R' S ⊗ₘ 𝟙 R) (assoc S' (R' ⊗ S) R)).inv :=
  unit_hom_eq_whiskerLeft_varSrcFirst (whiskerRightEquivUnit (assocCounit S' R' S).symm R) (whiskerRightEquivCounit (assocUnit S' R' S).symm R)
    (whiskerLeftEquiv_assocUnit_assocCounit_left_mirror R S R' S') (pentVar₃ S' R' S R).symm

/-- `K_Lᵐ`'s cell (1), `(whiskerRightEquivCounit (assocCounit S' R' S) R).symm`, is the unit `whiskerRightEquivUnit (assocCounit S' R' S).symm R`
(`whiskerRightEquivCounit_symm_eq` at `(assocCounit S' R' S).symm`, `Iso.symm_symm_eq`). -/
theorem killThetaLMirror_unit₁_eq (R R' S S' : B) :
    (whiskerRightEquivCounit (assocCounit S' R' S) R).symm = whiskerRightEquivUnit (assocCounit S' R' S).symm R := by
  have h := whiskerRightEquivCounit_symm_eq (assocCounit S' R' S).symm R
  rw [Iso.symm_symm_eq] at h
  rw [h, Iso.symm_symm_eq]

/-- Brick FBΘᵐ, right-hand side: yΘ2ᵐ's remaining hexagon `(tensorLeftIso₃₃ S' (hexS R' S R))⁻¹` (the closing of `WordR`'s `S' ⊗ −` triple), then frame cells only —
`cyclicShiftMirrorThetaMidFrame` on `a_{S'⊗R',S,R} ⊙ a_{S',R',S⊗R} ⊙ (S' ⊗ a•_{R',S,R})`, SU2's frame cell (A) `cyclicShiftFrontFrame R' R S' S` on `Front'`,
B3ᵐ's tail mate `blockBraidHalfRBackTail R' R S' S` on `(S' ⊗ a•_{R,R',S}) ⊙ Back' ⊙ a_{S',R,Qᵐ}`. -/
def cyclicShiftMirrorThetaFPartFrame (R R' S S' : B) :
    (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ≫ assoc S' R (R' ⊗ S) ≅
      assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R))
      (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' S R)).symm (blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorThetaMidFrame R R' S S') ((𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S)
      (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))
      (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
