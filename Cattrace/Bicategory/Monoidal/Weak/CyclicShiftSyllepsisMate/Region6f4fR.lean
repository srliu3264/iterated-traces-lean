import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fD

/-!
# Region 6f₄f-R: the restricted blocks of s3, s4, s5

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; item (C) `reduce₅_eq_red`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The s4 block of `cyclicShiftReduce₅` restricted to its six letters: `assocNat`/`tensorIdLeft`, frame F, `assocInvNat`/`tensorIdRight`,
`(braidInterchange R S S' R').symm`; `l0 ⊙ … ⊙ l5 ≅ (b_{R,S'} ⊗ 𝟙 (S⊗R')) ⊙ (𝟙 (S'⊗R) ⊗ b_{S,R'}) ⊙ a•_{S'⊗R,R',S}`. -/
def cyclicShiftRed₅FrontBlock (R R' S S' : B) : assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≅ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid S R')).symm ≪≫ whiskerRightIso (tensorIdLeft R S' (braid S R')) (assoc R S' (R' ⊗ S))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R ⊗ S') ⊗ₘ braid S R')) (whiskerRightIso (cyclicShiftFrameF R R' S S') (((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R ⊗ S') ⊗ₘ braid S R')) ((assocInvNat (braid R S') (𝟙 R') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S)) ≪⊗≫
    whiskerRightIso (braidInterchange R S S' R').symm (assocInv (S' ⊗ R) R' S) ≪⊗≫
    Iso.refl _

/-- The frame part of the s3 block restricted to its seven letters: frame E, `assocNat (𝟙 S') (braid R R') (𝟙 S)`, the unit pair. -/
def cyclicShiftRed₅EBlock (R R' S S' : B) : ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≅ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftFrameE R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S') (braid R R') (𝟙 S)) ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R R' S).symm).symm ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

/-- The frame part of the s5 block restricted to its five letters: `pentagonator S' R R' S`, `assocCounit (S' ⊗ R) R' S`,
`assocNat (𝟙 S') (𝟙 R) (braid S R')` with `tensorIdLeft`. -/
def cyclicShiftRed₅PentBlock (R R' S S' : B) : (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≅ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid S R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S) (pentagonator S' R R' S) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid S R')) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) (assoc S' R (R' ⊗ S))) ≪⊗≫
    (whiskerRightIso (tensorIdLeft S' R (braid S R')).symm (assoc S' R (R' ⊗ S)) ≪≫ assocNat (𝟙 S') (𝟙 R) (braid S R')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
