import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5

/-!
# Region 6e₆ of the lower mate identity: `M₆ = M₇` — slide_W at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3a, step 6e₆ = second half of 6e₅).
The fused letter `a•_{R',R,S'} ⊙ b_{W,S'}` of Region6e5 is `hexSSrc R' R S' ⊙ a_{S',R',R}` up to the counit `ε_{S',R',R}`
(`hexSSrc R' R S' = a•_{R',R,S'} ⊙ b_{W,S'} ⊙ a•_{S',R',R}`). Four rewrites at the Iso level, no coherence proof:

* `cyclicShiftSlideWLetter R R' S' : hexSSrc R' R S' ≫ assoc S' R' R ≅ assocInv R' R S' ≫ braid W S'` (the counit, framed);
* `cyclicShiftSlideWHex` — the slide `braidNat (𝟙 S) (a• ≫ b)` at strand level: N1 along the letter iso (`braidNat_id_conj_weak`), N2 for
  `hexSSrc ⊙ a` (`braidNat_id_comp_weak`), N1 at `hexS R' R S'` (`braidNat_id_hexSSrc S S' R' R`), the expansion across `hexSTgt R' R S'`
  (`braidNat_id_hexSTgt_expand S S' R' R`); the remaining atoms are the letter slides `braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')`,
  `braidNat (𝟙 S) (assocInv R' S' R)`, `braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)`, `braidNat (𝟙 S) (assoc S' R' R)`, the tensorators
  (`tensorLeftComp`, `tensorRightComp`), the whiskers `tlWhisk S (hexS R' R S')`, `trWhisk (hexS R' R S') S`, `tlWhisk S μ`, `trWhisk μ S`;
* `slideW_eq_hex` — PROVED (the four `rw`, then `rfl`);
* `cyclicShiftSlideWStrand`, `slideWFused_eq_strand`; `cyclicShiftLambdaRCore₂`, `lambdaRCore_eq₂`; `cyclicShiftMateStrand₄` (= `M₇`),
  `mateStrand_eq₄ : cyclicShiftMateStrand₃ = cyclicShiftMateStrand₄` — PROVED (`rw` + `rfl` on the named suffixes, as in Region6e5).

The two single-strand slides inside (`braidNat (𝟙 S) (braid R S')`, `braidNat (𝟙 S) (braid R' S')`) are exposed by `braidNat_tensor_snd_left (braid R S') R' S`
and `braidNat_tensor_snd_right (braid R' S') R S` (BraidingNaturalityTensorFactor; `.hom`-level words) when 6f needs them — not here.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6e6.lean`).** Atom map as in 6a–6e₅; `hexSSrc/hexSTgt/hexS R' R S' ↦ hexRSrc/hexRTgt/hexR`
at the mirror letters, `assocCounit ↦ assocUnit`, `assoc ↔ assocInv` as in 6a. The mirror's moving strand is the FIRST argument of `braidNat`, so the four
rewrites use the first-slot twins: N1/N2 of the form `braidNat g (𝟙 Z)` (Region6e5a's note; `tlWhisk ↔ trWhisk`, `tensorLeftComp ↔ tensorRightComp`,
the paste with its two squares exchanged) and their `hexR` instances — the mirror of Region6e5b (`braidNat_hexRSrc_id`, `braidNat_hexRTgt_id_expand`),
one module by the same two proofs. The `rfl`s transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The fused letter `a•_{R',R,S'} ⊙ b_{W,S'}` is `hexSSrc R' R S' ⊙ a_{S',R',R}` up to the counit `ε_{S',R',R}`. -/
def cyclicShiftSlideWLetter (R R' S' : B) :
    hexSSrc R' R S' ≫ assoc S' R' R ≅ assocInv R' R S' ≫ braid (R' ⊗ R) S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv R' R S' ≫ braid (R' ⊗ R) S') (assocCounit S' R' R) ≪⊗≫ Iso.refl _

/-- The slide of `S` across the fused letter at strand level: N1 along `cyclicShiftSlideWLetter`, N2 (`hexSSrc ⊙ a`), N1 at `hexS R' R S'`,
the expansion across `hexSTgt R' R S'` — the letter slides `braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')`, `braidNat (𝟙 S) (assocInv R' S' R)`,
`braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)`, `braidNat (𝟙 S) (assoc S' R' R)` between the tensorators and the two `hexS` whiskers. -/
def cyclicShiftSlideWHex (R R' S S' : B) :
    (𝟙 S ⊗ₘ (assocInv R' R S' ≫ braid (R' ⊗ R) S')) ≫ braid S (S' ⊗ (R' ⊗ R)) ≅ braid S (R' ⊗ (R ⊗ S')) ≫ ((assocInv R' R S' ≫ braid (R' ⊗ R) S') ⊗ₘ 𝟙 S) :=
  whiskerRightIso (tlWhisk S (cyclicShiftSlideWLetter R R' S')).symm (braid S (S' ⊗ (R' ⊗ R))) ≪≫
      (whiskerRightIso (tensorLeftComp S (hexSSrc R' R S') (assoc S' R' R)).symm (braid S (S' ⊗ (R' ⊗ R))) ≪≫
        squarePaste
          (whiskerRightIso (tlWhisk S (hexS R' R S')) (braid S ((S' ⊗ R') ⊗ R)) ≪≫
          (whiskerRightIso (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).symm (braid S ((S' ⊗ R') ⊗ R)) ≪≫
            squarePaste (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S'))
              (whiskerRightIso (tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).symm (braid S ((S' ⊗ R') ⊗ R)) ≪≫
                squarePaste (braidNat (𝟙 S) (assocInv R' S' R)) (braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)) ≪≫
                whiskerLeftIso (braid S (R' ⊗ (S' ⊗ R))) (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S)) ≪≫
            whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S)) ≪≫
          whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (trWhisk (hexS R' R S') S).symm)
          (braidNat (𝟙 S) (assoc S' R' R)) ≪≫
        whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (hexSSrc R' R S') (assoc S' R' R) S)) ≪≫
      whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (trWhisk (cyclicShiftSlideWLetter R R' S') S)

/-- The fused slide at strand level (N1, N2, N1 at `hexS`, the expansion). -/
theorem slideW_eq_hex (R R' S S' : B) :
    braidNat (𝟙 S) (assocInv R' R S' ≫ braid (R' ⊗ R) S') = cyclicShiftSlideWHex R R' S S' := by
  rw [braidNat_id_conj_weak S (cyclicShiftSlideWLetter R R' S'), braidNat_id_comp_weak, braidNat_id_hexSSrc, braidNat_id_hexSTgt_expand]
  rfl

/-- `cyclicShiftSlideWFused` with the fused slide at strand level (`cyclicShiftSlideWHex`). -/
def cyclicShiftSlideWStrand (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ (((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ braid S (S' ⊗ (R' ⊗ R))) ≫ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S')) (braid S (S' ⊗ (R' ⊗ R))) ≪⊗≫
      cyclicShiftSlideWHex R R' S S' ≪⊗≫
      whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm)
      (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (hexR (R' ⊗ R) S' S).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) (assocUnit S' S (R' ⊗ R)).symm ≪⊗≫
    Iso.refl _

/-- The fused tail is the strand-level tail (`slideW_eq_hex`). -/
theorem slideWFused_eq_strand (R R' S S' : B) :
    cyclicShiftSlideWFused R R' S S' = cyclicShiftSlideWStrand R R' S S' := by
  rw [cyclicShiftSlideWStrand, ← slideW_eq_hex]
  rfl

/-- `Λ_R`'s core with its tail at strand level. -/
def cyclicShiftLambdaRCore₂ (R R' S S' : B) :
    blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (syllepsisHexRStrandsW S' S R' R).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' R S)).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR S R' R)).symm (((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R' R S).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (assocCounit S' (R' ⊗ R) S).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ assocInv S S' (R' ⊗ R))
      (whiskerRightIso (hexR S S' (R' ⊗ R)).symm
        (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (assocCounit S S' (R' ⊗ R))
        (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫
          assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ braid S (S' ⊗ (R' ⊗ R)))
      (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftSlideWStrand R R' S S'

/-- `cyclicShiftLambdaRCore₁ = cyclicShiftLambdaRCore₂` up to the tail. -/
theorem lambdaRCore_eq₂ (R R' S S' : B) :
    cyclicShiftLambdaRCore₁ R R' S S' = cyclicShiftLambdaRCore₂ R R' S S' := by
  rw [cyclicShiftLambdaRCore₂, ← slideWFused_eq_strand]
  rfl

/-- `M₇`: `M₆` with `Λ_R`'s core replaced by `cyclicShiftLambdaRCore₂` (slide_W at strand level). -/
def cyclicShiftMateStrand₄ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- `M₆ = M₇`. -/
theorem mateStrand_eq₄ (R R' S S' : B) :
    cyclicShiftMateStrand₃ R R' S S' = cyclicShiftMateStrand₄ R R' S S' := by
  unfold cyclicShiftMateStrand₃ cyclicShiftMateStrand₄
  rw [lambdaRCore_eq₂]

end BraidedMonoidalBicategory
end Cattrace
