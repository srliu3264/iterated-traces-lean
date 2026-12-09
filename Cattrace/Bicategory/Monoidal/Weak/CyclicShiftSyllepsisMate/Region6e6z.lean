import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e3

/-!
# Region 6e₆z of the lower mate identity: `M₉ = M₁₀` — slide_Z at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, step 6e₆ = slide_Z). The first cell of `Λ_L`'s
core (`cyclicShiftLambdaLCore`, Region6e2) is the slide `braidNat (𝟙 S) (braid Z R')`, `Z = R ⊗ S'`, whiskered on the left by
`a•_{Z,S,R'} ⊙ (b_{Z,S} ⊗ R') ⊙ a_{S,Z,R'}` and on the right by `(a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}`. The letter `b_{Z,R'}` is
`a_{R,S',R'} ⊙ hexSSrc R S' R' ⊙ a_{R',R,S'}` up to the unit cells `η⁻¹_{R,S',R'}`, `ε_{R',R,S'}` (`hexSSrc R S' R' = a•_{R,S',R'} ⊙ b_{Z,R'} ⊙ a•_{R',R,S'}`).
Five rewrites at the Iso level (the method of Region6e6), no coherence proof:

* `cyclicShiftSlideZLetter R R' S' : assoc R S' R' ≫ hexSSrc R S' R' ≫ assoc R' R S' ≅ braid Z R'`;
* `cyclicShiftSlideZHex` — the slide at strand level: N1 along the letter iso (`braidNat_id_conj_weak`), N2 twice (`braidNat_id_comp_weak`, pinned),
  N1 at `hexS R S' R'` (`braidNat_id_hexSSrc S R' R S'`), the expansion across `hexSTgt R S' R'` (`braidNat_id_hexSTgt_expand S R' R S'`); the
  remaining atoms are the letter slides `braidNat (𝟙 S) (assoc R S' R')`, `braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')`, `braidNat (𝟙 S) (assocInv R R' S')`,
  `braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')`, `braidNat (𝟙 S) (assoc R' R S')`, the tensorators, `tlWhisk S (hexS R S' R')`/`trWhisk`, `tlWhisk S μ`/`trWhisk μ S`;
* `slideZ_eq_hex` — PROVED (the five `rw`, then `rfl`);
* `cyclicShiftLambdaLCore₁`, `lambdaLCore_eq₁`; `cyclicShiftMateStrand₇` (= `M₁₀`), `mateStrand_eq₇ : cyclicShiftMateStrand₆ = cyclicShiftMateStrand₇` — PROVED.

The single-strand slides inside (`braidNat (𝟙 S) (braid S' R')`, `braidNat (𝟙 S) (braid R R')`) are exposed by `braidNat_tensor_snd_left (braid S' R') R S`
and `braidNat_tensor_snd_right (braid R R') S' S` when 6f needs them — not here.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6e6z.lean`).** As for Region6e6: atom map of 6a–6e₆, `hexSSrc/hexSTgt/hexS R S' R' ↦
hexRSrc/hexRTgt/hexR` at the mirror letters, `assocUnit ↔ assocCounit`, `assoc ↔ assocInv`; the five rewrites use the first-slot twins
(`braidNat g (𝟙 Z)` forms of N1/N2 and of Region6e5b at `hexR`); the `rfl`s transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter `b_{Z,R'}` is `a_{R,S',R'} ⊙ hexSSrc R S' R' ⊙ a_{R',R,S'}` up to the two unit cells. -/
def cyclicShiftSlideZLetter (R R' S' : B) :
    assoc R S' R' ≫ hexSSrc R S' R' ≫ assoc R' R S' ≅ braid (R ⊗ S') R' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit R S' R').symm (braid (R ⊗ S') R' ≫ assocInv R' R S' ≫ assoc R' R S') ≪⊗≫
    whiskerLeftIso (braid (R ⊗ S') R') (assocCounit R' R S') ≪⊗≫ Iso.refl _

/-- The slide of `S` across `b_{Z,R'}` at strand level: N1 along `cyclicShiftSlideZLetter`, N2 twice, N1 at `hexS R S' R'`, the expansion across
`hexSTgt R S' R'` — the letter slides `braidNat (𝟙 S) (assoc R S' R')`, `braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R')`, `braidNat (𝟙 S) (assocInv R R' S')`,
`braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')`, `braidNat (𝟙 S) (assoc R' R S')` between the tensorators and the `hexS` whiskers. -/
def cyclicShiftSlideZHex (R R' S S' : B) :
    (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≫ braid S (R' ⊗ (R ⊗ S')) ≅ braid S ((R ⊗ S') ⊗ R') ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) :=
  whiskerRightIso (tlWhisk S (cyclicShiftSlideZLetter R R' S')).symm (braid S (R' ⊗ (R ⊗ S'))) ≪≫
      (whiskerRightIso (tensorLeftComp S (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S')).symm (braid S (R' ⊗ (R ⊗ S'))) ≪≫
        squarePaste (braidNat (𝟙 S) (assoc R S' R'))
          (whiskerRightIso (tensorLeftComp S (hexSSrc R S' R') (assoc R' R S')).symm (braid S (R' ⊗ (R ⊗ S'))) ≪≫
            squarePaste
              (whiskerRightIso (tlWhisk S (hexS R S' R')) (braid S ((R' ⊗ R) ⊗ S')) ≪≫
              (whiskerRightIso (tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).symm (braid S ((R' ⊗ R) ⊗ S')) ≪≫
                squarePaste (braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R'))
                  (whiskerRightIso (tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).symm (braid S ((R' ⊗ R) ⊗ S')) ≪≫
                    squarePaste (braidNat (𝟙 S) (assocInv R R' S')) (braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')) ≪≫
                    whiskerLeftIso (braid S (R ⊗ (R' ⊗ S'))) (tensorRightComp (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S)) ≪≫
                whiskerLeftIso (braid S (R ⊗ (S' ⊗ R'))) (tensorRightComp (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) S)) ≪≫
              whiskerLeftIso (braid S (R ⊗ (S' ⊗ R'))) (trWhisk (hexS R S' R') S).symm)
              (braidNat (𝟙 S) (assoc R' R S')) ≪≫
            whiskerLeftIso (braid S (R ⊗ (S' ⊗ R'))) (tensorRightComp (hexSSrc R S' R') (assoc R' R S') S)) ≪≫
        whiskerLeftIso (braid S ((R ⊗ S') ⊗ R')) (tensorRightComp (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S') S)) ≪≫
      whiskerLeftIso (braid S ((R ⊗ S') ⊗ R')) (trWhisk (cyclicShiftSlideZLetter R R' S') S)

/-- slide_Z at strand level (N1, N2, N2, N1 at `hexS`, the expansion). -/
theorem slideZ_eq_hex (R R' S S' : B) :
    braidNat (𝟙 S) (braid (R ⊗ S') R') = cyclicShiftSlideZHex R R' S S' := by
  rw [braidNat_id_conj_weak S (cyclicShiftSlideZLetter R R' S'), braidNat_id_comp_weak S (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S'),
    braidNat_id_comp_weak S (hexSSrc R S' R') (assoc R' R S'), braidNat_id_hexSSrc S R' R S', braidNat_id_hexSTgt_expand S R' R S']
  rfl

/-- `Λ_L`'s core with slide_Z at strand level. -/
def cyclicShiftLambdaLCore₁ (R R' S S' : B) :
    assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZHex R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R'))
      (whiskerRightIso ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R') :
        braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≅ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R').symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftLambdaLCore = cyclicShiftLambdaLCore₁` (`slideZ_eq_hex`). -/
theorem lambdaLCore_eq₁ (R R' S S' : B) :
    cyclicShiftLambdaLCore R R' S S' = cyclicShiftLambdaLCore₁ R R' S S' := by
  rw [cyclicShiftLambdaLCore₁, ← slideZ_eq_hex]
  rfl

/-- `M₁₀`: `M₉` with `Λ_L`'s core replaced by `cyclicShiftLambdaLCore₁` (slide_Z at strand level). -/
def cyclicShiftMateStrand₇ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore₁ R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- `M₉ = M₁₀`. -/
theorem mateStrand_eq₇ (R R' S S' : B) :
    cyclicShiftMateStrand₆ R R' S S' = cyclicShiftMateStrand₇ R R' S S' := by
  unfold cyclicShiftMateStrand₆ cyclicShiftMateStrand₇
  rw [lambdaLCore_eq₁]

end BraidedMonoidalBicategory
end Cattrace
