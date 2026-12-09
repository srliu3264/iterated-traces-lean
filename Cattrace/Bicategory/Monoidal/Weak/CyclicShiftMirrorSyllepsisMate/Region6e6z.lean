import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e3

/-!
# Region 6e₆z of the MIRROR mate identity: `Mᵐ₉ = Mᵐ₁₀` — slide_Zᵐ at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e6z` (md5 bc3aee91) through the dictionary (generator `gen_region6e6z_mirror.py`). The first cell
of `Λᵐ_L`'s core (`cyclicShiftMirrorLambdaLCore`, the mirror Region6e2) is the slide `braidNat (braid R' Zᵐ) (𝟙 S)`, `Zᵐ = S' ⊗ R`, whiskered on the left by
`a_{R',S,Zᵐ} ⊙ (R' ⊗ b_{S,Zᵐ}) ⊙ a•_{R',Zᵐ,S}` and on the right by `(S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}`. The letter `b_{R',Zᵐ}` is `a•_{R',S',R} ⊙ hexRSrc R' S' R ⊙ a•_{S',R,R'}`
up to the unit cells `ε_{R',S',R}`, `η⁻¹_{S',R,R'}` (`hexRSrc R' S' R = a_{R',S',R} ⊙ b_{R',Zᵐ} ⊙ a_{S',R,R'}`). Five rewrites at the Iso level, no coherence proof — with BB's
slot twins (the moving strand `S` is the second argument of `braidNat` in the mirror): `braidNat_conj_id_weak`, `braidNat_comp_id_weak` (twice, pinned),
`braidNat_hexRSrc_id S R' R S'`, `braidNat_hexRTgt_id_expand S R' R S'`.

* `cyclicShiftMirrorSlideZLetter R R' S' : assocInv R' S' R ≫ hexRSrc R' S' R ≫ assocInv S' R R' ≅ braid R' Zᵐ`;
* `cyclicShiftMirrorSlideZHex` — the slide at strand level; the remaining atoms are the letter slides `braidNat (assocInv R' S' R) (𝟙 S)`, `braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)`,
  `braidNat (assoc S' R' R) (𝟙 S)`, `braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)`, `braidNat (assocInv S' R R') (𝟙 S)`, the tensorators, `trWhisk (hexR R' S' R) S`/`tlWhisk`, `trWhisk μ S`/`tlWhisk S μ`;
* `slideZMirror_eq_hex` — PROVED (the five `rw`, then `rfl`);
* `cyclicShiftMirrorLambdaLCore₁`, `lambdaLMirrorCore_eq₁`; `cyclicShiftMirrorMateStrand₇` (= `Mᵐ₁₀`), `mateStrandMirror_eq₇ : cyclicShiftMirrorMateStrand₆ = cyclicShiftMirrorMateStrand₇` — PROVED.

The single-strand slides inside (`braidNat (braid R' S') (𝟙 S)`, `braidNat (braid R' R) (𝟙 S)`) are exposed by the library's `braidNat_tensor_fst_right/left` when the
mirror of 6f needs them — not here.

Dictionary of this module: as for the mirror Region6e6, with `hexS R S' R' ↦ hexR R' S' R` (Src/Tgt accordingly), `(assocUnit R S' R').symm ↦ assocCounit R' S' R`,
`assocCounit R' R S' ↦ (assocUnit S' R R').symm`, `assoc R S' R' ↦ assocInv R' S' R`, `assoc R' R S' ↦ assocInv S' R R'`, and the slot exchange of the slides, whiskers and
tensorators; the five rewrites ↦ the slot twins at the same letters `(S, R', R, S')`. Whiskering sides and composition order unchanged; the `rfl`s transcribe.
Not a transcription: nothing beyond the slot exchange.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter `b_{R',Zᵐ}` is `a•_{R',S',R} ⊙ hexRSrc R' S' R ⊙ a•_{S',R,R'}` up to the two unit cells (the mirror of `cyclicShiftSlideZLetter`). -/
def cyclicShiftMirrorSlideZLetter (R R' S' : B) :
    assocInv R' S' R ≫ hexRSrc R' S' R ≫ assocInv S' R R' ≅ braid R' (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocCounit R' S' R) (braid R' (S' ⊗ R) ≫ assoc S' R R' ≫ assocInv S' R R') ≪⊗≫
    whiskerLeftIso (braid R' (S' ⊗ R)) ((assocUnit S' R R').symm) ≪⊗≫ Iso.refl _

/-- The slide of `S` (second slot) across `b_{R',Zᵐ}` at strand level: N1ᵐ along `cyclicShiftMirrorSlideZLetter`, N2ᵐ twice, N1ᵐ at `hexR R' S' R`, the
expansion across `hexRTgt R' S' R` — the letter slides `braidNat (assocInv R' S' R) (𝟙 S)`, `braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S)`, `braidNat (assoc S' R' R) (𝟙 S)`,
`braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)`, `braidNat (assocInv S' R R') (𝟙 S)` between the tensorators and the `hexR` whiskers. -/
def cyclicShiftMirrorSlideZHex (R R' S S' : B) :
    (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≫ braid ((S' ⊗ R) ⊗ R') S ≅ braid (R' ⊗ (S' ⊗ R)) S ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) :=
  whiskerRightIso (trWhisk (cyclicShiftMirrorSlideZLetter R R' S') S).symm (braid ((S' ⊗ R) ⊗ R') S) ≪≫
      (whiskerRightIso (tensorRightComp (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R') S).symm (braid ((S' ⊗ R) ⊗ R') S) ≪≫
        squarePaste (braidNat (assocInv R' S' R) (𝟙 S))
          (whiskerRightIso (tensorRightComp (hexRSrc R' S' R) (assocInv S' R R') S).symm (braid ((S' ⊗ R) ⊗ R') S) ≪≫
            squarePaste
              (whiskerRightIso (trWhisk (hexR R' S' R) S) (braid (S' ⊗ (R ⊗ R')) S) ≪≫
              (whiskerRightIso (tensorRightComp (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).symm (braid (S' ⊗ (R ⊗ R')) S) ≪≫
                squarePaste (braidNat (braid R' S' ⊗ₘ 𝟙 R) (𝟙 S))
                  (whiskerRightIso (tensorRightComp (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).symm (braid (S' ⊗ (R ⊗ R')) S) ≪≫
                    squarePaste (braidNat (assoc S' R' R) (𝟙 S)) (braidNat (𝟙 S' ⊗ₘ braid R' R) (𝟙 S)) ≪≫
                    whiskerLeftIso (braid ((S' ⊗ R') ⊗ R) S) (tensorLeftComp S (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R))) ≪≫
                whiskerLeftIso (braid ((R' ⊗ S') ⊗ R) S) (tensorLeftComp S (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)))) ≪≫
              whiskerLeftIso (braid ((R' ⊗ S') ⊗ R) S) (tlWhisk S (hexR R' S' R)).symm)
              (braidNat (assocInv S' R R') (𝟙 S)) ≪≫
            whiskerLeftIso (braid ((R' ⊗ S') ⊗ R) S) (tensorLeftComp S (hexRSrc R' S' R) (assocInv S' R R'))) ≪≫
        whiskerLeftIso (braid (R' ⊗ (S' ⊗ R)) S) (tensorLeftComp S (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R'))) ≪≫
      whiskerLeftIso (braid (R' ⊗ (S' ⊗ R)) S) (tlWhisk S (cyclicShiftMirrorSlideZLetter R R' S'))

/-- slide_Zᵐ at strand level (N1ᵐ, N2ᵐ, N2ᵐ, N1ᵐ at `hexR`, the expansion — BB's slot twins of Regions 6e5a/6e5b). -/
theorem slideZMirror_eq_hex (R R' S S' : B) :
    braidNat (braid R' (S' ⊗ R)) (𝟙 S) = cyclicShiftMirrorSlideZHex R R' S S' := by
  rw [braidNat_conj_id_weak S (cyclicShiftMirrorSlideZLetter R R' S'), braidNat_comp_id_weak S (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R'),
    braidNat_comp_id_weak S (hexRSrc R' S' R) (assocInv S' R R'), braidNat_hexRSrc_id S R' R S', braidNat_hexRTgt_id_expand S R' R S']
  rfl

/-- `Λᵐ_L`'s core with slide_Zᵐ at strand level. -/
def cyclicShiftMirrorLambdaLCore₁ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R) ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅ cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorSlideZHex R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ braid (R' ⊗ (S' ⊗ R)) S) (whiskerRightIso (assocCounit S R' (S' ⊗ R)).symm ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (assocUnit R' (S' ⊗ R) S) (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S) (whiskerRightIso (hexS R' (S' ⊗ R) S) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R)) ≫ assocInv R' (S' ⊗ R) S ≫ assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ R) S))
      (whiskerRightIso ((varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R)) :
        braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≅ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R)).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (assocCounit R' (S' ⊗ R) S) ((𝟙 R' ⊗ₘ braid (S' ⊗ R) S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))))
    ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorKillLStrand R R' S S') (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorLambdaLCore = cyclicShiftMirrorLambdaLCore₁` (`slideZMirror_eq_hex`). -/
theorem lambdaLMirrorCore_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorLambdaLCore R R' S S' = cyclicShiftMirrorLambdaLCore₁ R R' S S' := by
  rw [cyclicShiftMirrorLambdaLCore₁, ← slideZMirror_eq_hex]
  rfl

/-- `Mᵐ₁₀`: `Mᵐ₉` with `Λᵐ_L`'s core replaced by `cyclicShiftMirrorLambdaLCore₁` (slide_Zᵐ at strand level). -/
def cyclicShiftMirrorMateStrand₇ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore₁ R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Mᵐ₉ = Mᵐ₁₀`. -/
theorem mateStrandMirror_eq₇ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₆ R R' S S' = cyclicShiftMirrorMateStrand₇ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₆ cyclicShiftMirrorMateStrand₇
  rw [lambdaLMirrorCore_eq₁]

end BraidedMonoidalBicategory
end Cattrace
