import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5r

/-!
# Region 6e₈ of the MIRROR mate identity (Θ side): `Θᵐ_R'³ = Θᵐ_R'³₁` — `Pᵐ` in node G's framing

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT8` (md5 82e39cf6; generator `gen_region6eT7T8_mirror.py`). First move on
`Θᵐ_R'³ = cyclicShiftMirrorThetaRStrand` (the mirror Region6d): its S0–S3 open `Pᵐ`'s block braiding to
`(a_{R',S,S'} ⊗ R) ⊙ (b_{R',Vᵐ} ⊗ R) ⊙ a_{Vᵐ,R',R} ⊙ (Vᵐ ⊗ b_{R',R})` (`Vᵐ = S ⊗ S'`); they are the cells of `cyclicShiftMirrorBraidRHead S S' R R'` (the mirror
Region4b at the Θ letters), and by the mirror Region5r's L2ᵐ at those letters (`cyclicShiftMirrorBraidRHead_eq_framedLast S S' R R'`) they are
`cyclicShiftMirrorFramedLast R R' S S'` followed by node G's first-stage opening `strandBlockNestedFirst R' S S' R` (the hexagon `R_{R',Vᵐ,R}`) in the node's
frame and the unit `η⁻¹_{S,S',Wᵐ}` (`Wᵐ = R ⊗ R'`).

* `thetaRMirror_head : cyclicShiftMirrorThetaRStrand = whiskerRightIso (cyclicShiftMirrorBraidRHead S S' R R') g'ᵐ ≪⊗≫ [S4 … S8]` — the fold of S0–S3 (coherence);
* `cyclicShiftMirrorThetaRStrand₁ R R' S S' : cyclicShiftMirror R R' S S' ⊙ g'ᵐ ≅ cyclicShiftMirrorMid S S' R R'` — the folded text with the head replaced by
  `cyclicShiftMirrorBraidRHead_eq_framedLast S S' R R'`'s right-hand side;
* `thetaRMirrorStrand_eq₁ : cyclicShiftMirrorThetaRStrand = cyclicShiftMirrorThetaRStrand₁` (the fold, then one `rw`; the analogue of CS's Region6e₁).

Dictionary of this module: the text is BB's landed mirror Region6d (`cyclicShiftMirrorThetaRStrand`) folded as CR folds his; the head's replacement is the
right-hand side of BB's `cyclicShiftMirrorBraidRHead_eq_framedLast` at `(S, S', R, R')` (`strandBlockNestedFirst R' S S' R`, `(assocUnit S S' (R ⊗ R')).symm` where
CR has `blockStrandNestedFirst R S' S R'`, `assocCounit (R' ⊗ R) S' S`). The fold's `simp only` set and `bicategory`, and the `rw`s, transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The S0–S3 of `Θᵐ_R'³` are `cyclicShiftMirrorBraidRHead S S' R R'`, whiskered by `g'ᵐ` (coherence: the same four cells). -/
theorem thetaRMirror_head (R R' S S' : B) :
    cyclicShiftMirrorThetaRStrand R R' S S' =
      whiskerRightIso (cyclicShiftMirrorBraidRHead S S' R R') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    -- S4
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
      (cyclicShiftMirrorHexR4 S S' R R') ≪⊗≫
    -- S5: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R)
      (whiskerRightIso (hexS (S ⊗ S') R' R).symm
        (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S5: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit (S ⊗ S') R' R).symm
        (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        braid ((S ⊗ S') ⊗ R') R)
      (whiskerRightIso (assocCounit R (S ⊗ S') R')
        ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S6
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (braidNat (braid (S ⊗ S') R') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S7
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorKillThetaR R R' S S')
        (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S8
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorThetaRStrand, cyclicShiftMirrorBraidRHead, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Θᵐ_R'³₁`: the folded `Θᵐ_R'³` with `cyclicShiftMirrorBraidRHead S S' R R'` replaced by `cyclicShiftMirrorFramedLast R R' S S'` ≪≫ node G's
`strandBlockNestedFirst R' S S' R` (framed) ≪⊗≫ `η⁻¹_{S,S',Wᵐ}`. -/
def cyclicShiftMirrorThetaRStrand₁ (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅ cyclicShiftMirrorMid S S' R R' :=
  whiskerRightIso
    (cyclicShiftMirrorFramedLast R R' S S' ≪≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R)
        (whiskerRightIso (strandBlockNestedFirst R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
          assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
        (assocUnit S S' (R ⊗ R')).symm ≪⊗≫
      Iso.refl (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫
        (𝟙 (S ⊗ S') ⊗ₘ braid R' R)))
    (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    -- S4
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
      (cyclicShiftMirrorHexR4 S S' R R') ≪⊗≫
    -- S5: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R)
      (whiskerRightIso (hexS (S ⊗ S') R' R).symm
        (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S5: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit (S ⊗ S') R' R).symm
        (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        braid ((S ⊗ S') ⊗ R') R)
      (whiskerRightIso (assocCounit R (S ⊗ S') R')
        ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S6
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (braidNat (braid (S ⊗ S') R') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S7
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorKillThetaR R R' S S')
        (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S8
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_R'³ = Θᵐ_R'³₁` (the fold, then the mirror Region5r's L2ᵐ at the Θ letters). -/
theorem thetaRMirrorStrand_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorThetaRStrand R R' S S' = cyclicShiftMirrorThetaRStrand₁ R R' S S' := by
  rw [thetaRMirror_head]
  unfold cyclicShiftMirrorThetaRStrand₁
  rw [cyclicShiftMirrorBraidRHead_eq_framedLast]

end BraidedMonoidalBicategory
end Cattrace
