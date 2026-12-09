import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5wR2
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror

/-!
# Region 6d of the MIRROR mate identity: `Θᵐ₃` — `Θ'ᵐ` with its two block syllepses at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6d` (landing 20261118T021343-G1-2539419, md5 049b19cb) through the Region-6c
dictionary (`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`; generator `gen_region6d_mirror.py`). Letters as in the mirror Regions 6a–6c
(`Qᵐ = R' ⊗ S`, `Vᵐ = S ⊗ S'`). The right-hand side of the mirror identity, `Θ'ᵐ = cyclicShiftMirrorBraid S S' R R' = cyclicShiftMirrorBraidL S S' R R' ≪≫
(cyclicShiftMirrorBraidR S S' R R').symm`, contains exactly two block syllepses, both RIGHT-whiskered by `R` (the mirror of CR's left-whiskered ones):
the kill `K_Lᵐ := whiskerRightEquivCounit (syllepsis (R' ⊗ S) S') R` (`ν_{Qᵐ,S'} ⊗ R`, L5 of `cyclicShiftMirrorBraidL S S' R R'`) and
`K_Rᵐ := whiskerRightEquivCounit (syllepsis R' (S ⊗ S')) R` (`ν_{R',Vᵐ} ⊗ R`, R7 of `cyclicShiftMirrorBraidR S S' R R'`, inserted in `Θ'ᵐ` through `.symm`).
Both are written at strand level, by CR's right bridges (`Region5wR2`: `whiskerRightEquivCounit_syllepsis_inv_eq_hexS/RBundleWR`) and CR's
right-whiskered kit identities (`Region5wR`) solved for the Bundle's inverse. The forms exchange against CR's module (`hexR ↔ hexS`,
`assocUnit ↔ assocCounit` absorbed by R-form ↔ S-form): `K_L` (the left R-form at `(R, S', S, R')`) ↦ `K_Lᵐ` (the right S-form at `(R', S, S', R)`),
`K_R` (the left S-form) ↦ `K_Rᵐ` (the right R-form), both at `(X, Y, Z, W) = (R', S, S', R)`.

* `syllepsisHexRBundleWR_inv (X Y Z W)`: CR's R-form kit `syllepsis_hexR_counit_form_whiskerRight` solved for `Bundle⁻¹` — the twin of
  Region6c's `syllepsisHexSBundleWR_inv` (strand twists inserted by `(syllepsisHexRStrandsWR X Y Z W)⁻¹`, then the two closings
  `(tensorRightIso₃₃ (hexS Y Z X) W)⁻¹`, `(tensorRightIso₃₃ (hexR X Y Z) W)⁻¹`). Not stated before; needed by `K_Rᵐ` (and by nothing in the lower chain).
* `cyclicShiftMirrorKillThetaL R R' S S' : (b_{Qᵐ,S'} ⊗ R) ⊙ (b_{S',Qᵐ} ⊗ R) ≅ 𝟙`: `K_Lᵐ` at strand level — frames `ε₁'⁻¹ = (ε_{S',R',S} ⊗ R)⁻¹`,
  `δ⁻¹ = (η_{R',S,S'} ⊗ R)` (twice), the openings `S_{R',S,S'} ⊗ R` of `[Qᵐ×S']` and `R_{S',R',S} ⊗ R` of `[S'×Qᵐ]` (`tensorRightIso₃₃ (hexS R' S S') R`,
  `tensorRightIso₃₃ (hexR S' R' S) R`), the four strand cancellations `syllepsisHexSStrandsWR R' S S' R`, `δ`; body cell for cell the mirror of CR's
  `cyclicShiftKillThetaL` (and the letter-substitute of Region6c's `cyclicShiftKillLStrand`). `cyclicShiftMirrorKillThetaL_eq : K_Lᵐ = …` (as Isos).
* `cyclicShiftMirrorKillThetaR R R' S S' : (b_{R',Vᵐ} ⊗ R) ⊙ (b_{Vᵐ,R'} ⊗ R) ≅ 𝟙`: `K_Rᵐ` at strand level — the right R-form at `(R', S, S', R)`: frames
  `ε₁'⁻¹ = (η_{S,S',R'} ⊗ R)`, `δ⁻¹ = (ε_{R',S,S'} ⊗ R)⁻¹`, the openings `R_{R',S,S'} ⊗ R` of `[R'×Vᵐ]` and `S_{S,S',R'} ⊗ R` of `[Vᵐ×R']`
  (`tensorRightIso₃₃ (hexR R' S S') R`, `tensorRightIso₃₃ (hexS S S' R') R`), the four strand cancellations `syllepsisHexRStrandsWR R' S S' R`, `δ`;
  `cyclicShiftMirrorKillThetaR_eq : K_Rᵐ = …`.
* `cyclicShiftMirrorThetaLStrand R R' S S'` (`Θᵐ_L'` at strand level) := the text of `cyclicShiftMirrorBraidL S S' R R'` (the landed mirror `Θᵐ_L`, letters as
  instantiated) with `K_Lᵐ` replaced by `cyclicShiftMirrorKillThetaL`; `thetaLMirror_eq_strand : cyclicShiftMirrorBraidL S S' R R' = cyclicShiftMirrorThetaLStrand R R' S S'`
  (one `rw`). `cyclicShiftMirrorThetaRStrand R R' S S'` (`Θᵐ_R'`) likewise from `cyclicShiftMirrorBraidR S S' R R'` with `K_Rᵐ` replaced; `thetaRMirror_eq_strand`.
* `cyclicShiftMirrorBraid_eq_strand : cyclicShiftMirrorBraid S S' R R' = cyclicShiftMirrorThetaLStrand R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand R R' S S').symm` —
  the right-hand side is `Θᵐ₃`, the normal form of `Θ'ᵐ` the mirror chain compares with `Mᵐ₃`.

NOT a transcription of CR's text: the bricks exchange sides (left ↦ right whiskering) and forms (R ↔ S) as listed, `syllepsisHexRBundleWR_inv` is
new, and the strand-level Θ halves are the LANDED mirror `Θᵐ_L`/`Θᵐ_R` texts (not the images of CR's `Θ_L`/`Θ_R` texts). No pentagon cell of node F
and no triangle identity of `a` appears here (no `pentVar₂` question arises in this module).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- CR's right-whiskered R-form kit (`syllepsis_hexR_counit_form_whiskerRight`, Region5wR), solved for the Bundle's inverse: the twin of
Region6c's `syllepsisHexSBundleWR_inv` (and of Region6d's `syllepsisHexSBundleW_inv`). -/
theorem syllepsisHexRBundleWR_inv (X Y Z W : B) :
    (syllepsisHexRBundleWR X Y Z W).inv =
      (syllepsisHexRStrandsWR X Y Z W).inv ≫
        (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W)) ◁
          (tensorRightIso₃₃ (hexS Y Z X) W).inv ≫
        (tensorRightIso₃₃ (hexR X Y Z) W).inv ▷
          ((assocInv Y Z X ⊗ₘ 𝟙 W) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) := by
  rw [← cancel_epi (syllepsisHexRBundleWR X Y Z W).hom, Iso.hom_inv_id, ← syllepsis_hexR_counit_form_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight]

/-- `K_Lᵐ = ν_{Qᵐ,S'} ⊗ R` at strand level (the right S-form at `(R', S, S', R)`): frames `ε₁'⁻¹`, `δ⁻¹`, `δ⁻¹`, the openings `S_{R',S,S'} ⊗ R` and
`R_{S',R',S} ⊗ R`, the four strand cancellations `syllepsisHexSStrandsWR R' S S' R`, `δ`. The mirror of CR's `cyclicShiftKillThetaL`. -/
def cyclicShiftMirrorKillThetaL (R R' S S' : B) :
    (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≅ 𝟙 (((R' ⊗ S) ⊗ S') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R' S) R).symm (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R))
      (whiskerRightEquivCounit (assocUnit R' S S').symm R).symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocUnit R' S S').symm R).symm
      ((braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫
        (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R' S S' ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorRightIso₃₃ (hexS R' S S') R)
        (((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R))
      (whiskerRightIso (tensorRightIso₃₃ (hexR S' R' S) R) (assocInv R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R' S S' ⊗ₘ 𝟙 R)
      (whiskerRightIso (syllepsisHexSStrandsWR R' S S' R) (assocInv R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightEquivCounit (assocUnit R' S S').symm R ≪⊗≫
    Iso.refl _

/-- `K_Lᵐ` at strand level, as Isos (the bridge `whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR R' S S' R`, the solved kit, coherence). -/
theorem cyclicShiftMirrorKillThetaL_eq (R R' S S' : B) :
    whiskerRightEquivCounit (syllepsis (R' ⊗ S) S') R = cyclicShiftMirrorKillThetaL R R' S S' := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  rw [whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR R' S S' R, syllepsisHexSBundleWR_inv]
  simp only [cyclicShiftMirrorKillThetaL, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `K_Rᵐ = ν_{R',Vᵐ} ⊗ R` at strand level (the right R-form at `(R', S, S', R)`): frames `ε₁'⁻¹`, `δ⁻¹`, `δ⁻¹`, the openings `R_{R',S,S'} ⊗ R` and
`S_{S,S',R'} ⊗ R`, the four strand cancellations `syllepsisHexRStrandsWR R' S S' R`, `δ`. The mirror of CR's `cyclicShiftKillThetaR`. -/
def cyclicShiftMirrorKillThetaR (R R' S S' : B) :
    (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≅ 𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid R' (S ⊗ S') ⊗ₘ 𝟙 R)
      (whiskerRightIso (whiskerRightEquivCounit (assocUnit S S' R').symm R).symm (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R))
      (whiskerRightEquivCounit (assocCounit R' S S') R).symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S S') R).symm
      ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R' S S' ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorRightIso₃₃ (hexR R' S S') R)
        (((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (tensorRightIso₃₃ (hexS S S' R') R) (assoc R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R' S S' ⊗ₘ 𝟙 R)
      (whiskerRightIso (syllepsisHexRStrandsWR R' S S' R) (assoc R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R' S S') R ≪⊗≫
    Iso.refl _

/-- `K_Rᵐ` at strand level, as Isos (the bridge `whiskerRightEquivCounit_syllepsis_inv_eq_hexRBundleWR R' S S' R`, `syllepsisHexRBundleWR_inv`, coherence). -/
theorem cyclicShiftMirrorKillThetaR_eq (R R' S S' : B) :
    whiskerRightEquivCounit (syllepsis R' (S ⊗ S')) R = cyclicShiftMirrorKillThetaR R R' S S' := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  rw [whiskerRightEquivCounit_syllepsis_inv_eq_hexRBundleWR R' S S' R, syllepsisHexRBundleWR_inv]
  simp only [cyclicShiftMirrorKillThetaR, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `Θᵐ_L'` at strand level: the text of `cyclicShiftMirrorBraidL S S' R R'` (the letters as instantiated) with the one block syllepsis of its L5,
`K_Lᵐ = whiskerRightEquivCounit (syllepsis (R' ⊗ S) S') R`, replaced by `cyclicShiftMirrorKillThetaL R R' S S'`. -/
def cyclicShiftMirrorThetaLStrand (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerRightIso (varSrcFirst (assocCounit (R' ⊗ S) S' R) (hexR (R' ⊗ S) S' R))
      (braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
        assocInv R R' (S ⊗ S')) ≪⊗≫
    -- L2
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫
        (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))
      (whiskerRightIso (varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S)))
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R)
      (whiskerRightIso (hexS S' (R' ⊗ S) R).symm
        (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
          assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit S' (R' ⊗ S) R).symm
        (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫
          (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ braid (S' ⊗ (R' ⊗ S)) R)
      (whiskerRightIso (assocCounit R S' (R' ⊗ S))
        ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (braidNat (braid S' (R' ⊗ S)) (𝟙 R)).symm
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S')
        (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_L' = Θᵐ_L'` at strand level. -/
theorem thetaLMirror_eq_strand (R R' S S' : B) :
    cyclicShiftMirrorBraidL S S' R R' = cyclicShiftMirrorThetaLStrand R R' S S' := by
  unfold cyclicShiftMirrorBraidL cyclicShiftMirrorThetaLStrand
  rw [cyclicShiftMirrorKillThetaL_eq]

/-- `Θᵐ_R'` at strand level: the text of `cyclicShiftMirrorBraidR S S' R R'` with the one block syllepsis of its R7,
`K_Rᵐ = whiskerRightEquivCounit (syllepsis R' (S ⊗ S')) R`, replaced by `cyclicShiftMirrorKillThetaR R R' S S'`. -/
def cyclicShiftMirrorThetaRStrand (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- S0
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)))
      (whiskerRightIso (cyclicShiftMirrorPentR0 S S' R R').symm (braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
    -- S1
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (braidNat (𝟙 R') (assocInv S S' R)).symm
        (assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
    -- S2
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R))
      (whiskerRightIso (varSrcFirst (assocCounit R' (S ⊗ S') R) (hexR R' (S ⊗ S') R))
        (braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
    -- S3
    whiskerRightIso (cyclicShiftMirrorPentR3 S S' R R')
      ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫
        braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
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

/-- `Θᵐ_R' = Θᵐ_R'` at strand level. -/
theorem thetaRMirror_eq_strand (R R' S S' : B) :
    cyclicShiftMirrorBraidR S S' R R' = cyclicShiftMirrorThetaRStrand R R' S S' := by
  unfold cyclicShiftMirrorBraidR cyclicShiftMirrorThetaRStrand
  rw [cyclicShiftMirrorKillThetaR_eq]

/-- REGION 6d (mirror): `Θ'ᵐ = Θᵐ₃` — `cyclicShiftMirrorBraid S S' R R'` with its two block syllepses at strand level; the right-hand side is `Θᵐ₃`. -/
theorem cyclicShiftMirrorBraid_eq_strand (R R' S S' : B) :
    cyclicShiftMirrorBraid S S' R R' =
      cyclicShiftMirrorThetaLStrand R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand R R' S S').symm := by
  unfold cyclicShiftMirrorBraid
  rw [thetaLMirror_eq_strand, thetaRMirror_eq_strand]

end BraidedMonoidalBicategory

end Cattrace
