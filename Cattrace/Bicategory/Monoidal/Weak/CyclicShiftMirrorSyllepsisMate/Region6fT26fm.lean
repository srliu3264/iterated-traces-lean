import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fl

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 33

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* the last twelve cells: `pentRev R R' S' S` of the head against r5ᵐ's — the full mate of the full mate of the pentagonator. `(pentagonator R R' S' S)⁻¹` is moved in front, the three counits of the frame are slid across the letters it makes (triangle identities), and the rest cancels
* reduction step 1: slide (whiskerLeftEquivCounit R (assocCounit R' S' S)).symm before, then cancel; cancel whiskerLeftEquivUnit R (assocUnit R' S' S) with step 9 (right, 1 runs)

Continued in Region6fT26fn.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₁ (R R' S S' : B) :
    (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (R' ⊗ S')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R R' S') S ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₆₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₂ (R R' S S' : B) :
    assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      𝟙 (R ⊗ ((R' ⊗ S') ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₁ R R' S S') (assoc R (R' ⊗ S') S)) ≪⊗≫
    assocCounit R (R' ⊗ S') S ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₆₀_eq_HLL₂₉₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₆₀ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₆₀ cyclicShiftMirrorThetaHLL₂₉₂ cyclicShiftMirrorThetaHLSeg₁₇₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₆₀_eq_HLL₂₉₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₆₀ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₂ R R' S S' := by
  rw [thetaHKSegMirror₁₆₀_eq_HLL₂₉₂]

/-- `HLSeg₁₇₀` with `HKSeg₁₆₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₂₉₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₇₀_eq_HLL₂₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₀ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₇₀ cyclicShiftMirrorThetaHLL₂₉₃
  rw [thetaHKSegMirror₁₆₀_eq_HLL₂₉₂_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₃ (R R' S S' : B) := whiskerLeftIso _ (assocCounit R (R' ⊗ S') S) ≪≫ whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₃x (R R' S S' : B) := whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) _ ≪≫ whiskerLeftIso _ (assocCounit R (R' ⊗ S') S)

theorem thetaHLPairMirror₆₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₃ R R' S S' = cyclicShiftMirrorThetaHLPair₆₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The kill of `(R ⊗ a) ⊙ (R ⊗ a•)` moved in front of the counit of `a_{R,R'⊗S',S}` — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₇g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₁ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₉₃_eq_HLF₁₂₇g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₉₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₉₃ cyclicShiftMirrorThetaHLF₁₂₇g cyclicShiftMirrorThetaHLL₂₉₂ cyclicShiftMirrorThetaHLPair₆₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The kill of `(R ⊗ a) ⊙ (R ⊗ a•)` moved in front of the counit of `a_{R,R'⊗S',S}`. -/
def cyclicShiftMirrorThetaHLF₁₂₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₁ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₃x R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₇g_eq_HLF₁₂₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₇g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₇g cyclicShiftMirrorThetaHLF₁₂₇
  rw [thetaHLPairMirror₆₃_eq]

theorem thetaHLSegMirror₁₇₀_eq_HLF₁₂₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₇ R R' S S' := by
  rw [thetaHLSegMirror₁₇₀_eq_HLL₂₉₃, thetaHLLMirror₂₉₃_eq_HLF₁₂₇g, thetaHLFMirror₁₂₇g_eq_HLF₁₂₇]

/-- `HLL₂₉₁` with `HLSeg₁₇₀` replaced by `HLF₁₂₇`. -/
def cyclicShiftMirrorThetaHLD₁₆₄ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLF₁₂₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₂₉₁_eq_HLD₁₆₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₉₁ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₉₁ cyclicShiftMirrorThetaHLD₁₆₄
  rw [thetaHLSegMirror₁₇₀_eq_HLF₁₂₇_d]

theorem thetaHLFMirror₁₂₆_eq_HLD₁₆₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₄ R R' S S' := by
  rw [thetaHLFMirror₁₂₆_eq_HLL₂₉₁_cut, thetaHLLMirror₂₉₁_eq_HLD₁₆₄]

/-- `HLD₁₆₃` with `HLF₁₂₆` replaced by `HLD₁₆₄`. -/
def cyclicShiftMirrorThetaHLD₁₆₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₆₄ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₃_eq_HLD₁₆₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₃ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₃ cyclicShiftMirrorThetaHLD₁₆₅
  rw [thetaHLFMirror₁₂₆_eq_HLD₁₆₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≅
      assocInv R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLSeg₁₇₁ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) (assocInv R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

/-- `HLF₁₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₂ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerRightIso (assocCounit R (R' ⊗ S') S) ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₇_eq_HLL₂₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₇ cyclicShiftMirrorThetaHLL₂₉₄ cyclicShiftMirrorThetaHLPair₆₃x cyclicShiftMirrorThetaHLSeg₁₇₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₁₂₇_eq_HLL₂₉₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₄ R R' S S' := by
  rw [thetaHLFMirror₁₂₇_eq_HLL₂₉₄]

/-- `HLD₁₆₄` with `HLF₁₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₅ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLL₂₉₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₄_eq_HLL₂₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₄ cyclicShiftMirrorThetaHLL₂₉₅
  rw [thetaHLFMirror₁₂₇_eq_HLL₂₉₄_cut]

/-- The counit of `a_{R,R'⊗S',S}` slid across the letter made by `(pentagonator R R' S' S)⁻¹` — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₈g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₂ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (α_ (assoc R (R' ⊗ S') S) (assocInv R (R' ⊗ S') S) (assoc R (R' ⊗ S') S) ≪≫ whiskerLeftIso (assoc R (R' ⊗ S') S) (assocCounit R (R' ⊗ S') S) ≪≫ ρ_ (assoc R (R' ⊗ S') S) ≪≫ (λ_ (assoc R (R' ⊗ S') S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₉₅_eq_HLF₁₂₈g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₉₅ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₉₅ cyclicShiftMirrorThetaHLF₁₂₈g cyclicShiftMirrorThetaHLL₂₉₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The counit of `a_{R,R'⊗S',S}` slid across the letter made by `(pentagonator R R' S' S)⁻¹`. -/
def cyclicShiftMirrorThetaHLF₁₂₈ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₂ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) (assoc R (R' ⊗ S') S)) ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₈g_eq_HLF₁₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₈g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₈g cyclicShiftMirrorThetaHLF₁₂₈
  rw [show α_ (assoc R (R' ⊗ S') S) (assocInv R (R' ⊗ S') S) (assoc R (R' ⊗ S') S) ≪≫ whiskerLeftIso (assoc R (R' ⊗ S') S) (assocCounit R (R' ⊗ S') S) ≪≫ ρ_ (assoc R (R' ⊗ S') S) ≪≫ (λ_ (assoc R (R' ⊗ S') S)).symm = whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) (assoc R (R' ⊗ S') S) from (whiskerRightIso_unit_symm_eq_of_triangle (assocUnit R (R' ⊗ S') S) (assocCounit R (R' ⊗ S') S) (assocUnit_assocCounit_left R (R' ⊗ S') S)).symm]

theorem thetaHLDMirror₁₆₄_eq_HLF₁₂₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₄ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₈ R R' S S' := by
  rw [thetaHLDMirror₁₆₄_eq_HLL₂₉₅, thetaHLLMirror₂₉₅_eq_HLF₁₂₈g, thetaHLFMirror₁₂₈g_eq_HLF₁₂₈]

/-- `HLD₁₆₅` with `HLD₁₆₄` replaced by `HLF₁₂₈`. -/
def cyclicShiftMirrorThetaHLD₁₆₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₂₈ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₅_eq_HLD₁₆₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₅ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₅ cyclicShiftMirrorThetaHLD₁₆₆
  rw [thetaHLDMirror₁₆₄_eq_HLF₁₂₈_d]

/-- `HLSeg₁₇₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≅
      assocInv R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightEquivCounit (assocCounit R R' S') S) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) (assocInv R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₇₂_eq_HLL₂₉₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₂ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₇₂ cyclicShiftMirrorThetaHLL₂₉₆ cyclicShiftMirrorThetaHLSeg₁₇₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₇₂_eq_HLL₂₉₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₂ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₆ R R' S S' := by
  rw [thetaHLSegMirror₁₇₂_eq_HLL₂₉₆]

/-- `HLF₁₂₈` with `HLSeg₁₇₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₇ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLL₂₉₆ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) (assoc R (R' ⊗ S') S)) ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₈_eq_HLL₂₉₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₈ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₈ cyclicShiftMirrorThetaHLL₂₉₇
  rw [thetaHLSegMirror₁₇₂_eq_HLL₂₉₆_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₆₄Y (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≅
      𝟙 ((R ⊗ (R' ⊗ S')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) (assocInv R (R' ⊗ S') S)) ≪⊗≫
    (assocUnit R (R' ⊗ S') S).symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₄ (R R' S S' : B) := whiskerLeftIso _ (whiskerRightEquivCounit (assocCounit R R' S') S) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₄x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerRightEquivCounit (assocCounit R R' S') S)

theorem thetaHLPairMirror₆₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₄ R R' S S' = cyclicShiftMirrorThetaHLPair₆₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The counit of `a_{R,R',S'} ⊗ S` moved behind the two kills — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₉g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₉₇_eq_HLF₁₂₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₉₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₉₇ cyclicShiftMirrorThetaHLF₁₂₉g cyclicShiftMirrorThetaHLL₂₉₆ cyclicShiftMirrorThetaHLPair₆₄ cyclicShiftMirrorThetaHLPair₆₄Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The counit of `a_{R,R',S'} ⊗ S` moved behind the two kills. -/
def cyclicShiftMirrorThetaHLF₁₂₉ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄x R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₉g_eq_HLF₁₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₉g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₉g cyclicShiftMirrorThetaHLF₁₂₉
  rw [thetaHLPairMirror₆₄_eq]

theorem thetaHLFMirror₁₂₈_eq_HLF₁₂₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₈ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₉ R R' S S' := by
  rw [thetaHLFMirror₁₂₈_eq_HLL₂₉₇, thetaHLLMirror₂₉₇_eq_HLF₁₂₉g, thetaHLFMirror₁₂₉g_eq_HLF₁₂₉]

/-- `HLD₁₆₆` with `HLF₁₂₈` replaced by `HLF₁₂₉`. -/
def cyclicShiftMirrorThetaHLD₁₆₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₂₉ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₆_eq_HLD₁₆₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₆ cyclicShiftMirrorThetaHLD₁₆₇
  rw [thetaHLFMirror₁₂₈_eq_HLF₁₂₉_d]

/-- The counit of `a_{R,R',S'} ⊗ S` slid across the letter made by `(pentagonator R R' S' S)⁻¹` — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₀g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (α_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ((assocInv R R' S' ⊗ₘ 𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪≫ whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightEquivCounit (assocCounit R R' S') S) ≪≫ ρ_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪≫ (λ_ ((assoc R R' S' ⊗ₘ 𝟙 S))).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₉_eq_HLF₁₃₀g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₉ cyclicShiftMirrorThetaHLF₁₃₀g cyclicShiftMirrorThetaHLPair₆₄x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The counit of `a_{R,R',S'} ⊗ S` slid across the letter made by `(pentagonator R R' S' S)⁻¹`. -/
def cyclicShiftMirrorThetaHLF₁₃₀ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₀g_eq_HLF₁₃₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₀g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₀g cyclicShiftMirrorThetaHLF₁₃₀
  rw [show α_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ((assocInv R R' S' ⊗ₘ 𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪≫ whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightEquivCounit (assocCounit R R' S') S) ≪≫ ρ_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪≫ (λ_ ((assoc R R' S' ⊗ₘ 𝟙 S))).symm = whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S)) from (whiskerRightIso_unit_symm_eq_of_triangle (whiskerRightEquivUnit (assocUnit R R' S') S) (whiskerRightEquivCounit (assocCounit R R' S') S) (whiskerRightEquiv_assocUnit_assocCounit_left R R' S' S)).symm]

theorem thetaHLFMirror₁₂₉_eq_HLF₁₃₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₀ R R' S S' := by
  rw [thetaHLFMirror₁₂₉_eq_HLF₁₃₀g, thetaHLFMirror₁₃₀g_eq_HLF₁₃₀]

/-- `HLD₁₆₇` with `HLF₁₂₉` replaced by `HLF₁₃₀`. -/
def cyclicShiftMirrorThetaHLD₁₆₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₀ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₇_eq_HLD₁₆₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₇ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₇ cyclicShiftMirrorThetaHLD₁₆₈
  rw [thetaHLFMirror₁₂₉_eq_HLF₁₃₀_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (pentagonator R R' S' S) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₆₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₈ (R R' S S' : B) :
    𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) ≅
      (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    (whiskerLeftEquivCounit R (assocCounit R' S' S)).symm ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S)) (cyclicShiftMirrorThetaHLSeg₁₇₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₆₈_eq_HLL₂₉₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₆₈ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₆₈ cyclicShiftMirrorThetaHLL₂₉₈ cyclicShiftMirrorThetaHLSeg₁₇₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₆₈_eq_HLL₂₉₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₆₈ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₈ R R' S S' := by
  rw [thetaHLSegMirror₁₆₈_eq_HLL₂₉₈]

/-- `HLSeg₁₆₉` with `HLSeg₁₆₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₉ (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₂₉₈ R R' S S') (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₆₉_eq_HLL₂₉₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₆₉ cyclicShiftMirrorThetaHLL₂₉₉
  rw [thetaHLSegMirror₁₆₈_eq_HLL₂₉₈_cut]

/-- The pentagonator against its full mate's full mate, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₁g (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (λ_ ((𝟙 R ⊗ₘ assoc R' S' S)) ≪≫ (ρ_ ((𝟙 R ⊗ₘ assoc R' S' S))).symm ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S)) ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) ≪≫ (α_ ((𝟙 R ⊗ₘ assoc R' S' S)) ((𝟙 R ⊗ₘ assocInv R' S' S)) ((𝟙 R ⊗ₘ assoc R' S' S))).symm) (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₃ R R' S S') (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₉₉_eq_HLF₁₃₁g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₉₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₉₉ cyclicShiftMirrorThetaHLF₁₃₁g cyclicShiftMirrorThetaHLL₂₉₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 1. -/
def cyclicShiftMirrorThetaHLF₁₃₁ (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit R' S' S)) ((𝟙 R ⊗ₘ assoc R' S' S))) (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₃ R R' S S') (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₁g_eq_HLF₁₃₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₁g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₁g cyclicShiftMirrorThetaHLF₁₃₁
  rw [show λ_ ((𝟙 R ⊗ₘ assoc R' S' S)) ≪≫ (ρ_ ((𝟙 R ⊗ₘ assoc R' S' S))).symm ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S)) ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) ≪≫ (α_ ((𝟙 R ⊗ₘ assoc R' S' S)) ((𝟙 R ⊗ₘ assocInv R' S' S)) ((𝟙 R ⊗ₘ assoc R' S' S))).symm = whiskerRightIso (whiskerLeftEquivUnit R (assocUnit R' S' S)) ((𝟙 R ⊗ₘ assoc R' S' S)) from (whiskerRightIso_unit_eq_of_triangle (whiskerLeftEquivUnit R (assocUnit R' S' S)) (whiskerLeftEquivCounit R (assocCounit R' S' S)) (whiskerLeftEquiv_assocUnit_assocCounit_left R R' S' S)).symm]

theorem thetaHLSegMirror₁₆₉_eq_HLF₁₃₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₁ R R' S S' := by
  rw [thetaHLSegMirror₁₆₉_eq_HLL₂₉₉, thetaHLLMirror₂₉₉_eq_HLF₁₃₁g, thetaHLFMirror₁₃₁g_eq_HLF₁₃₁]

/-- `HLF₁₃₀` with `HLSeg₁₆₉` replaced by `HLF₁₃₁`. -/
def cyclicShiftMirrorThetaHLD₁₆₉ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₁ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₀_eq_HLD₁₆₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₀ cyclicShiftMirrorThetaHLD₁₆₉
  rw [thetaHLSegMirror₁₆₉_eq_HLF₁₃₁_d]

/-- `HLD₁₆₈` with `HLF₁₃₀` replaced by `HLD₁₆₉`. -/
def cyclicShiftMirrorThetaHLD₁₇₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₆₉ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₈_eq_HLD₁₇₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₈ cyclicShiftMirrorThetaHLD₁₇₀
  rw [thetaHLFMirror₁₃₀_eq_HLD₁₆₉]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₃ R R' S S') (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

/-- `HLF₁₃₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₀ (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit R' S' S)) ((𝟙 R ⊗ₘ assoc R' S' S))) (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (cyclicShiftMirrorThetaHLSeg₁₇₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₃₁_eq_HLL₃₀₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₁ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₁ cyclicShiftMirrorThetaHLL₃₀₀ cyclicShiftMirrorThetaHLSeg₁₇₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₁₃₁_eq_HLL₃₀₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₁ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₀ R R' S S' := by
  rw [thetaHLFMirror₁₃₁_eq_HLL₃₀₀]

/-- `HLD₁₆₉` with `HLF₁₃₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₁ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₃₀₀ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₉_eq_HLL₃₀₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₉ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₉ cyclicShiftMirrorThetaHLL₃₀₁
  rw [thetaHLFMirror₁₃₁_eq_HLL₃₀₀_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₆₅Y (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₄ R R' S S') (assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ((assocUnit (R ⊗ R') S' S).symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₅ (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivUnit R (assocUnit R' S' S)) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₆₅Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₅x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₆₅Y R R' S S') ≪≫ whiskerRightIso (whiskerLeftEquivUnit R (assocUnit R' S' S)) _

theorem thetaHLPairMirror₆₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₅ R R' S S' = cyclicShiftMirrorThetaHLPair₆₅x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

end BraidedMonoidalBicategory
end Cattrace
