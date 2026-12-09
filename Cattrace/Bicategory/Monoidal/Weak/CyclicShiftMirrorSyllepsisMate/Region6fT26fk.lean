import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fj

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 31

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 25: cancel tensorIdRight (braid R' R) S' S with step 15 (right, 1 runs)
* reduction step 26: exchange blocks [2,12) and [12,13) (L) to enable a cancellation
* reduction step 27: slide (assocCounit (R ⊗ R') S' S).symm after, then cancel; cancel (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm with step 14 (right, 1 runs)

Continued in Region6fT26fl.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₀₃_eq_HLL₂₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₀₃ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₀₃ cyclicShiftMirrorThetaHLL₂₈₁ cyclicShiftMirrorThetaHLSeg₁₆₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₀₃_eq_HLL₂₈₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₀₃ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₁ R R' S S' := by
  rw [thetaHLSegMirror₁₀₃_eq_HLL₂₈₁]

/-- `HLPair₄₄Y` with `HLSeg₁₀₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₂ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₂₈₁ R R' S S' ≪⊗≫
    cyclicShiftMirrorThetaHLPair₄₁Y R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLPairMirror₄₄Y_eq_HLL₂₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₄₄Y R R' S S' = cyclicShiftMirrorThetaHLL₂₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₄₄Y cyclicShiftMirrorThetaHLL₂₈₂
  rw [thetaHLSegMirror₁₀₃_eq_HLL₂₈₁_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₅₆Y (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S' ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₄ R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅₆ (R R' S S' : B) := whiskerRightIso (tensorIdRight (braid R' R) S' S) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₅₆Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅₆x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₅₆Y R R' S S') ≪≫ whiskerRightIso (tensorIdRight (braid R' R) S' S) _

theorem thetaHLPairMirror₅₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₆ R R' S S' = cyclicShiftMirrorThetaHLPair₅₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₅g (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₆ R R' S S' ≪⊗≫
    whiskerRightIso (((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' R) S' S) (assocInv (R ⊗ R') S' S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₈₂_eq_HLF₁₁₅g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₈₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₈₂ cyclicShiftMirrorThetaHLF₁₁₅g cyclicShiftMirrorThetaHLL₂₈₁ cyclicShiftMirrorThetaHLPair₄₁Y cyclicShiftMirrorThetaHLPair₅₆ cyclicShiftMirrorThetaHLPair₅₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 25. -/
def cyclicShiftMirrorThetaHLF₁₁₅ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₆x R R' S S' ≪⊗≫
    whiskerRightIso (((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' R) S' S) (assocInv (R ⊗ R') S' S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₅g_eq_HLF₁₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₅g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₅g cyclicShiftMirrorThetaHLF₁₁₅
  rw [thetaHLPairMirror₅₆_eq]

theorem thetaHLPairMirror₄₄Y_eq_HLF₁₁₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₄₄Y R R' S S' = cyclicShiftMirrorThetaHLF₁₁₅ R R' S S' := by
  rw [thetaHLPairMirror₄₄Y_eq_HLL₂₈₂, thetaHLLMirror₂₈₂_eq_HLF₁₁₅g, thetaHLFMirror₁₁₅g_eq_HLF₁₁₅]

/-- `HLF₁₁₄` with `HLPair₄₄Y` replaced by `HLF₁₁₅`. -/
def cyclicShiftMirrorThetaHLD₁₄₃ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLF₁₁₅ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₄_eq_HLD₁₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₄ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₄ cyclicShiftMirrorThetaHLD₁₄₃
  rw [thetaHLPairMirror₄₄Y_eq_HLF₁₁₅_d]

/-- `HLD₁₄₂` with `HLF₁₁₄` replaced by `HLD₁₄₃`. -/
def cyclicShiftMirrorThetaHLD₁₄₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₄₃ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₂_eq_HLD₁₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₂ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₂ cyclicShiftMirrorThetaHLD₁₄₄
  rw [thetaHLFMirror₁₁₄_eq_HLD₁₄₃]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₃ (R R' S S' : B) := (tensorIdRight (braid R' R) S' S) ≪≫ ((tensorIdRight (braid R' R) S' S).symm)

theorem thetaHLPairCMirror₅₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FNᵐ and SL-L, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₆g (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S))) (cyclicShiftMirrorThetaHLPair₅₆Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₃ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁₅_eq_HLF₁₁₆g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₅ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₅ cyclicShiftMirrorThetaHLF₁₁₆g cyclicShiftMirrorThetaHLPair₅₆x cyclicShiftMirrorThetaHLPairC₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 25. -/
def cyclicShiftMirrorThetaHLF₁₁₆ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S))) (cyclicShiftMirrorThetaHLPair₅₆Y R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)))) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₆g_eq_HLF₁₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₆g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₆g cyclicShiftMirrorThetaHLF₁₁₆
  rw [thetaHLPairCMirror₅₃_eq]

theorem thetaHLFMirror₁₁₅_eq_HLF₁₁₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₅ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₆ R R' S S' := by
  rw [thetaHLFMirror₁₁₅_eq_HLF₁₁₆g, thetaHLFMirror₁₁₆g_eq_HLF₁₁₆]

/-- `HLD₁₄₃` with `HLF₁₁₅` replaced by `HLF₁₁₆`. -/
def cyclicShiftMirrorThetaHLD₁₄₅ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLF₁₁₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₃_eq_HLD₁₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₃ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₃ cyclicShiftMirrorThetaHLD₁₄₅
  rw [thetaHLFMirror₁₁₅_eq_HLF₁₁₆_d]

/-- `HLD₁₄₄` with `HLD₁₄₃` replaced by `HLD₁₄₅`. -/
def cyclicShiftMirrorThetaHLD₁₄₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₄₅ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₄_eq_HLD₁₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₄ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₄ cyclicShiftMirrorThetaHLD₁₄₆
  rw [thetaHLDMirror₁₄₃_eq_HLD₁₄₅]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅₇ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S') ≪≫ whiskerRightIso ((assocCounit (R ⊗ R') S' S).symm) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅₇x (R R' S S' : B) := whiskerRightIso ((assocCounit (R ⊗ R') S' S).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S')

theorem thetaHLPairMirror₅₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₇ R R' S S' = cyclicShiftMirrorThetaHLPair₅₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FNᵐ and SL-L, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₇g (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S) ((pentagonator R R' S' S).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPairMirror₅₆Y_eq_HLF₁₁₇g (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₆Y R R' S S' = cyclicShiftMirrorThetaHLF₁₁₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₅₆Y cyclicShiftMirrorThetaHLF₁₁₇g cyclicShiftMirrorThetaHLSeg₁₃₄ cyclicShiftMirrorThetaHLPair₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 26. -/
def cyclicShiftMirrorThetaHLF₁₁₇ (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₇x R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S) ((pentagonator R R' S' S).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₇g_eq_HLF₁₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₇g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₇g cyclicShiftMirrorThetaHLF₁₁₇
  rw [thetaHLPairMirror₅₇_eq]

theorem thetaHLPairMirror₅₆Y_eq_HLF₁₁₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₆Y R R' S S' = cyclicShiftMirrorThetaHLF₁₁₇ R R' S S' := by
  rw [thetaHLPairMirror₅₆Y_eq_HLF₁₁₇g, thetaHLFMirror₁₁₇g_eq_HLF₁₁₇]

/-- `HLF₁₁₆` with `HLPair₅₆Y` replaced by `HLF₁₁₇`. -/
def cyclicShiftMirrorThetaHLD₁₄₇ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S))) (cyclicShiftMirrorThetaHLF₁₁₇ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)))) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₆_eq_HLD₁₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₆ cyclicShiftMirrorThetaHLD₁₄₇
  rw [thetaHLPairMirror₅₆Y_eq_HLF₁₁₇_d]

/-- `HLD₁₄₅` with `HLF₁₁₆` replaced by `HLD₁₄₇`. -/
def cyclicShiftMirrorThetaHLD₁₄₈ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLD₁₄₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₅_eq_HLD₁₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₅ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₅ cyclicShiftMirrorThetaHLD₁₄₈
  rw [thetaHLFMirror₁₁₆_eq_HLD₁₄₇]

/-- `HLD₁₄₆` with `HLD₁₄₅` replaced by `HLD₁₄₈`. -/
def cyclicShiftMirrorThetaHLD₁₄₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₄₈ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₆_eq_HLD₁₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₆ cyclicShiftMirrorThetaHLD₁₄₉
  rw [thetaHLDMirror₁₄₅_eq_HLD₁₄₈]

/-- After FNᵐ and SL-L, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₈g (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocCounit (R ⊗ R') S' S).symm) (assocInv (R ⊗ R') S' S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S) (cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S) ((pentagonator R R' S' S).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁₇_eq_HLF₁₁₈g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₇ cyclicShiftMirrorThetaHLF₁₁₈g cyclicShiftMirrorThetaHLPair₅₇x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 27. -/
def cyclicShiftMirrorThetaHLF₁₁₈ (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (assocInv (R ⊗ R') S' S) ≪≫ (ρ_ (assocInv (R ⊗ R') S' S)).symm ≪≫ whiskerLeftIso (assocInv (R ⊗ R') S' S) (assocUnit (R ⊗ R') S' S) ≪≫ (α_ (assocInv (R ⊗ R') S' S) (assoc (R ⊗ R') S' S) (assocInv (R ⊗ R') S' S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S) (cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S) ((pentagonator R R' S' S).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₈g_eq_HLF₁₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₈g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₈g cyclicShiftMirrorThetaHLF₁₁₈
  rw [show whiskerRightIso ((assocCounit (R ⊗ R') S' S).symm) (assocInv (R ⊗ R') S' S) = λ_ (assocInv (R ⊗ R') S' S) ≪≫ (ρ_ (assocInv (R ⊗ R') S' S)).symm ≪≫ whiskerLeftIso (assocInv (R ⊗ R') S' S) (assocUnit (R ⊗ R') S' S) ≪≫ (α_ (assocInv (R ⊗ R') S' S) (assoc (R ⊗ R') S' S) (assocInv (R ⊗ R') S' S)).symm from whiskerRightIso_unit_eq_of_triangle ((assocCounit (R ⊗ R') S' S).symm) ((assocUnit (R ⊗ R') S' S).symm) ((by have h := (assocInvAdj (R ⊗ R') S' S).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

theorem thetaHLFMirror₁₁₇_eq_HLF₁₁₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₈ R R' S S' := by
  rw [thetaHLFMirror₁₁₇_eq_HLF₁₁₈g, thetaHLFMirror₁₁₈g_eq_HLF₁₁₈]

/-- `HLD₁₄₇` with `HLF₁₁₇` replaced by `HLF₁₁₈`. -/
def cyclicShiftMirrorThetaHLD₁₅₀ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S))) (cyclicShiftMirrorThetaHLF₁₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)))) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₇_eq_HLD₁₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₇ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₇ cyclicShiftMirrorThetaHLD₁₅₀
  rw [thetaHLFMirror₁₁₇_eq_HLF₁₁₈_d]

/-- `HLD₁₄₈` with `HLD₁₄₇` replaced by `HLD₁₅₀`. -/
def cyclicShiftMirrorThetaHLD₁₅₁ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLD₁₅₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₈_eq_HLD₁₅₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₈ cyclicShiftMirrorThetaHLD₁₅₁
  rw [thetaHLDMirror₁₄₇_eq_HLD₁₅₀]

/-- `HLD₁₄₉` with `HLD₁₄₈` replaced by `HLD₁₅₁`. -/
def cyclicShiftMirrorThetaHLD₁₅₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₅₁ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₉_eq_HLD₁₅₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₉ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₉ cyclicShiftMirrorThetaHLD₁₅₂
  rw [thetaHLDMirror₁₄₈_eq_HLD₁₅₁]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₆₁ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₆₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₃ (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHLSeg₁₆₅ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₆₄_eq_HLL₂₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₆₄ cyclicShiftMirrorThetaHLL₂₈₃ cyclicShiftMirrorThetaHKPair₄₇Y cyclicShiftMirrorThetaHLSeg₁₆₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₆₄_eq_HLL₂₈₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₃ R R' S S' := by
  rw [thetaHLSegMirror₁₆₄_eq_HLL₂₈₃]

/-- `HLF₁₁₈` with `HLSeg₁₆₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₄ (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (assocInv (R ⊗ R') S' S) ≪≫ (ρ_ (assocInv (R ⊗ R') S' S)).symm ≪≫ whiskerLeftIso (assocInv (R ⊗ R') S' S) (assocUnit (R ⊗ R') S' S) ≪≫ (α_ (assocInv (R ⊗ R') S' S) (assoc (R ⊗ R') S' S) (assocInv (R ⊗ R') S' S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S) (cyclicShiftMirrorThetaHLL₂₈₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S) ((pentagonator R R' S' S).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₈_eq_HLL₂₈₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₈ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₈ cyclicShiftMirrorThetaHLL₂₈₄
  rw [thetaHLSegMirror₁₆₄_eq_HLL₂₈₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₆ (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHLSeg₁₆₅ R R' S S') ≪⊗≫
    (pentagonator R R' S' S).symm ≪⊗≫
    Iso.refl _

/-- `HLF₁₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₅ (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (assocInv (R ⊗ R') S' S) ≪≫ (ρ_ (assocInv (R ⊗ R') S' S)).symm ≪≫ whiskerLeftIso (assocInv (R ⊗ R') S' S) (assocUnit (R ⊗ R') S' S) ≪≫ (α_ (assocInv (R ⊗ R') S' S) (assoc (R ⊗ R') S' S) (assocInv (R ⊗ R') S' S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S) (whiskerRightIso (assocUnit R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₈₄_eq_HLL₂₈₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₈₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₈₄ cyclicShiftMirrorThetaHLL₂₈₅ cyclicShiftMirrorThetaHLL₂₈₃ cyclicShiftMirrorThetaHLSeg₁₆₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₁₁₈_eq_HLL₂₈₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₈ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₅ R R' S S' := by
  rw [thetaHLFMirror₁₁₈_eq_HLL₂₈₄, thetaHLLMirror₂₈₄_eq_HLL₂₈₅]

/-- `HLD₁₅₀` with `HLF₁₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₆ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S))) (cyclicShiftMirrorThetaHLL₂₈₅ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)))) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₀_eq_HLL₂₈₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₀ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₀ cyclicShiftMirrorThetaHLL₂₈₆
  rw [thetaHLFMirror₁₁₈_eq_HLL₂₈₅_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₅₈Y (R R' S S' : B) :
    𝟙 (((R ⊗ R') ⊗ S') ⊗ S) ≅
      assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    assocUnit (R ⊗ R') S' S ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) (whiskerRightIso (assocUnit R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅₈ (R R' S S' : B) := whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅₈x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ≪≫ whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) _

theorem thetaHLPairMirror₅₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₈ R R' S S' = cyclicShiftMirrorThetaHLPair₅₈x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₉g (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)) ≫ assocInv (R ⊗ R') S' S) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₈₆_eq_HLF₁₁₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₈₆ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₈₆ cyclicShiftMirrorThetaHLF₁₁₉g cyclicShiftMirrorThetaHLL₂₈₅ cyclicShiftMirrorThetaHLPair₅₈ cyclicShiftMirrorThetaHLPair₅₈Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 27. -/
def cyclicShiftMirrorThetaHLF₁₁₉ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈x R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)) ≫ assocInv (R ⊗ R') S' S) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₉g_eq_HLF₁₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₉g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₉g cyclicShiftMirrorThetaHLF₁₁₉
  rw [thetaHLPairMirror₅₈_eq]

theorem thetaHLDMirror₁₅₀_eq_HLF₁₁₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₉ R R' S S' := by
  rw [thetaHLDMirror₁₅₀_eq_HLL₂₈₆, thetaHLLMirror₂₈₆_eq_HLF₁₁₉g, thetaHLFMirror₁₁₉g_eq_HLF₁₁₉]

/-- `HLD₁₅₁` with `HLD₁₅₀` replaced by `HLF₁₁₉`. -/
def cyclicShiftMirrorThetaHLD₁₅₃ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLF₁₁₉ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₁_eq_HLD₁₅₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₁ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₁ cyclicShiftMirrorThetaHLD₁₅₃
  rw [thetaHLDMirror₁₅₀_eq_HLF₁₁₉_d]

/-- `HLD₁₅₂` with `HLD₁₅₁` replaced by `HLD₁₅₃`. -/
def cyclicShiftMirrorThetaHLD₁₅₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₅₃ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₂_eq_HLD₁₅₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₂ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₂ cyclicShiftMirrorThetaHLD₁₅₄
  rw [thetaHLDMirror₁₅₁_eq_HLD₁₅₃]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅₉ (R R' S S' : B) := whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅₉x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪≫ whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) _

theorem thetaHLPairMirror₅₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₉ R R' S S' = cyclicShiftMirrorThetaHLPair₅₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₀g (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₉ R R' S S' ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁₉_eq_HLF₁₂₀g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₉ cyclicShiftMirrorThetaHLF₁₂₀g cyclicShiftMirrorThetaHLPair₅₈x cyclicShiftMirrorThetaHLPair₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 27. -/
def cyclicShiftMirrorThetaHLF₁₂₀ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₉x R R' S S' ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₀g_eq_HLF₁₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₀g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₀g cyclicShiftMirrorThetaHLF₁₂₀
  rw [thetaHLPairMirror₅₉_eq]

theorem thetaHLFMirror₁₁₉_eq_HLF₁₂₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₀ R R' S S' := by
  rw [thetaHLFMirror₁₁₉_eq_HLF₁₂₀g, thetaHLFMirror₁₂₀g_eq_HLF₁₂₀]

/-- `HLD₁₅₃` with `HLF₁₁₉` replaced by `HLF₁₂₀`. -/
def cyclicShiftMirrorThetaHLD₁₅₅ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLF₁₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₃_eq_HLD₁₅₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₃ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₃ cyclicShiftMirrorThetaHLD₁₅₅
  rw [thetaHLFMirror₁₁₉_eq_HLF₁₂₀_d]

/-- `HLD₁₅₄` with `HLD₁₅₃` replaced by `HLD₁₅₅`. -/
def cyclicShiftMirrorThetaHLD₁₅₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₅₅ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₄_eq_HLD₁₅₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₄ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₄ cyclicShiftMirrorThetaHLD₁₅₆
  rw [thetaHLDMirror₁₅₃_eq_HLD₁₅₅]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₄ (R R' S S' : B) := ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ≪≫ (assocInvNat (braid R' R) (𝟙 S') (𝟙 S))

theorem thetaHLPairCMirror₅₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₄ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

end BraidedMonoidalBicategory
end Cattrace
