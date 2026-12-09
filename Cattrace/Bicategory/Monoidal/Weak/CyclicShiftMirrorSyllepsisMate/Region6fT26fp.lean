import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fo

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 36

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 6: cancel whiskerRightEquivUnit (assocUnit R R' S') S with step 1 (right, 0 runs)
* **the chain is the identity** (`headLMirror₀_eq_refl`); `headE₁Mirror_eq_steps : HeadE₁ = Step3ᵐ ≪≫ Step4ᵐ ≪≫ Step5ᵐ ≪≫ Step6ᵐ` — the last part of the family; `thetaHeadMirror_eq_reduce₀` is in the head module Region6fT26
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem thetaHLFMirror₁₄₄g_eq_HLF₁₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₄g R R' S S' = cyclicShiftMirrorThetaHLF₁₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₄g cyclicShiftMirrorThetaHLF₁₄₄
  rw [thetaHLPairCMirror₆₁_eq]

theorem thetaHLFMirror₁₄₃_eq_HLF₁₄₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₄ R R' S S' := by
  rw [thetaHLFMirror₁₄₃_eq_HLF₁₄₄g, thetaHLFMirror₁₄₄g_eq_HLF₁₄₄]

/-- `HLD₁₈₃` with `HLF₁₄₃` replaced by `HLF₁₄₄`. -/
def cyclicShiftMirrorThetaHLD₁₈₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₄₄ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₈₃_eq_HLD₁₈₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₈₃ R R' S S' = cyclicShiftMirrorThetaHLD₁₈₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₈₃ cyclicShiftMirrorThetaHLD₁₈₄
  rw [thetaHLFMirror₁₄₃_eq_HLF₁₄₄_d]

theorem headLMirror₀_eq_last (R R' S S' : B) : cyclicShiftMirrorThetaHL₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₈₄ R R' S S' := by
  rw [thetaHLMirror₀_eq_HLD₂, thetaHLDMirror₂_eq_HLB₂g, thetaHLBMirror₂g_eq_HLB₂, thetaHLBMirror₂_eq_HLD₆, thetaHLDMirror₆_eq_HLL₁_cut, thetaHLLMirror₁_eq_HLN₂g, thetaHLNMirror₂g_eq_HLN₂, thetaHLNMirror₂_eq_HLD₇, thetaHLDMirror₇_eq_HLL₂_cut, thetaHLLMirror₂_eq_HLN₄, thetaHLNMirror₄_eq_HLD₉, thetaHLDMirror₉_eq_HLD₁₁, thetaHLDMirror₁₁_eq_HLD₁₃, thetaHLDMirror₁₃_eq_HLD₁₄, thetaHLDMirror₁₄_eq_HLD₁₅, thetaHLDMirror₁₅_eq_HLL₂₉, thetaHLLMirror₂₉_eq_HLL₃₃, thetaHLLMirror₃₃_eq_HLF₅g, thetaHLFMirror₅g_eq_HLF₅, thetaHLFMirror₅_eq_HLL₃₅, thetaHLLMirror₃₅_eq_HLF₆g, thetaHLFMirror₆g_eq_HLF₆, thetaHLFMirror₆_eq_HLD₁₆, thetaHLDMirror₁₆_eq_HLD₁₇, thetaHLDMirror₁₇_eq_HLD₁₉, thetaHLDMirror₁₉_eq_HLD₂₁, thetaHLDMirror₂₁_eq_HLD₂₃, thetaHLDMirror₂₃_eq_HLD₂₅, thetaHLDMirror₂₅_eq_HLD₂₈, thetaHLDMirror₂₈_eq_HLD₃₁, thetaHLDMirror₃₁_eq_HLD₃₅, thetaHLDMirror₃₅_eq_HLD₃₉, thetaHLDMirror₃₉_eq_HLD₄₃, thetaHLDMirror₄₃_eq_HLD₄₇, thetaHLDMirror₄₇_eq_HLD₅₁, thetaHLDMirror₅₁_eq_HLD₅₅, thetaHLDMirror₅₅_eq_HLD₅₆, thetaHLDMirror₅₆_eq_HLD₅₇, thetaHLDMirror₅₇_eq_HLD₅₈, thetaHLDMirror₅₈_eq_HLD₅₉, thetaHLDMirror₅₉_eq_HLD₆₀, thetaHLDMirror₆₀_eq_HLD₆₁, thetaHLDMirror₆₁_eq_HLD₆₂, thetaHLDMirror₆₂_eq_HLD₆₃, thetaHLDMirror₆₃_eq_HLD₆₄, thetaHLDMirror₆₄_eq_HLD₆₅, thetaHLDMirror₆₅_eq_HLD₆₉, thetaHLDMirror₆₉_eq_HLD₇₃, thetaHLDMirror₇₃_eq_HLD₇₇, thetaHLDMirror₇₇_eq_HLD₈₁, thetaHLDMirror₈₁_eq_HLD₈₅, thetaHLDMirror₈₅_eq_HLD₈₆, thetaHLDMirror₈₆_eq_HLD₈₈, thetaHLDMirror₈₈_eq_HLD₈₉, thetaHLDMirror₈₉_eq_HLD₉₀, thetaHLDMirror₉₀_eq_HLD₉₁, thetaHLDMirror₉₁_eq_HLD₉₂, thetaHLDMirror₉₂_eq_HLD₉₃, thetaHLDMirror₉₃_eq_HLD₉₄, thetaHLDMirror₉₄_eq_HLD₉₅, thetaHLDMirror₉₅_eq_HLD₉₆, thetaHLDMirror₉₆_eq_HLD₉₇, thetaHLDMirror₉₇_eq_HLD₉₈, thetaHLDMirror₉₈_eq_HLD₉₉, thetaHLDMirror₉₉_eq_HLD₁₀₀, thetaHLDMirror₁₀₀_eq_HLD₁₀₁, thetaHLDMirror₁₀₁_eq_HLD₁₀₂, thetaHLDMirror₁₀₂_eq_HLD₁₀₃, thetaHLDMirror₁₀₃_eq_HLD₁₀₄, thetaHLDMirror₁₀₄_eq_HLD₁₀₅, thetaHLDMirror₁₀₅_eq_HLD₁₀₆, thetaHLDMirror₁₀₆_eq_HLD₁₀₇, thetaHLDMirror₁₀₇_eq_HLD₁₀₈, thetaHLDMirror₁₀₈_eq_HLD₁₀₉, thetaHLDMirror₁₀₉_eq_HLD₁₁₀, thetaHLDMirror₁₁₀_eq_HLD₁₁₁, thetaHLDMirror₁₁₁_eq_HLD₁₁₃, thetaHLDMirror₁₁₃_eq_HLD₁₁₄, thetaHLDMirror₁₁₄_eq_HLL₁₈₆, thetaHLLMirror₁₈₆_eq_HLL₁₉₄, thetaHLLMirror₁₉₄_eq_HLF₆₃g, thetaHLFMirror₆₃g_eq_HLF₆₃, thetaHLFMirror₆₃_eq_HLF₆₄g, thetaHLFMirror₆₄g_eq_HLF₆₄, thetaHLFMirror₆₄_eq_HLL₁₉₅_cut, thetaHLLMirror₁₉₅_eq_HLD₁₁₅, thetaHLDMirror₁₁₅_eq_HLL₂₀₁, thetaHLLMirror₂₀₁_eq_HLF₆₆g, thetaHLFMirror₆₆g_eq_HLF₆₆, thetaHLFMirror₆₆_eq_HLD₁₁₇, thetaHLDMirror₁₁₇_eq_HLD₁₁₈, thetaHLDMirror₁₁₈_eq_HLB₄g, thetaHLBMirror₄g_eq_HLB₄, thetaHLBMirror₄_eq_HLL₂₀₃_cut, thetaHLLMirror₂₀₃_eq_HLD₁₁₉, thetaHLDMirror₁₁₉_eq_HLD₁₂₀, thetaHLDMirror₁₂₀_eq_HLL₂₀₅, thetaHLLMirror₂₀₅_eq_HLF₇₀g, thetaHLFMirror₇₀g_eq_HLF₇₀, thetaHLFMirror₇₀_eq_HLL₂₀₇, thetaHLLMirror₂₀₇_eq_HLF₇₁g, thetaHLFMirror₇₁g_eq_HLF₇₁, thetaHLFMirror₇₁_eq_HLL₂₀₉, thetaHLLMirror₂₀₉_eq_HLF₇₂g, thetaHLFMirror₇₂g_eq_HLF₇₂, thetaHLFMirror₇₂_eq_HLF₇₃g, thetaHLFMirror₇₃g_eq_HLF₇₃, thetaHLFMirror₇₃_eq_HLL₂₁₃, thetaHLLMirror₂₁₃_eq_HLF₇₄g, thetaHLFMirror₇₄g_eq_HLF₇₄, thetaHLFMirror₇₄_eq_HLL₂₁₄_cut, thetaHLLMirror₂₁₄_eq_HLD₁₂₁, thetaHLDMirror₁₂₁_eq_HLD₁₂₂, thetaHLDMirror₁₂₂_eq_HLD₁₂₄, thetaHLDMirror₁₂₄_eq_HLD₁₂₅, thetaHLDMirror₁₂₅_eq_HLD₁₂₇, thetaHLDMirror₁₂₇_eq_HLD₁₂₈, thetaHLDMirror₁₂₈_eq_HLD₁₃₀, thetaHLDMirror₁₃₀_eq_HLD₁₃₁, thetaHLDMirror₁₃₁_eq_HLL₂₂₃, thetaHLLMirror₂₂₃_eq_HLL₂₂₉, thetaHLLMirror₂₂₉_eq_HLF₈₃g, thetaHLFMirror₈₃g_eq_HLF₈₃, thetaHLFMirror₈₃_eq_HLL₂₃₅, thetaHLLMirror₂₃₅_eq_HLF₈₄g, thetaHLFMirror₈₄g_eq_HLF₈₄, thetaHLFMirror₈₄_eq_HLL₂₃₉, thetaHLLMirror₂₃₉_eq_HLF₈₅g, thetaHLFMirror₈₅g_eq_HLF₈₅, thetaHLFMirror₈₅_eq_HLL₂₄₃, thetaHLLMirror₂₄₃_eq_HLF₈₆g, thetaHLFMirror₈₆g_eq_HLF₈₆, thetaHLFMirror₈₆_eq_HLF₈₇g, thetaHLFMirror₈₇g_eq_HLF₈₇, thetaHLFMirror₈₇_eq_HLL₂₄₅, thetaHLLMirror₂₄₅_eq_HLF₈₈g, thetaHLFMirror₈₈g_eq_HLF₈₈, thetaHLFMirror₈₈_eq_HLF₈₉g, thetaHLFMirror₈₉g_eq_HLF₈₉, thetaHLFMirror₈₉_eq_HLL₂₄₇, thetaHLLMirror₂₄₇_eq_HLF₉₀g, thetaHLFMirror₉₀g_eq_HLF₉₀, thetaHLFMirror₉₀_eq_HLL₂₅₃, thetaHLLMirror₂₅₃_eq_HLF₉₁g, thetaHLFMirror₉₁g_eq_HLF₉₁, thetaHLFMirror₉₁_eq_HLL₂₅₇, thetaHLLMirror₂₅₇_eq_HLF₉₂g, thetaHLFMirror₉₂g_eq_HLF₉₂, thetaHLFMirror₉₂_eq_HLF₉₃g, thetaHLFMirror₉₃g_eq_HLF₉₃, thetaHLFMirror₉₃_eq_HLF₉₄g, thetaHLFMirror₉₄g_eq_HLF₉₄, thetaHLFMirror₉₄_eq_HLL₂₅₉, thetaHLLMirror₂₅₉_eq_HLF₉₅g, thetaHLFMirror₉₅g_eq_HLF₉₅, thetaHLFMirror₉₅_eq_HLF₉₆g, thetaHLFMirror₉₆g_eq_HLF₉₆, thetaHLFMirror₉₆_eq_HLL₂₆₁, thetaHLLMirror₂₆₁_eq_HLF₉₇g, thetaHLFMirror₉₇g_eq_HLF₉₇, thetaHLFMirror₉₇_eq_HLF₉₈g, thetaHLFMirror₉₈g_eq_HLF₉₈, thetaHLFMirror₉₈_eq_HLL₂₆₂_cut, thetaHLLMirror₂₆₂_eq_HLD₁₃₂, thetaHLDMirror₁₃₂_eq_HLL₂₆₆, thetaHLLMirror₂₆₆_eq_HLF₁₀₀g, thetaHLFMirror₁₀₀g_eq_HLF₁₀₀, thetaHLFMirror₁₀₀_eq_HLD₁₃₃, thetaHLDMirror₁₃₃_eq_HLL₂₇₀, thetaHLLMirror₂₇₀_eq_HLF₁₀₂g, thetaHLFMirror₁₀₂g_eq_HLF₁₀₂, thetaHLFMirror₁₀₂_eq_HLD₁₃₄, thetaHLDMirror₁₃₄_eq_HLL₂₇₄, thetaHLLMirror₂₇₄_eq_HLF₁₀₄g, thetaHLFMirror₁₀₄g_eq_HLF₁₀₄, thetaHLFMirror₁₀₄_eq_HLD₁₃₅, thetaHLDMirror₁₃₅_eq_HLL₂₇₆, thetaHLLMirror₂₇₆_eq_HLF₁₀₆g, thetaHLFMirror₁₀₆g_eq_HLF₁₀₆, thetaHLFMirror₁₀₆_eq_HLD₁₃₆, thetaHLDMirror₁₃₆_eq_HLF₁₀₈g, thetaHLFMirror₁₀₈g_eq_HLF₁₀₈, thetaHLFMirror₁₀₈_eq_HLD₁₃₇, thetaHLDMirror₁₃₇_eq_HLD₁₃₈, thetaHLDMirror₁₃₈_eq_HLD₁₃₉, thetaHLDMirror₁₃₉_eq_HLD₁₄₀, thetaHLDMirror₁₄₀_eq_HLD₁₄₁, thetaHLDMirror₁₄₁_eq_HLD₁₄₂, thetaHLDMirror₁₄₂_eq_HLD₁₄₄, thetaHLDMirror₁₄₄_eq_HLD₁₄₆, thetaHLDMirror₁₄₆_eq_HLD₁₄₉, thetaHLDMirror₁₄₉_eq_HLD₁₅₂, thetaHLDMirror₁₅₂_eq_HLD₁₅₄, thetaHLDMirror₁₅₄_eq_HLD₁₅₆, thetaHLDMirror₁₅₆_eq_HLD₁₅₈, thetaHLDMirror₁₅₈_eq_HLD₁₅₉, thetaHLDMirror₁₅₉_eq_HLD₁₆₀, thetaHLDMirror₁₆₀_eq_HLD₁₆₁, thetaHLDMirror₁₆₁_eq_HLD₁₆₂, thetaHLDMirror₁₆₂_eq_HLD₁₆₃, thetaHLDMirror₁₆₃_eq_HLD₁₆₅, thetaHLDMirror₁₆₅_eq_HLD₁₆₆, thetaHLDMirror₁₆₆_eq_HLD₁₆₇, thetaHLDMirror₁₆₇_eq_HLD₁₆₈, thetaHLDMirror₁₆₈_eq_HLD₁₇₀, thetaHLDMirror₁₇₀_eq_HLD₁₇₁, thetaHLDMirror₁₇₁_eq_HLD₁₇₂, thetaHLDMirror₁₇₂_eq_HLD₁₇₃, thetaHLDMirror₁₇₃_eq_HLD₁₇₅, thetaHLDMirror₁₇₅_eq_HLD₁₇₆, thetaHLDMirror₁₇₆_eq_HLD₁₇₇, thetaHLDMirror₁₇₇_eq_HLD₁₇₈, thetaHLDMirror₁₇₈_eq_HLD₁₇₉, thetaHLDMirror₁₇₉_eq_HLD₁₈₀, thetaHLDMirror₁₈₀_eq_HLD₁₈₁, thetaHLDMirror₁₈₁_eq_HLD₁₈₂, thetaHLDMirror₁₈₂_eq_HLD₁₈₃, thetaHLDMirror₁₈₃_eq_HLD₁₈₄]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- **`HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` is the identity of the mirror `Word₀₂`**: after KYB′#2ᵐ, SL-L (twice) and FNᵐ every cell of the head has its inverse among the cells of r3ᵐ–r6ᵐ (inverse pairs brought together by exchanges and by the triangle identities). -/
theorem headLMirror₀_eq_refl (R R' S S' : B) : cyclicShiftMirrorThetaHL₀ R R' S S' = Iso.refl _ := by
  rw [headLMirror₀_eq_last]
  unfold cyclicShiftMirrorThetaHLD₁₈₄ cyclicShiftMirrorThetaHLF₁₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem headE₁_stepsMirror_refl (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadE₁ R R' S S' ≪≫ (cyclicShiftMirrorThetaStep6E R R' S S').symm ≪≫ (cyclicShiftMirrorReduce₀Step5 R R' S S').symm ≪≫ (cyclicShiftMirrorReduce₀Step4 R R' S S').symm ≪≫ (cyclicShiftMirrorReduce₀Step3 R R' S S').symm = Iso.refl _ := by
  rw [headE₁_stepsMirror_eq, headLMirror₀_eq_refl]

/-- **The mirror head behind Frame₀ᵐ, r1ᵐ, r2ᵐ is r3ᵐ … r6ᵐ**: `HeadE₁ = Step3ᵐ ≪≫ Step4ᵐ ≪≫ Step5ᵐ ≪≫ Step6ᵐ` (`Step6ᵐ` in its form with the seven letters). -/
theorem headE₁Mirror_eq_steps (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadE₁ R R' S S' = cyclicShiftMirrorReduce₀Step3 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step4 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step5 R R' S S' ≪≫ cyclicShiftMirrorThetaStep6E R R' S S' := by
  have h := headE₁_stepsMirror_refl R R' S S'
  have h2 : (cyclicShiftMirrorThetaHeadE₁ R R' S S' ≪≫ (cyclicShiftMirrorThetaStep6E R R' S S').symm ≪≫ (cyclicShiftMirrorReduce₀Step5 R R' S S').symm ≪≫ (cyclicShiftMirrorReduce₀Step4 R R' S S').symm ≪≫ (cyclicShiftMirrorReduce₀Step3 R R' S S').symm) ≪≫ cyclicShiftMirrorReduce₀Step3 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step4 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step5 R R' S S' ≪≫ cyclicShiftMirrorThetaStep6E R R' S S' = cyclicShiftMirrorThetaHeadE₁ R R' S S' := by
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [h, Iso.refl_trans] at h2
  exact h2.symm

end BraidedMonoidalBicategory
end Cattrace
