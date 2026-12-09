import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ba

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 28

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT23–T27, hand CR's method and chain engine, handed over with `MIRROR_HEAD_PLAN.md`). The left side of `thetaHeadMirror_eq_reduce₀` (Region6fT26) is written as one chain of landed mirror cells on the mirror `Word₀` (`cyclicShiftMirrorThetaHM₀`: the dressing `(blockBraidDressing R' S S' R).symm`, the P-brick frame, `cyclicShiftMirrorThetaHeadPe`, `cyclicShiftMirrorThetaLRestB`; mirror Region6fT20d–y) and reduced: every frame is opened into its primitive cells (unit and counit insertions and kills of `a ⊣ a•` and their whiskerings, pentagonators, the naturality cells of `a•`, unit constraints) and inverse pairs are cancelled after being brought together by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`) and by the triangle identities. Normal forms of the mirror run: a naturality cell of `a` is read as the vertical mate of `a•`'s (`assocInvNat_symm_eq_vmate_weak_mirror`: the mirror exchanges `a` and `a•`, and the mirror bricks are stated with `assocInvNat`); a whiskered unit or counit cell written with the `.symm` inside is written as the inverse of the whiskered cell (`whiskerRightEquivCounit_symm_eq`, `whiskerLeftEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq`). No letterwise correspondence with the lower chain is used: the mirror dressing is opened as it is (`blockBraidDressing_symm_eq_mirror` is not needed). Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh2.py`; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting).

This module:
* reduction step 3: cancel (tensorIdLeft S' R' (braid S R)).symm with step 68 (right, 1 runs)
* reduction step 4: cancel (braidInterchange R' S S' R).symm with step 67 (right, 1 runs)
* **stage (i): the far move of the dressing cancelled against Γ′ᵐ's** — `cyclicShiftMirrorThetaHeadM₁`, `dressing₀_headThetaMirror₁₀_eq₁ : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ = HeadM₁`
* stage (ii): the window of `kybSecondR_tensorRight_block_window S R R' S'` (mirror Region6f5c1W) made consecutive — a kill of the frame moved in front of the Yang–Baxter cell, the closing of the Yang–Baxter cell exchanged behind the kill of `ν_{R',S'}`

Continued in Region6fT26bc.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMFMirror₇₉_eq_HMF₈₀g (R R' S S' : B) : cyclicShiftMirrorThetaHMF₇₉ R R' S S' = cyclicShiftMirrorThetaHMF₈₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₇₉ cyclicShiftMirrorThetaHMF₈₀g cyclicShiftMirrorThetaHMPair₄₂x cyclicShiftMirrorThetaHMPairC₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mirror head, stage (i), after the sorting, reduction step 3. -/
def cyclicShiftMirrorThetaHMF₈₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((braidInterchange R' S S' R).symm) (assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocUnit S' R' (R ⊗ S)).symm) ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (Iso.refl ((𝟙 (S' ⊗ R') ⊗ₘ braid S R))) ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₁₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₈₀g_eq_HMF₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₀g R R' S S' = cyclicShiftMirrorThetaHMF₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₈₀g cyclicShiftMirrorThetaHMF₈₀
  rw [thetaHMPairCMirror₂₅_eq]

theorem thetaHMFMirror₇₉_eq_HMF₈₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHMF₇₉ R R' S S' = cyclicShiftMirrorThetaHMF₈₀ R R' S S' := by
  rw [thetaHMFMirror₇₉_eq_HMF₈₀g, thetaHMFMirror₈₀g_eq_HMF₈₀]

/-- `HMD₃₄₇` with `HMF₇₉` replaced by `HMF₈₀`. -/
def cyclicShiftMirrorThetaHMD₃₄₈ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₂₆ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMF₈₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₄₇_eq_HMD₃₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₄₇ R R' S S' = cyclicShiftMirrorThetaHMD₃₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₄₇ cyclicShiftMirrorThetaHMD₃₄₈
  rw [thetaHMFMirror₇₉_eq_HMF₈₀_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHMPair₄₃ (R R' S S' : B) := whiskerRightIso ((braidInterchange R' S S' R).symm) _ ≪≫ whiskerLeftIso _ ((assocUnit S' R' (R ⊗ S)).symm)

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHMPair₄₃x (R R' S S' : B) := whiskerLeftIso _ ((assocUnit S' R' (R ⊗ S)).symm) ≪≫ whiskerRightIso ((braidInterchange R' S S' R).symm) _

theorem thetaHMPairMirror₄₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₄₃ R R' S S' = cyclicShiftMirrorThetaHMPair₄₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The mirror head, stage (i), after the sorting, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₈₁g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₄₃ R R' S S') ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₁₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMFMirror₈₀_eq_HMF₈₁g (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₀ R R' S S' = cyclicShiftMirrorThetaHMF₈₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₈₀ cyclicShiftMirrorThetaHMF₈₁g cyclicShiftMirrorThetaHMPair₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mirror head, stage (i), after the sorting, reduction step 4. -/
def cyclicShiftMirrorThetaHMF₈₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₄₃x R R' S S') ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₁₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₈₁g_eq_HMF₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₁g R R' S S' = cyclicShiftMirrorThetaHMF₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₈₁g cyclicShiftMirrorThetaHMF₈₁
  rw [thetaHMPairMirror₄₃_eq]

theorem thetaHMFMirror₈₀_eq_HMF₈₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₀ R R' S S' = cyclicShiftMirrorThetaHMF₈₁ R R' S S' := by
  rw [thetaHMFMirror₈₀_eq_HMF₈₁g, thetaHMFMirror₈₁g_eq_HMF₈₁]

/-- `HMD₃₄₈` with `HMF₈₀` replaced by `HMF₈₁`. -/
def cyclicShiftMirrorThetaHMD₃₄₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₂₆ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMF₈₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₄₈_eq_HMD₃₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₄₈ R R' S S' = cyclicShiftMirrorThetaHMD₃₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₄₈ cyclicShiftMirrorThetaHMD₃₄₉
  rw [thetaHMFMirror₈₀_eq_HMF₈₁_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHMPairC₂₆ (R R' S S' : B) := ((braidInterchange R' S S' R).symm) ≪≫ (braidInterchange R' S S' R)

theorem thetaHMPairCMirror₂₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPairC₂₆ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The mirror head, stage (i), after the sorting, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₈₂g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S))) (whiskerRightIso ((assocUnit S' R' (R ⊗ S)).symm) ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (cyclicShiftMirrorThetaHMPairC₂₆ R R' S S') ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMN₂₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMFMirror₈₁_eq_HMF₈₂g (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₁ R R' S S' = cyclicShiftMirrorThetaHMF₈₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₈₁ cyclicShiftMirrorThetaHMF₈₂g cyclicShiftMirrorThetaHMPair₄₃x cyclicShiftMirrorThetaHMSeg₁₁₉ cyclicShiftMirrorThetaHMPairC₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mirror head, stage (i), after the sorting, reduction step 4. -/
def cyclicShiftMirrorThetaHMF₈₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S))) (whiskerRightIso ((assocUnit S' R' (R ⊗ S)).symm) ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (Iso.refl ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)))) ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMN₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₈₂g_eq_HMF₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₂g R R' S S' = cyclicShiftMirrorThetaHMF₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₈₂g cyclicShiftMirrorThetaHMF₈₂
  rw [thetaHMPairCMirror₂₆_eq]

theorem thetaHMFMirror₈₁_eq_HMF₈₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₁ R R' S S' = cyclicShiftMirrorThetaHMF₈₂ R R' S S' := by
  rw [thetaHMFMirror₈₁_eq_HMF₈₂g, thetaHMFMirror₈₂g_eq_HMF₈₂]

/-- `HMD₃₄₉` with `HMF₈₁` replaced by `HMF₈₂`. -/
def cyclicShiftMirrorThetaHMD₃₅₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₂₆ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMF₈₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₄₉_eq_HMD₃₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₄₉ R R' S S' = cyclicShiftMirrorThetaHMD₃₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₄₉ cyclicShiftMirrorThetaHMD₃₅₀
  rw [thetaHMFMirror₈₁_eq_HMF₈₂_d]

/-- **The head of the mirror Θ-half behind the dressing, with the two far moves cancelled** (`Word₀ᵐ ≅ Midᵐ`): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀` in primitive cells after the far move `(braidInterchange R' S S' R)⁻¹` of the dressing `(blockBraidDressing R' S S' R).symm` has met the far move of Γ′ᵐ: the cells between them on other letters exchanged out (four exchanges of blocks), the seven cells left between them (a unit constraint, `a•`'s naturality at `(U, U, b_{S,R})` and a unit–counit pair, with their inverses) cancelled. -/
def cyclicShiftMirrorThetaHeadM₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₂₆ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMF₈₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₅₀_eq_HeadM₁ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₅₀ R R' S S' = cyclicShiftMirrorThetaHeadM₁ R R' S S' := rfl

theorem thetaHMMirror₀_eq_HeadM₁ (R R' S S' : B) : cyclicShiftMirrorThetaHM₀ R R' S S' = cyclicShiftMirrorThetaHeadM₁ R R' S S' := by
  rw [thetaHMMirror₀_eq_HMN₁g, thetaHMNMirror₁g_eq_HMN₁, thetaHMNMirror₁_eq_HML₁_cut, thetaHMLMirror₁_eq_HMN₂, thetaHMNMirror₂_eq_HMD₁, thetaHMDMirror₁_eq_HMD₂, thetaHMDMirror₂_eq_HMD₄, thetaHMDMirror₄_eq_HMD₇, thetaHMDMirror₇_eq_HMD₈, thetaHMDMirror₈_eq_HMD₁₂, thetaHMDMirror₁₂_eq_HMD₁₆, thetaHMDMirror₁₆_eq_HMD₂₀, thetaHMDMirror₂₀_eq_HMD₂₅, thetaHMDMirror₂₅_eq_HMD₃₁, thetaHMDMirror₃₁_eq_HMD₃₅, thetaHMDMirror₃₅_eq_HMD₄₀, thetaHMDMirror₄₀_eq_HMD₄₆, thetaHMDMirror₄₆_eq_HMD₅₁, thetaHMDMirror₅₁_eq_HMD₅₆, thetaHMDMirror₅₆_eq_HMD₆₁, thetaHMDMirror₆₁_eq_HMD₆₆, thetaHMDMirror₆₆_eq_HMD₇₃, thetaHMDMirror₇₃_eq_HMD₇₉, thetaHMDMirror₇₉_eq_HMD₈₄, thetaHMDMirror₈₄_eq_HMD₈₈, thetaHMDMirror₈₈_eq_HMD₉₃, thetaHMDMirror₉₃_eq_HMD₉₅, thetaHMDMirror₉₅_eq_HMD₁₀₁, thetaHMDMirror₁₀₁_eq_HMD₁₀₇, thetaHMDMirror₁₀₇_eq_HMD₁₁₃, thetaHMDMirror₁₁₃_eq_HMD₁₁₉, thetaHMDMirror₁₁₉_eq_HMD₁₂₂, thetaHMDMirror₁₂₂_eq_HMD₁₂₅, thetaHMDMirror₁₂₅_eq_HMD₁₂₈, thetaHMDMirror₁₂₈_eq_HMD₁₃₀, thetaHMDMirror₁₃₀_eq_HMD₁₃₂, thetaHMDMirror₁₃₂_eq_HMD₁₃₄, thetaHMDMirror₁₃₄_eq_HMD₁₃₇, thetaHMDMirror₁₃₇_eq_HMD₁₄₀, thetaHMDMirror₁₄₀_eq_HMD₁₄₃, thetaHMDMirror₁₄₃_eq_HMD₁₄₅, thetaHMDMirror₁₄₅_eq_HMD₁₄₇, thetaHMDMirror₁₄₇_eq_HMD₁₄₈, thetaHMDMirror₁₄₈_eq_HMD₁₄₉, thetaHMDMirror₁₄₉_eq_HMD₁₅₀, thetaHMDMirror₁₅₀_eq_HMD₁₅₁, thetaHMDMirror₁₅₁_eq_HMD₁₅₈, thetaHMDMirror₁₅₈_eq_HMD₁₆₅, thetaHMDMirror₁₆₅_eq_HMD₁₇₂, thetaHMDMirror₁₇₂_eq_HMD₁₇₉, thetaHMDMirror₁₇₉_eq_HMD₁₈₃, thetaHMDMirror₁₈₃_eq_HMD₁₈₇, thetaHMDMirror₁₈₇_eq_HMD₁₉₁, thetaHMDMirror₁₉₁_eq_HMD₁₉₇, thetaHMDMirror₁₉₇_eq_HMD₂₀₃, thetaHMDMirror₂₀₃_eq_HMD₂₀₉, thetaHMDMirror₂₀₉_eq_HMD₂₁₅, thetaHMDMirror₂₁₅_eq_HMD₂₂₁, thetaHMDMirror₂₂₁_eq_HMD₂₂₇, thetaHMDMirror₂₂₇_eq_HMD₂₃₀, thetaHMDMirror₂₃₀_eq_HMD₂₃₂, thetaHMDMirror₂₃₂_eq_HMD₂₃₄, thetaHMDMirror₂₃₄_eq_HMD₂₄₀, thetaHMDMirror₂₄₀_eq_HMD₂₄₆, thetaHMDMirror₂₄₆_eq_HMD₂₅₂, thetaHMDMirror₂₅₂_eq_HML₈₁, thetaHMLMirror₈₁_eq_HML₈₅, thetaHMLMirror₈₅_eq_HMF₃₉g, thetaHMFMirror₃₉g_eq_HMF₃₉, thetaHMFMirror₃₉_eq_HML₈₉, thetaHMLMirror₈₉_eq_HMF₄₀g, thetaHMFMirror₄₀g_eq_HMF₄₀, thetaHMFMirror₄₀_eq_HML₉₅, thetaHMLMirror₉₅_eq_HMF₄₁g, thetaHMFMirror₄₁g_eq_HMF₄₁, thetaHMFMirror₄₁_eq_HML₁₀₇, thetaHMLMirror₁₀₇_eq_HMF₄₂g, thetaHMFMirror₄₂g_eq_HMF₄₂, thetaHMFMirror₄₂_eq_HML₁₀₈_cut, thetaHMLMirror₁₀₈_eq_HMD₂₅₃, thetaHMDMirror₂₅₃_eq_HML₁₁₈, thetaHMLMirror₁₁₈_eq_HML₁₂₀, thetaHMLMirror₁₂₀_eq_HMF₄₄g, thetaHMFMirror₄₄g_eq_HMF₄₄, thetaHMFMirror₄₄_eq_HMF₄₅g, thetaHMFMirror₄₅g_eq_HMF₄₅, thetaHMFMirror₄₅_eq_HMF₄₆g, thetaHMFMirror₄₆g_eq_HMF₄₆, thetaHMFMirror₄₆_eq_HML₁₂₆, thetaHMLMirror₁₂₆_eq_HMF₄₇g, thetaHMFMirror₄₇g_eq_HMF₄₇, thetaHMFMirror₄₇_eq_HML₁₂₇_cut, thetaHMLMirror₁₂₇_eq_HMD₂₅₄, thetaHMDMirror₂₅₄_eq_HMD₂₆₁, thetaHMDMirror₂₆₁_eq_HMD₂₆₈, thetaHMDMirror₂₆₈_eq_HMD₂₇₅, thetaHMDMirror₂₇₅_eq_HMD₂₈₂, thetaHMDMirror₂₈₂_eq_HMD₂₈₉, thetaHMDMirror₂₈₉_eq_HMD₂₉₆, thetaHMDMirror₂₉₆_eq_HMD₃₀₃, thetaHMDMirror₃₀₃_eq_HMD₃₁₀, thetaHMDMirror₃₁₀_eq_HMD₃₁₇, thetaHMDMirror₃₁₇_eq_HMD₃₁₉, thetaHMDMirror₃₁₉_eq_HML₁₄₅, thetaHMLMirror₁₄₅_eq_HML₁₅₃, thetaHMLMirror₁₅₃_eq_HMF₅₉g, thetaHMFMirror₅₉g_eq_HMF₅₉, thetaHMFMirror₅₉_eq_HML₁₆₅, thetaHMLMirror₁₆₅_eq_HMF₆₀g, thetaHMFMirror₆₀g_eq_HMF₆₀, thetaHMFMirror₆₀_eq_HMD₃₂₀, thetaHMDMirror₃₂₀_eq_HMD₃₂₁, thetaHMDMirror₃₂₁_eq_HML₁₆₉, thetaHMLMirror₁₆₉_eq_HML₁₇₁, thetaHMLMirror₁₇₁_eq_HMF₆₃g, thetaHMFMirror₆₃g_eq_HMF₆₃, thetaHMFMirror₆₃_eq_HMF₆₄g, thetaHMFMirror₆₄g_eq_HMF₆₄, thetaHMFMirror₆₄_eq_HMD₃₂₅, thetaHMDMirror₃₂₅_eq_HMD₃₂₉, thetaHMDMirror₃₂₉_eq_HMD₃₃₃, thetaHMDMirror₃₃₃_eq_HMD₃₃₇, thetaHMDMirror₃₃₇_eq_HMD₃₄₁, thetaHMDMirror₃₄₁_eq_HMD₃₄₂, thetaHMDMirror₃₄₂_eq_HMD₃₄₃, thetaHMDMirror₃₄₃_eq_HML₁₈₃, thetaHMLMirror₁₈₃_eq_HML₁₈₉, thetaHMLMirror₁₈₉_eq_HMF₇₂g, thetaHMFMirror₇₂g_eq_HMF₇₂, thetaHMFMirror₇₂_eq_HML₁₉₅, thetaHMLMirror₁₉₅_eq_HML₁₉₇, thetaHMLMirror₁₉₇_eq_HMF₇₃g, thetaHMFMirror₇₃g_eq_HMF₇₃, thetaHMFMirror₇₃_eq_HMF₇₄g, thetaHMFMirror₇₄g_eq_HMF₇₄, thetaHMFMirror₇₄_eq_HML₁₉₈_cut, thetaHMLMirror₁₉₈_eq_HMD₃₄₄, thetaHMDMirror₃₄₄_eq_HML₂₀₂, thetaHMLMirror₂₀₂_eq_HMF₇₆g, thetaHMFMirror₇₆g_eq_HMF₇₆, thetaHMFMirror₇₆_eq_HML₂₀₃_cut, thetaHMLMirror₂₀₃_eq_HMD₃₄₅, thetaHMDMirror₃₄₅_eq_HMD₃₄₆, thetaHMDMirror₃₄₆_eq_HMD₃₄₇, thetaHMDMirror₃₄₇_eq_HMD₃₄₈, thetaHMDMirror₃₄₈_eq_HMD₃₄₉, thetaHMDMirror₃₄₉_eq_HMD₃₅₀, thetaHMDMirror₃₅₀_eq_HeadM₁]

/-- **Stage (i) of the mirror Θ head** (the mirror of H3f): the dressing followed by the head of the mirror Θ middle, with the far move of the dressing cancelled against the far move of Γ′ᵐ. -/
theorem dressing₀_headThetaMirror₁₀_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' = cyclicShiftMirrorThetaHeadM₁ R R' S S' := by
  rw [dressing₀_headThetaMirror₁₀_eq, thetaHMMirror₀_eq_HeadM₁]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₁₃₀ (R R' S S' : B) :
    (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≅
      ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S ≪⊗≫
    whiskerLeftIso (((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) ≪⊗≫
    Iso.refl _

/-- `HMSeg₁₁₆` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₀₈ (R R' S S' : B) :
    (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHMF₆₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₃₀ R R' S S') (assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMSegMirror₁₁₆_eq_HML₂₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₁₆ R R' S S' = cyclicShiftMirrorThetaHML₂₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₁₁₆ cyclicShiftMirrorThetaHML₂₀₈ cyclicShiftMirrorThetaHMSeg₁₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMSegMirror₁₁₆_eq_HML₂₀₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₁₆ R R' S S' = cyclicShiftMirrorThetaHML₂₀₈ R R' S S' := by
  rw [thetaHMSegMirror₁₁₆_eq_HML₂₀₈]

/-- `HMSeg₁₁₇` with `HMSeg₁₁₆` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₀₉ (R R' S S' : B) :
    assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') R S) (cyclicShiftMirrorThetaHML₂₀₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S' R) S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMN₂₄ R R' S S') (assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

theorem thetaHMSegMirror₁₁₇_eq_HML₂₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₁₇ R R' S S' = cyclicShiftMirrorThetaHML₂₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₁₁₇ cyclicShiftMirrorThetaHML₂₀₉
  rw [thetaHMSegMirror₁₁₆_eq_HML₂₀₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₁₃₁ (R R' S S' : B) :
    assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≅
      (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') R S) (cyclicShiftMirrorThetaHMSeg₁₃₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S' R) S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S))) ≪⊗≫
    cyclicShiftMirrorThetaHMN₂₄ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HMSeg₁₁₇` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₀ (R R' S S' : B) :
    assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHMF₆₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₃₁ R R' S S') (assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₂₀₉_eq_HML₂₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHML₂₀₉ R R' S S' = cyclicShiftMirrorThetaHML₂₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₂₀₉ cyclicShiftMirrorThetaHML₂₁₀ cyclicShiftMirrorThetaHML₂₀₈ cyclicShiftMirrorThetaHMSeg₁₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMSegMirror₁₁₇_eq_HML₂₁₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₁₇ R R' S S' = cyclicShiftMirrorThetaHML₂₁₀ R R' S S' := by
  rw [thetaHMSegMirror₁₁₇_eq_HML₂₀₉, thetaHMLMirror₂₀₉_eq_HML₂₁₀]

/-- `HMPair₃₉Y` with `HMSeg₁₁₇` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₁ (R R' S S' : B) :
    assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHML₂₁₀ R R' S S' ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S' R') R S) (assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

theorem thetaHMPairMirror₃₉Y_eq_HML₂₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₃₉Y R R' S S' = cyclicShiftMirrorThetaHML₂₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMPair₃₉Y cyclicShiftMirrorThetaHML₂₁₁
  rw [thetaHMSegMirror₁₁₇_eq_HML₂₁₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₁₃₂ (R R' S S' : B) :
    assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≅
      (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₃₁ R R' S S' ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S' R') R S) (assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- `HMPair₃₉Y` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₂ (R R' S S' : B) :
    assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHMF₆₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₃₂ R R' S S') (assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₂₁₁_eq_HML₂₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHML₂₁₁ R R' S S' = cyclicShiftMirrorThetaHML₂₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₂₁₁ cyclicShiftMirrorThetaHML₂₁₂ cyclicShiftMirrorThetaHML₂₁₀ cyclicShiftMirrorThetaHMSeg₁₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMPairMirror₃₉Y_eq_HML₂₁₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₃₉Y R R' S S' = cyclicShiftMirrorThetaHML₂₁₂ R R' S S' := by
  rw [thetaHMPairMirror₃₉Y_eq_HML₂₁₁, thetaHMLMirror₂₁₁_eq_HML₂₁₂]

/-- `HMSeg₁₂₀` with `HMPair₃₉Y` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₃ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₁₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₁₄ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHML₂₁₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMSegMirror₁₂₀_eq_HML₂₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₂₀ R R' S S' = cyclicShiftMirrorThetaHML₂₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₁₂₀ cyclicShiftMirrorThetaHML₂₁₃
  rw [thetaHMPairMirror₃₉Y_eq_HML₂₁₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₁₃₃ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₁₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₁₄ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHMF₆₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

/-- `HMSeg₁₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₄ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₃₃ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₃₂ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₂₁₃_eq_HML₂₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHML₂₁₃ R R' S S' = cyclicShiftMirrorThetaHML₂₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₂₁₃ cyclicShiftMirrorThetaHML₂₁₄ cyclicShiftMirrorThetaHML₂₁₂ cyclicShiftMirrorThetaHMSeg₁₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMSegMirror₁₂₀_eq_HML₂₁₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₂₀ R R' S S' = cyclicShiftMirrorThetaHML₂₁₄ R R' S S' := by
  rw [thetaHMSegMirror₁₂₀_eq_HML₂₁₃, thetaHMLMirror₂₁₃_eq_HML₂₁₄]

/-- `HMSeg₁₂₆` with `HMSeg₁₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₅ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHML₂₁₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMSegMirror₁₂₆_eq_HML₂₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₂₆ R R' S S' = cyclicShiftMirrorThetaHML₂₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₁₂₆ cyclicShiftMirrorThetaHML₂₁₅
  rw [thetaHMSegMirror₁₂₀_eq_HML₂₁₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₁₃₄ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₃₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HMSeg₁₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₆ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₁₃₄ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₃₂ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₂₁₅_eq_HML₂₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHML₂₁₅ R R' S S' = cyclicShiftMirrorThetaHML₂₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₂₁₅ cyclicShiftMirrorThetaHML₂₁₆ cyclicShiftMirrorThetaHML₂₁₄ cyclicShiftMirrorThetaHMSeg₁₃₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMSegMirror₁₂₆_eq_HML₂₁₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₁₂₆ R R' S S' = cyclicShiftMirrorThetaHML₂₁₆ R R' S S' := by
  rw [thetaHMSegMirror₁₂₆_eq_HML₂₁₅, thetaHMLMirror₂₁₅_eq_HML₂₁₆]

/-- `HeadM₁` with `HMSeg₁₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHML₂₁₆ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMF₈₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHeadMMirror₁_eq_HML₂₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHeadM₁ R R' S S' = cyclicShiftMirrorThetaHML₂₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHeadM₁ cyclicShiftMirrorThetaHML₂₁₇
  rw [thetaHMSegMirror₁₂₆_eq_HML₂₁₆_cut]

/-- `HMF₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ (braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S))) (whiskerRightIso ((assocUnit S' R' (R ⊗ S)).symm) ((braid S' R' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMN₂₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMFMirror₈₂_eq_HML₂₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₂ R R' S S' = cyclicShiftMirrorThetaHML₂₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₈₂ cyclicShiftMirrorThetaHML₂₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMFMirror₈₂_eq_HML₂₁₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMF₈₂ R R' S S' = cyclicShiftMirrorThetaHML₂₁₈ R R' S S' := by
  rw [thetaHMFMirror₈₂_eq_HML₂₁₈]

/-- `HeadM₁` with `HMF₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHML₂₁₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHML₂₁₆ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHML₂₁₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMLMirror₂₁₇_eq_HML₂₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHML₂₁₇ R R' S S' = cyclicShiftMirrorThetaHML₂₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₂₁₇ cyclicShiftMirrorThetaHML₂₁₉
  rw [thetaHMFMirror₈₂_eq_HML₂₁₈_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHMPair₄₄ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHMSeg₁₃₂ R R' S S') ≪≫ whiskerRightIso ((assocUnit S' R' (R ⊗ S)).symm) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHMPair₄₄x (R R' S S' : B) := whiskerRightIso ((assocUnit S' R' (R ⊗ S)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHMSeg₁₃₂ R R' S S')

theorem thetaHMPairMirror₄₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₄₄ R R' S S' = cyclicShiftMirrorThetaHMPair₄₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The kill `(assocUnit S' R' (R ⊗ S))⁻¹` of the frame moved in front of the Yang–Baxter cell — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₈₃g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₃₄ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S))) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₄₄ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMN₂₅ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
