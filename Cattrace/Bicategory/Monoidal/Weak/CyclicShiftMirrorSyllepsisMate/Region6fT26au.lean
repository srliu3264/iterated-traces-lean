import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26at

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 21

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT23–T27, hand CR's method and chain engine, handed over with `MIRROR_HEAD_PLAN.md`). The left side of `thetaHeadMirror_eq_reduce₀` (Region6fT26) is written as one chain of landed mirror cells on the mirror `Word₀` (`cyclicShiftMirrorThetaHM₀`: the dressing `(blockBraidDressing R' S S' R).symm`, the P-brick frame, `cyclicShiftMirrorThetaHeadPe`, `cyclicShiftMirrorThetaLRestB`; mirror Region6fT20d–y) and reduced: every frame is opened into its primitive cells (unit and counit insertions and kills of `a ⊣ a•` and their whiskerings, pentagonators, the naturality cells of `a•`, unit constraints) and inverse pairs are cancelled after being brought together by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`) and by the triangle identities. Normal forms of the mirror run: a naturality cell of `a` is read as the vertical mate of `a•`'s (`assocInvNat_symm_eq_vmate_weak_mirror`: the mirror exchanges `a` and `a•`, and the mirror bricks are stated with `assocInvNat`); a whiskered unit or counit cell written with the `.symm` inside is written as the inverse of the whiskered cell (`whiskerRightEquivCounit_symm_eq`, `whiskerLeftEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq`). No letterwise correspondence with the lower chain is used: the mirror dressing is opened as it is (`blockBraidDressing_symm_eq_mirror` is not needed). Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh2.py`; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting).

This module:
* reduction step 18: slide (whiskerRightEquivCounit (assocCounit S' R' S) R).symm before, then cancel; cancel whiskerRightEquivUnit (assocUnit S' R' S) R with step 68 (right, 1 runs)
* reduction step 19: cancel (pentagonator S' R' S R).symm with step 65 (right, 2 runs)

Continued in Region6fT26av.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The mirror head, stage (i), reduction step 18. -/
def cyclicShiftMirrorThetaHMF₅₆ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≅
      assoc (S' ⊗ R') S R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMPair₂₉x R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R' S) R).symm) (assoc (S' ⊗ R') S R) ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₅₆g_eq_HMF₅₆ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₅₆g R R' S S' = cyclicShiftMirrorThetaHMF₅₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₅₆g cyclicShiftMirrorThetaHMF₅₆
  rw [thetaHMPairMirror₂₉_eq]

theorem thetaHMFMirror₅₅_eq_HMF₅₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHMF₅₅ R R' S S' = cyclicShiftMirrorThetaHMF₅₆ R R' S S' := by
  rw [thetaHMFMirror₅₅_eq_HMF₅₆g, thetaHMFMirror₅₆g_eq_HMF₅₆]

/-- `HMD₂₉₇` with `HMF₅₅` replaced by `HMF₅₆`. -/
def cyclicShiftMirrorThetaHMD₃₀₄ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≅
      assoc (S' ⊗ R') S R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMF₅₆ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₂₉₇_eq_HMD₃₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₂₉₇ R R' S S' = cyclicShiftMirrorThetaHMD₃₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₂₉₇ cyclicShiftMirrorThetaHMD₃₀₄
  rw [thetaHMFMirror₅₅_eq_HMF₅₆_d]

/-- `HMD₂₉₈` with `HMD₂₉₇` replaced by `HMD₃₀₄`. -/
def cyclicShiftMirrorThetaHMD₃₀₅ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMD₃₀₄ R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHMF₂₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₂₉₈_eq_HMD₃₀₅ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₂₉₈ R R' S S' = cyclicShiftMirrorThetaHMD₃₀₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₂₉₈ cyclicShiftMirrorThetaHMD₃₀₅
  rw [thetaHMDMirror₂₉₇_eq_HMD₃₀₄]

/-- `HMD₂₉₉` with `HMD₂₉₈` replaced by `HMD₃₀₅`. -/
def cyclicShiftMirrorThetaHMD₃₀₆ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₆ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₀₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S' R) S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMN₂₄ R R' S S') (assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₂₉₉_eq_HMD₃₀₆ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₂₉₉ R R' S S' = cyclicShiftMirrorThetaHMD₃₀₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₂₉₉ cyclicShiftMirrorThetaHMD₃₀₆
  rw [thetaHMDMirror₂₉₈_eq_HMD₃₀₅]

/-- `HMD₃₀₀` with `HMD₂₉₉` replaced by `HMD₃₀₆`. -/
def cyclicShiftMirrorThetaHMD₃₀₇ (R R' S S' : B) :
    assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') S R) (cyclicShiftMirrorThetaHMD₃₀₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ R') S R) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₀_eq_HMD₃₀₇ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₀ R R' S S' = cyclicShiftMirrorThetaHMD₃₀₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₀ cyclicShiftMirrorThetaHMD₃₀₇
  rw [thetaHMDMirror₂₉₉_eq_HMD₃₀₆]

/-- `HMD₃₀₁` with `HMD₃₀₀` replaced by `HMD₃₀₇`. -/
def cyclicShiftMirrorThetaHMD₃₀₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (cyclicShiftMirrorThetaHMD₃₀₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₅₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₁_eq_HMD₃₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₁ R R' S S' = cyclicShiftMirrorThetaHMD₃₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₁ cyclicShiftMirrorThetaHMD₃₀₈
  rw [thetaHMDMirror₃₀₀_eq_HMD₃₀₇]

/-- `HMD₃₀₂` with `HMD₃₀₁` replaced by `HMD₃₀₈`. -/
def cyclicShiftMirrorThetaHMD₃₀₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₃ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (Iso.refl (assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S))) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₀₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₂_eq_HMD₃₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₂ R R' S S' = cyclicShiftMirrorThetaHMD₃₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₂ cyclicShiftMirrorThetaHMD₃₀₉
  rw [thetaHMDMirror₃₀₁_eq_HMD₃₀₈]

/-- `HMD₃₀₃` with `HMD₃₀₂` replaced by `HMD₃₀₉`. -/
def cyclicShiftMirrorThetaHMD₃₁₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₄ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₀₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₃_eq_HMD₃₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₃ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₃ cyclicShiftMirrorThetaHMD₃₁₀
  rw [thetaHMDMirror₃₀₂_eq_HMD₃₀₉]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHMPairC₁₈ (R R' S S' : B) := (whiskerRightEquivUnit (assocUnit S' R' S) R) ≪≫ ((whiskerRightEquivUnit (assocUnit S' R' S) R).symm)

theorem thetaHMPairCMirror₁₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPairC₁₈ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The mirror head, stage (i), reduction step 18 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₅₇g (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≅
      assoc (S' ⊗ R') S R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₃ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMPairC₁₈ R R' S S') (assoc (S' ⊗ R') S R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMFMirror₅₆_eq_HMF₅₇g (R R' S S' : B) : cyclicShiftMirrorThetaHMF₅₆ R R' S S' = cyclicShiftMirrorThetaHMF₅₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₅₆ cyclicShiftMirrorThetaHMF₅₇g cyclicShiftMirrorThetaHMPair₂₉x cyclicShiftMirrorThetaHMPairC₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mirror head, stage (i), reduction step 18. -/
def cyclicShiftMirrorThetaHMF₅₇ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≅
      assoc (S' ⊗ R') S R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₃ R R' S S' ≪⊗≫
    whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ R') S R) ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₅₇g_eq_HMF₅₇ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₅₇g R R' S S' = cyclicShiftMirrorThetaHMF₅₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₅₇g cyclicShiftMirrorThetaHMF₅₇
  rw [thetaHMPairCMirror₁₈_eq]

theorem thetaHMFMirror₅₆_eq_HMF₅₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHMF₅₆ R R' S S' = cyclicShiftMirrorThetaHMF₅₇ R R' S S' := by
  rw [thetaHMFMirror₅₆_eq_HMF₅₇g, thetaHMFMirror₅₇g_eq_HMF₅₇]

/-- `HMD₃₀₄` with `HMF₅₆` replaced by `HMF₅₇`. -/
def cyclicShiftMirrorThetaHMD₃₁₁ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≅
      assoc (S' ⊗ R') S R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMF₅₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₄_eq_HMD₃₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₄ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₄ cyclicShiftMirrorThetaHMD₃₁₁
  rw [thetaHMFMirror₅₆_eq_HMF₅₇_d]

/-- `HMD₃₀₅` with `HMD₃₀₄` replaced by `HMD₃₁₁`. -/
def cyclicShiftMirrorThetaHMD₃₁₂ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMD₃₁₁ R R' S S') ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHMF₂₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' R' R) S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₅_eq_HMD₃₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₅ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₅ cyclicShiftMirrorThetaHMD₃₁₂
  rw [thetaHMDMirror₃₀₄_eq_HMD₃₁₁]

/-- `HMD₃₀₆` with `HMD₃₀₅` replaced by `HMD₃₁₂`. -/
def cyclicShiftMirrorThetaHMD₃₁₃ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₆ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₁₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S' R) S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMN₂₄ R R' S S') (assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₆_eq_HMD₃₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₆ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₆ cyclicShiftMirrorThetaHMD₃₁₃
  rw [thetaHMDMirror₃₀₅_eq_HMD₃₁₂]

/-- `HMD₃₀₇` with `HMD₃₀₆` replaced by `HMD₃₁₃`. -/
def cyclicShiftMirrorThetaHMD₃₁₄ (R R' S S' : B) :
    assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') S R) (cyclicShiftMirrorThetaHMD₃₁₃ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ R') S R) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₇_eq_HMD₃₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₇ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₇ cyclicShiftMirrorThetaHMD₃₁₄
  rw [thetaHMDMirror₃₀₆_eq_HMD₃₁₃]

/-- `HMD₃₀₈` with `HMD₃₀₇` replaced by `HMD₃₁₄`. -/
def cyclicShiftMirrorThetaHMD₃₁₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (cyclicShiftMirrorThetaHMD₃₁₄ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₅₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₈_eq_HMD₃₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₈ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₈ cyclicShiftMirrorThetaHMD₃₁₅
  rw [thetaHMDMirror₃₀₇_eq_HMD₃₁₄]

/-- `HMD₃₀₉` with `HMD₃₀₈` replaced by `HMD₃₁₅`. -/
def cyclicShiftMirrorThetaHMD₃₁₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₃ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (Iso.refl (assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S))) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₁₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₀₉_eq_HMD₃₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₀₉ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₀₉ cyclicShiftMirrorThetaHMD₃₁₆
  rw [thetaHMDMirror₃₀₈_eq_HMD₃₁₅]

/-- `HMD₃₁₀` with `HMD₃₀₉` replaced by `HMD₃₁₆`. -/
def cyclicShiftMirrorThetaHMD₃₁₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₄ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₁₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₁₀_eq_HMD₃₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₀ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₀ cyclicShiftMirrorThetaHMD₃₁₇
  rw [thetaHMDMirror₃₀₉_eq_HMD₃₁₆]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHMPair₃₀ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R) ((pentagonator S' R' S R).symm)) ≪≫ whiskerRightIso (cyclicShiftFrontFrame R' R S' S) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHMPair₃₀x (R R' S S' : B) := whiskerRightIso (cyclicShiftFrontFrame R' R S' S) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R) ((pentagonator S' R' S R).symm))

theorem thetaHMPairMirror₃₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₃₀ R R' S S' = cyclicShiftMirrorThetaHMPair₃₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The mirror head, stage (i), reduction step 19 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₅₈g (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMPair₃₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMSegMirror₆₅_eq_HMF₅₈g (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₆₅ R R' S S' = cyclicShiftMirrorThetaHMF₅₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₆₅ cyclicShiftMirrorThetaHMF₅₈g cyclicShiftMirrorThetaHMF₃₂ cyclicShiftMirrorThetaHMPair₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mirror head, stage (i), reduction step 19. -/
def cyclicShiftMirrorThetaHMF₅₈ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMPair₃₀x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₅₈g_eq_HMF₅₈ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₅₈g R R' S S' = cyclicShiftMirrorThetaHMF₅₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₅₈g cyclicShiftMirrorThetaHMF₅₈
  rw [thetaHMPairMirror₃₀_eq]

theorem thetaHMSegMirror₆₅_eq_HMF₅₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₆₅ R R' S S' = cyclicShiftMirrorThetaHMF₅₈ R R' S S' := by
  rw [thetaHMSegMirror₆₅_eq_HMF₅₈g, thetaHMFMirror₅₈g_eq_HMF₅₈]

/-- `HMSeg₈₄` with `HMSeg₆₅` replaced by `HMF₅₈`. -/
def cyclicShiftMirrorThetaHMD₃₁₈ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₁₉Y R R' S S') (assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHMSeg₅₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMF₅₈ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

theorem thetaHMSegMirror₈₄_eq_HMD₃₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₈₄ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₈₄ cyclicShiftMirrorThetaHMD₃₁₈
  rw [thetaHMSegMirror₆₅_eq_HMF₅₈_d]

/-- `HMD₃₁₇` with `HMSeg₈₄` replaced by `HMD₃₁₈`. -/
def cyclicShiftMirrorThetaHMD₃₁₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMD₃₁₈ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₁₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₁₇_eq_HMD₃₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₇ R R' S S' = cyclicShiftMirrorThetaHMD₃₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₇ cyclicShiftMirrorThetaHMD₃₁₉
  rw [thetaHMSegMirror₈₄_eq_HMD₃₁₈]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₉₄ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₁₉Y R R' S S') (assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHMSeg₅₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

/-- `HMD₃₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₄₄ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₄ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso ((pentagonator S' R' S R).symm) ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMDMirror₃₁₈_eq_HML₁₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₈ R R' S S' = cyclicShiftMirrorThetaHML₁₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₈ cyclicShiftMirrorThetaHML₁₄₄ cyclicShiftMirrorThetaHMF₅₈ cyclicShiftMirrorThetaHMPair₃₀x cyclicShiftMirrorThetaHMSeg₉₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMDMirror₃₁₈_eq_HML₁₄₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₈ R R' S S' = cyclicShiftMirrorThetaHML₁₄₄ R R' S S' := by
  rw [thetaHMDMirror₃₁₈_eq_HML₁₄₄]

/-- `HMD₃₁₉` with `HMD₃₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₄₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHML₁₄₄ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₁₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₁₉_eq_HML₁₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₉ R R' S S' = cyclicShiftMirrorThetaHML₁₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₉ cyclicShiftMirrorThetaHML₁₄₅
  rw [thetaHMDMirror₃₁₈_eq_HML₁₄₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₉₅ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMD₃₁₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S' R) S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMN₂₄ R R' S S') (assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

/-- `HMD₃₁₃` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₄₆ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₆ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMDMirror₃₁₃_eq_HML₁₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₃ R R' S S' = cyclicShiftMirrorThetaHML₁₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₃ cyclicShiftMirrorThetaHML₁₄₆ cyclicShiftMirrorThetaHMSeg₉₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMDMirror₃₁₃_eq_HML₁₄₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₃ R R' S S' = cyclicShiftMirrorThetaHML₁₄₆ R R' S S' := by
  rw [thetaHMDMirror₃₁₃_eq_HML₁₄₆]

/-- `HMD₃₁₄` with `HMD₃₁₃` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₄₇ (R R' S S' : B) :
    assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') S R) (cyclicShiftMirrorThetaHML₁₄₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ R') S R) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₁₄_eq_HML₁₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₄ R R' S S' = cyclicShiftMirrorThetaHML₁₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₄ cyclicShiftMirrorThetaHML₁₄₇
  rw [thetaHMDMirror₃₁₃_eq_HML₁₄₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₉₆ (R R' S S' : B) :
    assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') S R) (cyclicShiftMirrorThetaHMSeg₉₅ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ R') S R) ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

/-- `HMD₃₁₄` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₄₈ (R R' S S' : B) :
    assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ (braid S' R' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₆ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₁₄₇_eq_HML₁₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHML₁₄₇ R R' S S' = cyclicShiftMirrorThetaHML₁₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₁₄₇ cyclicShiftMirrorThetaHML₁₄₈ cyclicShiftMirrorThetaHML₁₄₆ cyclicShiftMirrorThetaHMSeg₉₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMDMirror₃₁₄_eq_HML₁₄₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₄ R R' S S' = cyclicShiftMirrorThetaHML₁₄₈ R R' S S' := by
  rw [thetaHMDMirror₃₁₄_eq_HML₁₄₇, thetaHMLMirror₁₄₇_eq_HML₁₄₈]

/-- `HMD₃₁₅` with `HMD₃₁₄` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₄₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (cyclicShiftMirrorThetaHML₁₄₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₅₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₁₅_eq_HML₁₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₅ R R' S S' = cyclicShiftMirrorThetaHML₁₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₅ cyclicShiftMirrorThetaHML₁₄₉
  rw [thetaHMDMirror₃₁₄_eq_HML₁₄₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₉₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₉₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₅₁ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HMD₃₁₅` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₅₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₆ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₁₄₉_eq_HML₁₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHML₁₄₉ R R' S S' = cyclicShiftMirrorThetaHML₁₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₁₄₉ cyclicShiftMirrorThetaHML₁₅₀ cyclicShiftMirrorThetaHML₁₄₈ cyclicShiftMirrorThetaHMSeg₉₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMDMirror₃₁₅_eq_HML₁₅₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₅ R R' S S' = cyclicShiftMirrorThetaHML₁₅₀ R R' S S' := by
  rw [thetaHMDMirror₃₁₅_eq_HML₁₄₉, thetaHMLMirror₁₄₉_eq_HML₁₅₀]

/-- `HMD₃₁₆` with `HMD₃₁₅` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₅₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₃ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) (whiskerRightIso (Iso.refl (assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S))) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHML₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₃₁₆_eq_HML₁₅₁ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₆ R R' S S' = cyclicShiftMirrorThetaHML₁₅₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₃₁₆ cyclicShiftMirrorThetaHML₁₅₁
  rw [thetaHMDMirror₃₁₅_eq_HML₁₅₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₉₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≅
      assocInv S' R' (S ⊗ R) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHMSeg₈₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₈₆ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

/-- `HMD₃₁₆` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₅₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (braid S' R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₉₈ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₁₅₁_eq_HML₁₅₂ (R R' S S' : B) : cyclicShiftMirrorThetaHML₁₅₁ R R' S S' = cyclicShiftMirrorThetaHML₁₅₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₁₅₁ cyclicShiftMirrorThetaHML₁₅₂ cyclicShiftMirrorThetaHML₁₅₀ cyclicShiftMirrorThetaHMSeg₉₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMDMirror₃₁₆_eq_HML₁₅₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMD₃₁₆ R R' S S' = cyclicShiftMirrorThetaHML₁₅₂ R R' S S' := by
  rw [thetaHMDMirror₃₁₆_eq_HML₁₅₁, thetaHMLMirror₁₅₁_eq_HML₁₅₂]

/-- `HMD₃₁₉` with `HMD₃₁₆` cut into segments. -/
def cyclicShiftMirrorThetaHML₁₅₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHML₁₄₄ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHML₁₅₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHMLMirror₁₄₅_eq_HML₁₅₃ (R R' S S' : B) : cyclicShiftMirrorThetaHML₁₄₅ R R' S S' = cyclicShiftMirrorThetaHML₁₅₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₁₄₅ cyclicShiftMirrorThetaHML₁₅₃
  rw [thetaHMDMirror₃₁₆_eq_HML₁₅₂_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHMPair₃₁ (R R' S S' : B) := whiskerRightIso ((pentagonator S' R' S R).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHMSeg₉₈ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHMPair₃₁x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHMSeg₉₈ R R' S S') ≪≫ whiskerRightIso ((pentagonator S' R' S R).symm) _

theorem thetaHMPairMirror₃₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₃₁ R R' S S' = cyclicShiftMirrorThetaHMPair₃₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The mirror head, stage (i), reduction step 19 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₅₉g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₇₉ R R' S S') (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₉₄ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₃₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₉₇ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
