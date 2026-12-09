import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26bp

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 43

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT23–T27, hand CR's method and chain engine, handed over with `MIRROR_HEAD_PLAN.md`). The left side of `thetaHeadMirror_eq_reduce₀` (Region6fT26) is written as one chain of landed mirror cells on the mirror `Word₀` (`cyclicShiftMirrorThetaHM₀`: the dressing `(blockBraidDressing R' S S' R).symm`, the P-brick frame, `cyclicShiftMirrorThetaHeadPe`, `cyclicShiftMirrorThetaLRestB`; mirror Region6fT20d–y) and reduced: every frame is opened into its primitive cells (unit and counit insertions and kills of `a ⊣ a•` and their whiskerings, pentagonators, the naturality cells of `a•`, unit constraints) and inverse pairs are cancelled after being brought together by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`) and by the triangle identities. Normal forms of the mirror run: a naturality cell of `a` is read as the vertical mate of `a•`'s (`assocInvNat_symm_eq_vmate_weak_mirror`: the mirror exchanges `a` and `a•`, and the mirror bricks are stated with `assocInvNat`); a whiskered unit or counit cell written with the `.symm` inside is written as the inverse of the whiskered cell (`whiskerRightEquivCounit_symm_eq`, `whiskerLeftEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq`). No letterwise correspondence with the lower chain is used: the mirror dressing is opened as it is (`blockBraidDressing_symm_eq_mirror` is not needed). Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh2.py`; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting).

This module:
* reduction step 2: slide assocCounit (S' ⊗ R') R S after, then cancel; cancel (assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm with step 55 (right, 8 runs)

Continued in Region6fT26br.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHMPair₇₇ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm)) ≪≫ whiskerRightIso (cyclicShiftFrontFrame R' R S' S) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHMPair₇₇x (R R' S S' : B) := whiskerRightIso (cyclicShiftFrontFrame R' R S' S) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm))

theorem thetaHMPairMirror₇₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₇₇ R R' S S' = cyclicShiftMirrorThetaHMPair₇₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The mirror head, stage (ii), the frames, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₁₂₂g (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) (cyclicShiftMirrorThetaHMSeg₂₀₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMPair₇₇ R R' S S') ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₃₅₃_eq_HMF₁₂₂g (R R' S S' : B) : cyclicShiftMirrorThetaHML₃₅₃ R R' S S' = cyclicShiftMirrorThetaHMF₁₂₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₃₅₃ cyclicShiftMirrorThetaHMF₁₂₂g cyclicShiftMirrorThetaHML₃₅₂ cyclicShiftMirrorThetaHMPair₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mirror head, stage (ii), the frames, reduction step 2. -/
def cyclicShiftMirrorThetaHMF₁₂₂ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) (cyclicShiftMirrorThetaHMSeg₂₀₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMPair₇₇x R R' S S') ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₁₂₂g_eq_HMF₁₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₁₂₂g R R' S S' = cyclicShiftMirrorThetaHMF₁₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₁₂₂g cyclicShiftMirrorThetaHMF₁₂₂
  rw [thetaHMPairMirror₇₇_eq]

theorem thetaHMDMirror₄₁₄_eq_HMF₁₂₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₄ R R' S S' = cyclicShiftMirrorThetaHMF₁₂₂ R R' S S' := by
  rw [thetaHMDMirror₄₁₄_eq_HML₃₅₃, thetaHMLMirror₃₅₃_eq_HMF₁₂₂g, thetaHMFMirror₁₂₂g_eq_HMF₁₂₂]

/-- `HMD₄₁₅` with `HMD₄₁₄` replaced by `HMF₁₂₂`. -/
def cyclicShiftMirrorThetaHMD₄₁₇ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMF₁₂₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₆₈Y R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (pentagonator S' R' R S) ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator S' R' R S).symm) (assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ assoc (S' ⊗ R') R S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₀₅ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) (whiskerRightIso (α_ (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S) (assocInv (S' ⊗ R') R S) ≪≫ whiskerLeftIso (assocInv (S' ⊗ R') R S) ((assocUnit (S' ⊗ R') R S).symm) ≪≫ ρ_ (assocInv (S' ⊗ R') R S) ≪≫ (λ_ (assocInv (S' ⊗ R') R S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₄₁₅_eq_HMD₄₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₅ R R' S S' = cyclicShiftMirrorThetaHMD₄₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₄₁₅ cyclicShiftMirrorThetaHMD₄₁₇
  rw [thetaHMDMirror₄₁₄_eq_HMF₁₂₂_d]

/-- `HMD₄₁₆` with `HMD₄₁₅` replaced by `HMD₄₁₇`. -/
def cyclicShiftMirrorThetaHMD₄₁₈ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMD₄₁₇ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₅₂ R R' S S') (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₅₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₄₁₆_eq_HMD₄₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₆ R R' S S' = cyclicShiftMirrorThetaHMD₄₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₄₁₆ cyclicShiftMirrorThetaHMD₄₁₈
  rw [thetaHMDMirror₄₁₅_eq_HMD₄₁₇]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₂₀₉ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMF₁₂₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₆₈Y R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₂₁₀ (R R' S S' : B) :
    (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') R S ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator S' R' R S) ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator S' R' R S).symm) (assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') R S) (cyclicShiftMirrorThetaHMSeg₂₀₅ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HMD₄₁₇` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₅₄ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₂₀₉ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₁₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) (whiskerRightIso (α_ (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S) (assocInv (S' ⊗ R') R S) ≪≫ whiskerLeftIso (assocInv (S' ⊗ R') R S) ((assocUnit (S' ⊗ R') R S).symm) ≪≫ ρ_ (assocInv (S' ⊗ R') R S) ≪≫ (λ_ (assocInv (S' ⊗ R') R S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMDMirror₄₁₇_eq_HML₃₅₄ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₇ R R' S S' = cyclicShiftMirrorThetaHML₃₅₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₄₁₇ cyclicShiftMirrorThetaHML₃₅₄ cyclicShiftMirrorThetaHMSeg₂₀₉ cyclicShiftMirrorThetaHMSeg₂₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMDMirror₄₁₇_eq_HML₃₅₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₇ R R' S S' = cyclicShiftMirrorThetaHML₃₅₄ R R' S S' := by
  rw [thetaHMDMirror₄₁₇_eq_HML₃₅₄]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₂₁₁ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R) (cyclicShiftMirrorThetaHMSeg₂₀₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R' R S' S) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S')) ≪⊗≫
    Iso.refl _

/-- `HMF₁₂₂` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₅₅ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₂₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMFMirror₁₂₂_eq_HML₃₅₅ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₁₂₂ R R' S S' = cyclicShiftMirrorThetaHML₃₅₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₁₂₂ cyclicShiftMirrorThetaHML₃₅₅ cyclicShiftMirrorThetaHMPair₇₇x cyclicShiftMirrorThetaHMSeg₂₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMFMirror₁₂₂_eq_HML₃₅₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMF₁₂₂ R R' S S' = cyclicShiftMirrorThetaHML₃₅₅ R R' S S' := by
  rw [thetaHMFMirror₁₂₂_eq_HML₃₅₅]

/-- `HMSeg₂₀₉` with `HMF₁₂₂` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₅₆ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHML₃₅₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₆₈Y R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMSegMirror₂₀₉_eq_HML₃₅₆ (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₂₀₉ R R' S S' = cyclicShiftMirrorThetaHML₃₅₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₂₀₉ cyclicShiftMirrorThetaHML₃₅₆
  rw [thetaHMFMirror₁₂₂_eq_HML₃₅₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₂₁₂ (R R' S S' : B) :
    assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₄₉ R R' S S') (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorThetaHMSeg₁₉₃ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₉₅ R R' S S') ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    Iso.refl _

/-- `HMPair₆₈Y` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₅₇ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≅
      (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftMirrorThetaHMSeg₂₁₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₀₁ R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMPairMirror₆₈Y_eq_HML₃₅₇ (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₆₈Y R R' S S' = cyclicShiftMirrorThetaHML₃₅₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMPair₆₈Y cyclicShiftMirrorThetaHML₃₅₇ cyclicShiftMirrorThetaHMSeg₂₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMPairMirror₆₈Y_eq_HML₃₅₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₆₈Y R R' S S' = cyclicShiftMirrorThetaHML₃₅₇ R R' S S' := by
  rw [thetaHMPairMirror₆₈Y_eq_HML₃₅₇]

/-- `HMSeg₂₀₉` with `HMPair₆₈Y` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₅₈ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHML₃₅₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorThetaHML₃₅₇ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMLMirror₃₅₆_eq_HML₃₅₈ (R R' S S' : B) : cyclicShiftMirrorThetaHML₃₅₆ R R' S S' = cyclicShiftMirrorThetaHML₃₅₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₃₅₆ cyclicShiftMirrorThetaHML₃₅₈
  rw [thetaHMPairMirror₆₈Y_eq_HML₃₅₇_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHMPair₇₈ (R R' S S' : B) := whiskerRightIso ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftMirrorThetaHMSeg₂₁₂ R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHMPair₇₈x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftMirrorThetaHMSeg₂₁₂ R R' S S')) ≪≫ whiskerRightIso ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm) _

theorem thetaHMPairMirror₇₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₇₈ R R' S S' = cyclicShiftMirrorThetaHMPair₇₈x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The mirror head, stage (ii), the frames, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₁₂₃g (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₂₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₇₈ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₀₁ R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMLMirror₃₅₈_eq_HMF₁₂₃g (R R' S S' : B) : cyclicShiftMirrorThetaHML₃₅₈ R R' S S' = cyclicShiftMirrorThetaHMF₁₂₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₃₅₈ cyclicShiftMirrorThetaHMF₁₂₃g cyclicShiftMirrorThetaHML₃₅₅ cyclicShiftMirrorThetaHML₃₅₇ cyclicShiftMirrorThetaHMPair₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mirror head, stage (ii), the frames, reduction step 2. -/
def cyclicShiftMirrorThetaHMF₁₂₃ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₂₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₇₈x R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₀₁ R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMFMirror₁₂₃g_eq_HMF₁₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₁₂₃g R R' S S' = cyclicShiftMirrorThetaHMF₁₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₁₂₃g cyclicShiftMirrorThetaHMF₁₂₃
  rw [thetaHMPairMirror₇₈_eq]

theorem thetaHMSegMirror₂₀₉_eq_HMF₁₂₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₂₀₉ R R' S S' = cyclicShiftMirrorThetaHMF₁₂₃ R R' S S' := by
  rw [thetaHMSegMirror₂₀₉_eq_HML₃₅₆, thetaHMLMirror₃₅₆_eq_HML₃₅₈, thetaHMLMirror₃₅₈_eq_HMF₁₂₃g, thetaHMFMirror₁₂₃g_eq_HMF₁₂₃]

/-- `HML₃₅₄` with `HMSeg₂₀₉` replaced by `HMF₁₂₃`. -/
def cyclicShiftMirrorThetaHMD₄₁₉ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMF₁₂₃ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₁₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) (whiskerRightIso (α_ (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S) (assocInv (S' ⊗ R') R S) ≪≫ whiskerLeftIso (assocInv (S' ⊗ R') R S) ((assocUnit (S' ⊗ R') R S).symm) ≪≫ ρ_ (assocInv (S' ⊗ R') R S) ≪≫ (λ_ (assocInv (S' ⊗ R') R S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMLMirror₃₅₄_eq_HMD₄₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHML₃₅₄ R R' S S' = cyclicShiftMirrorThetaHMD₄₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₃₅₄ cyclicShiftMirrorThetaHMD₄₁₉
  rw [thetaHMSegMirror₂₀₉_eq_HMF₁₂₃_d]

theorem thetaHMDMirror₄₁₇_eq_HMD₄₁₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₇ R R' S S' = cyclicShiftMirrorThetaHMD₄₁₉ R R' S S' := by
  rw [thetaHMDMirror₄₁₇_eq_HML₃₅₄_cut, thetaHMLMirror₃₅₄_eq_HMD₄₁₉]

/-- `HMD₄₁₈` with `HMD₄₁₇` replaced by `HMD₄₁₉`. -/
def cyclicShiftMirrorThetaHMD₄₂₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMD₄₁₉ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₅₂ R R' S S') (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₁₅₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₄₁₈_eq_HMD₄₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₈ R R' S S' = cyclicShiftMirrorThetaHMD₄₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₄₁₈ cyclicShiftMirrorThetaHMD₄₂₀
  rw [thetaHMDMirror₄₁₇_eq_HMD₄₁₉_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₂₁₃ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₂₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₁₂ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

/-- `HMF₁₂₃` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₅₉ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₂₁₃ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₀₁ R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMFMirror₁₂₃_eq_HML₃₅₉ (R R' S S' : B) : cyclicShiftMirrorThetaHMF₁₂₃ R R' S S' = cyclicShiftMirrorThetaHML₃₅₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMF₁₂₃ cyclicShiftMirrorThetaHML₃₅₉ cyclicShiftMirrorThetaHMPair₇₈x cyclicShiftMirrorThetaHMSeg₂₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMFMirror₁₂₃_eq_HML₃₅₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMF₁₂₃ R R' S S' = cyclicShiftMirrorThetaHML₃₅₉ R R' S S' := by
  rw [thetaHMFMirror₁₂₃_eq_HML₃₅₉]

/-- `HMD₄₁₉` with `HMF₁₂₃` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₆₀ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHML₃₅₉ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₁₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) (whiskerRightIso (α_ (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S) (assocInv (S' ⊗ R') R S) ≪≫ whiskerLeftIso (assocInv (S' ⊗ R') R S) ((assocUnit (S' ⊗ R') R S).symm) ≪≫ ρ_ (assocInv (S' ⊗ R') R S) ≪≫ (λ_ (assocInv (S' ⊗ R') R S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMDMirror₄₁₉_eq_HML₃₆₀ (R R' S S' : B) : cyclicShiftMirrorThetaHMD₄₁₉ R R' S S' = cyclicShiftMirrorThetaHML₃₆₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMD₄₁₉ cyclicShiftMirrorThetaHML₃₆₀
  rw [thetaHMFMirror₁₂₃_eq_HML₃₅₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHMSeg₂₁₄ (R R' S S' : B) :
    (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≅
      assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator S' R' R S) ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S)) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S)) ((pentagonator S' R' R S).symm) ≪⊗≫
    Iso.refl _

/-- `HMSeg₂₁₀` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₆₁ (R R' S S' : B) :
    (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc (S' ⊗ R') R S ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₁₄ R R' S S') (assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ R') R S) (cyclicShiftMirrorThetaHMSeg₂₀₅ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMSegMirror₂₁₀_eq_HML₃₆₁ (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₂₁₀ R R' S S' = cyclicShiftMirrorThetaHML₃₆₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMSeg₂₁₀ cyclicShiftMirrorThetaHML₃₆₁ cyclicShiftMirrorThetaHMSeg₂₁₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMSegMirror₂₁₀_eq_HML₃₆₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMSeg₂₁₀ R R' S S' = cyclicShiftMirrorThetaHML₃₆₁ R R' S S' := by
  rw [thetaHMSegMirror₂₁₀_eq_HML₃₆₁]

/-- `HMD₄₁₉` with `HMSeg₂₁₀` cut into segments. -/
def cyclicShiftMirrorThetaHML₃₆₂ (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHML₃₅₉ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S) (whiskerRightIso (cyclicShiftMirrorThetaHML₃₆₁ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) (whiskerRightIso (α_ (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S) (assocInv (S' ⊗ R') R S) ≪≫ whiskerLeftIso (assocInv (S' ⊗ R') R S) ((assocUnit (S' ⊗ R') R S).symm) ≪≫ ρ_ (assocInv (S' ⊗ R') R S) ≪≫ (λ_ (assocInv (S' ⊗ R') R S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHMLMirror₃₆₀_eq_HML₃₆₂ (R R' S S' : B) : cyclicShiftMirrorThetaHML₃₆₀ R R' S S' = cyclicShiftMirrorThetaHML₃₆₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHML₃₆₀ cyclicShiftMirrorThetaHML₃₆₂
  rw [thetaHMSegMirror₂₁₀_eq_HML₃₆₁_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHMPair₇₉Y (R R' S S' : B) :
    (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≅
      assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (cyclicShiftMirrorThetaHMSeg₂₀₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₁₄ R R' S S') (assocInv S' R' (R ⊗ S) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHMPair₇₉ (R R' S S' : B) := whiskerRightIso ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHMPair₇₉Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHMPair₇₉x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHMPair₇₉Y R R' S S') ≪≫ whiskerRightIso ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm) _

theorem thetaHMPairMirror₇₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₇₉ R R' S S' = cyclicShiftMirrorThetaHMPair₇₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The mirror head, stage (ii), the frames, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHMF₁₂₄g (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHMSeg₂₁₃ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R)) (whiskerRightIso (cyclicShiftMirrorThetaHMPair₇₉ R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R') R S ≫ assoc (S' ⊗ R') R S) (whiskerRightIso (cyclicShiftMirrorThetaHMSeg₂₀₅ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) (whiskerRightIso (α_ (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S) (assocInv (S' ⊗ R') R S) ≪≫ whiskerLeftIso (assocInv (S' ⊗ R') R S) ((assocUnit (S' ⊗ R') R S).symm) ≪≫ ρ_ (assocInv (S' ⊗ R') R S) ≪≫ (λ_ (assocInv (S' ⊗ R') R S)).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
