import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ck

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 64

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT23–T27, hand CR's method and chain engine, handed over with `MIRROR_HEAD_PLAN.md`). The left side of `thetaHeadMirror_eq_reduce₀` (Region6fT26) is written as one chain of landed mirror cells on the mirror `Word₀` (`cyclicShiftMirrorThetaHM₀`: the dressing `(blockBraidDressing R' S S' R).symm`, the P-brick frame, `cyclicShiftMirrorThetaHeadPe`, `cyclicShiftMirrorThetaLRestB`; mirror Region6fT20d–y) and reduced: every frame is opened into its primitive cells (unit and counit insertions and kills of `a ⊣ a•` and their whiskerings, pentagonators, the naturality cells of `a•`, unit constraints) and inverse pairs are cancelled after being brought together by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`) and by the triangle identities. Normal forms of the mirror run: a naturality cell of `a` is read as the vertical mate of `a•`'s (`assocInvNat_symm_eq_vmate_weak_mirror`: the mirror exchanges `a` and `a•`, and the mirror bricks are stated with `assocInvNat`); a whiskered unit or counit cell written with the `.symm` inside is written as the inverse of the whiskered cell (`whiskerRightEquivCounit_symm_eq`, `whiskerLeftEquivCounit_symm_eq`, `whiskerRightEquivUnit_symm_eq`). No letterwise correspondence with the lower chain is used: the mirror dressing is opened as it is (`blockBraidDressing_symm_eq_mirror` is not needed). Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh2.py`; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting).

This module:
* reduction step 20: exchange blocks [16,33) and [33,35) (L) to enable a cancellation
* reduction step 21: slide (assocCounit S' R (R' ⊗ S)).symm before, then cancel; cancel assocUnit S' R (R' ⊗ S) with step 35 (right, 1 runs)
* reduction step 22: slide (assocCounit (S' ⊗ R) R' S).symm before, then cancel; cancel pentagonator S' R R' S with step 19 (right, 1 runs)

Continued in Region6fT26cm.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJLMirror₉₁_eq_HJL₉₂ (R R' S S' : B) : cyclicShiftMirrorThetaHJL₉₁ R R' S S' = cyclicShiftMirrorThetaHJL₉₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJL₉₁ cyclicShiftMirrorThetaHJL₉₂ cyclicShiftMirrorThetaHJL₉₀ cyclicShiftMirrorThetaHJSeg₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJFMirror₄₂_eq_HJL₉₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₂ R R' S S' = cyclicShiftMirrorThetaHJL₉₂ R R' S S' := by
  rw [thetaHJFMirror₄₂_eq_HJL₉₁, thetaHJLMirror₉₁_eq_HJL₉₂]

/-- `HJSeg₅₀` with `HJF₄₂` cut into segments. -/
def cyclicShiftMirrorThetaHJL₉₃ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₃₉ R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaHJL₉₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJSegMirror₅₀_eq_HJL₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHJSeg₅₀ R R' S S' = cyclicShiftMirrorThetaHJL₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJSeg₅₀ cyclicShiftMirrorThetaHJL₉₃
  rw [thetaHJFMirror₄₂_eq_HJL₉₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHJPair₂₁X (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₃₈ R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHJSeg₅₃ R R' S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHJPair₂₁ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHJPair₂₁X R R' S S') ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₁ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHJPair₂₁x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₁ R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHJPair₂₁X R R' S S')

theorem thetaHJPairMirror₂₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHJPair₂₁ R R' S S' = cyclicShiftMirrorThetaHJPair₂₁x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 20 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHJF₄₃g (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R R' S)) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaHJPair₂₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (S' ⊗ R) R' S) (assocUnit S' R (R' ⊗ S))).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJLMirror₉₃_eq_HJF₄₃g (R R' S S' : B) : cyclicShiftMirrorThetaHJL₉₃ R R' S S' = cyclicShiftMirrorThetaHJF₄₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHJL₉₃ cyclicShiftMirrorThetaHJF₄₃g cyclicShiftMirrorThetaHJSeg₃₉ cyclicShiftMirrorThetaHJSeg₃₈ cyclicShiftMirrorThetaHJL₉₂ cyclicShiftMirrorThetaHJPair₂₁ cyclicShiftMirrorThetaHJPair₂₁X cyclicShiftMirrorThetaHJSeg₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 20. -/
def cyclicShiftMirrorThetaHJF₄₃ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R R' S)) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    cyclicShiftMirrorThetaHJPair₂₁x R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (S' ⊗ R) R' S) (assocUnit S' R (R' ⊗ S))).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHJFMirror₄₃g_eq_HJF₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₃g R R' S S' = cyclicShiftMirrorThetaHJF₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₃g cyclicShiftMirrorThetaHJF₄₃
  rw [thetaHJPairMirror₂₁_eq]

theorem thetaHJSegMirror₅₀_eq_HJF₄₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHJSeg₅₀ R R' S S' = cyclicShiftMirrorThetaHJF₄₃ R R' S S' := by
  rw [thetaHJSegMirror₅₀_eq_HJL₉₃, thetaHJLMirror₉₃_eq_HJF₄₃g, thetaHJFMirror₄₃g_eq_HJF₄₃]

/-- `HJL₈₇` with `HJSeg₅₀` replaced by `HJF₄₃`. -/
def cyclicShiftMirrorThetaHJD₈₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₄₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHJF₄₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJLMirror₈₇_eq_HJD₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHJL₈₇ R R' S S' = cyclicShiftMirrorThetaHJD₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJL₈₇ cyclicShiftMirrorThetaHJD₈₀
  rw [thetaHJSegMirror₅₀_eq_HJF₄₃_d]

theorem thetaHJDMirror₇₈_eq_HJD₈₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHJD₇₈ R R' S S' = cyclicShiftMirrorThetaHJD₈₀ R R' S S' := by
  rw [thetaHJDMirror₇₈_eq_HJL₈₇_cut, thetaHJLMirror₈₇_eq_HJD₈₀]

/-- `HJD₇₉` with `HJD₇₈` replaced by `HJD₈₀`. -/
def cyclicShiftMirrorThetaHJD₈₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis R' S') S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (vmate (assocUnit R (R' ⊗ S') S).symm (assocCounit R (S' ⊗ R') S).symm (assocInvNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHJD₈₀ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₇₉_eq_HJD₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₇₉ R R' S S' = cyclicShiftMirrorThetaHJD₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₇₉ cyclicShiftMirrorThetaHJD₈₁
  rw [thetaHJDMirror₇₈_eq_HJD₈₀_d]

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHJF₄₄g (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R R' S)) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₁ R R' S S') ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (whiskerRightIso (λ_ (assoc S' R (R' ⊗ S)) ≪≫ (ρ_ (assoc S' R (R' ⊗ S))).symm ≪≫ whiskerLeftIso (assoc S' R (R' ⊗ S)) ((assocCounit S' R (R' ⊗ S)).symm) ≪≫ (α_ (assoc S' R (R' ⊗ S)) (assocInv S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S))).symm) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S)) (whiskerRightIso (pentVar₂ S' R R' S) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit S' (R ⊗ R') S).symm) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R R') S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHJSeg₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (S' ⊗ R) R' S) (assocUnit S' R (R' ⊗ S))).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJFMirror₄₃_eq_HJF₄₄g (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₃ R R' S S' = cyclicShiftMirrorThetaHJF₄₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₃ cyclicShiftMirrorThetaHJF₄₄g cyclicShiftMirrorThetaHJPair₂₁x cyclicShiftMirrorThetaHJPair₂₁X cyclicShiftMirrorThetaHJSeg₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 21. -/
def cyclicShiftMirrorThetaHJF₄₄ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R R' S)) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₁ R R' S S') ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (whiskerRightIso (whiskerRightIso (assocUnit S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S))) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S)) (whiskerRightIso (pentVar₂ S' R R' S) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit S' (R ⊗ R') S).symm) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R R') S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHJSeg₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (S' ⊗ R) R' S) (assocUnit S' R (R' ⊗ S))).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHJFMirror₄₄g_eq_HJF₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₄g R R' S S' = cyclicShiftMirrorThetaHJF₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₄g cyclicShiftMirrorThetaHJF₄₄
  rw [show λ_ (assoc S' R (R' ⊗ S)) ≪≫ (ρ_ (assoc S' R (R' ⊗ S))).symm ≪≫ whiskerLeftIso (assoc S' R (R' ⊗ S)) ((assocCounit S' R (R' ⊗ S)).symm) ≪≫ (α_ (assoc S' R (R' ⊗ S)) (assocInv S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S))).symm = whiskerRightIso (assocUnit S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S)) from (whiskerRightIso_unit_eq_of_triangle (assocUnit S' R (R' ⊗ S)) (assocCounit S' R (R' ⊗ S)) (assocUnit_assocCounit_left S' R (R' ⊗ S))).symm]

theorem thetaHJFMirror₄₃_eq_HJF₄₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₃ R R' S S' = cyclicShiftMirrorThetaHJF₄₄ R R' S S' := by
  rw [thetaHJFMirror₄₃_eq_HJF₄₄g, thetaHJFMirror₄₄g_eq_HJF₄₄]

/-- `HJD₈₀` with `HJF₄₃` replaced by `HJF₄₄`. -/
def cyclicShiftMirrorThetaHJD₈₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₄₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHJF₄₄ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₀_eq_HJD₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₀ R R' S S' = cyclicShiftMirrorThetaHJD₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₀ cyclicShiftMirrorThetaHJD₈₂
  rw [thetaHJFMirror₄₃_eq_HJF₄₄_d]

/-- `HJD₈₁` with `HJD₈₀` replaced by `HJD₈₂`. -/
def cyclicShiftMirrorThetaHJD₈₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis R' S') S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (vmate (assocUnit R (R' ⊗ S') S).symm (assocCounit R (S' ⊗ R') S).symm (assocInvNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHJD₈₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₁_eq_HJD₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₁ R R' S S' = cyclicShiftMirrorThetaHJD₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₁ cyclicShiftMirrorThetaHJD₈₃
  rw [thetaHJDMirror₈₀_eq_HJD₈₂]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHJSeg₅₄ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₁ R R' S S') ((𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHJSeg₅₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocUnit S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S))) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S)) (whiskerRightIso (pentVar₂ S' R R' S) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit S' (R ⊗ R') S).symm) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R R') S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHJSeg₅₃ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HJF₄₄` cut into segments. -/
def cyclicShiftMirrorThetaHJL₉₄ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₄ R R' S S') (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJSeg₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (S' ⊗ R) R' S) (assocUnit S' R (R' ⊗ S))).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJFMirror₄₄_eq_HJL₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₄ R R' S S' = cyclicShiftMirrorThetaHJL₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₄ cyclicShiftMirrorThetaHJL₉₄ cyclicShiftMirrorThetaHJSeg₅₄ cyclicShiftMirrorThetaHJSeg₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJFMirror₄₄_eq_HJL₉₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₄ R R' S S' = cyclicShiftMirrorThetaHJL₉₄ R R' S S' := by
  rw [thetaHJFMirror₄₄_eq_HJL₉₄]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHJPair₂₂Y (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentVar₂ S' R R' S) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit S' (R ⊗ R') S).symm) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R R') S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHJSeg₅₃ R R' S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHJPair₂₂ (R R' S S' : B) := whiskerRightIso (assocUnit S' R (R' ⊗ S)) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHJPair₂₂Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHJPair₂₂x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHJPair₂₂Y R R' S S') ≪≫ whiskerRightIso (assocUnit S' R (R' ⊗ S)) _

theorem thetaHJPairMirror₂₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHJPair₂₂ R R' S S' = cyclicShiftMirrorThetaHJPair₂₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHJF₄₅g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHJPair₂₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSegMirror₅₅_eq_HJF₄₅g (R R' S S' : B) : cyclicShiftMirrorThetaHJSeg₅₅ R R' S S' = cyclicShiftMirrorThetaHJF₄₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHJSeg₅₅ cyclicShiftMirrorThetaHJF₄₅g cyclicShiftMirrorThetaHJPair₂₂ cyclicShiftMirrorThetaHJPair₂₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 21. -/
def cyclicShiftMirrorThetaHJF₄₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHJPair₂₂x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJFMirror₄₅g_eq_HJF₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₅g R R' S S' = cyclicShiftMirrorThetaHJF₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₅g cyclicShiftMirrorThetaHJF₄₅
  rw [thetaHJPairMirror₂₂_eq]

theorem thetaHJSegMirror₅₅_eq_HJF₄₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHJSeg₅₅ R R' S S' = cyclicShiftMirrorThetaHJF₄₅ R R' S S' := by
  rw [thetaHJSegMirror₅₅_eq_HJF₄₅g, thetaHJFMirror₄₅g_eq_HJF₄₅]

/-- `HJL₉₄` with `HJSeg₅₅` replaced by `HJF₄₅`. -/
def cyclicShiftMirrorThetaHJD₈₄ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₄ R R' S S') (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJF₄₅ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (S' ⊗ R) R' S) (assocUnit S' R (R' ⊗ S))).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHJLMirror₉₄_eq_HJD₈₄ (R R' S S' : B) : cyclicShiftMirrorThetaHJL₉₄ R R' S S' = cyclicShiftMirrorThetaHJD₈₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJL₉₄ cyclicShiftMirrorThetaHJD₈₄
  rw [thetaHJSegMirror₅₅_eq_HJF₄₅_d]

theorem thetaHJFMirror₄₄_eq_HJD₈₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₄ R R' S S' = cyclicShiftMirrorThetaHJD₈₄ R R' S S' := by
  rw [thetaHJFMirror₄₄_eq_HJL₉₄_cut, thetaHJLMirror₉₄_eq_HJD₈₄]

/-- `HJD₈₂` with `HJF₄₄` replaced by `HJD₈₄`. -/
def cyclicShiftMirrorThetaHJD₈₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₄₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHJD₈₄ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₂_eq_HJD₈₅ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₂ R R' S S' = cyclicShiftMirrorThetaHJD₈₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₂ cyclicShiftMirrorThetaHJD₈₅
  rw [thetaHJFMirror₄₄_eq_HJD₈₄_d]

/-- `HJD₈₃` with `HJD₈₂` replaced by `HJD₈₅`. -/
def cyclicShiftMirrorThetaHJD₈₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis R' S') S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (vmate (assocUnit R (R' ⊗ S') S).symm (assocCounit R (S' ⊗ R') S).symm (assocInvNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHJD₈₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₃_eq_HJD₈₆ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₃ R R' S S' = cyclicShiftMirrorThetaHJD₈₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₃ cyclicShiftMirrorThetaHJD₈₆
  rw [thetaHJDMirror₈₂_eq_HJD₈₅]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHJPairC₁₉ (R R' S S' : B) := (assocUnit S' R (R' ⊗ S)) ≪≫ ((assocUnit S' R (R' ⊗ S)).symm)

theorem thetaHJPairCMirror₁₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHJPairC₁₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHJF₄₆g (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₄ R R' S S') (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJPair₂₂Y R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorThetaHJPairC₁₉ R R' S S') (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (S' ⊗ R) R' S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJDMirror₈₄_eq_HJF₄₆g (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₄ R R' S S' = cyclicShiftMirrorThetaHJF₄₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₄ cyclicShiftMirrorThetaHJF₄₆g cyclicShiftMirrorThetaHJF₄₅ cyclicShiftMirrorThetaHJPair₂₂x compUnit₂ cyclicShiftMirrorThetaHJPairC₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 21. -/
def cyclicShiftMirrorThetaHJF₄₆ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₄ R R' S S') (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJPair₂₂Y R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (S' ⊗ R) R' S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHJFMirror₄₆g_eq_HJF₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₆g R R' S S' = cyclicShiftMirrorThetaHJF₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₆g cyclicShiftMirrorThetaHJF₄₆
  rw [thetaHJPairCMirror₁₉_eq]

theorem thetaHJDMirror₈₄_eq_HJF₄₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₄ R R' S S' = cyclicShiftMirrorThetaHJF₄₆ R R' S S' := by
  rw [thetaHJDMirror₈₄_eq_HJF₄₆g, thetaHJFMirror₄₆g_eq_HJF₄₆]

/-- `HJD₈₅` with `HJD₈₄` replaced by `HJF₄₆`. -/
def cyclicShiftMirrorThetaHJD₈₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₄₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHJF₄₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₅_eq_HJD₈₇ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₅ R R' S S' = cyclicShiftMirrorThetaHJD₈₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₅ cyclicShiftMirrorThetaHJD₈₇
  rw [thetaHJDMirror₈₄_eq_HJF₄₆_d]

/-- `HJD₈₆` with `HJD₈₅` replaced by `HJD₈₇`. -/
def cyclicShiftMirrorThetaHJD₈₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis R' S') S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (vmate (assocUnit R (R' ⊗ S') S).symm (assocCounit R (S' ⊗ R') S).symm (assocInvNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHJD₈₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₆_eq_HJD₈₈ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₆ R R' S S' = cyclicShiftMirrorThetaHJD₈₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₆ cyclicShiftMirrorThetaHJD₈₈
  rw [thetaHJDMirror₈₅_eq_HJD₈₇]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHJSeg₅₆ (R R' S S' : B) :
    assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator S' R R' S).symm) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit S' (R ⊗ R') S).symm) ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R R') S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHJSeg₅₃ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HJPair₂₂Y` cut into segments. -/
def cyclicShiftMirrorThetaHJL₉₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (S' ⊗ R) R' S).symm) (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJSeg₅₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJPairMirror₂₂Y_eq_HJL₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHJPair₂₂Y R R' S S' = cyclicShiftMirrorThetaHJL₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJPair₂₂Y cyclicShiftMirrorThetaHJL₉₅ pentVar₂ varTgtLast varSrcFirst cyclicShiftMirrorThetaHJSeg₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJPairMirror₂₂Y_eq_HJL₉₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHJPair₂₂Y R R' S S' = cyclicShiftMirrorThetaHJL₉₅ R R' S S' := by
  rw [thetaHJPairMirror₂₂Y_eq_HJL₉₅]

/-- `HJF₄₆` with `HJPair₂₂Y` cut into segments. -/
def cyclicShiftMirrorThetaHJL₉₆ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₄ R R' S S') (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJL₉₅ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (S' ⊗ R) R' S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHJFMirror₄₆_eq_HJL₉₆ (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₆ R R' S S' = cyclicShiftMirrorThetaHJL₉₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₆ cyclicShiftMirrorThetaHJL₉₆
  rw [thetaHJPairMirror₂₂Y_eq_HJL₉₅_cut]

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHJF₄₇g (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₄ R R' S S') (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (λ_ (assoc (S' ⊗ R) R' S) ≪≫ (ρ_ (assoc (S' ⊗ R) R' S)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ R) R' S) ((assocCounit (S' ⊗ R) R' S).symm) ≪≫ (α_ (assoc (S' ⊗ R) R' S) (assocInv (S' ⊗ R) R' S) (assoc (S' ⊗ R) R' S)).symm) (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJSeg₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (S' ⊗ R) R' S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJLMirror₉₆_eq_HJF₄₇g (R R' S S' : B) : cyclicShiftMirrorThetaHJL₉₆ R R' S S' = cyclicShiftMirrorThetaHJF₄₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHJL₉₆ cyclicShiftMirrorThetaHJF₄₇g cyclicShiftMirrorThetaHJL₉₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with Frame₀ᵐ, r1ᵐ, r2ᵐ, reduction step 22. -/
def cyclicShiftMirrorThetaHJF₄₇ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHJSeg₅₄ R R' S S') (assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso (assocUnit (S' ⊗ R) R' S) (assoc (S' ⊗ R) R' S)) (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S) (cyclicShiftMirrorThetaHJSeg₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (S' ⊗ R) R' S).symm) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHJFMirror₄₇g_eq_HJF₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₇g R R' S S' = cyclicShiftMirrorThetaHJF₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJF₄₇g cyclicShiftMirrorThetaHJF₄₇
  rw [show λ_ (assoc (S' ⊗ R) R' S) ≪≫ (ρ_ (assoc (S' ⊗ R) R' S)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ R) R' S) ((assocCounit (S' ⊗ R) R' S).symm) ≪≫ (α_ (assoc (S' ⊗ R) R' S) (assocInv (S' ⊗ R) R' S) (assoc (S' ⊗ R) R' S)).symm = whiskerRightIso (assocUnit (S' ⊗ R) R' S) (assoc (S' ⊗ R) R' S) from (whiskerRightIso_unit_eq_of_triangle (assocUnit (S' ⊗ R) R' S) (assocCounit (S' ⊗ R) R' S) (assocUnit_assocCounit_left (S' ⊗ R) R' S)).symm]

theorem thetaHJFMirror₄₆_eq_HJF₄₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHJF₄₆ R R' S S' = cyclicShiftMirrorThetaHJF₄₇ R R' S S' := by
  rw [thetaHJFMirror₄₆_eq_HJL₉₆, thetaHJLMirror₉₆_eq_HJF₄₇g, thetaHJFMirror₄₇g_eq_HJF₄₇]

/-- `HJD₈₇` with `HJF₄₆` replaced by `HJF₄₇`. -/
def cyclicShiftMirrorThetaHJD₈₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₄₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHJF₄₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₇_eq_HJD₈₉ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₇ R R' S S' = cyclicShiftMirrorThetaHJD₈₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₇ cyclicShiftMirrorThetaHJD₈₉
  rw [thetaHJFMirror₄₆_eq_HJF₄₇_d]

/-- `HJD₈₈` with `HJD₈₇` replaced by `HJD₈₉`. -/
def cyclicShiftMirrorThetaHJD₉₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis R' S') S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (vmate (assocUnit R (R' ⊗ S') S).symm (assocCounit R (S' ⊗ R') S).symm (assocInvNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHJD₈₉ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHJDMirror₈₈_eq_HJD₉₀ (R R' S S' : B) : cyclicShiftMirrorThetaHJD₈₈ R R' S S' = cyclicShiftMirrorThetaHJD₉₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHJD₈₈ cyclicShiftMirrorThetaHJD₉₀
  rw [thetaHJDMirror₈₇_eq_HJD₈₉]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHJSeg₅₇ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit S' R R') S).symm) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    Iso.refl _

/-- `HJSeg₅₄` cut into segments. -/
def cyclicShiftMirrorThetaHJL₉₇ (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≅
      (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHJSeg₅₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator S' R R' S) ((𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
