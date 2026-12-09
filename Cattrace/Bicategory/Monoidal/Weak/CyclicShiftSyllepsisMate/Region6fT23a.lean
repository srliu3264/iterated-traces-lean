import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20y
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak

/-!
# Region 6f, Θ-half, Stage 3, part 23 — H3f: the far move of the dressing `D₀` cancelled — part 1 of 8

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H3). H3f is the last piece of region H3: in `D₀ ≪≫ HeadA'` (the dressing `blockBraidDressing R S' S R'` followed by the head up to the far move, Region6fT20m–y) the far move R6 `braidInterchange R S' S R'` of the dressing meets the inverse far move of Γ' and cancels, and with it the dressing's R8 (`pentVar₂ S R R' S'`), R10, R11, R12, the frames Φ, Φ_L, Φ_e, BRK-A's faces 6 and 9 and Γ''s carry cells. Method: the chain is sorted by exchanges of disjoint blocks (`whiskerIso_exchange_left_right`) so that the fourteen cells that cancel form a window `cyclicShiftThetaHFW` on six letters; `a•`'s naturality at `(b_{R,S}, U, U)` is read as the vertical mate of `a`'s, the frames of the window are unfolded into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) where a step needs them, and the window is reduced to the identity by inverse pairs brought together by exchanges and by the triangle identities (`whiskerRightIso_unit_eq_of_triangle`, `whiskerRightIso_unit_symm_eq_of_triangle`, `ThreeBlockCells/DemateTransparency`). Every step is a named equation between explicit chains; the forms `cyclicShiftThetaHFF…` and pairs `cyclicShiftThetaHFPair…` are written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h3f.py`). Result: `dressing₀_headA_eq_f`, `dressing₀_headΘ₁₀_eq`.

This module:
* the chain `cyclicShiftThetaHeadDA` (`D₀ ≪≫ HeadA'` on `Word₀`: dressing, P-brick frame, `cyclicShiftThetaHeadPe`), `dressing₀_headA_eq`; the P-brick frame exchanged before the dressing (`cyclicShiftThetaHeadDA₁`)
* `cyclicShiftThetaHeadPe` sorted by four exchanges of blocks into its `f'`-cells (`cyclicShiftThetaHFf`), its `P'`-cells (`cyclicShiftThetaHFp`) and the mixed cells (`cyclicShiftThetaHFm`): `cyclicShiftThetaHeadPf`, `thetaHeadPe_eq_f`

Continued in Region6fT23b.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `D₀ ≪≫ HeadA'` as one chain on `Word₀`: the dressing `blockBraidDressing R S' S R'`, the P-brick frame, the head up to the far move (`cyclicShiftThetaHeadPe`, Region6fT20y). -/
def cyclicShiftThetaHeadDA (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (blockBraidDressing R S' S R') (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHeadPe R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- The dressing followed by the head up to the far move, as the chain `cyclicShiftThetaHeadDA`. -/
theorem dressing₀_headA_eq (R R' S S' : B) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftThetaHeadA' R R' S S' = cyclicShiftThetaHeadDA R R' S S' := by
  rw [thetaHeadA'_eq_e]
  unfold cyclicShiftDressing₀ cyclicShiftThetaHeadDA
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₁ (R R' S S' : B) := whiskerRightIso (blockBraidDressing R S' S R') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ((cyclicShiftPBrickPFrame S S' R R').symm))

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₁x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ((cyclicShiftPBrickPFrame S S' R R').symm)) ≪≫ whiskerRightIso (blockBraidDressing R S' S R') _

theorem thetaHFPair₁_eq (R R' S S' : B) : cyclicShiftThetaHFPair₁ R R' S S' = cyclicShiftThetaHFPair₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- `HeadDA` with the P-brick frame (letters of `P'`) before the dressing (letters of `f'`) — the cells of the step gathered. -/
def cyclicShiftThetaHeadDA₁g (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHFPair₁ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHeadPe R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHeadDA_eq_HeadDA₁g (R R' S S' : B) : cyclicShiftThetaHeadDA R R' S S' = cyclicShiftThetaHeadDA₁g R R' S S' := by
  unfold cyclicShiftThetaHeadDA cyclicShiftThetaHeadDA₁g cyclicShiftThetaHFPair₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `HeadDA` with the P-brick frame (letters of `P'`) before the dressing (letters of `f'`). -/
def cyclicShiftThetaHeadDA₁ (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHFPair₁x R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHeadPe R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHeadDA₁g_eq_HeadDA₁ (R R' S S' : B) : cyclicShiftThetaHeadDA₁g R R' S S' = cyclicShiftThetaHeadDA₁ R R' S S' := by
  unfold cyclicShiftThetaHeadDA₁g cyclicShiftThetaHeadDA₁
  rw [thetaHFPair₁_eq]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₂X (R R' S S' : B) :
    assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S')) ((blockStrandHexToHalfLeft S R' R S').symm) ≪⊗≫
    whiskerRightIso ((assocUnit S R' (R ⊗ S')).symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ R') R S').symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₂Y (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (cyclicShiftThetaMidFrameDemate R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₂ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (cyclicShiftThetaHFPair₂X R R' S S')) ≪≫ whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (cyclicShiftThetaHFPair₂X R R' S S'))

theorem thetaHFPair₂_eq (R R' S S' : B) : cyclicShiftThetaHFPair₂ R R' S S' = cyclicShiftThetaHFPair₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- `HeadPe` with Φ and `FrontFrame` before the three frame cells of `P'` — the cells of the step gathered. -/
def cyclicShiftThetaHFPe₁g (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') (whiskerRightIso (cyclicShiftThetaH3PhiM R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (cyclicShiftThetaHE R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHeadPe_eq_HFPe₁g (R R' S S' : B) : cyclicShiftThetaHeadPe R R' S S' = cyclicShiftThetaHFPe₁g R R' S S' := by
  unfold cyclicShiftThetaHeadPe cyclicShiftThetaHFPe₁g cyclicShiftThetaHFPair₂ cyclicShiftThetaHFPair₂X cyclicShiftThetaHFPair₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `HeadPe` with Φ and `FrontFrame` before the three frame cells of `P'`. -/
def cyclicShiftThetaHFPe₁ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂x R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') (whiskerRightIso (cyclicShiftThetaH3PhiM R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (cyclicShiftThetaHE R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHFPe₁g_eq_HFPe₁ (R R' S S' : B) : cyclicShiftThetaHFPe₁g R R' S S' = cyclicShiftThetaHFPe₁ R R' S S' := by
  unfold cyclicShiftThetaHFPe₁g cyclicShiftThetaHFPe₁
  rw [thetaHFPair₂_eq]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₃X (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (cyclicShiftThetaHFPair₂X R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaH3PhiM R R' S S' ≪⊗≫
    Iso.refl _

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₃Y (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (assocNat (𝟙 S) (braid R R') (𝟙 S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₃ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHFPair₃X R R' S S') ≪≫ whiskerRightIso (cyclicShiftThetaHFPair₃Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHFPair₃Y R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHFPair₃X R R' S S')

theorem thetaHFPair₃_eq (R R' S S' : B) : cyclicShiftThetaHFPair₃ R R' S S' = cyclicShiftThetaHFPair₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- `HeadPe` with face 6, Φ_L, face 9, Φ_e before the frame cells of `P'` and Φ_m — the cells of the step gathered. -/
def cyclicShiftThetaHFPe₂g (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₃ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFPe₁_eq_HFPe₂g (R R' S S' : B) : cyclicShiftThetaHFPe₁ R R' S S' = cyclicShiftThetaHFPe₂g R R' S S' := by
  unfold cyclicShiftThetaHFPe₁ cyclicShiftThetaHFPe₂g cyclicShiftThetaHFPair₂x cyclicShiftThetaHFPair₂X cyclicShiftThetaHE cyclicShiftThetaHFPair₃ cyclicShiftThetaHFPair₃X cyclicShiftThetaHFPair₂X cyclicShiftThetaHFPair₃Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `HeadPe` with face 6, Φ_L, face 9, Φ_e before the frame cells of `P'` and Φ_m. -/
def cyclicShiftThetaHFPe₂ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₃x R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHFPe₂g_eq_HFPe₂ (R R' S S' : B) : cyclicShiftThetaHFPe₂g R R' S S' = cyclicShiftThetaHFPe₂ R R' S S' := by
  unfold cyclicShiftThetaHFPe₂g cyclicShiftThetaHFPe₂
  rw [thetaHFPair₃_eq]

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₄ (R R' S S' : B) := whiskerLeftIso _ (tensorIdLeft S R (braid R' S')) ≪≫ whiskerRightIso ((braidInterchange R S' S R').symm) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₄x (R R' S S' : B) := whiskerRightIso ((braidInterchange R S' S R').symm) _ ≪≫ whiskerLeftIso _ (tensorIdLeft S R (braid R' S'))

theorem thetaHFPair₄_eq (R R' S S' : B) : cyclicShiftThetaHFPair₄ R R' S S' = cyclicShiftThetaHFPair₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- `HeadPe` with the unit constraint of `b_{R',S'}` after the inverse far move — the cells of the step gathered. -/
def cyclicShiftThetaHFPe₃g (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₃x R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHFPair₄ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFPe₂_eq_HFPe₃g (R R' S S' : B) : cyclicShiftThetaHFPe₂ R R' S S' = cyclicShiftThetaHFPe₃g R R' S S' := by
  unfold cyclicShiftThetaHFPe₂ cyclicShiftThetaHFPe₃g cyclicShiftThetaFN1TRfar cyclicShiftThetaHFPair₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `HeadPe` with the unit constraint of `b_{R',S'}` after the inverse far move. -/
def cyclicShiftThetaHFPe₃ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₃x R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHFPair₄x R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHFPe₃g_eq_HFPe₃ (R R' S S' : B) : cyclicShiftThetaHFPe₃g R R' S S' = cyclicShiftThetaHFPe₃ R R' S S' := by
  unfold cyclicShiftThetaHFPe₃g cyclicShiftThetaHFPe₃
  rw [thetaHFPair₄_eq]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₅X (R R' S S' : B) :
    assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHFPair₃X R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₅Y (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) ((braidInterchange R S' S R').symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₅ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHFPair₅X R R' S S') ≪≫ whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₅x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHFPair₅X R R' S S')

theorem thetaHFPair₅_eq (R R' S S' : B) : cyclicShiftThetaHFPair₅ R R' S S' = cyclicShiftThetaHFPair₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- `HeadPe` with Γ''s carry cells and the inverse far move before the `P'`-cells and the mixed cells — the cells of the step gathered. -/
def cyclicShiftThetaHFPe₄g (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₃Y R R' S S') (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaHFPair₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R')) (whiskerRightIso (tensorIdLeft S R (braid R' S')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
