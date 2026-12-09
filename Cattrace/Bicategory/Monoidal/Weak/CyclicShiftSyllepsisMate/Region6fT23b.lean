import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT23a

/-!
# Region 6f, Θ-half, Stage 3, part 23 — H3f: the far move of the dressing `D₀` cancelled — part 2 of 8

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H3). H3f is the last piece of region H3: in `D₀ ≪≫ HeadA'` (the dressing `blockBraidDressing R S' S R'` followed by the head up to the far move, Region6fT20m–y) the far move R6 `braidInterchange R S' S R'` of the dressing meets the inverse far move of Γ' and cancels, and with it the dressing's R8 (`pentVar₂ S R R' S'`), R10, R11, R12, the frames Φ, Φ_L, Φ_e, BRK-A's faces 6 and 9 and Γ''s carry cells. Method: the chain is sorted by exchanges of disjoint blocks (`whiskerIso_exchange_left_right`) so that the fourteen cells that cancel form a window `cyclicShiftThetaHFW` on six letters; `a•`'s naturality at `(b_{R,S}, U, U)` is read as the vertical mate of `a`'s, the frames of the window are unfolded into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) where a step needs them, and the window is reduced to the identity by inverse pairs brought together by exchanges and by the triangle identities (`whiskerRightIso_unit_eq_of_triangle`, `whiskerRightIso_unit_symm_eq_of_triangle`, `ThreeBlockCells/DemateTransparency`). Every step is a named equation between explicit chains; the forms `cyclicShiftThetaHFF…` and pairs `cyclicShiftThetaHFPair…` are written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h3f.py`). Result: `dressing₀_headA_eq_f`, `dressing₀_headΘ₁₀_eq`.

This module:
* `cyclicShiftThetaHeadPe` sorted by four exchanges of blocks into its `f'`-cells (`cyclicShiftThetaHFf`), its `P'`-cells (`cyclicShiftThetaHFp`) and the mixed cells (`cyclicShiftThetaHFm`): `cyclicShiftThetaHeadPf`, `thetaHeadPe_eq_f`
* `HeadDA` with `HeadPe` sorted; the `f'`-part `cyclicShiftThetaHFdf` (dressing and `f'`-cells) gathered (`cyclicShiftThetaHeadDA₃`)
* the `f'`-part sorted by three exchanges: the cells that stay (`cyclicShiftThetaHFPre`: R4, R5, `pentVar₁ R S S' R'`, `assocNat (U_R, b_{S',S}, U_{R'})`, `FrontFrame`), then the window `cyclicShiftThetaHFW` of the fourteen cells that cancel (six letters)

Continued in Region6fT23c.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFPe₃_eq_HFPe₄g (R R' S S' : B) : cyclicShiftThetaHFPe₃ R R' S S' = cyclicShiftThetaHFPe₄g R R' S S' := by
  unfold cyclicShiftThetaHFPe₃ cyclicShiftThetaHFPe₄g cyclicShiftThetaHFPair₃x cyclicShiftThetaHFPair₃X cyclicShiftThetaHFPair₂X cyclicShiftThetaHFPair₄x cyclicShiftThetaHFPair₅ cyclicShiftThetaHFPair₅X cyclicShiftThetaHFPair₃X cyclicShiftThetaHFPair₂X cyclicShiftThetaHFPair₅Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `HeadPe` with Γ''s carry cells and the inverse far move before the `P'`-cells and the mixed cells. -/
def cyclicShiftThetaHFPe₄ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₃Y R R' S S') (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaHFPair₅x R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R')) (whiskerRightIso (tensorIdLeft S R (braid R' S')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHFPe₄g_eq_HFPe₄ (R R' S S' : B) : cyclicShiftThetaHFPe₄g R R' S S' = cyclicShiftThetaHFPe₄ R R' S S' := by
  unfold cyclicShiftThetaHFPe₄g cyclicShiftThetaHFPe₄
  rw [thetaHFPair₅_eq]

/-- The `f'`-cells of `HeadPe`: Φ, `FrontFrame`, face 6, Φ_L, face 9, Φ_e, Γ''s carry cells, the inverse far move. -/
def cyclicShiftThetaHFf (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₂Y R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (cyclicShiftThetaHFPair₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

/-- The `P'`-cells of `HeadPe`: the three frame cells, Φ_m, Φ_R. -/
def cyclicShiftThetaHFp (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₃X R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    Iso.refl _

/-- The mixed cells of `HeadPe`: the Yang–Baxter under `S`, its closing, `assocNat (U_S, U_R, b_{R',S'})⁻¹` and the unit constraint. -/
def cyclicShiftThetaHFm (R R' S S' : B) :
    assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S')) (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R))) ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) ≪⊗≫
    whiskerLeftIso (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso (tensorIdLeft S R (braid R' S')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `HeadPe` sorted: its `f'`-cells, then its `P'`-cells, then the mixed cells. -/
def cyclicShiftThetaHeadPf (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFf R R' S S') (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (cyclicShiftThetaHFp R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R')) (whiskerRightIso (cyclicShiftThetaHFm R R' S S') (assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFPe₄_eq_HeadPf (R R' S S' : B) : cyclicShiftThetaHFPe₄ R R' S S' = cyclicShiftThetaHeadPf R R' S S' := by
  unfold cyclicShiftThetaHFPe₄ cyclicShiftThetaHeadPf cyclicShiftThetaHFPair₅x cyclicShiftThetaHFPair₅X cyclicShiftThetaHFf cyclicShiftThetaHFp cyclicShiftThetaHFm
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHeadPe_eq_f (R R' S S' : B) : cyclicShiftThetaHeadPe R R' S S' = cyclicShiftThetaHeadPf R R' S S' := by
  rw [thetaHeadPe_eq_HFPe₁g, thetaHFPe₁g_eq_HFPe₁, thetaHFPe₁_eq_HFPe₂g, thetaHFPe₂g_eq_HFPe₂, thetaHFPe₂_eq_HFPe₃g, thetaHFPe₃g_eq_HFPe₃, thetaHFPe₃_eq_HFPe₄g, thetaHFPe₄g_eq_HFPe₄, thetaHFPe₄_eq_HeadPf]

/-- `HeadDA` with `HeadPe` sorted. -/
def cyclicShiftThetaHeadDA₂ (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHFPair₁x R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHeadPf R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHeadDA₁_eq_HeadDA₂ (R R' S S' : B) : cyclicShiftThetaHeadDA₁ R R' S S' = cyclicShiftThetaHeadDA₂ R R' S S' := by
  unfold cyclicShiftThetaHeadDA₁ cyclicShiftThetaHeadDA₂
  rw [thetaHeadPe_eq_f]

/-- The `f'`-part of `HeadDA`: the dressing `blockBraidDressing R S' S R'` and the `f'`-cells of `HeadPe`. -/
def cyclicShiftThetaHFdf (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (blockBraidDressing R S' S R') ≪⊗≫
    cyclicShiftThetaHFf R R' S S' ≪⊗≫
    Iso.refl _

/-- `HeadDA`: the P-brick frame, the `f'`-part (dressing and `f'`-cells), the `P'`-part, the mixed cells. -/
def cyclicShiftThetaHeadDA₃ (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFdf R R' S S') (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHFp R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R')) (whiskerRightIso (cyclicShiftThetaHFm R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHeadDA₂_eq_HeadDA₃ (R R' S S' : B) : cyclicShiftThetaHeadDA₂ R R' S S' = cyclicShiftThetaHeadDA₃ R R' S S' := by
  unfold cyclicShiftThetaHeadDA₂ cyclicShiftThetaHeadDA₃ cyclicShiftThetaHFPair₁x cyclicShiftThetaHeadPf cyclicShiftThetaHFdf
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₆ (R R' S S' : B) := whiskerLeftIso _ (braidInterchange R S' S R') ≪≫ whiskerRightIso (pentVar₁ R S S' R') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₆x (R R' S S' : B) := whiskerRightIso (pentVar₁ R S S' R') _ ≪≫ whiskerLeftIso _ (braidInterchange R S' S R')

theorem thetaHFPair₆_eq (R R' S S' : B) : cyclicShiftThetaHFPair₆ R R' S S' = cyclicShiftThetaHFPair₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The `f'`-part with `pentVar₁ R S S' R'` before the far move — the cells of the step gathered. -/
def cyclicShiftThetaHFDf₁g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid S' R')).symm ≪≫ whiskerRightIso (tensorIdLeft S R (braid S' R')) (assoc S R (R' ⊗ S'))) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHFPair₆ R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (pentVar₂ S R R' S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ((assocNat (𝟙 S) (braid R R') (𝟙 S')).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R S) R' S').symm (assocInv (S ⊗ R) R' S') ≪≫ assocInvNat (braid R S) (𝟙 R') (𝟙 S')) ((assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    cyclicShiftThetaHFf R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFdf_eq_HFDf₁g (R R' S S' : B) : cyclicShiftThetaHFdf R R' S S' = cyclicShiftThetaHFDf₁g R R' S S' := by
  unfold cyclicShiftThetaHFdf cyclicShiftThetaHFDf₁g blockBraidDressing cyclicShiftThetaHFPair₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The `f'`-part with `pentVar₁ R S S' R'` before the far move. -/
def cyclicShiftThetaHFDf₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid S' R')).symm ≪≫ whiskerRightIso (tensorIdLeft S R (braid S' R')) (assoc S R (R' ⊗ S'))) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHFPair₆x R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (pentVar₂ S R R' S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ((assocNat (𝟙 S) (braid R R') (𝟙 S')).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R S) R' S').symm (assocInv (S ⊗ R) R' S') ≪≫ assocInvNat (braid R S) (𝟙 R') (𝟙 S')) ((assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    cyclicShiftThetaHFf R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHFDf₁g_eq_HFDf₁ (R R' S S' : B) : cyclicShiftThetaHFDf₁g R R' S S' = cyclicShiftThetaHFDf₁ R R' S S' := by
  unfold cyclicShiftThetaHFDf₁g cyclicShiftThetaHFDf₁
  rw [thetaHFPair₆_eq]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₇X (R R' S S' : B) :
    (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≅
      (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (pentVar₂ S R R' S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₇ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R')) (cyclicShiftThetaHFPair₇X R R' S S')) ≪≫ whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₇x (R R' S S' : B) := whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R')) (cyclicShiftThetaHFPair₇X R R' S S'))

theorem thetaHFPair₇_eq (R R' S S' : B) : cyclicShiftThetaHFPair₇ R R' S S' = cyclicShiftThetaHFPair₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The `f'`-part with `assocNat (U_R, b_{S',S}, U_{R'})` before the far move and `pentVar₂ S R R' S'` — the cells of the step gathered. -/
def cyclicShiftThetaHFDf₂g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid S' R')).symm ≪≫ whiskerRightIso (tensorIdLeft S R (braid S' R')) (assoc S R (R' ⊗ S'))) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentVar₁ R S S' R') ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHFPair₇ R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ((assocNat (𝟙 S) (braid R R') (𝟙 S')).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R S) R' S').symm (assocInv (S ⊗ R) R' S') ≪≫ assocInvNat (braid R S) (𝟙 R') (𝟙 S')) ((assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    cyclicShiftThetaHFf R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFDf₁_eq_HFDf₂g (R R' S S' : B) : cyclicShiftThetaHFDf₁ R R' S S' = cyclicShiftThetaHFDf₂g R R' S S' := by
  unfold cyclicShiftThetaHFDf₁ cyclicShiftThetaHFDf₂g cyclicShiftThetaHFPair₆x cyclicShiftThetaHFPair₇ cyclicShiftThetaHFPair₇X
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The `f'`-part with `assocNat (U_R, b_{S',S}, U_{R'})` before the far move and `pentVar₂ S R R' S'`. -/
def cyclicShiftThetaHFDf₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid S' R')).symm ≪≫ whiskerRightIso (tensorIdLeft S R (braid S' R')) (assoc S R (R' ⊗ S'))) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentVar₁ R S S' R') ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHFPair₇x R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ((assocNat (𝟙 S) (braid R R') (𝟙 S')).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R S) R' S').symm (assocInv (S ⊗ R) R' S') ≪≫ assocInvNat (braid R S) (𝟙 R') (𝟙 S')) ((assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    cyclicShiftThetaHFf R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHFDf₂g_eq_HFDf₂ (R R' S S' : B) : cyclicShiftThetaHFDf₂g R R' S S' = cyclicShiftThetaHFDf₂ R R' S S' := by
  unfold cyclicShiftThetaHFDf₂g cyclicShiftThetaHFDf₂
  rw [thetaHFPair₇_eq]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₈X (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHFPair₇X R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ((assocNat (𝟙 S) (braid R R') (𝟙 S')).symm) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R S) R' S').symm (assocInv (S ⊗ R) R' S') ≪≫ assocInvNat (braid R S) (𝟙 R') (𝟙 S')) ((assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₈ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaHFPair₈X R R' S S')) ≪≫ whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₈x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaHFPair₈X R R' S S'))

theorem thetaHFPair₈_eq (R R' S S' : B) : cyclicShiftThetaHFPair₈ R R' S S' = cyclicShiftThetaHFPair₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The `f'`-part with `FrontFrame` before the cells that H3f cancels — the cells of the step gathered. -/
def cyclicShiftThetaHFDf₃g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid S' R')).symm ≪≫ whiskerRightIso (tensorIdLeft S R (braid S' R')) (assoc S R (R' ⊗ S'))) ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentVar₁ R S S' R') ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    cyclicShiftThetaHFPair₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (cyclicShiftThetaHFPair₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
