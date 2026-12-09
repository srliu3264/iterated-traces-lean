import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20l
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocFree

/-!
# Region 6f, Θ-half, Stage 3, part 20m — the head split for H3: `HeadΘ₁₃ = HeadA ≪≫ ThetaLRestB`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` §1 H3). Region H3 cancels `D₀`'s far
move `braidInterchange R S' S R'` (R6 of `blockBraidDressing R S' S R'`) against its inverse in Γ' (`cyclicShiftThetaFN1TR`). This module cuts the head
chain at the far move: `cyclicShiftThetaFN1TR = TRa ≪≫ TRb` (`TRa` ends with the far move, `TRb` starts with the kill), `cyclicShiftThetaLRest₁₀ =
cyclicShiftThetaLRestA ≪≫ cyclicShiftThetaLRestB`, and `cyclicShiftMiddleHeadΘ₁₃ = cyclicShiftThetaHeadA ≪≫ cyclicShiftThetaLRestB`, where `HeadA :
cyclicShiftOpenWord₀Θ ≅ W_A` holds everything `D₀` has to be cancelled against (the P-brick frame, `cyclicShiftThetaPSideLeftF`, the associator slide,
`ε^a`, Γ''s prefix and the far move). The associator slide `c₇ = (braidNat (𝟙 R) (assoc S R' S'))⁻¹` is written in LA's frame-free BRK-A form
`slideAssocFree R S R' S'` (`braidNat_assoc_symm_eq_free`): `cyclicShiftThetaLRestA'`, `cyclicShiftThetaHeadA'`. H3 proper is then `D₀ ≪≫ HeadA' = …`
with no far move. Also the wrap: `cyclicShiftMiddleHeadΘ₁₃` (ThetaLRest₁₀ in place), `middleΘ_head₁₃`, `cyclicShiftMiddleΘ₁₇`, `middleΘ_eq₁₇`,
`middleΘ_eq_stage3c`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Γ''s tail up to and including the far move `(braidInterchange R S' S R')⁻¹`. -/
def cyclicShiftThetaFN1TRfar (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R').symm ((𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    Iso.refl _

/-- Γ''s tail from the kill `ν_{S',R'}` under `(S ⊗ R) ⊗ −` on. -/
def cyclicShiftThetaFN1TRkill (R R' S S' : B) :
    (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (whiskerLeftEquivCounit (S ⊗ R) (syllepsis S' R')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (assoc R S (S' ⊗ R')) ≫ braid R (S ⊗ (S' ⊗ R'))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerRightIso (assocCounit R S (S' ⊗ R')) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaFN1TR_split (R R' S S' : B) :
    cyclicShiftThetaFN1TR R R' S S' = cyclicShiftThetaFN1TRfar R R' S S' ≪≫ cyclicShiftThetaFN1TRkill R R' S S' := by
  unfold cyclicShiftThetaFN1TR cyclicShiftThetaFN1TRfar cyclicShiftThetaFN1TRkill
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem thetaFN1R_split (R R' S S' : B) :
    cyclicShiftThetaFN1R R R' S S' = cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S' ≪≫ cyclicShiftThetaFN1TRkill R R' S S' := by
  unfold cyclicShiftThetaFN1R
  rw [thetaFN1TR_split]

/-- ThetaLRest₁₀ up to the far move. -/
def cyclicShiftThetaLRestA (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') ≫ ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (braidNat (𝟙 R) (assoc S R' S')).symm (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- ThetaLRest₁₀ from the kill `ν_{S',R'}` on. -/
def cyclicShiftThetaLRestB (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (cyclicShiftThetaFN1TRkill R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S S' R')).symm (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso (slideWhiskerRightFreeBreenI R S S' R').symm ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (braidNat (𝟙 R) (assoc S' S R')).symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocUnit S S' R').symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 2000000 in
theorem thetaLRest₁₀_split (R R' S S' : B) :
    cyclicShiftThetaLRest₁₀ R R' S S' = cyclicShiftThetaLRestA R R' S S' ≪≫ cyclicShiftThetaLRestB R R' S S' := by
  unfold cyclicShiftThetaLRest₁₀ cyclicShiftThetaLRestA cyclicShiftThetaLRestB
  rw [thetaFN1R_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `HeadΘ₁₃`: `HeadΘ₁₂` with `cyclicShiftThetaLRest₁₀` (H1, H2 applied). -/
def cyclicShiftMiddleHeadΘ₁₃ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeftF R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₁₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem middleΘ_head₁₃ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₁₂ R R' S S' = cyclicShiftMiddleHeadΘ₁₃ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₁₂ cyclicShiftMiddleHeadΘ₁₃
  rw [thetaLRest₈_eq₉, thetaLRest₉_eq₁₀]

/-- The head up to the far move: the P-brick frame, `cyclicShiftThetaPSideLeftF`, `ThetaLRestA`. -/
def cyclicShiftThetaHeadA (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeftF R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRestA R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem headΘ₁₃_split (R R' S S' : B) :
    cyclicShiftMiddleHeadΘ₁₃ R R' S S' = cyclicShiftThetaHeadA R R' S S' ≪≫ cyclicShiftThetaLRestB R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₁₃ cyclicShiftThetaHeadA
  rw [thetaLRest₁₀_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `X_Θ¹⁷`. -/
def cyclicShiftMiddleΘ₁₇ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₁₃ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₁₂ R R' S S'

theorem middleΘ_eq₁₇ (R R' S S' : B) : cyclicShiftMiddleΘ₁₆ R R' S S' = cyclicShiftMiddleΘ₁₇ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁₆ cyclicShiftMiddleΘ₁₇
  rw [middleΘ_head₁₃]

theorem middleΘ_eq_stage3c (R R' S S' : B) : cyclicShiftMiddleΘ R R' S S' = cyclicShiftMiddleΘ₁₇ R R' S S' := by
  rw [middleΘ_eq_stage3b, middleΘ_eq₁₇]

/-- `ThetaLRestA` with the associator slide in LA's frame-free BRK-A form `slideAssocFree R S R' S'`. -/
def cyclicShiftThetaLRestA' (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') ≫ ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFree R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaLRestA_eq_A' (R R' S S' : B) : cyclicShiftThetaLRestA R R' S S' = cyclicShiftThetaLRestA' R R' S S' := by
  unfold cyclicShiftThetaLRestA cyclicShiftThetaLRestA'
  rw [braidNat_assoc_symm_eq_free]

/-- `HeadA` with the associator slide in BRK-A form. -/
def cyclicShiftThetaHeadA' (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeftF R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRestA' R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHeadA_eq_A' (R R' S S' : B) : cyclicShiftThetaHeadA R R' S S' = cyclicShiftThetaHeadA' R R' S S' := by
  unfold cyclicShiftThetaHeadA cyclicShiftThetaHeadA'
  rw [thetaLRestA_eq_A']

end BraidedMonoidalBicategory
end Cattrace
