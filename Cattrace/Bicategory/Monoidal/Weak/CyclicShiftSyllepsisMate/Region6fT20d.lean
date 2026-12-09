import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT18
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20b

/-!
# Region 6f, Θ-half, Stage 3, part 20d — the Θ-chains with their letter slides elementarised: `HeadΘ₁₁`, `TailΘ₁₁`, `X_Θ¹⁵`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` §1/§2 "normal form", step 1). The two slide
modules of the Θ-chains are replaced by their elementarised forms of Region6fT20b: in the head, `(cyclicShiftSlideZMid S S' R R')⁻¹` inside
`cyclicShiftThetaLRest₆` (Region6fT10) becomes `(cyclicShiftSlideZMidE S S' R R')⁻¹` (`cyclicShiftThetaLRest₇`, `cyclicShiftMiddleHeadΘ₁₁`); in the tail,
`cyclicShiftSlideVMid` inside `cyclicShiftMiddleTailΘ₁₀` (Region6fT18) becomes `cyclicShiftSlideVMidE` (`cyclicShiftMiddleTailΘ₁₁`). `cyclicShiftMiddleΘ₁₅`,
`middleΘ_eq₁₅`, `middleΘ_eq_stage3a : cyclicShiftMiddleΘ = cyclicShiftMiddleΘ₁₅`. After this every Yang–Baxter of `Y_Θ` is a `breenFramedIsoMirror` cell and
every far move a `whiskerNatRight/Left (braidNat (𝟙 R) (𝟙 _)) _` cell (→ `braidInterchange` by Region6fT20c); the kills are the strand-level
`syllepsisHexRStrandsW R S' S R'` / `syllepsisHexSStrandsW R S' S R'`; all else is frames.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftThetaLRest₆` with slide_Q's letter slides elementarised. -/
def cyclicShiftThetaLRest₇ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) ≫ braid R ((S ⊗ R') ⊗ S') ≫ ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))) (whiskerRightIso (cyclicShiftSlideZMidE S S' R R').symm ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ ((𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))))) (whiskerRightIso (cyclicShiftKSThetaLFrame R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftKillThetaLRest₂ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaLRest₆_eq₇ (R R' S S' : B) : cyclicShiftThetaLRest₆ R R' S S' = cyclicShiftThetaLRest₇ R R' S S' := by
  unfold cyclicShiftThetaLRest₆ cyclicShiftThetaLRest₇
  rw [slideZMid_eq_E]

/-- `HeadΘ₁₁`: `HeadΘ₁₀` with slide_Q elementarised. -/
def cyclicShiftMiddleHeadΘ₁₁ (R R' S S' : B) :
    cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaPSideLeftF R R' S S') (((assoc S R' S' ⊗ₘ 𝟙 R) ≫ (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaLRest₇ R R' S S' ≪⊗≫ Iso.refl _

theorem middleΘ_head₁₁ (R R' S S' : B) : cyclicShiftMiddleHeadΘ₁₀ R R' S S' = cyclicShiftMiddleHeadΘ₁₁ R R' S S' := by
  unfold cyclicShiftMiddleHeadΘ₁₀ cyclicShiftMiddleHeadΘ₁₁
  rw [thetaLRest₆_eq₇]

/-- `TailΘ₁₁`: `TailΘ₁₀` with slide_V elementarised. -/
def cyclicShiftMiddleTailΘ₁₁ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMidE R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂F R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) (whiskerRightIso (cyclicShiftGBThetaFrame R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S))
      (whiskerRightIso (tensorLeftIso₃₃ R' (hexR R S' S)) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

theorem middleΘ_tail₁₁ (R R' S S' : B) : cyclicShiftMiddleTailΘ₁₀ R R' S S' = cyclicShiftMiddleTailΘ₁₁ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₁₀ cyclicShiftMiddleTailΘ₁₁
  rw [slideVMid_eq_E]

/-- `X_Θ¹⁵`: both slides elementarised. -/
def cyclicShiftMiddleΘ₁₅ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₁₁ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₁₁ R R' S S'

theorem middleΘ_eq₁₅ (R R' S S' : B) : cyclicShiftMiddleΘ₁₄ R R' S S' = cyclicShiftMiddleΘ₁₅ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁₄ cyclicShiftMiddleΘ₁₅
  rw [middleΘ_head₁₁, middleΘ_tail₁₁]

theorem middleΘ_eq_stage3a (R R' S S' : B) : cyclicShiftMiddleΘ R R' S S' = cyclicShiftMiddleΘ₁₅ R R' S S' := by
  rw [middleΘ_eq_stage2', middleΘ_eq₁₅]

end BraidedMonoidalBicategory
end Cattrace
