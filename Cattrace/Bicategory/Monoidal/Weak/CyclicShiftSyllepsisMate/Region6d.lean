import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6c0
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding

/-!
# Region 6d of the lower mate identity: `Θ₃` — `Θ'` with its two block syllepses at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; the frozen interface of CS's DESIGN57.md §7.4.0).
Letters as in Region6a–6c (`Q = S ⊗ R'`, `V = S' ⊗ S`). The right-hand side of the mate identity, `Θ' = cyclicShiftBraid S S' R R' =
cyclicShiftBraidL S S' R R' ≪≫ (cyclicShiftBraidR S S' R R').symm`, contains exactly two block syllepses, both left-whiskered by `R`:
the kill `K_L := whiskerLeftEquivCounit R (syllepsis S' (S ⊗ R'))` (`R ⊗ ν_{S',Q}`, L5 of `cyclicShiftBraidL S S' R R'`) and
`K_R := whiskerLeftEquivCounit R (syllepsis (S' ⊗ S) R')` (`R ⊗ ν_{V,R'}`, R7 of `cyclicShiftBraidR S S' R R'`, inserted in `Θ'` through `.symm`).
Both are written at strand level here, as Region6c does for `M₂`'s two: by the left bridges of Region6c0
(`whiskerLeftEquivCounit_syllepsis_inv_eq_hexR/SBundleW`) and SW's whiskered kit identities
(`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker`), solved for the Bundle's inverse.

* `syllepsisHexSBundleW_inv (W X Y Z)`: SW's S-form kit `syllepsis_hexS_counit_form_whiskerLeft` solved for `Bundle⁻¹` — the exact analogue of
  Region6c's `syllepsisHexRBundleW_inv` (strand twists inserted by `(syllepsisHexSStrandsW W X Y Z)⁻¹`, then the two closings
  `(tensorLeftIso₃₃ W (hexR Z X Y))⁻¹`, `(tensorLeftIso₃₃ W (hexS X Y Z))⁻¹`).
* `cyclicShiftKillThetaL R R' S S' : (R ⊗ b_{S',Q}) ⊙ (R ⊗ b_{Q,S'}) ≅ 𝟙`: `K_L` at strand level — the R-form at `(W, X, Y, Z) = (R, S', S, R')`:
  frames `ε₁'⁻¹ = (R ⊗ η_{S,R',S'})`, `δ⁻¹ = (R ⊗ ε_{S',S,R'})⁻¹` (twice), the openings `R ⊗ R_{S',S,R'}` of `[S'×Q]` and `R ⊗ S_{S,R',S'}` of `[Q×S']`
  (`tensorLeftIso₃₃ R (hexR S' S R')`, `tensorLeftIso₃₃ R (hexS S R' S')`), the four strand cancellations `syllepsisHexRStrandsW R S' S R'`
  (`R ⊗ (S ⊗ ν_{S',R'})`, `R ⊗ η_a`, `R ⊗ (ν_{S',S} ⊗ R')`), `δ`; body cell for cell as Region6c's `cyclicShiftKillLStrand`.
  `cyclicShiftKillThetaL_eq : K_L = cyclicShiftKillThetaL R R' S S'` (as Isos; `Iso.inv_eq_inv`, the bridge, the solved kit, `bicategory`).
* `cyclicShiftKillThetaR R R' S S' : (R ⊗ b_{V,R'}) ⊙ (R ⊗ b_{R',V}) ≅ 𝟙`: `K_R` at strand level — the S-form at `(R, S', S, R')`: frames
  `ε₁'⁻¹ = (R ⊗ ε_{R',S',S})⁻¹`, `δ⁻¹ = (R ⊗ η_{S',S,R'})`, the openings `R ⊗ S_{S',S,R'}` of `[V×R']` and `R ⊗ R_{R',S',S}` of `[R'×V]`
  (`tensorLeftIso₃₃ R (hexS S' S R')`, `tensorLeftIso₃₃ R (hexR R' S' S)`), the four strand cancellations `syllepsisHexSStrandsW R S' S R'`
  (`R ⊗ (ν_{S',R'} ⊗ S)`, `R ⊗ ε_a`, `R ⊗ (S' ⊗ ν_{S,R'})`), `δ`; `cyclicShiftKillThetaR_eq : K_R = cyclicShiftKillThetaR R R' S S'`.
* `cyclicShiftThetaLStrand R R' S S'` (`Θ_L'` at strand level) := the text of `cyclicShiftBraidL S S' R R'` with `K_L` replaced by
  `cyclicShiftKillThetaL`; `thetaL_eq_strand : cyclicShiftBraidL S S' R R' = cyclicShiftThetaLStrand R R' S S'` (one `rw`).
  `cyclicShiftThetaRStrand R R' S S'` (`Θ_R'`) likewise from `cyclicShiftBraidR S S' R R'` with `K_R` replaced; `thetaR_eq_strand`.
* `cyclicShiftBraid_eq_strand : cyclicShiftBraid S S' R R' = cyclicShiftThetaLStrand R R' S S' ≪≫ (cyclicShiftThetaRStrand R R' S S').symm` —
  the right-hand side is `Θ₃`, the normal form of `Θ'` the chain compares with `M₃` (Regions 6e/6f).

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6d.lean`).** Atom map as in Region6c; left ↔ right whiskering throughout: the
two kills become right-whiskered ones, with CR's bridges `whiskerRightEquivCounit_syllepsis_inv_eq_hexR/SBundleWR` (Region5wR2) and the solved
kits `syllepsisHexRBundleWR_inv` (to be stated, mirror of `syllepsisHexSBundleWR_inv` of Region6c) / `syllepsisHexSBundleWR_inv` (Region6c),
`syllepsisHexR/SStrandsWR (X Y Z U)` with the whiskering object LAST, `tensorRightIso₃₃ (hex…) uᵐ`; `hexR ↔ hexS`, `assocUnit ↔ assocCounit`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The whiskered S-form kit (SW's `syllepsis_hexS_counit_form_whiskerLeft`), solved for the Bundle's inverse: the exact analogue of
Region6c's `syllepsisHexRBundleW_inv`. -/
theorem syllepsisHexSBundleW_inv (W X Y Z : B) :
    (syllepsisHexSBundleW W X Y Z).inv =
      (syllepsisHexSStrandsW W X Y Z).inv ≫
        ((𝟙 W ⊗ₘ (𝟙 X ⊗ₘ braid Y Z)) ≫ (𝟙 W ⊗ₘ assocInv X Z Y) ≫ (𝟙 W ⊗ₘ (braid X Z ⊗ₘ 𝟙 Y))) ◁
          (tensorLeftIso₃₃ W (hexR Z X Y)).inv ≫
        (tensorLeftIso₃₃ W (hexS X Y Z)).inv ▷
          ((𝟙 W ⊗ₘ assoc Z X Y) ≫ (𝟙 W ⊗ₘ braid Z (X ⊗ Y)) ≫ (𝟙 W ⊗ₘ assoc X Y Z)) := by
  rw [← cancel_epi (syllepsisHexSBundleW W X Y Z).hom, Iso.hom_inv_id, ← syllepsis_hexS_counit_form_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight]

/-- `K_L = R ⊗ ν_{S',Q}` at strand level (the R-form at `(R, S', S, R')`): frames `ε₁'⁻¹`, `δ⁻¹`, `δ⁻¹`, the openings `R ⊗ R_{S',S,R'}` and
`R ⊗ S_{S,R',S'}`, the four strand cancellations `syllepsisHexRStrandsW R S' S R'`, `δ`. -/
def cyclicShiftKillThetaL (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≅ 𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ braid S' (S ⊗ R'))
      (whiskerRightIso (whiskerLeftEquivCounit R (assocUnit S R' S').symm).symm (𝟙 R ⊗ₘ braid (S ⊗ R') S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S'))
      (whiskerLeftEquivCounit R (assocCounit S' S R')).symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')).symm
      ((𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫
        (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv S' S R')
      (whiskerRightIso (tensorLeftIso₃₃ R (hexR S' S R'))
        (((𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ (𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (tensorLeftIso₃₃ R (hexS S R' S')) (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assocInv S' S R')
      (whiskerRightIso (syllepsisHexRStrandsW R S' S R') (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit S' S R') ≪⊗≫
    Iso.refl _

/-- `K_L` at strand level, as Isos. -/
theorem cyclicShiftKillThetaL_eq (R R' S S' : B) :
    whiskerLeftEquivCounit R (syllepsis S' (S ⊗ R')) = cyclicShiftKillThetaL R R' S S' := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  rw [whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW R S' S R', syllepsisHexRBundleW_inv]
  simp only [cyclicShiftKillThetaL, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `K_R = R ⊗ ν_{V,R'}` at strand level (the S-form at `(R, S', S, R')`): frames `ε₁'⁻¹`, `δ⁻¹`, `δ⁻¹`, the openings `R ⊗ S_{S',S,R'}` and
`R ⊗ R_{R',S',S}`, the four strand cancellations `syllepsisHexSStrandsW R S' S R'`, `δ`. -/
def cyclicShiftKillThetaR (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≅ 𝟙 (R ⊗ ((S' ⊗ S) ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ braid (S' ⊗ S) R')
      (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)).symm (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)))
      (whiskerLeftEquivCounit R (assocUnit S' S R').symm).symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (assocUnit S' S R').symm).symm
      ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫
        (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assoc S' S R')
      (whiskerRightIso (tensorLeftIso₃₃ R (hexS S' S R'))
        (((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))
      (whiskerRightIso (tensorLeftIso₃₃ R (hexR R' S' S)) (𝟙 R ⊗ₘ assocInv S' S R')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ assoc S' S R')
      (whiskerRightIso (syllepsisHexSStrandsW R S' S R') (𝟙 R ⊗ₘ assocInv S' S R')) ≪⊗≫
    whiskerLeftEquivCounit R (assocUnit S' S R').symm ≪⊗≫
    Iso.refl _

/-- `K_R` at strand level, as Isos. -/
theorem cyclicShiftKillThetaR_eq (R R' S S' : B) :
    whiskerLeftEquivCounit R (syllepsis (S' ⊗ S) R') = cyclicShiftKillThetaR R R' S S' := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  rw [whiskerLeftEquivCounit_syllepsis_inv_eq_hexSBundleW R S' S R', syllepsisHexSBundleW_inv]
  simp only [cyclicShiftKillThetaR, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `Θ_L'` at strand level: the text of `cyclicShiftBraidL S S' R R'` (the letters as instantiated) with the one block syllepsis of its L5,
`K_L = whiskerLeftEquivCounit R (syllepsis S' (S ⊗ R'))`, replaced by `cyclicShiftKillThetaL R R' S S'`. -/
def cyclicShiftThetaLStrand (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerRightIso (varSrcFirst (assocUnit R S' (S ⊗ R')).symm (hexS R S' (S ⊗ R')))
      (braid ((S ⊗ R') ⊗ R) S' ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
        assoc (S' ⊗ S) R' R) ≪⊗≫
    -- L2
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ assocInv R (S ⊗ R') S' ≫
        (braid R (S ⊗ R') ⊗ₘ 𝟙 S'))
      (whiskerRightIso (varSrcFirst (assocUnit (S ⊗ R') R S').symm (hexS (S ⊗ R') R S'))
        ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ assocInv R (S ⊗ R') S')
      (whiskerRightIso (hexR R (S ⊗ R') S').symm
        (assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
          assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')))
      (whiskerRightIso (assocCounit R (S ⊗ R') S')
        (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫
          (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ braid R ((S ⊗ R') ⊗ S'))
      (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm
        ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L4
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')))
      (whiskerRightIso (braidNat (𝟙 R) (braid (S ⊗ R') S')).symm
        ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L5
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (cyclicShiftKillThetaL R R' S S')
        (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `Θ_L' = Θ_L'` at strand level. -/
theorem thetaL_eq_strand (R R' S S' : B) :
    cyclicShiftBraidL S S' R R' = cyclicShiftThetaLStrand R R' S S' := by
  unfold cyclicShiftBraidL cyclicShiftThetaLStrand
  rw [cyclicShiftKillThetaL_eq]

/-- `Θ_R'` at strand level: the text of `cyclicShiftBraidR S S' R R'` with the one block syllepsis of its R7,
`K_R = whiskerLeftEquivCounit R (syllepsis (S' ⊗ S) R')`, replaced by `cyclicShiftKillThetaR R R' S S'`. -/
def cyclicShiftThetaRStrand (R R' S S' : B) :
    cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- R0
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R')
      (whiskerRightIso (cyclicShiftPentR0 S S' R R').symm (braid (R' ⊗ R) (S' ⊗ S))) ≪⊗≫
    -- R1
    whiskerLeftIso (assocInv (R ⊗ S') S R')
      (whiskerRightIso (braidNat (assoc R S' S) (𝟙 R')).symm
        (assocInv R' R (S' ⊗ S) ≫ braid (R' ⊗ R) (S' ⊗ S))) ≪⊗≫
    -- R2
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R'))
      (whiskerRightIso (varSrcFirst (assocUnit R (S' ⊗ S) R').symm (hexS R (S' ⊗ S) R'))
        (braid (R' ⊗ R) (S' ⊗ S))) ≪⊗≫
    -- R3
    whiskerRightIso (cyclicShiftPentR3 S S' R R')
      ((𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫
        braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    -- R4
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (cyclicShiftHexR4 S S' R R') ≪⊗≫
    -- R5: `R⁻¹`
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        assocInv R R' (S' ⊗ S))
      (whiskerRightIso (hexR R R' (S' ⊗ S)).symm
        (assocInv R' (S' ⊗ S) R ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (assocCounit R R' (S' ⊗ S))
        (braid R (R' ⊗ (S' ⊗ S)) ≫ assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫
          (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        braid R (R' ⊗ (S' ⊗ S)))
      (whiskerRightIso (assocUnit R' (S' ⊗ S) R).symm
        ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R6
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (braidNat (𝟙 R) (braid R' (S' ⊗ S))).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R7
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (cyclicShiftKillThetaR R R' S S')
        (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R8
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `Θ_R' = Θ_R'` at strand level. -/
theorem thetaR_eq_strand (R R' S S' : B) :
    cyclicShiftBraidR S S' R R' = cyclicShiftThetaRStrand R R' S S' := by
  unfold cyclicShiftBraidR cyclicShiftThetaRStrand
  rw [cyclicShiftKillThetaR_eq]

/-- REGION 6d: `Θ' = Θ₃` — `cyclicShiftBraid S S' R R'` with its two block syllepses at strand level; the right-hand side is `Θ₃`. -/
theorem cyclicShiftBraid_eq_strand (R R' S S' : B) :
    cyclicShiftBraid S S' R R' = cyclicShiftThetaLStrand R R' S S' ≪≫ (cyclicShiftThetaRStrand R R' S S').symm := by
  unfold cyclicShiftBraid
  rw [thetaL_eq_strand, thetaR_eq_strand]

end BraidedMonoidalBicategory

end Cattrace
