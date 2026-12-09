import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5r

/-!
# Region 6e₈ of the lower mate identity (Θ side): `Θ_R'³ = Θ_R'³₁` — `P` in node G″'s framing

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.4, step 6e₈). First move on
`Θ_R'³ = cyclicShiftThetaRStrand` (Region6d): its R0–R3 open `P`'s block braiding to `(R ⊗ b_{V,R'}) ⊙ a•_{R,R',V} ⊙ (b_{R,R'} ⊗ V)` (`V = S' ⊗ S`); they
are the cells of `cyclicShiftBraidRHead S S' R R'` (Region4b at the Θ letters), and by Region5r's L2 at those letters
(`cyclicShiftBraidRHead_eq_framedLast S S' R R'`) they are `cyclicShiftFramedLast R R' S S'` followed by the first-stage opening
`blockStrandNestedFirst R S' S R'` (the hexagon `S_{R,V,R'}`) in the node's frame and the counit `ε_{W,S',S}` (`W = R' ⊗ R`).

* `thetaR_head : cyclicShiftThetaRStrand = whiskerRightIso (cyclicShiftBraidRHead S S' R R') g' ≪⊗≫ [R4 … R8]` — the fold of R0–R3 (coherence);
* `cyclicShiftThetaRStrand₁ R R' S S' : cyclicShift R R' S S' ⊙ g' ≅ cyclicShiftMid S S' R R'` — the folded text with the Head replaced by
  `cyclicShiftBraidRHead_eq_framedLast S S' R R'`'s right-hand side;
* `thetaRStrand_eq₁ : cyclicShiftThetaRStrand = cyclicShiftThetaRStrand₁` (the fold, then one `rw`; the analogue of CS's Region6e₁).

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eT8.lean`): atom map as in 6a–6e₂; `cyclicShiftBraidRHead_eq_framedLast ↦` its
mirror in BB's Region5r mirror (`strandBlockNestedFirst`, `cyclicShiftMirrorFramedLast`); the fold is a transcription.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The R0–R3 of `Θ_R'³` are `cyclicShiftBraidRHead S S' R R'`, whiskered by `g'` (coherence: the same four cells). -/
theorem thetaR_head (R R' S S' : B) :
    cyclicShiftThetaRStrand R R' S S' =
      whiskerRightIso (cyclicShiftBraidRHead S S' R R') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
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
    Iso.refl _ := by
  ext
  simp only [cyclicShiftThetaRStrand, cyclicShiftBraidRHead, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Θ_R'³₁`: the folded `Θ_R'³` with `cyclicShiftBraidRHead S S' R R'` replaced by `cyclicShiftFramedLast R R' S S'` ≪≫ node G″'s
`blockStrandNestedFirst R S' S R'` (framed) ≪⊗≫ `ε_{W,S',S}`. -/
def cyclicShiftThetaRStrand₁ (R R' S S' : B) :
    cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) ≅ cyclicShiftMid S S' R R' :=
  whiskerRightIso
    (cyclicShiftFramedLast R R' S S' ≪≫
      whiskerLeftIso (assoc R S' (S ⊗ R'))
        (whiskerRightIso (blockStrandNestedFirst R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
      whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
          assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
        (assocCounit (R' ⊗ R) S' S) ≪⊗≫
      Iso.refl (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫
        (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))))
    (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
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

/-- `Θ_R'³ = Θ_R'³₁` (the fold, then Region5r's L2 at the Θ letters). -/
theorem thetaRStrand_eq₁ (R R' S S' : B) :
    cyclicShiftThetaRStrand R R' S S' = cyclicShiftThetaRStrand₁ R R' S S' := by
  rw [thetaR_head]
  unfold cyclicShiftThetaRStrand₁
  rw [cyclicShiftBraidRHead_eq_framedLast]

end BraidedMonoidalBicategory
end Cattrace
