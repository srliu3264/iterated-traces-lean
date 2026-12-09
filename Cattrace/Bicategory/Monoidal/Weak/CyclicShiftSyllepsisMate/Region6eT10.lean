import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT7
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB5

/-!
# Region 6e₁₀ of the lower mate identity (Θ side): `Θ_L'³₁ = Θ_L'³₂` — `P'` opened in node G″'s framing

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.4, step 6e₁₀, statements confirmed by CS 05:3xZ).
In `Θ_L'³₁` (Region6eT7) the L2 cell `varSrcFirst (assocUnit Q R S').symm (hexS Q R S')` (`Q = S ⊗ R'`) opens `P'`'s block braiding `b_{Q⊗R,S'}`; with
`P'`'s first letter `a•_{Q,R,S'}` it is SU2's `cyclicShiftOpenP S S' R R'` (brick B5 at the Θ letters = B6, `Region6eB5`), whose
`cyclicShiftOpenP_eq_blockStrandFramedToHex` puts it in node G″'s framing (`cyclicShiftFramedLast S S' R R'`, `blockStrandFramedToHex S R' R S'`, the
units `η⁻¹_{S,R',Z}`, `ε⁻¹_{Q,R,S'}`). L1 (now in node F's form, 6e₇) acts on `f' ⊙ a•_{Q,R,S'}` and L2 on `b_{Q⊗R,S'} ⊙ a•_{S',Q,R}`: disjoint factors.

* `thetaLStrand₁_openP : cyclicShiftThetaLStrand₁ = f' ◁ cyclicShiftOpenP S S' R R' ≪⊗≫ [L1 in F's form] ▷ (a_{Q,R,S'} ⊙ hexSTgt Q R S' ⊙ tail) ≪⊗≫ L3 … L5`
  — L2 moved in front of L1 (one pinned interchange, coherence);
* `cyclicShiftThetaLStrand₂ R R' S S' : f' ⊙ cyclicShift S S' R R' ≅ cyclicShiftMid S S' R R'` — that text with `cyclicShiftOpenP S S' R R'` replaced by
  the right-hand side of `cyclicShiftOpenP_eq_blockStrandFramedToHex S S' R R'` verbatim; `thetaLStrand_eq₂ : cyclicShiftThetaLStrand₁ = cyclicShiftThetaLStrand₂`.
  L3 (the merge `R⁻¹_{R,Q,S'}` with its two cancellations) stays verbatim: it is the Θ-side twin of M's R5 trio, handled in 6f.

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eT10.lean`): atom map as in 6a–6e₂; `cyclicShiftOpenP ↦` its mirror (SU2's B5 mirror by
BB), `blockStrandFramedToHex ↦ strandBlockFramedToHex`-type mirror; the interchange transcribes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **6e₁₀, step (i).** `Θ_L'³₁` with L2 moved in front of L1 (disjoint factors: L1 acts on `f' ⊙ a•_{Q,R,S'}`, L2 on
`b_{Q⊗R,S'} ⊙ a•_{S',Q,R}`) and folded with `P'`'s first letter `a•_{Q,R,S'}` into `cyclicShiftOpenP S S' R R'` (SU2's B5 at the Θ letters); one
pinned interchange, then coherence. -/
theorem thetaLStrand₁_openP (R R' S S' : B) :
    cyclicShiftThetaLStrand₁ R R' S S' =
      whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftOpenP S S' R R') ≪⊗≫
      -- L1 in node F's HalfL form (B3), now whiskered by the opened `P'`
      whiskerRightIso
        (whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
            whiskerLeftIso (blockBraidFront R S' S R')
              (whiskerRightIso (blockBraidFramedToHalfL R S' S R') (blockBraidBack R S' S R')))
          (assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
          (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
            assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
        Iso.refl (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')))
        (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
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
 := by
  unfold cyclicShiftThetaLStrand₁ cyclicShiftOpenP
  generalize hL :
        (whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
            whiskerLeftIso (blockBraidFront R S' S R')
              (whiskerRightIso (blockBraidFramedToHalfL R S' S R') (blockBraidBack R S' S R')))
          (assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
          (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
            assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
        Iso.refl (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R'))) = L1F
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R') ⊗≫
        (L1F.hom ▷ ((braid ((S ⊗ R') ⊗ R) S' ≫ assocInv S' (S ⊗ R') R) ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≫
          (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ◁ ((varSrcFirst (assocUnit (S ⊗ R') R S').symm (hexS (S ⊗ R') R S')).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ assocInv R (S ⊗ R') S') ◁ ((hexR R (S ⊗ R') S').inv ▷ (assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R'))) ◁ ((assocCounit R (S ⊗ R') S').hom ▷ (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ braid R ((S ⊗ R') ⊗ S')) ◁ ((assocUnit (S ⊗ R') S' R).inv ▷ ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R'))) ◁ ((braidNat (𝟙 R) (braid (S ⊗ R') S')).inv ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((cyclicShiftKillThetaL R R' S S').hom ▷ (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        𝟙 (cyclicShiftMid S S' R R') := by
        bicategory
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R') ⊗≫
        ((braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ◁ ((varSrcFirst (assocUnit (S ⊗ R') R S').symm (hexS (S ⊗ R') R S')).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≫
          L1F.hom ▷ ((assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S') ≫ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ assocInv R (S ⊗ R') S') ◁ ((hexR R (S ⊗ R') S').inv ▷ (assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R'))) ◁ ((assocCounit R (S ⊗ R') S').hom ▷ (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ braid R ((S ⊗ R') ⊗ S')) ◁ ((assocUnit (S ⊗ R') S' R).inv ▷ ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R'))) ◁ ((braidNat (𝟙 R) (braid (S ⊗ R') S')).inv ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((cyclicShiftKillThetaL R R' S S').hom ▷ (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        𝟙 (cyclicShiftMid S S' R R') := by
        rw [← whisker_exchange L1F.hom ((varSrcFirst (assocUnit (S ⊗ R') R S').symm (hexS (S ⊗ R') R S')).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))]
    _ = _ := by
        bicategory

/-- **6e₁₀, step (ii).** `Θ_L'³₂`: the text of `thetaLStrand₁_openP`'s right-hand side with `cyclicShiftOpenP S S' R R'` replaced by the right-hand side
of `cyclicShiftOpenP_eq_blockStrandFramedToHex S S' R R'` (B6 = SU2's B5 at `(S, S', R, R')`) verbatim — `P'` opened in node G″'s framing
(`cyclicShiftFramedLast S S' R R'`, `blockStrandFramedToHex S R' R S'`, the units `η⁻¹_{S,R',Z}`, `ε⁻¹_{Q,R,S'}`). -/
def cyclicShiftThetaLStrand₂ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShiftMid S S' R R' :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R'))
        ((cyclicShiftFramedLast S S' R R' ≪≫
            whiskerLeftIso (assoc S R' (R ⊗ S'))
              (whiskerRightIso (blockStrandFramedToHex S R' R S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
          whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          whiskerRightIso (assocCounit (S ⊗ R') R S').symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
            assoc (S' ⊗ S) R' R)) ≪⊗≫
      whiskerRightIso
        (whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
            whiskerLeftIso (blockBraidFront R S' S R')
              (whiskerRightIso (blockBraidFramedToHalfL R S' S R') (blockBraidBack R S' S R')))
          (assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
          (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
            assocInv (S ⊗ R') R S') ≪⊗≫
        whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
        Iso.refl (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')))
        (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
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

/-- `Θ_L'³₁ = Θ_L'³₂` (the interchange, then brick B6). -/
theorem thetaLStrand_eq₂ (R R' S S' : B) :
    cyclicShiftThetaLStrand₁ R R' S S' = cyclicShiftThetaLStrand₂ R R' S S' := by
  rw [thetaLStrand₁_openP]
  unfold cyclicShiftThetaLStrand₂
  rw [cyclicShiftOpenP_eq_blockStrandFramedToHex]

end BraidedMonoidalBicategory
end Cattrace
