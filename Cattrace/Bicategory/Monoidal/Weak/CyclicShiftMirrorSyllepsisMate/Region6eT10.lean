import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eT7
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB5

/-!
# Region 6e₁₀ of the MIRROR mate identity (Θ side): `Θᵐ_L'³₁ = Θᵐ_L'³₂` — `P'ᵐ` opened in node G's framing

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT10` (md5 f800d07e; generator `gen_region6eT10_mirror.py`). In `Θᵐ_L'³₁` (the mirror
Region6eT7) the L2ᵐ cell `varSrcFirst (assocCounit S' R Qᵐ) (hexR S' R Qᵐ)` (`Qᵐ = R' ⊗ S`) opens `P'ᵐ`'s block braiding `b_{S',R⊗Qᵐ}`; with `P'ᵐ`'s first
letter `a_{S',R,Qᵐ}` it is SU2's `cyclicShiftMirrorOpenP S S' R R'` (brick B5ᵐ at the Θ letters, the mirror `Region6eB5`), whose
`cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex` puts it in node G's framing (`cyclicShiftMirrorFramedLast S S' R R'`, `strandBlockFramedToHex S' R R' S`,
the units `ε_{Zᵐ,R',S}`, `η_{S',R,Qᵐ}`). L1ᵐ (now in node F's HalfR form, 6e₇) acts on `f'ᵐ ⊙ a_{S',R,Qᵐ}` and L2ᵐ on `b_{S',R⊗Qᵐ} ⊙ a_{R,Qᵐ,S'}`: disjoint factors.

* `thetaLMirrorStrand₁_openP : cyclicShiftMirrorThetaLStrand₁ = f'ᵐ ◁ cyclicShiftMirrorOpenP S S' R R' ≪⊗≫ [L1ᵐ in F's form] ▷ (a•_{S',R,Qᵐ} ⊙ hexRTgt S' R Qᵐ ⊙ tail) ≪⊗≫ L3 … L5`
  — L2ᵐ moved in front of L1ᵐ (one pinned interchange, coherence);
* `cyclicShiftMirrorThetaLStrand₂ R R' S S' : f'ᵐ ⊙ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R'` — that text with `cyclicShiftMirrorOpenP S S' R R'`
  replaced by the right-hand side of `cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex S S' R R'` verbatim; `thetaLMirrorStrand_eq₂ : cyclicShiftMirrorThetaLStrand₁ = cyclicShiftMirrorThetaLStrand₂`.
  L3 (the merge `S⁻¹_{S',Qᵐ,R}` with its two cancellations) stays verbatim: it is the Θ-side twin of Mᵐ's S5 trio, handled in the mirror of 6f.

Dictionary of this module: the strand is BB's mirror Region6eT7 text edited as CR edits his; `cyclicShiftOpenP S S' R R' ↦ cyclicShiftMirrorOpenP S S' R R'`
(SU2's B5ᵐ, in the form of BB's plan), its right-hand side `cyclicShiftFramedLast S S' R R' ≪≫ a ◁ blockStrandFramedToHex S R' R S' ▷ a ≪⊗≫ η⁻¹ ▷ _ ≪⊗≫ ε⁻¹ ▷ _ ↦
cyclicShiftMirrorFramedLast S S' R R' ≪≫ a• ◁ strandBlockFramedToHex S' R R' S ▷ a• ≪⊗≫ ε ▷ _ ≪⊗≫ η ▷ _`; the `calc` is the hom form of BB's own cells (the one
interchange `whisker_exchange L1F.hom (L2ᵐ.hom ▷ tail)` pinned as CR pins his); the `rw`s transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **6e₁₀ᵐ, step (i).** `Θᵐ_L'³₁` with L2ᵐ moved in front of L1ᵐ (disjoint factors: L1ᵐ acts on `f'ᵐ ⊙ a_{S',R,Qᵐ}`, L2ᵐ on
`b_{S',R⊗Qᵐ} ⊙ a_{R,Qᵐ,S'}`) and folded with `P'ᵐ`'s first letter `a_{S',R,Qᵐ}` into `cyclicShiftMirrorOpenP S S' R R'` (SU2's B5ᵐ at the Θ letters); one
pinned interchange, then coherence. -/
theorem thetaLMirrorStrand₁_openP (R R' S S' : B) :
    cyclicShiftMirrorThetaLStrand₁ R R' S S' =
      whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorOpenP S S' R R') ≪⊗≫
      -- L1ᵐ in node F's HalfR form (B3ᵐ), now whiskered by the opened `P'ᵐ`
    whiskerRightIso
      (whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
          whiskerLeftIso (blockBraidFront R' S S' R)
            (whiskerRightIso (blockBraidFramedToHalfR R' S S' R) (blockBraidBack R' S S' R)))
        (assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
        (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
      Iso.refl (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R))
      (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R)
      (whiskerRightIso (hexS S' (R' ⊗ S) R).symm
        (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
          assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit S' (R' ⊗ S) R).symm
        (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫
          (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ braid (S' ⊗ (R' ⊗ S)) R)
      (whiskerRightIso (assocCounit R S' (R' ⊗ S))
        ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (braidNat (braid S' (R' ⊗ S)) (𝟙 R)).symm
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S')
        (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _
 := by
  unfold cyclicShiftMirrorThetaLStrand₁ cyclicShiftMirrorOpenP
  generalize hL :
        (whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫ whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidFramedToHalfR R' S S' R) (blockBraidBack R' S S' R))) (assoc S' R (R' ⊗ S)) ≪⊗≫ whiskerRightIso (blockBraidFrontHalfRHead R' R S' S) (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫ Iso.refl (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R)) = L1F
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R') ⊗≫
        (L1F.hom ▷ ((braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S') ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≫
          (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) ◁ ((varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S))).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R) ◁ ((hexS S' (R' ⊗ S) R).inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (R' ⊗ S) R).inv ▷ (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ braid (S' ⊗ (R' ⊗ S)) R) ◁ ((assocCounit R S' (R' ⊗ S)).hom ▷ ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((braidNat (braid S' (R' ⊗ S)) (𝟙 R)).inv ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R) ◁ ((cyclicShiftMirrorKillThetaL R R' S S').hom ▷ (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        𝟙 (cyclicShiftMirrorMid S S' R R') := by
        bicategory
    _ = 𝟙 (braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R') ⊗≫
        ((braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S)) ◁ ((varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S))).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≫
          L1F.hom ▷ ((assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S)) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R) ◁ ((hexS S' (R' ⊗ S) R).inv ▷ (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((assocUnit S' (R' ⊗ S) R).inv ▷ (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ braid (S' ⊗ (R' ⊗ S)) R) ◁ ((assocCounit R S' (R' ⊗ S)).hom ▷ ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R)) ◁ ((braidNat (braid S' (R' ⊗ S)) (𝟙 R)).inv ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (assocInv (R' ⊗ S) S' R) ◁ ((cyclicShiftMirrorKillThetaL R R' S S').hom ▷ (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        𝟙 (cyclicShiftMirrorMid S S' R R') := by
        rw [← whisker_exchange L1F.hom ((varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S))).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))]
    _ = _ := by
        bicategory

/-- **6e₁₀ᵐ, step (ii).** `Θᵐ_L'³₂`: the text of `thetaLMirrorStrand₁_openP`'s right-hand side with `cyclicShiftMirrorOpenP S S' R R'` replaced by the right-hand
side of `cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex S S' R R'` (SU2's B5ᵐ at `(S, S', R, R')`) verbatim — `P'ᵐ` opened in node G's framing
(`cyclicShiftMirrorFramedLast S S' R R'`, `strandBlockFramedToHex S' R R' S`, the units `ε_{Zᵐ,R',S}`, `η_{S',R,Qᵐ}`). -/
def cyclicShiftMirrorThetaLStrand₂ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R' :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R))
        ((cyclicShiftMirrorFramedLast S S' R R' ≪≫
              whiskerLeftIso (assocInv (S' ⊗ R) R' S)
                (whiskerRightIso (strandBlockFramedToHex S' R R' S) (assocInv R R' (S ⊗ S')))) ≪⊗≫
            whiskerRightIso (assocCounit (S' ⊗ R) R' S)
              (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
            whiskerRightIso (assocUnit S' R (R' ⊗ S))
              (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
            Iso.refl (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
                 assocInv R R' (S ⊗ S'))) ≪⊗≫
      -- L1ᵐ in node F's HalfR form (B3ᵐ), now whiskered by the opened `P'ᵐ`
    whiskerRightIso
      (whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
          whiskerLeftIso (blockBraidFront R' S S' R)
            (whiskerRightIso (blockBraidFramedToHalfR R' S S' R) (blockBraidBack R' S S' R)))
        (assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
        (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
      Iso.refl (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R))
      (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R)
      (whiskerRightIso (hexS S' (R' ⊗ S) R).symm
        (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
          assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit S' (R' ⊗ S) R).symm
        (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫
          (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ braid (S' ⊗ (R' ⊗ S)) R)
      (whiskerRightIso (assocCounit R S' (R' ⊗ S))
        ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (braidNat (braid S' (R' ⊗ S)) (𝟙 R)).symm
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S')
        (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_L'³₁ = Θᵐ_L'³₂` (the interchange, then brick B5ᵐ at the Θ letters). -/
theorem thetaLMirrorStrand_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaLStrand₁ R R' S S' = cyclicShiftMirrorThetaLStrand₂ R R' S S' := by
  rw [thetaLMirrorStrand₁_openP]
  unfold cyclicShiftMirrorThetaLStrand₂
  rw [cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex]

end BraidedMonoidalBicategory
end Cattrace
