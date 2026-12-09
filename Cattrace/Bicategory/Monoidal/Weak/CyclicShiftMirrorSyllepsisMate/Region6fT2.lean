import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT1

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 1, move S1.1Θᵐ — the head of `Xᵐ_Θ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT2` (md5 3ef07a3a; generator `gen_region6fT2_mirror.py`; the role-swap of the mirror Region6f2b).
In `Xᵐ_Θ = O₀Θᵐ⁻¹ ≪≫ Θᵐ_L'³₃ ≪≫ (Θᵐ_R'³₃)⁻¹ ≪≫ O₅Θᵐ` (`middleThetaMirror_eq_chain`), `O₀Θᵐ⁻¹` re-closes `P'ᵐ` (to `cyclicShiftMirror S S' R R'`, through
`strandBlockOpenAssoc⁻¹` and `cyclicShiftMirrorFramedLast⁻¹`) and then `f'ᵐ` (`blockBraidOpenR⁻¹`, `blockBraidFramedIso⁻¹`), while `Θᵐ_L'³₃` starts with
`f'ᵐ ◁ (cyclicShiftMirrorFramedLast S S' R R' ≪≫ …)` (brick B5ᵐ at the Θ letters, the mirror Region6eT10). The f'ᵐ-re-closing (on the factor `f'ᵐ`) and
`FramedLastᵐ` (on `P'ᵐ`) act on disjoint factors: one interchange, and `FramedLastᵐ⁻¹ ; FramedLastᵐ` cancels.

* `cyclicShiftMirrorThetaLRest : (f'ᵐ ⊙ a_{S',R,Qᵐ}) ⊙ (a•_{S',R,Qᵐ} ⊙ hexRTgt S' R Qᵐ ⊙ (R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',Vᵐ}) ≅ Midᵐ` — `Θᵐ_L'³₃` after its first cell
  (B3ᵐ's form of `f'ᵐ`'s opening, L3, L4 at strand level, L5), the suffix of BB's landed `cyclicShiftMirrorThetaLStrand₃` verbatim;
  `thetaLMirrorStrand₃_split : Θᵐ_L'³₃ = f'ᵐ ◁ (B5ᵐ block) ≪⊗≫ cyclicShiftMirrorThetaLRest` (`rfl`);
* `cyclicShiftMirrorMiddleHeadΘ₁ : Word₀Θᵐ ≅ Midᵐ` — `P'ᵐ` re-closed only to `strandBlockFramed` (inside `FramedLastᵐ`'s frame, `strandBlockOpenAssoc⁻¹`),
  `f'ᵐ` re-closed, then `Θᵐ_L'³₃` from the `strandBlockFramedToHex` cell on;
* `middleThetaMirror_head₁ : O₀Θᵐ⁻¹ ≪≫ Θᵐ_L'³₃ = cyclicShiftMirrorMiddleHeadΘ₁` (`whisker_exchange`, `whiskerLeft_inv_hom`, coherence);
* `cyclicShiftMirrorMiddleΘ₁ := cyclicShiftMirrorMiddleHeadΘ₁ ≪≫ (Θᵐ_R'³₃)⁻¹ ≪≫ O₅Θᵐ`, `middleThetaMirror_eq₁ : cyclicShiftMirrorMiddleΘ = cyclicShiftMirrorMiddleΘ₁`.

Dictionary of this module: on the Θ side the mirror opens `f'ᵐ` RIGHT-first — CR's node-F L-forms at `(R, S', S, R')` (`OpenL`, `WordL`, `FramedToHalfL`,
B3's `blockBraidFrontHalfLHead/HalfLBackTail R R' S S'`) ↦ R-forms at `(R', S, S', R)` (`OpenR`, `WordR`, `FramedToHalfR`, B3ᵐ's `blockBraidFrontHalfRHead/HalfRBackTail
R' R S' S`: CR's own B1-pattern cells, so the exchange needs NO package here); G′ `blockStrand* S R' R S'` ↦ G `strandBlock* S' R R' S`; B6 = B5 at the Θ letters ↦ B5ᵐ
at the Θ letters (`assoc S R' Z ↦ assocInv Zᵐ R' S`, `η⁻¹_{S,R',Z} ↦ ε_{Zᵐ,R',S}`, `ε⁻¹_{Q,R,S'} ↦ η_{S',R,Qᵐ}`, `hexSTgt Q R S' ↦ hexRTgt S' R Qᵐ`). The Rest is BB's own
text, not the image of CR's; the pinned interchange and the tactic lines transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ_L'³₃` after its first cell: `f'ᵐ` in node F's HalfR form (brick B3ᵐ), L3, L4 at strand level (6e₁₁ᵐ), L5 — the suffix of BB's `cyclicShiftMirrorThetaLStrand₃`. -/
def cyclicShiftMirrorThetaLRest (R R' S S' : B) :
    (braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S)) ≫
        (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅
      cyclicShiftMirrorMid S S' R R' :=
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
    -- L4 at strand level
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorThetaSlideQHex R R' S S').symm
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S')
        (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_L'³₃` is the B5ᵐ block (at the Θ letters) followed by the rest (a syntactic suffix). -/
theorem thetaLMirrorStrand₃_split (R R' S S' : B) :
    cyclicShiftMirrorThetaLStrand₃ R R' S S' =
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
      cyclicShiftMirrorThetaLRest R R' S S' := rfl

/-- The head of `Xᵐ_Θ` after S1.1Θᵐ: `P'ᵐ` re-closed (inside `FramedLastᵐ`'s frame) to `strandBlockFramed`, then `f'ᵐ` re-closed, then `Θᵐ_L'³₃` from the
`strandBlockFramedToHex` cell on. -/
def cyclicShiftMirrorMiddleHeadΘ₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockOpenAssoc S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
        whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidOpenR R' S S' R) (blockBraidBack R' S S' R))).symm
      (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R))
        (whiskerLeftIso (assocInv (S' ⊗ R) R' S)
              (whiskerRightIso (strandBlockFramedToHex S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
          whiskerRightIso (assocCounit (S' ⊗ R) R' S)
            (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
          whiskerRightIso (assocUnit S' R (R' ⊗ S))
            (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
          Iso.refl (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
            assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest R R' S S'

set_option maxHeartbeats 1000000 in
/-- S1.1Θᵐ: one interchange (the f'ᵐ-re-closing, on the factor `f'ᵐ`, past `f'ᵐ ◁ FramedLastᵐ`, on `P'ᵐ`), then `FramedLastᵐ⁻¹ ; FramedLastᵐ` cancels. -/
theorem middleThetaMirror_head₁ (R R' S S' : B) :
    (cyclicShiftMirrorOpen₀Θ R R' S S').symm ≪≫ cyclicShiftMirrorThetaLStrand₃ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₁ R R' S S' := by
  rw [thetaLMirrorStrand₃_split]
  unfold cyclicShiftMirrorOpen₀Θ cyclicShiftMirrorMiddleHeadΘ₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeft_comp]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁
          (assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        (((blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁ (cyclicShiftMirrorFramedLast S S' R R').inv ≫
            (blockBraidFront R' S S' R ◁ (blockBraidOpenR R' S S' R).inv ▷ blockBraidBack R' S S' R ≫ (blockBraidFramedIso R' S S' R).inv) ▷
              cyclicShiftMirror S S' R R') ≫
          braid (R' ⊗ S) (S' ⊗ R) ◁ (cyclicShiftMirrorFramedLast S S' R R').hom) ⊗≫
        braid (R' ⊗ S) (S' ⊗ R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockFramedToHex S' R R' S).hom ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        braid (R' ⊗ S) (S' ⊗ R) ◁
          ((assocCounit (S' ⊗ R) R' S).hom ▷ (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        braid (R' ⊗ S) (S' ⊗ R) ◁
          ((assocUnit S' R (R' ⊗ S)).hom ▷ (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (cyclicShiftMirrorThetaLRest R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀Θ R R' S S') ⊗≫
        (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R) ◁
          (assocInv (S' ⊗ R) R' S ◁ ((strandBlockOpenAssoc S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        (((blockBraidFront R' S S' R ◁ (blockBraidOpenR R' S S' R).inv ▷ blockBraidBack R' S S' R ≫ (blockBraidFramedIso R' S S' R).inv) ▷
              (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≫
            braid (R' ⊗ S) (S' ⊗ R) ◁ (cyclicShiftMirrorFramedLast S S' R R').inv) ≫
          braid (R' ⊗ S) (S' ⊗ R) ◁ (cyclicShiftMirrorFramedLast S S' R R').hom) ⊗≫
        braid (R' ⊗ S) (S' ⊗ R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockFramedToHex S' R R' S).hom ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        braid (R' ⊗ S) (S' ⊗ R) ◁
          ((assocCounit (S' ⊗ R) R' S).hom ▷ (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        braid (R' ⊗ S) (S' ⊗ R) ◁
          ((assocUnit S' R (R' ⊗ S)).hom ▷ (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (cyclicShiftMirrorThetaLRest R R' S S').hom ⊗≫ 𝟙 (cyclicShiftMirrorMid S S' R R') := by
        rw [whisker_exchange
          (blockBraidFront R' S S' R ◁ (blockBraidOpenR R' S S' R).inv ▷ blockBraidBack R' S S' R ≫ (blockBraidFramedIso R' S S' R).inv)
          (cyclicShiftMirrorFramedLast S S' R R').inv]
    _ = _ := by
        simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
        bicategory

/-- `Xᵐ_Θ` after S1.1Θ. -/
def cyclicShiftMirrorMiddleΘ₁ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₁ R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftMirrorOpen₅Θ R R' S S'

/-- `Xᵐ_Θ = Xᵐ_Θ¹`. -/
theorem middleThetaMirror_eq₁ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ R R' S S' = cyclicShiftMirrorMiddleΘ₁ R R' S S' := by
  rw [middleThetaMirror_eq_chain]
  unfold cyclicShiftMirrorThetaStrand₃ cyclicShiftMirrorMiddleΘ₁
  rw [← middleThetaMirror_head₁]
  simp only [Iso.trans_assoc]

end BraidedMonoidalBicategory
end Cattrace
