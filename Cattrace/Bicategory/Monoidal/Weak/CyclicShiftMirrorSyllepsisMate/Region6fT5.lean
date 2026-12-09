import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT4

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 1, move S1.5Θᵐ — the tail of `Xᵐ_Θ`: `Pᵐ`'s framing cancels

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT5` (md5 75adc01e; generator `gen_region6fT5_mirror.py`; the role-swap of the mirror Region6f2e).
The tail of `Xᵐ_Θ` is `(Θᵐ_R'³₃)⁻¹ ≪≫ O₅Θᵐ`. `Θᵐ_R'³₃` (the mirror Region6eT12) begins with the head block `cyclicShiftMirrorFramedLast R R' S S' ≪≫
a• ◁ strandBlockNestedFirst R' S S' R ▷ a• ≪⊗≫ η⁻¹_{S,S',Wᵐ}` (6e₈ᵐ, the mirror Region5r's L2ᵐ) whiskered by `g'ᵐ`; inverted, it ends the Θᵐ_R-part with
`η_{S,S',Wᵐ} ; NestedFirst⁻¹ ; FramedLastᵐ⁻¹` on `Pᵐ`, and `O₅Θᵐ` then opens `Pᵐ` by `FramedLastᵐ ; a• ◁ strandBlockOpenNested ▷ a•` (= `NestedFirst ≪⊗≫
strandBlockNestedRest`, the mirror Region6f2d). The pairs `FramedLastᵐ⁻¹ ; FramedLastᵐ` and `NestedFirst⁻¹ ; NestedFirst` are adjacent and cancel.

* `cyclicShiftMirrorThetaRRest₃ : (W₅ᵐ ⊙ g'ᵐ) ≅ Midᵐ` — `Θᵐ_R'³₃` after its head block (S4 in node F's HalfR form, BB's B4ᵐ with its two mate cells; the S5 trio;
  S6 at strand level; S7; S8), BB's own text; `thetaRMirrorStrand₃_split : Θᵐ_R'³₃ = (head block ▷ g'ᵐ) ≪⊗≫ cyclicShiftMirrorThetaRRest₃` (`rfl`);
* `cyclicShiftMirrorMiddleTailΘ₁ : Midᵐ ≅ Word₅Θᵐ` — the tail after S1.5Θᵐ: `(cyclicShiftMirrorThetaRRest₃)⁻¹`, then `η_{S,S',Wᵐ} ▷ g'ᵐ`, then
  `a• ◁ strandBlockNestedRest R' S S' R ▷ a•` on `Pᵐ` (whiskered by `g'ᵐ`), then `O₅Θᵐ`'s opening of `g'ᵐ`;
* `middleThetaMirror_tail₁ : (Θᵐ_R'³₃)⁻¹ ≪≫ O₅Θᵐ = cyclicShiftMirrorMiddleTailΘ₁` (the two cancellations, coherence);
* `cyclicShiftMirrorMiddleΘ₄ := cyclicShiftMirrorMiddleHeadΘ₃ ≪≫ cyclicShiftMirrorMiddleTailΘ₁`, `middleThetaMirror_eq₄ : cyclicShiftMirrorMiddleΘ₃ = cyclicShiftMirrorMiddleΘ₄` —
  `Xᵐ_Θ` with no `O₅Θᵐ` factor left.

Dictionary of this module: the Θ-R atoms — the chain prefix `a_{R,S',Q} ⊙ (R ⊗ a•_{S',S,R'}) ⊙ (R ⊗ b_{V,R'}) ⊙ a•_{R,R',V} ⊙ (b_{R,R'} ⊗ V) ↦ a•_{Qᵐ,S',R} ⊙ (a_{R',S,S'} ⊗ R) ⊙
(b_{R',Vᵐ} ⊗ R) ⊙ a_{Vᵐ,R',R} ⊙ (Vᵐ ⊗ b_{R',R})`, `ε_{W,S',S} ↦ η⁻¹_{S,S',Wᵐ}`; G′ `blockStrand* R S' S R' ↦` G `strandBlock* R' S S' R` (BB's G twins of the mirror Region6f2d);
g'ᵐ opened RIGHT-first: CR's L-forms at `(R', R, S', S)` ↦ R-forms at `(S, S', R, R')`. The Rest is BB's own text; the tactic lines transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ_R'³₃` after its head block: S4 in node F's HalfR form (brick B4ᵐ: `varSrcLast η_{R,R',Vᵐ}` with the two mate frame cells), the S5 trio, S6 at strand
level (6e₁₂ᵐ), S7, S8 — the suffix of BB's `cyclicShiftMirrorThetaRStrand₃`. -/
def cyclicShiftMirrorThetaRRest₃ (R R' S S' : B) :
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ≫ braid (S ⊗ S') (R ⊗ R') ≅ cyclicShiftMirrorMid S S' R R' :=
    -- S4 in node F's HalfR form (brick B4ᵐ: the chain cell as `varSrcLast η_{R,R',Vᵐ}` of F's opening with the two mate frame cells)
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
      (varSrcLast (assocUnit R R' (S ⊗ S'))
        (whiskerRightIso (blockBraidFramedIso S S' R R' ≪≫
            whiskerLeftIso (blockBraidFront S S' R R')
              (whiskerRightIso (blockBraidFramedToHalfR S S' R R') (blockBraidBack S S' R R')))
          (assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfRHead S R' R S')
          (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') (blockBraidHalfRBackTail S R' R S') ≪⊗≫
        Iso.refl (assocInv (S ⊗ S') R R' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R')))) ≪⊗≫
    -- S5: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R)
      (whiskerRightIso (hexS (S ⊗ S') R' R).symm
        (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S5: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit (S ⊗ S') R' R).symm
        (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        braid ((S ⊗ S') ⊗ R') R)
      (whiskerRightIso (assocCounit R (S ⊗ S') R')
        ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S6 at strand level
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorThetaSlideVHex R R' S S').symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S7
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorKillThetaR R R' S S')
        (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S8
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_R'³₃` is its head block (whiskered by `g'ᵐ`) followed by the rest (a syntactic suffix). -/
theorem thetaRMirrorStrand₃_split (R R' S S' : B) :
    cyclicShiftMirrorThetaRStrand₃ R R' S S' =
      whiskerRightIso
    (cyclicShiftMirrorFramedLast R R' S S' ≪≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R)
        (whiskerRightIso (strandBlockNestedFirst R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
          assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
        (assocUnit S S' (R ⊗ R')).symm ≪⊗≫
      Iso.refl (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫
        (𝟙 (S ⊗ S') ⊗ₘ braid R' R)))
    (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
      cyclicShiftMirrorThetaRRest₃ R R' S S' := rfl

/-- The tail of `Xᵐ_Θ` after S1.5Θᵐ: `(Θᵐ_R'³₃)`'s rest inverted, `η_{S,S',Wᵐ}`, `Pᵐ` opened only through `strandBlockNestedRest` (in the frame), then
`O₅Θᵐ`'s opening of `g'ᵐ`. -/
def cyclicShiftMirrorMiddleTailΘ₁ (R R' S S' : B) :
    cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  (cyclicShiftMirrorThetaRRest₃ R R' S S').symm ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (assocUnit S S' (R ⊗ R')))
      (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockNestedRest R' S S' R) (assocInv S S' (R ⊗ R'))))
      (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
      (blockBraidFramedIso S S' R R' ≪≫
        whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidOpenR S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.5Θᵐ: `cyclicShiftMirrorFramedLast R R' S S'⁻¹ ; cyclicShiftMirrorFramedLast` and `strandBlockNestedFirst⁻¹ ; strandBlockNestedFirst` cancel (adjacent). -/
theorem middleThetaMirror_tail₁ (R R' S S' : B) :
    (cyclicShiftMirrorThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftMirrorOpen₅Θ R R' S S' = cyclicShiftMirrorMiddleTailΘ₁ R R' S S' := by
  have hpairs : (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedFirst R' S S' R).inv ▷ assocInv S S' (R ⊗ R')) ≫
        ((cyclicShiftMirrorFramedLast R R' S S').inv ≫ (cyclicShiftMirrorFramedLast R R' S S').hom) ≫
        assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedFirst R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) = 𝟙 _ := by
    rw [Iso.inv_hom_id, Category.id_comp, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  rw [thetaRMirrorStrand₃_split]
  unfold cyclicShiftMirrorOpen₅Θ cyclicShiftMirrorMiddleTailΘ₁
  rw [strandBlockOpenNested_eq_nestedFirst]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMirrorMid S S' R R') ⊗≫ (cyclicShiftMirrorThetaRRest₃ R R' S S').inv ⊗≫
        ((assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ (assocUnit S S' (R ⊗ R')).hom) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        ((assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedFirst R' S S' R).inv ▷ assocInv S S' (R ⊗ R')) ≫ ((cyclicShiftMirrorFramedLast R R' S S').inv ≫ (cyclicShiftMirrorFramedLast R R' S S').hom) ≫
            assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedFirst R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
        (assocInv (R' ⊗ S) S' R ◁ ((strandBlockNestedRest R' S S' R).hom ▷ assocInv S S' (R ⊗ R'))) ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ ((blockBraidFramedIso S S' R R').hom ≫ blockBraidFront S S' R R' ◁ ((blockBraidOpenR S S' R R').hom ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hpairs, id_whiskerRight]
        bicategory

/-- `Xᵐ_Θ` after S1.5Θ: no `O₅Θᵐ` factor left. -/
def cyclicShiftMirrorMiddleΘ₄ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₃ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₁ R R' S S'

/-- `Xᵐ_Θ³ = Xᵐ_Θ⁴`. -/
theorem middleThetaMirror_eq₄ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₃ R R' S S' = cyclicShiftMirrorMiddleΘ₄ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₃ cyclicShiftMirrorMiddleΘ₄
  rw [← middleThetaMirror_tail₁]

end BraidedMonoidalBicategory
end Cattrace
