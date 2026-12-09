import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT4

/-!
# Region 6f, Θ-half, Stage 1, move S1.5Θ — the tail of `X_Θ`: `P`'s framing cancels

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D', the Θ-half; the role-swap of CS's S1.5,
Region6f2e). The tail of `X_Θ` is `(Θ_R'³₃)⁻¹ ≪≫ O₅Θ`. `Θ_R'³₃` (Region6eT12) begins with the head block `cyclicShiftFramedLast R R' S S' ≪≫
a ◁ blockStrandNestedFirst R S' S R' ▷ a ≪⊗≫ ε_(W,S',S)` (6e₈, Region5r's L2) whiskered by `g'`; inverted, it ends the Θ_R-part with
`ε⁻¹_(W,S',S) ; NestedFirst⁻¹ ; FramedLast⁻¹` on `P`, and `O₅Θ` then opens `P` by `FramedLast ; a ◁ blockStrandOpenNested ▷ a` (= `NestedFirst ≪⊗≫
blockStrandNestedRest`, Region6f2d). The pairs `FramedLast⁻¹ ; FramedLast` and `NestedFirst⁻¹ ; NestedFirst` are adjacent and cancel.

* `cyclicShiftThetaRRest₃ : (W₅ ⊙ g') ≅ Mid` — `Θ_R'³₃` after its head block (R4 in node F's HalfL form with BB's four units, the R5 trio, R6 at
  strand level, R7, R8); `thetaRStrand₃_split : Θ_R'³₃ = (head block ▷ g') ≪⊗≫ cyclicShiftThetaRRest₃` (`rfl`);
* `cyclicShiftMiddleTailΘ₁ : Mid ≅ Word₅Θ` — the tail after S1.5Θ: `(cyclicShiftThetaRRest₃)⁻¹`, then `ε⁻¹_(W,S',S) ▷ g'`, then
  `a ◁ blockStrandNestedRest R S' S R' ▷ a` on `P` (whiskered by `g'`), then `O₅Θ`'s opening of `g'`;
* `middleΘ_tail₁ : (Θ_R'³₃)⁻¹ ≪≫ O₅Θ = cyclicShiftMiddleTailΘ₁` (the two cancellations, coherence);
* `cyclicShiftMiddleΘ₄ := cyclicShiftMiddleHeadΘ₃ ≪≫ cyclicShiftMiddleTailΘ₁`, `middleΘ_eq₄ : cyclicShiftMiddleΘ₃ = cyclicShiftMiddleΘ₄` — `X_Θ`
  with no `O₅Θ` factor left.

Next (S1.4Θ, Region6fT6): in `cyclicShiftThetaRRest₃⁻¹` the g'-closing proper (`(blockBraidFramedIso ≪≫ Front' ◁ blockBraidFramedToHalfL ▷ Back')⁻¹`,
from B4's units form inverted) passes `ε⁻¹_(W,S',S)` and `blockStrandNestedRest` (two pinned interchanges) and cancels against `O₅Θ`'s opening.

Mirror (BB): the same move on the mirror middle.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θ_R'³₃` after its head block: R4 in node F's HalfL form (brick B4, BB's four units), the R5 trio, R6 at strand level (6e₁₂), R7, R8. -/
def cyclicShiftThetaRRest₃ (R R' S S' : B) :
    (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ≫ braid (R' ⊗ R) (S' ⊗ S) ≅ cyclicShiftMid S S' R R' :=
    -- R4 in node F's HalfL form (brick B4 solved for `cyclicShiftHexR4`), the four re-closed units staying in the word
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (
        (blockBraidFramedIso R' R S' S ≪≫
          whiskerLeftIso (blockBraidFront R' R S' S)
            (whiskerRightIso (blockBraidFramedToHalfL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' R (S' ⊗ S)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          Iso.refl ((assoc R' R (S' ⊗ S) ≫ hexSTgt R' R (S' ⊗ S)) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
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
    -- R6 at strand level
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (cyclicShiftThetaSlideVHex R R' S S').symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R7
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (cyclicShiftKillThetaR R R' S S')
        (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R8
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `Θ_R'³₃` is its head block (whiskered by `g'`) followed by the rest (a syntactic suffix). -/
theorem thetaRStrand₃_split (R R' S S' : B) :
    cyclicShiftThetaRStrand₃ R R' S S' =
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
      cyclicShiftThetaRRest₃ R R' S S' := rfl

/-- The tail of `X_Θ` after S1.5Θ: `(Θ_R'³₃)`'s rest inverted, `ε⁻¹_(W,S',S)`, `P` opened only through `blockStrandNestedRest` (in the frame), then
`O₅Θ`'s opening of `g'`. -/
def cyclicShiftMiddleTailΘ₁ (R R' S S' : B) :
    cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  (cyclicShiftThetaRRest₃ R R' S S').symm ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (assocCounit (R' ⊗ R) S' S).symm)
      (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerRightIso
      (whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandNestedRest R S' S R') (assoc (R' ⊗ R) S' S)))
      (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
      (blockBraidFramedIso R' R S' S ≪≫
        whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidOpenL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.5Θ: `cyclicShiftFramedLast R R' S S'⁻¹ ; cyclicShiftFramedLast` and `blockStrandNestedFirst⁻¹ ; blockStrandNestedFirst` cancel (adjacent). -/
theorem middleΘ_tail₁ (R R' S S' : B) :
    (cyclicShiftThetaRStrand₃ R R' S S').symm ≪≫ cyclicShiftOpen₅Θ R R' S S' = cyclicShiftMiddleTailΘ₁ R R' S S' := by
  have hpairs : (assoc R S' (S ⊗ R') ◁ ((blockStrandNestedFirst R S' S R').inv ▷ assoc (R' ⊗ R) S' S) ≫
        ((cyclicShiftFramedLast R R' S S').inv ≫ (cyclicShiftFramedLast R R' S S').hom) ≫
        assoc R S' (S ⊗ R') ◁ ((blockStrandNestedFirst R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) = 𝟙 _ := by
    rw [Iso.inv_hom_id, Category.id_comp, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  rw [thetaRStrand₃_split]
  unfold cyclicShiftOpen₅Θ cyclicShiftMiddleTailΘ₁
  rw [blockStrandOpenNested_eq_nestedFirst]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftMid S S' R R') ⊗≫ (cyclicShiftThetaRRest₃ R R' S S').inv ⊗≫
        ((assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ (assocCounit (R' ⊗ R) S' S).inv) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        ((assoc R S' (S ⊗ R') ◁ ((blockStrandNestedFirst R S' S R').inv ▷ assoc (R' ⊗ R) S' S) ≫ ((cyclicShiftFramedLast R R' S S').inv ≫ (cyclicShiftFramedLast R R' S S').hom) ≫
            assoc R S' (S ⊗ R') ◁ ((blockStrandNestedFirst R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        (assoc R S' (S ⊗ R') ◁ ((blockStrandNestedRest R S' S R').hom ▷ assoc (R' ⊗ R) S' S)) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ ((blockBraidFramedIso R' R S' S).hom ≫ blockBraidFront R' R S' S ◁ ((blockBraidOpenL R' R S' S).hom ▷ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (cyclicShiftOpenWord₅Θ R R' S S') := by
        bicategory
    _ = _ := by
        rw [hpairs, id_whiskerRight]
        bicategory

/-- `X_Θ` after S1.5Θ: no `O₅Θ` factor left. -/
def cyclicShiftMiddleΘ₄ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₃ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₁ R R' S S'

/-- `X_Θ³ = X_Θ⁴`. -/
theorem middleΘ_eq₄ (R R' S S' : B) : cyclicShiftMiddleΘ₃ R R' S S' = cyclicShiftMiddleΘ₄ R R' S S' := by
  unfold cyclicShiftMiddleΘ₃ cyclicShiftMiddleΘ₄
  rw [← middleΘ_tail₁]

end BraidedMonoidalBicategory
end Cattrace
