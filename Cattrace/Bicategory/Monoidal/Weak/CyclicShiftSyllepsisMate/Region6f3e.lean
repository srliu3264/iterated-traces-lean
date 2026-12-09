import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBp

/-!
# Region 6f₃e: the M-half, Stage 2, P2.3a — slide_W's letter preparation exposed and brought next to `P'`'s re-closing; PB's LHS `cyclicShiftPBLHS`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D''''). In `Y_M` the `P'`-cells begin with
`blockStrandNestedRest⁻¹` (R5⁻¹, R4⁻¹ = `(tensorLeftIso₃₃ S (hexS R' R S'))⁻¹`, R3⁻¹ = `pentRev S S' R' R`, R2⁻¹), then `Λ_R`'s core₄RestPre: thirteen
cells on the letters AFTER `(S ⊗ a•_{R',R,S'}) ⊙ (S ⊗ b_{W,S'})` (`cyclicShiftRCoreSuffix`), then the fused slide of `S`, whose first four cells — the fusion,
`(tlWhisk S μ_W)⁻¹`, the unfusion, `tlWhisk S (hexS R' R S')` — prepare exactly those two letters (`cyclicShiftSlideWPrep`). One generic interchange
(`squarePaste_whiskerRight_trans`) separates the preparation from the slide of `S ⊗ a_{S',R',R}` inside `cyclicShiftSlideWHex`; one iso-level interchange
(`whiskerIso_exchange_left_right`) moves it past the thirteen cells to sit right after `blockStrandNestedRest⁻¹`: together they are PB's LHS
`cyclicShiftPBLHS` (RB's brick `pbLHS_eq_frame`, DESIGN57 §7.5.D'''': frame-only, the hexagon pair cancelling inside).

* `cyclicShiftSlideWPrep₀`, `cyclicShiftSlideWPrep`, `cyclicShiftSlideWHexRest`, `slideWHex_eq_prep`;
* `cyclicShiftSlideWStrand₂Rest`, `slideWStrand₂Pre_split`; `cyclicShiftRCoreSuffix`, `lambdaRCore₄RestPre_regroup`;
* `cyclicShiftPBLHS` (PB's LHS), `cyclicShiftPPart₂`, `cyclicShiftMiddleM₁₂ : Word₀ ≅ Word₅`, `middleM_eq₁₂ : cyclicShiftMiddleM₁₁ = cyclicShiftMiddleM₁₂` — PROVED.

Mirror (BB) / Θ-half (CR): the same split and interchange at the mirrored / Θ letters (Θ: pairs 4 and 5 of §7.5.D''Θ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_W's letter preparation on the fused letter: `(tlWhisk S μ_W)⁻¹`, the unfusion, `tlWhisk S (hexS R' R S')` — from `S ⊗ (a•_{R',R,S'} ⊙ b_{W,S'})` to
`(S ⊗ hexSTgt R' R S') ⊙ (S ⊗ a_{S',R',R})`. -/
def cyclicShiftSlideWPrep₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (assocInv R' R S' ≫ braid (R' ⊗ R) S')) ≅ (𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) :=
  (tlWhisk S (cyclicShiftSlideWLetter R R' S')).symm ≪≫
    (tensorLeftComp S (hexSSrc R' R S') (assoc S' R' R)).symm ≪≫
    whiskerRightIso (tlWhisk S (hexS R' R S')) (𝟙 S ⊗ₘ assoc S' R' R)

/-- slide_W's letter preparation with the fusion in front: from `(S ⊗ a•_{R',R,S'}) ⊙ (S ⊗ b_{W,S'})` — `NFT`'s first two letters — to
`(S ⊗ hexSTgt R' R S') ⊙ (S ⊗ a_{S',R',R})`. The partner of `blockStrandNestedRest⁻¹`'s `(tensorLeftIso₃₃ S (hexS R' R S'))⁻¹` (PB). -/
def cyclicShiftSlideWPrep (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≅ (𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) :=
  tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S') ≪≫ cyclicShiftSlideWPrep₀ R R' S S'

/-- `cyclicShiftSlideWHex` after the preparation: the slides of the letters of `S ⊗ hexSTgt R' R S'` (with their unfusions) and of `S ⊗ a_{S',R',R}` across `S`,
the fusions, `(trWhisk (hexS R' R S') S)⁻¹`, `trWhisk μ_W S` — the same cells as in `cyclicShiftSlideWHex`. -/
def cyclicShiftSlideWHexRest (R R' S S' : B) :
    ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ braid S (S' ⊗ (R' ⊗ R)) ≅ braid S (R' ⊗ (R ⊗ S')) ≫ ((assocInv R' R S' ≫ braid (R' ⊗ R) S') ⊗ₘ 𝟙 S) :=
  squarePaste
      (          (whiskerRightIso (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).symm (braid S ((S' ⊗ R') ⊗ R)) ≪≫
            squarePaste (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S'))
              (whiskerRightIso (tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).symm (braid S ((S' ⊗ R') ⊗ R)) ≪≫
                squarePaste (braidNat (𝟙 S) (assocInv R' S' R)) (braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)) ≪≫
                whiskerLeftIso (braid S (R' ⊗ (S' ⊗ R))) (tensorRightComp (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S)) ≪≫
            whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R)) S)) ≪≫
          whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (trWhisk (hexS R' R S') S).symm)
      (braidNat (𝟙 S) (assoc S' R' R)) ≪≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (hexSSrc R' R S') (assoc S' R' R) S) ≪≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (trWhisk (cyclicShiftSlideWLetter R R' S') S)

set_option maxHeartbeats 1000000 in
/-- slide_W's hex form is the preparation (whiskered by the braid) followed by the rest: one interchange of `tlWhisk S (hexS R' R S')` with the slide of
`S ⊗ a_{S',R',R}` (`squarePaste_whiskerRight_trans`), then coherence. -/
theorem slideWHex_eq_prep (R R' S S' : B) :
    cyclicShiftSlideWHex R R' S S' = whiskerRightIso (cyclicShiftSlideWPrep₀ R R' S S') (braid S (S' ⊗ (R' ⊗ R))) ≪≫ cyclicShiftSlideWHexRest R R' S S' := by
  unfold cyclicShiftSlideWHex
  rw [squarePaste_whiskerRight_trans]
  ext
  simp only [cyclicShiftSlideWPrep₀, cyclicShiftSlideWHexRest, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The strand tail's pre-part after slide_W's preparation. -/
def cyclicShiftSlideWStrand₂Rest (R R' S S' : B) :
    (((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ braid S (S' ⊗ (R' ⊗ R))) ≫ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (cyclicShiftSlideWHexRest R R' S S' ≪⊗≫ whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm)
      (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftSlideWStrand₂Pre` is slide_W's preparation (with its fusion) followed by the rest (`slideWHex_eq_prep`; regrouping). -/
theorem slideWStrand₂Pre_split (R R' S S' : B) :
    cyclicShiftSlideWStrand₂Pre R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftSlideWPrep R R' S S') (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫ cyclicShiftSlideWStrand₂Rest R R' S S' := by
  unfold cyclicShiftSlideWStrand₂Pre cyclicShiftSlideWStrand₂Rest cyclicShiftSlideWPrep
  rw [slideWHex_eq_prep]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Λ_R`'s core₄RestPre without its last cell (the fused slide) and without the common left whisker `(S ⊗ a•_{R',R,S'}) ⊙ (S ⊗ b_{W,S'})`, which its
thirteen cells do not touch: the units, `KitR²`, the `hexR S R' R` kit, `hexR⁻¹_{S,S',W}`, `ε_{S,S',W}`, `η⁻¹_{S',W,S}` — from
`a•_{S,S',W} ⊙ (b_{S,S'} ⊗ W) ⊙ a•_{V,R',R} ⊙ a_{V,R',R}` to `b_{S,S'⊗W} ⊙ a_{S',W,S} ⊙ (S' ⊗ b_{W,S}) ⊙ a•_{S',S,W}`. -/
def cyclicShiftRCoreSuffix (R R' S S' : B) :
    (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅ braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (syllepsisHexRStrandsW S' S R' R).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' R S)).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR S R' R)).symm (((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R' R S).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (assocCounit S' (R' ⊗ R) S).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R)) (whiskerRightIso (hexR S S' (R' ⊗ R)).symm
        (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    (whiskerRightIso (assocCounit S S' (R' ⊗ R))
        (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫
          assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (braid S (S' ⊗ (R' ⊗ R))) (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `Λ_R`'s core₄RestPre regrouped: the thirteen cells under the whisker, then slide_W's preparation, then the rest of the fused slide
(`slideWStrand₂Pre_split`; coherence). -/
theorem lambdaRCore₄RestPre_regroup (R R' S S' : B) :
    cyclicShiftLambdaRCore₄RestPre R R' S S' =
      Iso.refl _ ≪⊗≫
        (whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) (cyclicShiftRCoreSuffix R R' S S') ≪≫ whiskerRightIso (cyclicShiftSlideWPrep R R' S S') (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
        cyclicShiftSlideWStrand₂Rest R R' S S' ≪⊗≫ Iso.refl _ := by
  unfold cyclicShiftLambdaRCore₄RestPre cyclicShiftRCoreSuffix
  rw [slideWStrand₂Pre_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- PB's LHS: `P'`'s second-stage re-closing `blockStrandNestedRest⁻¹` followed by slide_W's preparation — from `blockStrandWord S R' R S'` to
`(S ⊗ hexSTgt R' R S') ⊙ (S ⊗ a_{S',R',R}) ⊙ a•_{S,S',W} ⊙ (b_{S,S'} ⊗ W) ⊙ a•_{V,R',R}`. RB's brick `pbLHS_eq_frame` says it is a frame cell
(DESIGN57 §7.5.D''''): R5⁻¹, the fusion, the pentRev variation, R2⁻¹; the `hexS R' R S'` pair cancels inside. -/
def cyclicShiftPBLHS (R R' S S' : B) :
    blockStrandWord S R' R S' ≅ ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  (blockStrandNestedRest S R' R S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftSlideWPrep R R' S S') (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫ Iso.refl _

/-- The `P'`-cells of `Y_M` after PB's LHS: the thirteen cells of `Λ_R`'s core₄RestPre under the prepared letters, the rest of the fused slide, B2's frame cells
inverted. -/
def cyclicShiftPPart₂ (R R' S S' : B) :
    (((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (cyclicShiftRCoreSuffix R R' S S') ≪⊗≫ cyclicShiftSlideWStrand₂Rest R R' S S' ≪⊗≫
    cyclicShiftGFrame₁ R R' S S' ≪⊗≫ cyclicShiftGFrame₂ R R' S S' ≪⊗≫ Iso.refl _

/-- `M₁₂`: `M₁₁` with PB's LHS `cyclicShiftPBLHS` as one cell, the rest of the `P'`-cells after it. -/
def cyclicShiftMiddleM₁₂ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPBLHS R R' S S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFPartKZ R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide₅ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.3a: `cyclicShiftMiddleM₁₁ = cyclicShiftMiddleM₁₂` (`lambdaRCore₄RestPre_regroup`, one iso-level interchange, coherence). -/
theorem middleM_eq₁₂ (R R' S S' : B) : cyclicShiftMiddleM₁₁ R R' S S' = cyclicShiftMiddleM₁₂ R R' S S' := by
  unfold cyclicShiftMiddleM₁₁ cyclicShiftMiddleM₁₂ cyclicShiftPPart cyclicShiftPPart₂ cyclicShiftPBLHS
  rw [lambdaRCore₄RestPre_regroup, whiskerIso_exchange_left_right]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
