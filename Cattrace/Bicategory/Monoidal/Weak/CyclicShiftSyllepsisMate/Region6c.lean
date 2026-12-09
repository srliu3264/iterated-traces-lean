import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6c0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5wR2

/-!
# Region 6c of the lower mate identity: `Λ_R¹ = Λ_R²`, `Λ_L¹ = Λ_L²` — the two remaining block syllepses of `M₂` at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.3, §7.3.1). Letters as in Region6a/6b
(`Z = R ⊗ S'`, `W = R' ⊗ R`, `V = S' ⊗ S`, `prefix₄`, `P_rest`). After Regions 6a/6b, `M₂ = (f' ◁ Λ_R¹) ; a°⁻¹ ; (Λ_L¹ ▷ g')` contains exactly two block
syllepses: `(S' ⊗ ν_{S,W})⁻¹ = (whiskerLeftEquivCounit S' (syllepsis S (R' ⊗ R))).inv` in `KitR¹` and the kill `ν_{Z,S} ⊗ R' = whiskerRightEquivCounit
(syllepsis (R ⊗ S') S) R'` ending `Λ_L¹`. Both are written at strand level here, by the bridges of Region6c0 (left) and CR's Region5wR2 (right) and
the whiskered kit identities of SW (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitFormsWhisker`, left) and CR (Region5wR, right):

* R side. `syllepsisHexRBundleW_inv (W X Y Z)`: SW's `syllepsis_hexR_counit_form_whiskerLeft` solved for `Bundle⁻¹` (strand twists inserted by
  `(syllepsisHexRStrandsW W X Y Z)⁻¹`, then the two closings `(tensorLeftIso₃₃ W (hexS Y Z X))⁻¹`, `(tensorLeftIso₃₃ W (hexR X Y Z))⁻¹`).
  `cyclicShiftKitRStrand` (= `KitR²`): `KitR¹` with its twist replaced by `η, δ⁻¹, Strands⁻¹, the two closings, δ, δ, ε₁'` (the bridge
  `whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW S' S R' R`, Region6c0) and then `ε⁻¹_{S',W,S}` as before.
  `cyclicShiftLambdaRStrand := Head_R ≪⊗≫ KitR² ≪⊗≫ Tail¹` (= `Λ_R²`); `lambdaR_eq_strand : cyclicShiftLambdaRSlide = cyclicShiftLambdaRStrand` — PROVED.
* L side. `syllepsisHexSBundleWR_inv (X Y Z W)`: CR's `syllepsis_hexS_counit_form_whiskerRight` solved for `Bundle⁻¹`.
  `cyclicShiftKillLStrand : (b_{Z,S} ⊗ R') ⊙ (b_{S,Z} ⊗ R') ≅ 𝟙`: the kill at strand level — frames `ε₁'⁻¹`, `δ⁻¹`, `δ⁻¹`, the openings
  `S_{R,S',S} ⊗ R'` of f''s `[Z×S]` and `R_{S,R,S'} ⊗ R'` of `[S×Z]` (`tensorRightIso₃₃ (hexS R S' S) R'`, `tensorRightIso₃₃ (hexR S R S') R'`), the four strand
  cancellations `syllepsisHexSStrandsWR R S' S R'` (`(ν_{R,S} ⊗ S') ⊗ R'`, `ε_a ⊗ R'`, `(R ⊗ ν_{S',S}) ⊗ R'`), `δ`.
  `cyclicShiftKillLStrand_eq : whiskerRightEquivCounit (syllepsis (R ⊗ S') S) R' = cyclicShiftKillLStrand` (as Isos; via `Iso.inv_eq_inv`, the bridge
  `whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR R S' S R'` of Region5wR2 and the solved kit).
  `cyclicShiftLambdaLStrand` (= `Λ_L²`): `Λ_L¹` (Region6b's chain, restated) with its last cell replaced by `cyclicShiftKillLStrand`;
  `lambdaL_eq_strand : cyclicShiftLambdaLSlide = cyclicShiftLambdaLStrand` — PROVED (one `rw`).

So `M₃ := (f' ◁ Λ_R²) ; a°⁻¹ ; (Λ_L² ▷ g') = M` carries only STRAND syllepses: inserted `S' ⊗ (R' ⊗ ν_{S,R})⁻¹`, `S' ⊗ (ν_{S,R'} ⊗ R)⁻¹`; killed
`(ν_{R,S} ⊗ S') ⊗ R'`, `(R ⊗ ν_{S',S}) ⊗ R'` (with the closings `(S' ⊗ S_{R',R,S})⁻¹`, `(S' ⊗ R_{S,R',R})⁻¹` and the openings `S_{R,S',S} ⊗ R'`, `R_{S,R,S'} ⊗ R'`
explicit). The reformulation that merges the opened strands by node G's `(strandBlockOpenAssoc S S' R' R)⁻¹` instead of R5 and leaves g' open as
F's `blockBraidOpenR R' R S' S` second stage carries G's and F's pentagonator dressings, which cancel only against Θ''s through the shuffle
theorems (Region5c) — it is a step of (γ) (Region6e), not of 6c.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6c.lean`).** Atom map as in Region6a/6b; left ↔ right whiskering throughout:
the R side's bricks become the right-whiskered S-form ones (`whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR`, `syllepsis_hexS_counit_form_whiskerRight`,
`syllepsisHexSBundleWR/StrandsWR (X Y Z U)` with the whiskering object LAST, `tensorRightIso₃₃ (hex…) uᵐ`) and the L side's the left-whiskered R-form ones
(`whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW`, `syllepsis_hexR_counit_form_whiskerLeft`, `syllepsisHexRBundleW/StrandsW (W X Y Z)`); the solved
kits `syllepsisHexRBundleW_inv` / `syllepsisHexSBundleWR_inv` are generic (reuse, do not restate); `hexR ↔ hexS`, `assocUnit ↔ assocCounit`. No triangle
identity of `a` appears here (they sit inside the bridges).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `KitR²`: `KitR¹` with its block twist written at strand level — `η_{S',S,W}`, the frame `δ⁻¹`, the four strand twists S–R', S–R
(`syllepsisHexRStrandsW S' S R' R`)⁻¹, the two closings `(S' ⊗ S_{R',R,S})⁻¹`, `(S' ⊗ R_{S,R',R})⁻¹`, the frame cancellations `δ`, `δ`, `ε₁'`, then
`ε⁻¹_{S',W,S}` as in `KitR¹`. -/
def cyclicShiftKitRStrand (R R' S S' : B) :
    (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≅ (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (syllepsisHexRStrandsW S' S R' R).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' R S)).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR S R' R)).symm (((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R' R S).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (assocCounit S' (R' ⊗ R) S).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

/-- `Λ_R² := Head_R ≪⊗≫ KitR² ≪⊗≫ Tail¹`. -/
def cyclicShiftLambdaRStrand (R R' S S' : B) : cyclicShift S S' R R' ≅ cyclicShiftMid R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  cyclicShiftBraidRHead R R' S S' ≪⊗≫ cyclicShiftKitRStrand R R' S S' ≪⊗≫ cyclicShiftBraidRTailSlide R R' S S'

/-- The whiskered R-form kit, solved for the Bundle's inverse. -/
theorem syllepsisHexRBundleW_inv (W X Y Z : B) :
    (syllepsisHexRBundleW W X Y Z).inv =
      (syllepsisHexRStrandsW W X Y Z).inv ≫
        ((𝟙 W ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 W ⊗ₘ assoc Y X Z) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid X Z))) ◁
          (tensorLeftIso₃₃ W (hexS Y Z X)).inv ≫
        (tensorLeftIso₃₃ W (hexR X Y Z)).inv ▷
          ((𝟙 W ⊗ₘ assocInv Y Z X) ≫ (𝟙 W ⊗ₘ braid (Y ⊗ Z) X) ≫ (𝟙 W ⊗ₘ assocInv X Y Z)) := by
  rw [← cancel_epi (syllepsisHexRBundleW W X Y Z).hom, Iso.hom_inv_id, ← syllepsis_hexR_counit_form_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight]

set_option maxHeartbeats 1000000 in
/-- REGION 6c (R side): `Λ_R¹ = Λ_R²`. -/
theorem lambdaR_eq_strand (R R' S S' : B) :
    cyclicShiftLambdaRSlide R R' S S' = cyclicShiftLambdaRStrand R R' S S' := by
  have hK : cyclicShiftKitRSlide R R' S S' = cyclicShiftKitRStrand R R' S S' := by
    ext
    simp only [cyclicShiftKitRSlide, cyclicShiftKitRStrand, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [whiskerLeftEquivCounit_syllepsis_inv_eq_hexRBundleW S' S R' R, syllepsisHexRBundleW_inv]
    bicategory
  unfold cyclicShiftLambdaRSlide cyclicShiftLambdaRStrand
  rw [hK]


/-- The right-whiskered S-form kit, solved for the Bundle's inverse. -/
theorem syllepsisHexSBundleWR_inv (X Y Z W : B) :
    (syllepsisHexSBundleWR X Y Z W).inv =
      (syllepsisHexSStrandsWR X Y Z W).inv ≫
        (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) ◁
          (tensorRightIso₃₃ (hexR Z X Y) W).inv ≫
        (tensorRightIso₃₃ (hexS X Y Z) W).inv ▷
          ((assoc Z X Y ⊗ₘ 𝟙 W) ≫ (braid Z (X ⊗ Y) ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) := by
  rw [← cancel_epi (syllepsisHexSBundleWR X Y Z W).hom, Iso.hom_inv_id, ← syllepsis_hexS_counit_form_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight]

/-- The kill `ν_{Z,S} ⊗ R'` of `KitL` at strand level: frames `ε₁'⁻¹`, `δ⁻¹`, `δ⁻¹`, the openings `S_{R,S',S} ⊗ R'` (f''s `[Z×S]`) and
`R_{S,R,S'} ⊗ R'` (`[S×Z]`), the four strand cancellations `syllepsisHexSStrandsWR R S' S R'` (`(ν_{R,S} ⊗ S') ⊗ R'`, `ε ⊗ R'`, `(R ⊗ ν_{S',S}) ⊗ R'`), `δ`. -/
def cyclicShiftKillLStrand (R R' S S' : B) : (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≅ 𝟙 (((R ⊗ S') ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R ⊗ S') S ⊗ₘ 𝟙 R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R S') R').symm (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightEquivCounit (assocUnit R S' S).symm R').symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocUnit R S' S).symm R').symm ((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (assoc R S' S ⊗ₘ 𝟙 R') (whiskerRightIso (tensorRightIso₃₃ (hexS R S' S) R') (((assoc S R S' ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ≫ (assocInv R S' S ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (tensorRightIso₃₃ (hexR S R S') R') (assocInv R S' S ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso (assoc R S' S ⊗ₘ 𝟙 R') (whiskerRightIso (syllepsisHexSStrandsWR R S' S R') (assocInv R S' S ⊗ₘ 𝟙 R')) ≪⊗≫
    (whiskerRightEquivCounit (assocUnit R S' S).symm R') ≪⊗≫
    Iso.refl _

theorem cyclicShiftKillLStrand_eq (R R' S S' : B) :
    whiskerRightEquivCounit (syllepsis (R ⊗ S') S) R' = cyclicShiftKillLStrand R R' S S' := by
  refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
  rw [whiskerRightEquivCounit_syllepsis_inv_eq_hexSBundleWR, syllepsisHexSBundleWR_inv]
  simp only [cyclicShiftKillLStrand, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `Λ_L²`: `Λ_L¹` (Region6b) with its last cell, the block kill `ν_{Z,S} ⊗ R'`, replaced by `cyclicShiftKillLStrand`. -/
def cyclicShiftLambdaLStrand (R R' S S' : B) : braid (R ⊗ S') (S ⊗ R') ≫ cyclicShiftMid R R' S S' ≅ cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R').symm (braid (R ⊗ S') (S ⊗ R') ≫ cyclicShiftMid R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (hexR (R ⊗ S') S R') (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (braidNat (𝟙 S) (braid (R ⊗ S') R')) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R'))
      (whiskerRightIso ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R') :
        braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≅ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R').symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- REGION 6c (L side): `Λ_L¹ = Λ_L²`. -/
theorem lambdaL_eq_strand (R R' S S' : B) :
    cyclicShiftLambdaLSlide R R' S S' = cyclicShiftLambdaLStrand R R' S S' := by
  unfold cyclicShiftLambdaLSlide cyclicShiftLambdaLStrand
  rw [cyclicShiftKillLStrand_eq]

end BraidedMonoidalBicategory
end Cattrace
