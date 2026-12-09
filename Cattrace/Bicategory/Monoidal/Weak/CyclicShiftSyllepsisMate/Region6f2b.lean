import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2a

/-!
# Region 6f₂b: the M-half, Stage 1, move S1.1 — the head of `X_M`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'). In `X_M = O₀⁻¹ ≪≫ M₁₂ ≪≫ O₅`
(`middleM_eq_chain`), `O₀⁻¹` re-closes `P'` (to `cyclicShift S S' R R'`, through `FramedLast⁻¹`) and then `f'`, while `M₁₂` starts with
`f' ◁ cyclicShiftFramedLast S S' R R'`. The f'-re-closing (on the factor `f'`) and `FramedLast` (on `P'`) act on disjoint factors: one interchange, and
`FramedLast⁻¹ ; FramedLast` cancels.

* `cyclicShiftMiddleHead₁ : Word₀ ≅ P ⊙ g'` — `P'` re-closed only to `blockStrandFramed` (inside `FramedLast`'s frame, `blockStrandOpenNested⁻¹`),
  `f'` re-closed (`blockBraidOpenR⁻¹`, `blockBraidFramedIso⁻¹`), then `M₁₂` from `cyclicShiftOpenF` on;
* `middleM_head₁ : O₀⁻¹ ≪≫ M₁₂ = cyclicShiftMiddleHead₁` — PROVED (`whisker_exchange`, `whiskerLeft_inv_hom`, coherence);
* `cyclicShiftMiddleM₁ := cyclicShiftMiddleHead₁ ≪≫ O₅`, `middleM_eq₁ : cyclicShiftMiddleM = cyclicShiftMiddleM₁`.

Mirror (BB): the same move on the mirror middle. Next (S1.2): `blockBraidFramedIso⁻¹ ; blockBraidFramedIso` and `blockBraidFramedToHalfR⁻¹ ; blockBraidFramedToHalfR`
cancel after `cyclicShiftOpenF` is written in B1's form (`cyclicShiftOpenF_eq_blockBraidFramedToHalfR`, Region6eB1).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The head of `X_M` after S1.1: `P'` re-closed (inside `FramedLast`'s frame) to `blockStrandFramed`, then `f'` re-closed, then `M₁₂` from `OpenF` on. -/
def cyclicShiftMiddleHead₁ (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandOpenNested S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidOpenR R S' S R') (blockBraidBack R S' S R'))).symm (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore₃ R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.1: one interchange (the f'-re-closing, on the factor `f'`, past `f' ◁ FramedLast`, on `P'`), then `FramedLast⁻¹ ; FramedLast` cancels. -/
theorem middleM_head₁ (R R' S S' : B) :
    (cyclicShiftOpen₀ R R' S S').symm ≪≫ cyclicShiftMateStrand₉ R R' S S' = cyclicShiftMiddleHead₁ R R' S S' := by
  ext
  simp only [cyclicShiftOpen₀, cyclicShiftMateStrand₉, cyclicShiftMiddleHead₁, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ (blockStrandOpenNested S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (cyclicShiftFramedLast S S' R R').inv ≫ (blockBraidFront R S' S R' ◁ (blockBraidOpenR R S' S R').inv ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) ▷ cyclicShift S S' R R') ≫ braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').hom) ⊗≫
        (cyclicShiftOpenF R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄ R R' S S').hom ⊗≫
        (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ (blockStrandOpenNested S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (((blockBraidFront R S' S R' ◁ (blockBraidOpenR R S' S R').inv ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').inv) ≫ braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftFramedLast S S' R R').hom) ⊗≫
        (cyclicShiftOpenF R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄ R R' S S').hom ⊗≫
        (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by rw [whisker_exchange (blockBraidFront R S' S R' ◁ (blockBraidOpenR R S' S R').inv ▷ blockBraidBack R S' S R' ≫ (blockBraidFramedIso R S' S R').inv) (cyclicShiftFramedLast S S' R R').inv]
    _ = _ := by
        simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
        bicategory


/-- `X_M` after S1.1. -/
def cyclicShiftMiddleM₁ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  cyclicShiftMiddleHead₁ R R' S S' ≪≫ cyclicShiftOpen₅ R R' S S'

/-- `X_M = X_M¹`. -/
theorem middleM_eq₁ (R R' S S' : B) : cyclicShiftMiddleM R R' S S' = cyclicShiftMiddleM₁ R R' S S' := by
  rw [middleM_eq_chain, ← Iso.trans_assoc, middleM_head₁]
  rfl

end BraidedMonoidalBicategory
end Cattrace
