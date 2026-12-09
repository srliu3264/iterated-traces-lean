import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3g2

/-!
# Region 6f₄a: the g'-half `Λ_R` of `M₁₆` — `v3`, `cyclicShiftLambdaR`, the split `middleM₁₆_split`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; CS's `P0_M_A_REGIONS.md` §7.6.P0 M-(A) REGIONS, 6776d846).
Stage 3 of the M-half compares `M₁₆` (Region6f3g₂, the end form of Stage 2) with the canonical reduction. Brick GB's frame `GBF` acts on the
P'-letters only, so `M₁₆` is cut after it: `v3` is the target of `cyclicShiftStage3GBF`, and the blocks after it — `Ff`, `Y₃`, `Y₄`, `F₅` — form
`Λ_R : v3 ≅ Word₅`. The split `middleM₁₆_split : M₁₆ = (refl ≪⊗≫ F₀ ≪⊗≫ Y₁ ≪⊗≫ Y₂ ≪⊗≫ GBF) ≪≫ Λ_R` is coherence from `middleM₁₆_blocks`.
Half (A) of Stage 3, `lambdaR_eq_six : cyclicShiftLambdaR = cyclicShiftSixV3` (the six-move canonical path `Red(v3)`), follows in the
regions 6f₄b–6f₄e; the vertex 1-cells, the opening `O` and `cyclicShiftSixV3` are defined with them.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `v3`: the vertex of `M₁₆` after brick GB's frame — the target 1-cell of `cyclicShiftStage3GBF` (the f'-word, `a_{S,R',Z}`, the block crossing
`b_{S,R'⊗Z}`, the frames `a•_{R',R,S'} ⊗ S`, `a_{W,S',S}`, then `g'`). -/
abbrev cyclicShiftV3 (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ braid S (R' ⊗ (R ⊗ S'))) ≫
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S

/-- `Λ_R`: the g'-half of `M₁₆` — the blocks after `GBF`: `Ff`, `Y₃`, `Y₄`, `F₅`. -/
def cyclicShiftLambdaR (R R' S S' : B) : cyclicShiftV3 R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftStage3Ff R R' S S' ≪⊗≫ cyclicShiftStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftStage3Y₄ R R' S S' ≪⊗≫
    cyclicShiftStage3F₅ R R' S S' ≪⊗≫ Iso.refl _

/-- `M₁₆` split at `v3`: the four blocks before `GBF` with `GBF`, then `Λ_R` (coherence from `middleM₁₆_blocks`). -/
theorem middleM₁₆_split (R R' S S' : B) :
    cyclicShiftMiddleM₁₆ R R' S S' =
      (Iso.refl _ ≪⊗≫ cyclicShiftStage3F₀ R R' S S' ≪⊗≫ cyclicShiftStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftStage3GBF R R' S S') ≪≫ cyclicShiftLambdaR R R' S S' := by
  rw [middleM₁₆_blocks]
  ext
  simp only [cyclicShiftLambdaR, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
