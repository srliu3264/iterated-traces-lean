import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.PairCancel

/-! # `CompareThreeShadowsRearrangementCompat.SideA`: the left `sideA` square from the routes, their conjugations and the leaf

PROVED (G3, RESIDUES worker, 2026-10-30; `rcL_sideA_of_routes` by rewriting with the landed statements, no `sorry` of its own; the mirror of `…CompatRight.SideA`). The `sideA`
hypothesis of the `_of_bridges` reduction: `pentLA3Open ≫ g1sA Z₀' ≫ bridgeA = β_ S Q ≫ pentLPre ≫ pentLNormA Z₀`. Parameters: the `N_full`
route `RA` of the bridge, the fixed routes `g1sA`, `pentLnA` conjugated into the opened encoding (`g1sAop : rcLW0AslotText ≅ rcLWAslotText`
with `hg` — landed as `rcL_g1sAOp`, `rcL_conjG1sA`; `pentLnAop : pentLPreWord2 ≅ rcLWApentText` with `hp` — `pentLnA` moves the slot at
16 steps, its conjugation is a Route E instance), and the A-side leaf: the two routes from `rcLW0AslotText` to `rcLWApentText` —
`g1sAop ≫ RA` through the slot normal form and `N_full`, and `rcL_blockSwap ≫ pentLPreStep1 ≫ pentLPreStep2 ≫ pentLnAop` through the block swap,
the two source moves and the pentagon normal form — agree (necklace coherence plus the Σ-sorting of the block swap, Route E). Landed inputs:
`rcL_betaSwap` (`BetaSwap`), `rcL_pairCancel` (`PairCancel`), `pentLNormA = pentLFrameAOpen ≪≫ pentLnA`.

## Proof (natural language)
LHS `= pentLA3Open ≫ g1sA ≫ openASlot ≫ RA ≫ openAPent⁻¹ = pentLA3Open ≫ open0ASlot ≫ g1sAop ≫ RA ≫ openAPent⁻¹` (`hg`).
RHS `= β_ ≫ pentLPre ≫ pentLFrameAOpen ≫ pentLnA` (`pentLNormA` unfolded) `= β_ ≫ pentLPre ≫ pentLFrameAOpen ≫ open0APent ≫ pentLnAop ≫
openAPent⁻¹` (`hp`, as `pentLnA = open0APent ≫ pentLnAop ≫ openAPent⁻¹`) `= β_ ≫ pentLA4Open ≫ Step1 ≫ Step2 ≫ pentLnAop ≫ openAPent⁻¹`
(`rcL_pairCancel`) `= pentLA3Open ≫ open0ASlot ≫ rcL_blockSwap ≫ Step1 ≫ Step2 ≫ pentLnAop ≫ openAPent⁻¹` (`rcL_betaSwap`); `leafA` closes.
All `rw`/`simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]` with the hypotheses. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}


/-- **The left `sideA` square from the routes, their conjugations and the A-side leaf** (the module docstring; proved by the rewrites listed there). -/
theorem rcL_sideA_of_routes (d : TwoDualizableData A) (M N P : A ⟶ A)
    (RA : rcLWAslotText d M N P ≅ rcLWApentText d M N P)
    (g1sAop : rcLW0AslotText d M N P ≅ rcLWAslotText d M N P)
    (hg : (g1sA d M N P (pentLZ0 d)).hom ≫ (rcL_openASlot d M N P).hom = (rcL_open0ASlot d M N P).hom ≫ g1sAop.hom)
    (pentLnAop : pentLPreWord2 d M N P ≅ rcLWApentText d M N P)
    (hp : (pentLnA d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcL_openAPent d M N P).hom =
      (rcL_open0APent d M N P).hom ≫ pentLnAop.hom)
    (leafA : g1sAop.hom ≫ RA.hom =
      (rcL_blockSwap d M N P).hom ≫ (pentLPreStep1 d M N P ≪≫ pentLPreStep2 d M N P).hom ≫ pentLnAop.hom) :
    (pentLA3Open d M N P).hom ≫ (g1sA d M N P (pentLZ0 d)).hom ≫
        (rcL_openASlot d M N P ≪≫ RA ≪≫ (rcL_openAPent d M N P).symm).hom =
      (β_ (pentLS d M N P) (pentLQplus d M N P)).hom ≫ pentLPre d M N P ≫ (pentLNormA d M N P (d.coevDual ≫ d.coev)).hom := by
  have hp' : (pentLnA d M N P (d.coevDual ≫ d.coev)).hom =
      ((rcL_open0APent d M N P).hom ≫ pentLnAop.hom) ≫ (rcL_openAPent d M N P).inv := by
    rw [Iso.eq_comp_inv]; exact hp
  have hc := rcL_pairCancel d M N P
  have hb := rcL_betaSwap d M N P
  simp only [Iso.trans_hom] at hc
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, pentLNormA]
  rw [reassoc_of% hg, reassoc_of% leafA, hp']
  simp only [Category.assoc]
  rw [reassoc_of% hc, reassoc_of% hb]
  simp only [Iso.trans_hom, Category.assoc]

end TwoDualizableData

end Cattrace
