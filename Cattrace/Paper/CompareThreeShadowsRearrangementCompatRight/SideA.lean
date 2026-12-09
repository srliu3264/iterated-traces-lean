import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen

/-! # `CompareThreeShadowsRearrangementCompatRight.SideA`: the right `sideA` square from the routes, their conjugations and the leaf

STATEMENT MODULE (G3, right residue worker, 2026-10-30; PROVED 2026-10-30 (proof-only re-land); formerly one `sorry`, `rcR_sideA_of_routes`; prefix `rcR_`). The `sideA` hypothesis of the
`_of_bridges` reduction: `pentRA3Open ≫ g1rA Z₀' ≫ bridgeA = β_ S Q₊ ≫ pentRPre ≫ pentRNormA Z₀`. Its parameters are what the engine
produces (WIDENING_REQUEST.md §5.2, §3): the `N_full` route `RA` of the bridge, the fixed routes `g1rA`, `pentRnA` CONJUGATED into the opened
encoding (`g1rAop : rcRWA0Text ≅ rcRWAslotText`, `pentRnAop : pentRPreWord2 ≅ rcRWApentText`, with the conjugation identities `hg`, `hp`:
route ≫ opening of the end = opening of the start ≫ opened route), and the A-side leaf: the two routes from `rcRWA0Text` to `rcRWApentText`
— `g1rAop ≫ RA` through the slot normal form and `N_full`, and `rcR_blockSwap ≫ pentRPreStep1 ≫ pentRPreStep2 ≫ pentRnAop` through the
block swap, the two sink moves and the pentagon normal form — agree (necklace coherence plus the Σ-sorting of the block swap, Route E).
Everything else is landed: `rcR_betaSwap` (`BetaSwap`), `rcR_pre_frame_opened` (`FrameOpen`), `pentRNormA = pentRFrameAOpen ≪≫ pentRnA`.

## Proof (natural language)
LHS `= pentRA3Open ≫ g1rA ≫ openASlot ≫ RA ≫ openAPent⁻¹ = pentRA3Open ≫ openA0 ≫ g1rAop ≫ RA ≫ openAPent⁻¹` (`hg`).
RHS `= β_ ≫ pentRPre ≫ pentRFrameAOpen ≫ pentRnA` (`pentRNormA` unfolded) `= β_ ≫ pentRPre ≫ pentRFrameAOpen ≫ openPentA0 ≫ pentRnAop ≫
openAPent⁻¹` (`hp`, as `pentRnA = openPentA0 ≫ pentRnAop ≫ openAPent⁻¹`) `= β_ ≫ pentRA4Open ≫ Step1 ≫ Step2 ≫ pentRnAop ≫ openAPent⁻¹`
(`rcR_pre_frame_opened`) `= pentRA3Open ≫ openA0 ≫ rcR_blockSwap ≫ Step1 ≫ Step2 ≫ pentRnAop ≫ openAPent⁻¹` (`rcR_betaSwap`); the two agree by
`leafA`. All steps are `rw`/`simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]` with the hypotheses. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The right `sideA` square from the routes, their conjugations and the A-side leaf** (the module docstring). -/
theorem rcR_sideA_of_routes (d : TwoDualizableData A) (M N P : A ⟶ A)
    (RA : rcRWAslotText d M N P ≅ rcRWApentText d M N P)
    (g1rAop : rcRWA0Text d M N P ≅ rcRWAslotText d M N P)
    (hg : (g1rA d M N P (pentRZ0 d)).hom ≫ (rcR_openASlot d M N P).hom = (rcR_openA0 d M N P).hom ≫ g1rAop.hom)
    (pentRnAop : pentRPreWord2 d M N P ≅ rcRWApentText d M N P)
    (hp : (pentRnA d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openAPent d M N P).hom =
      (rcR_openPentA0 d M N P).hom ≫ pentRnAop.hom)
    (leafA : g1rAop.hom ≫ RA.hom =
      (rcR_blockSwap d M N P).hom ≫ (pentRPreStep1 d M N P ≪≫ pentRPreStep2 d M N P).hom ≫ pentRnAop.hom) :
    (pentRA3Open d M N P).hom ≫ (g1rA d M N P (pentRZ0 d)).hom ≫
        (rcR_openASlot d M N P ≪≫ RA ≪≫ (rcR_openAPent d M N P).symm).hom =
      (β_ (pentRS d M N P) (pentRQplus d M N P)).hom ≫ pentRPre d M N P ≫ (pentRNormA d M N P (d.coevDual ≫ d.coev)).hom := by
  have hp' : (pentRnA d M N P (d.coevDual ≫ d.coev)).hom =
      (rcR_openPentA0 d M N P).hom ≫ pentRnAop.hom ≫ (rcR_openAPent d M N P).inv := by
    rw [← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [pentRNormA, Iso.trans_hom, Iso.symm_hom]
  rw [hp', reassoc_of% (rcR_pre_frame_opened d M N P)]
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (rcR_betaSwap d M N P), reassoc_of% hg, reassoc_of% leafA]
  simp only [Iso.trans_hom, Category.assoc]

end TwoDualizableData

end Cattrace
