import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen

/-! # `CompareThreeShadowsRearrangementCompat.SideB`: the left `sideB` square from the routes, their conjugations and the leaf

PROVED (G3, RESIDUES worker, 2026-10-30; `rcL_sideB_of_routes` by rewriting with the landed statements, no `sorry` of its own; the mirror of `…CompatRight.SideB`). The `sideB`
hypothesis of the `_of_bridges` reduction: `(g1sB Z₀')⁻¹ ≫ pentLRhoB = bridgeB ≫ (pentLNormB Z₀)⁻¹ ≫ pentLFComp`. Parameters: the `N_full` route
`RB`, the fixed routes `g1sB`, `pentLnB` conjugated into the opened encoding (`g1sBop : rcLW0BslotText ≅ rcLWBslotText` with `hg` — `g1sB`
moves the slot at 10 steps, a Route E instance; `pentLnBop : pentLB3 ≅ rcLWBpentText` with `hp` — landed as `rcL_pentLnBOp`, `rcL_conjPentLnB`
up to `rcL_B3open`), and the B-side leaf: the two routes from `rcLW0BslotText` to `B3` — the direct syllepsis cancellations `rcL_rhoBOp` and
`g1sBop ≫ RB ≫ pentLnBop⁻¹` through the slot normal form, `N_full` and the pentagon normal form backwards — agree (necklace coherence; the
syllepsis cancellations are casts under Route E). Landed inputs: `rcL_rhoB_open` (`RhoBOpen`), `rcL_FComp_opened` (`FrameOpen`),
`pentLNormB = pentLFrameBOpen ≪≫ pentLnB`.

## Proof (natural language)
Multiply by `g1sB` on the left. LHS becomes `pentLRhoB = open0BSlot ≫ rcL_rhoBOp` (`rcL_rhoB_open`). RHS becomes `g1sB ≫ openBSlot ≫ RB ≫
openBPent⁻¹ ≫ pentLnB⁻¹ ≫ pentLFrameBOpen⁻¹ ≫ pentLFComp = open0BSlot ≫ g1sBop ≫ RB ≫ openBPent⁻¹ ≫ pentLnB⁻¹ ≫ open0BPentB3` (`hg`,
`rcL_FComp_opened`) `= open0BSlot ≫ g1sBop ≫ RB ≫ pentLnBop⁻¹` (`hp`); `leafB` closes. `Iso.inv_comp_eq`, `Iso.eq_inv_comp`,
`simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}


/-- **The left `sideB` square from the routes, their conjugations and the B-side leaf** (the module docstring; proved by the rewrites listed there). -/
theorem rcL_sideB_of_routes (d : TwoDualizableData A) (M N P : A ⟶ A)
    (RB : rcLWBslotText d M N P ≅ rcLWBpentText d M N P)
    (g1sBop : rcLW0BslotText d M N P ≅ rcLWBslotText d M N P)
    (hg : (g1sB d M N P (pentLZ0 d)).hom ≫ (rcL_openBSlot d M N P).hom = (rcL_open0BSlot d M N P).hom ≫ g1sBop.hom)
    (pentLnBop : pentLB3 d M N P ≅ rcLWBpentText d M N P)
    (hp : (pentLnB d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcL_openBPent d M N P).hom =
      (rcL_open0BPentB3 d M N P).hom ≫ pentLnBop.hom)
    (leafB : (rcL_rhoBOp d M N P).hom = g1sBop.hom ≫ RB.hom ≫ pentLnBop.inv) :
    (g1sB d M N P (pentLZ0 d)).inv ≫ (pentLRhoB d M N P).hom =
      (rcL_openBSlot d M N P ≪≫ RB ≪≫ (rcL_openBPent d M N P).symm).hom ≫
        (pentLNormB d M N P (d.coevDual ≫ d.coev)).inv ≫ (pentLFComp d M N P).hom := by
  have hg' : (g1sB d M N P (pentLZ0 d)).inv ≫ (rcL_open0BSlot d M N P).hom ≫ g1sBop.hom = (rcL_openBSlot d M N P).hom := by
    rw [Iso.inv_comp_eq]; exact hg.symm
  have hpIso : pentLnB d M N P (d.coevDual ≫ d.coev) ≪≫ rcL_openBPent d M N P = rcL_open0BPentB3 d M N P ≪≫ pentLnBop :=
    Iso.ext (by simpa only [Iso.trans_hom] using hp)
  have hp' := congrArg Iso.inv hpIso
  simp only [Iso.trans_inv] at hp'
  have hf : (pentLFrameBOpen d M N P (d.coevDual ≫ d.coev)).inv ≫ (pentLFComp d M N P).hom = (rcL_open0BPentB3 d M N P).hom := by
    rw [Iso.inv_comp_eq]; exact rcL_FComp_opened d M N P
  rw [rcL_rhoB_open, leafB]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, pentLNormB]
  rw [hf, reassoc_of% hp', Iso.inv_hom_id, Category.comp_id, reassoc_of% hg']

end TwoDualizableData

end Cattrace
