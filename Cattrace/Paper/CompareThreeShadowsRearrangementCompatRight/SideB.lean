import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen

/-! # `CompareThreeShadowsRearrangementCompatRight.SideB`: the right `sideB` square from the routes, their conjugations and the leaf

STATEMENT MODULE (G3, right residue worker, 2026-10-30; PROVED 2026-10-30 (proof-only re-land); formerly one `sorry`, `rcR_sideB_of_routes`; prefix `rcR_`). The `sideB` hypothesis of the
`_of_bridges` reduction: `(g1rB Z₀')⁻¹ ≫ pentRRhoB = bridgeB ≫ (pentRNormB Z₀)⁻¹ ≫ pentRFComp`. Parameters: the `N_full` route `RB`, the
fixed routes `g1rB`, `pentRnB` conjugated into the opened encoding (`g1rBop : rcRWB0Text ≅ rcRWBslotText`, `pentRnBop : pentRB3 ≅ rcRWBpentText`,
with `hg`, `hp`), and the B-side leaf: the two routes from `rcRWB0Text` to `B3'` — the direct syllepsis cancellations `rcR_RhoBOpen` and
`g1rBop ≫ RB ≫ pentRnBop⁻¹` through the slot normal form, `N_full` and the pentagon normal form backwards — agree (necklace coherence; the
syllepsis cancellations are casts under Route E). Landed inputs: `rcR_RhoB_opened` (`RhoBOpen`), `rcR_FComp_opened` (`FrameOpen`),
`pentRNormB = pentRFrameBOpen ≪≫ pentRnB`.

## Proof (natural language)
Multiply by `g1rB` on the left. LHS becomes `pentRRhoB = openB0 ≫ rcR_RhoBOpen` (`rcR_RhoB_opened`). RHS becomes `g1rB ≫ openBSlot ≫ RB ≫
openBPent⁻¹ ≫ pentRnB⁻¹ ≫ pentRFrameBOpen⁻¹ ≫ pentRFComp = openB0 ≫ g1rBop ≫ RB ≫ openBPent⁻¹ ≫ pentRnB⁻¹ ≫ openPentB0` (`hg`,
`rcR_FComp_opened`) `= openB0 ≫ g1rBop ≫ RB ≫ pentRnBop⁻¹` (`hp`, as `openBPent⁻¹ ≫ pentRnB⁻¹ ≫ openPentB0 = (pentRnB ≫ openBPent)⁻¹ ≫
openPentB0 = (openPentB0 ≫ pentRnBop)⁻¹ ≫ openPentB0 = pentRnBop⁻¹`); `leafB` closes. `Iso.inv_comp_eq`, `Iso.eq_inv_comp`,
`simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The right `sideB` square from the routes, their conjugations and the B-side leaf** (the module docstring). -/
theorem rcR_sideB_of_routes (d : TwoDualizableData A) (M N P : A ⟶ A)
    (RB : rcRWBslotText d M N P ≅ rcRWBpentText d M N P)
    (g1rBop : rcRWB0Text d M N P ≅ rcRWBslotText d M N P)
    (hg : (g1rB d M N P (pentRZ0 d)).hom ≫ (rcR_openBSlot d M N P).hom = (rcR_openB0 d M N P).hom ≫ g1rBop.hom)
    (pentRnBop : pentRB3 d M N P ≅ rcRWBpentText d M N P)
    (hp : (pentRnB d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openBPent d M N P).hom =
      (rcR_openPentB0 d M N P).hom ≫ pentRnBop.hom)
    (leafB : (rcR_RhoBOpen d M N P).hom = g1rBop.hom ≫ RB.hom ≫ pentRnBop.inv) :
    (g1rB d M N P (pentRZ0 d)).inv ≫ (pentRRhoB d M N P).hom =
      (rcR_openBSlot d M N P ≪≫ RB ≪≫ (rcR_openBPent d M N P).symm).hom ≫
        (pentRNormB d M N P (d.coevDual ≫ d.coev)).inv ≫ (pentRFComp d M N P).hom := by
  have hp' : (rcR_openBPent d M N P).inv ≫ (pentRnB d M N P (d.coevDual ≫ d.coev)).inv ≫ (rcR_openPentB0 d M N P).hom =
      pentRnBop.inv := by
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← Category.assoc, hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Iso.inv_comp_eq]
  simp only [pentRNormB, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
  rw [rcR_FComp_opened, rcR_RhoB_opened, Iso.inv_hom_id_assoc, reassoc_of% hg, hp', leafB]

end TwoDualizableData

end Cattrace
