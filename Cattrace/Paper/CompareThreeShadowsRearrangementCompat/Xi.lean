import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiOpenSlot
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiOpenPent

/-! # `CompareThreeShadowsRearrangementCompat.Xi`: the left `xi` square from the two `N_full` routes and the leaf

PROVED (G3, RESIDUES worker, 2026-10-30; `rcL_xi_of_routes` by rewriting with the landed statements, no `sorry` of its own; the mirror of `…CompatRight.Xi`). The `xi` hypothesis
of the `_of_bridges` reduction (`Reduction`): with the bridges `bridgeA = rcL_openASlot ≪≫ RA ≪≫ rcL_openAPent⁻¹`, `bridgeB = rcL_openBSlot ≪≫
RB ≪≫ rcL_openBPent⁻¹` built from the two `N_full` routes `RA`, `RB` between the opened normal forms (`BridgeAPentSteps`, `BridgeBPentSteps` and
the slot-side stages once `NecklaceSrcAcross` lands), the square `bridgeA ≫ pentLNA_eq_NB Z₀ = gamma1SlotXi Z₀' ≫ bridgeB` follows from the
exchange of `openF` with the two Ξ's (`rcL_xiSlot_exchange`, `rcL_xiPent_exchange`) and ONE identity on the opened words, the leaf
`RA ≫ Ξ_pent^op = Ξ_slot^op ≫ RB` (two routes between the same opened words agree: `necklace_coherence`, or Route E's erase+sort) — the
hypothesis `leaf`.

## Proof (natural language)
`bridgeA.hom ≫ Ξ_pent.hom = openASlot ≫ RA ≫ (openAPent⁻¹ ≫ Ξ_pent) = openASlot ≫ RA ≫ (Ξ_pent^op ≫ openBPent⁻¹)` (`rcL_xiPent_exchange` read
as `openAPent⁻¹ ≫ Ξ_pent = Ξ_pent^op ≫ openBPent⁻¹`, `Iso.inv_comp_eq`) `= openASlot ≫ Ξ_slot^op ≫ RB ≫ openBPent⁻¹` (`leaf`) `= Ξ_slot ≫
openBSlot ≫ RB ≫ openBPent⁻¹` (`rcL_xiSlot_exchange`) `= Ξ_slot.hom ≫ bridgeB.hom`: `simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]`
and the three rewrites. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}


/-- **The left `xi` square from the routes and the leaf** (the module docstring; proved by the rewrites listed there). -/
theorem rcL_xi_of_routes (d : TwoDualizableData A) (M N P : A ⟶ A)
    (RA : rcLWAslotText d M N P ≅ rcLWApentText d M N P) (RB : rcLWBslotText d M N P ≅ rcLWBpentText d M N P)
    (leaf : RA.hom ≫ (rcL_xiPentOp d M N P).hom = (rcL_xiSlotOp d M N P).hom ≫ RB.hom) :
    (rcL_openASlot d M N P ≪≫ RA ≪≫ (rcL_openAPent d M N P).symm).hom ≫ (pentLNA_eq_NB d M N P (d.coevDual ≫ d.coev)).hom =
      (gamma1SlotXi d M N P (pentLZ0 d)).hom ≫ (rcL_openBSlot d M N P ≪≫ RB ≪≫ (rcL_openBPent d M N P).symm).hom := by
  have h1 := congrArg Iso.hom (rcL_xiPent_exchange d M N P)
  have h2 := congrArg Iso.hom (rcL_xiSlot_exchange d M N P)
  simp only [Iso.trans_hom] at h1 h2
  have h1' : (rcL_openAPent d M N P).inv ≫ (pentLNA_eq_NB d M N P (d.coevDual ≫ d.coev)).hom =
      (rcL_xiPentOp d M N P).hom ≫ (rcL_openBPent d M N P).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h1', reassoc_of% leaf, ← Category.assoc, h2, Category.assoc]

end TwoDualizableData

end Cattrace
