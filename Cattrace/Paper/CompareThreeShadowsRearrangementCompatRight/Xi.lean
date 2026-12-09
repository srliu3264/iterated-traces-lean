import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiOpen

/-! # `CompareThreeShadowsRearrangementCompatRight.Xi`: the right `xi` square from the two `N_full` routes and the leaf

STATEMENT MODULE (G3, right residue worker, 2026-10-30; PROVED 2026-10-30 (proof-only re-land); formerly one `sorry`, `rcR_xi_of_routes`; prefix `rcR_`). The `xi` hypothesis of the
`_of_bridges` reduction (`Reduction`, WIDENING_REQUEST.md §0): with the bridges `bridgeA = rcR_openASlot ≪≫ RA ≪≫ rcR_openAPent⁻¹`,
`bridgeB = rcR_openBSlot ≪≫ RB ≪≫ rcR_openBPent⁻¹` built from the two `N_full` routes `RA`, `RB` between the opened normal forms
(`BridgeA/*`, `BridgeB/*` once the slot-side stages exist), the square `bridgeA ≫ pentRNA_eq_NB Z₀ = gamma1SlotRXi Z₀' ≫ bridgeB` follows
from the exchange of `openF` with the two `Ξ`'s (`XiOpen`: `rcR_openSlot_Xi`, `rcR_openPent_Xi`) and ONE identity on the opened words, the
leaf `RA ≫ Ξ_pent^op = Ξ_slot^op ≫ RB` (an instance of `necklace_coherence`: two routes between the same opened words agree) — the
hypothesis `leaf` here.

## Proof (natural language)
`bridgeA.hom ≫ Ξ_pent.hom = openASlot ≫ RA ≫ (openAPent⁻¹ ≫ Ξ_pent) = openASlot ≫ RA ≫ (Ξ_pent^op ≫ openBPent⁻¹)` (`rcR_openPent_Xi`,
read as `openAPent⁻¹ ≫ Ξ_pent = Ξ_pent^op ≫ openBPent⁻¹` by `Iso.inv_comp_eq`) `= openASlot ≫ Ξ_slot^op ≫ RB ≫ openBPent⁻¹` (`leaf`)
`= Ξ_slot ≫ openBSlot ≫ RB ≫ openBPent⁻¹` (`rcR_openSlot_Xi`) `= Ξ_slot.hom ≫ bridgeB.hom`: `simp only [Iso.trans_hom, Iso.symm_hom,
Category.assoc]`, then the three rewrites. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The right `xi` square from the routes and the leaf** (the module docstring). -/
theorem rcR_xi_of_routes (d : TwoDualizableData A) (M N P : A ⟶ A)
    (RA : rcRWAslotText d M N P ≅ rcRWApentText d M N P) (RB : rcRWBslotText d M N P ≅ rcRWBpentText d M N P)
    (leaf : RA.hom ≫ (rcR_XiPentOpen d M N P).hom = (rcR_XiSlotOpen d M N P).hom ≫ RB.hom) :
    (rcR_openASlot d M N P ≪≫ RA ≪≫ (rcR_openAPent d M N P).symm).hom ≫ (pentRNA_eq_NB d M N P (d.coevDual ≫ d.coev)).hom =
      (gamma1SlotRXi d M N P (pentRZ0 d)).hom ≫ (rcR_openBSlot d M N P ≪≫ RB ≪≫ (rcR_openBPent d M N P).symm).hom := by
  have h1 : (rcR_openAPent d M N P).inv ≫ (pentRNA_eq_NB d M N P (d.coevDual ≫ d.coev)).hom =
      (rcR_XiPentOpen d M N P).hom ≫ (rcR_openBPent d M N P).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, rcR_openPent_Xi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h1, reassoc_of% leaf, reassoc_of% (rcR_openSlot_Xi d M N P)]

end TwoDualizableData

end Cattrace
