import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.SlotMaps
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.Nat

/-!
# `lem_slot_family_gamma1_natural_right`

The right pair-form slot family `ρ'_Z = gamma1SlotR Z` of `γ₁` is natural in the slot, `C1'^π ; ρ'_{Z'} = ρ'_Z ; B'^π`, as the component
form of the natural isomorphism `gamma1SlotRNat : twistC1SlotRF ≅ twistBSlotRF` of the generated steps (the module
`ThreeFoldTwistingGamma1SlotR.Nat`), typed on the frame maps of `SlotMaps`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_slot_family_gamma1_natural_right`**: the right slot family `ρ'_Z = gamma1SlotR Z` is natural in the slot: `C1'^π ; ρ'_{Z'} = ρ'_Z ; B'^π` for every 2-cell `π : Z ⟶ Z'`
(the component form of the natural isomorphism `gamma1SlotRNat` of the generated steps). -/
theorem gamma1SlotR_natural {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') :
    twistC1SlotRMap d M N P π ≫ (gamma1SlotR d M N P Z').hom =
      (gamma1SlotR d M N P Z).hom ≫ twistBSlotRMap d M N P π := by
  have h := (gamma1SlotRNat d M N P).hom.naturality π
  simp only [← Iso.app_hom, gamma1SlotRNat_app] at h
  exact h

end TwoDualizableData

end Cattrace
