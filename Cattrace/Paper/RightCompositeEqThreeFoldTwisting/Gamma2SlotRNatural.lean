import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.SlotMaps
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Nat

/-!
# `lem_slot_family_gamma2_natural_right`

The right slot family `σ'_Z = gamma2SlotR Z` of `γ₂` (the box `Z : A ⟶ A` on `pA` right after `P`) is natural in the slot,
`C4^π ; σ'_{Z'} = σ'_Z ; C5^π`, as the component form of the natural isomorphism `gamma2SlotRNat : twistC4SlotRF ≅ twistC5SlotRF` of the
generated steps (the module `ThreeFoldTwistingGamma2SlotR.Nat`), typed on the frame maps of `SlotMaps`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_slot_family_gamma2_natural_right`**: the right slot family `σ'_Z = gamma2SlotR Z` is natural in the slot: `C4^π ; σ'_{Z'} = σ'_Z ; C5^π` for every 2-cell `π : Z ⟶ Z'`
(the component form of the natural isomorphism `gamma2SlotRNat` of the generated steps). -/
theorem gamma2SlotR_natural {Z Z' : A ⟶ A} (π : Z ⟶ Z') :
    twistC4SlotRMap d M N P π ≫ (gamma2SlotR d M N P Z').hom =
      (gamma2SlotR d M N P Z).hom ≫ twistC5SlotRMap d M N P π := by
  have h := (gamma2SlotRNat d M N P).hom.naturality π
  simp only [← Iso.app_hom, gamma2SlotRNat_app] at h
  exact h

end TwoDualizableData

end Cattrace
