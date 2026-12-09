import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.SlotMaps
import Cattrace.Paper.ThreeFoldTwistingGamma2Slot.Nat

/-!
# `lem_slot_family_gamma2_natural`: the slot family `σ_Z` of `γ₂` is natural in the slot

The naturality square of the natural isomorphism `gamma2SlotNat : twistC4SlotF d M N P ≅ twistC5SlotF d M N P` of the γ₂ naturality set
(`Cattrace.Paper.ThreeFoldTwistingGamma2Slot.Nat`), read through `gamma2SlotNat_app` and the frame maps `twistC4SlotMap`, `twistC5SlotMap`
of `SlotMaps` (definitional). A part of the set of `lem_left_composite_eq_3_fold_twisting`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_slot_family_gamma2_natural`**: the slot family `σ_Z = gamma2Slot Z` of `γ₂` (the box `Z : A ⟶ A` on `ccA` between the
triangle `(C_c, E_d)` and `M`) is natural in the slot: `C4^π ; σ_{Z'} = σ_Z ; C5^π` for every `π : Z ⟶ Z'`. Proof as for
`gamma1Slot_natural`: every generated step of `gamma2Slot` is a brick whiskered into the word, natural in `Z` by the interchange law
when it acts on blocks disjoint from the box, and by the pseudonaturality of `b` in 2-cells (`braidNat_natural`, the box carried
through a crossing by `Word.transport`) and of `blockInterchange`/`srcBottomPast`/`sinkBottomPast` in the box's 1-cell when it moves
the box; `Ξ'` acts on the braid words, which do not contain `Z`. -/
theorem gamma2Slot_natural {Z Z' : A ⟶ A} (π : Z ⟶ Z') :
    twistC4SlotMap d M N P π ≫ (gamma2Slot d M N P Z').hom =
      (gamma2Slot d M N P Z).hom ≫ twistC5SlotMap d M N P π := by
  have h := (gamma2SlotNat d M N P).hom.naturality π
  simp only [← Iso.app_hom, gamma2SlotNat_app] at h
  exact h

end TwoDualizableData

end Cattrace
