import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafShapes

/-!
# The conjugation ladders: the generic shapes

Twins of SEG-L's `xlc_passBefore` for a jump step (one event becomes a source and its crossing: 1 → 2) and a merge step (two crossings become one: 2 → 1), and
shape P with ONE letter before the rest (the slot's letter against the opened content's `n` letters). Every bicategory. SCOPE_CONJ.md §2–3.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

variable {C : Type u} [Bicategory.{w, v} C]

/-- Shape Q for a 1 → 2 step (a jump: `wr σ R ≪≫ α_`): it commutes with a cell on the rest. -/
theorem xlc_passBefore12 {o₀ o₁' o₂ o₃ : C} {e : o₀ ⟶ o₂} {a' : o₀ ⟶ o₁'} {b' : o₁' ⟶ o₂} {R R' : o₂ ⟶ o₃} (σ : e ≅ a' ≫ b') (η : R ≅ R') :
    (whiskerRightIso σ R ≪≫ α_ a' b' R) ≪≫ whiskerLeftIso a' (whiskerLeftIso b' η) = whiskerLeftIso e η ≪≫ (whiskerRightIso σ R' ≪≫ α_ a' b' R') := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc]

/-- Shape Q for a 2 → 1 step (a merge: `(α_).symm ≪≫ wr σ R`): it commutes with a cell on the rest. -/
theorem xlc_passBefore21 {o₀ o₁ o₂ o₃ : C} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {e' : o₀ ⟶ o₂} {R R' : o₂ ⟶ o₃} (σ : a ≫ b ≅ e') (η : R ≅ R') :
    ((α_ a b R).symm ≪≫ whiskerRightIso σ R) ≪≫ whiskerLeftIso e' η = whiskerLeftIso a (whiskerLeftIso b η) ≪≫ ((α_ a b R').symm ≪≫ whiskerRightIso σ R') := by
  ext; simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]

end TwoDualizableData
end Cattrace
