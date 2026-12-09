import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafShapes

/-!
# The conjugation ladders: the generic shape P (the content BEFORE the step)

The twin of `xlc_passBefore` (XiLAssemblyCoreSegLTools) for a step whose window lies AFTER the content's letter: the rung cast opens the
content's one letter `s` into the two letters `a ≫ b` spliced before the rest (`whiskerRightIso O R ≪≫ α_ a b R`), and a cell `D` on the rest
commutes with it (whisker exchange and the naturality of the associator). `xlc_passAfter12` for an opening `O : s ≅ a ≫ b`,
`xlc_passAfter21` for a closing `O : a ≫ b ≅ s`. Every bicategory. SCOPE_CONJ.md §2–3 (shape P; G1 hand CL, 2026-10-31).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Shape P, 1 → 2**: a cell `D` on the rest after the content's letter `s` commutes with the opening `O : s ≅ a ≫ b` spliced
before the rest (the rung cast `whiskerRightIso O R ≪≫ α_ a b R`). -/
theorem xlc_passAfter12 {o₀ o₁ o₂ o₃ : C} {s : o₀ ⟶ o₂} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} (O : s ≅ a ≫ b) {R R' : o₂ ⟶ o₃} (D : R ≅ R') :
    whiskerLeftIso s D ≪≫ (whiskerRightIso O R' ≪≫ α_ a b R') = (whiskerRightIso O R ≪≫ α_ a b R) ≪≫ whiskerLeftIso a (whiskerLeftIso b D) := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right]

/-- **Shape P, 2 → 1**: a cell `D` on the rest after the two letters `a ≫ b` commutes with their closing `O : a ≫ b ≅ s` spliced before the
rest (the rung cast `(α_ a b R).symm ≪≫ whiskerRightIso O R`). -/
theorem xlc_passAfter21 {o₀ o₁ o₂ o₃ : C} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {s : o₀ ⟶ o₂} (O : a ≫ b ≅ s) {R R' : o₂ ⟶ o₃} (D : R ≅ R') :
    whiskerLeftIso a (whiskerLeftIso b D) ≪≫ ((α_ a b R').symm ≪≫ whiskerRightIso O R') = ((α_ a b R).symm ≪≫ whiskerRightIso O R) ≪≫ whiskerLeftIso s D := by
  ext; simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

end TwoDualizableData
end Cattrace
