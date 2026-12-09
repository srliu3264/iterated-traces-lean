import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.EqStepsA25
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex

/-!
# The brick-4 helpers of the blocks 25, 31 and 35 (`chainNat4`, `srcAcrossTree4`, `srcAcrossTree4_eq`, `g1eASrcAcross4_symm_eq`; G3, from Hex35.lean), moved here from `EqStepsA31`: the helper module before G3's `Hex25` modules of `Blk25`
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

-- G3: shared by blocks 25, 31 and 35 (from Hex35.lean; moved here from EqStepsA31): chainNat4, srcAcrossTree4, srcAcrossTree4_eq, g1eASrcAcross4_symm_eq
namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Chain4

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- `chainNat` in brick 4's association `(((L₁L₂)L₃)L₄)(L₅(L₆L₇))`: the transport of an event on the rest across the
crossing word of squares 31 and 35 (`rfl`). -/
def chainNat4 {Z₁ Z₁' Z₂ Z₂' W₁ W₁' W₂ W₂' T T' : B} (z₁ : Z₁ ⟶ Z₁') (z₂ : Z₂ ⟶ Z₂') (w₁ : W₁ ⟶ W₁') (w₂ : W₂ ⟶ W₂')
    (t : T ⟶ T') :=
  compNat (compNat (compNat (compNat (whiskerNatLeft z₁ (whiskerNatLeft z₂ (assocInvNat w₁ w₂ t)))
      (assocInvNat z₁ z₂ ((w₁ ⊗ₘ w₂) ⊗ₘ t))) (assocInvNat (z₁ ⊗ₘ z₂) (w₁ ⊗ₘ w₂) t))
      (whiskerNatRight (braidNat (z₁ ⊗ₘ z₂) (w₁ ⊗ₘ w₂)) t))
    (compNat (assocNat (w₁ ⊗ₘ w₂) (z₁ ⊗ₘ z₂) t)
      (compNat (assocNat w₁ w₂ ((z₁ ⊗ₘ z₂) ⊗ₘ t)) (whiskerNatLeft w₁ (whiskerNatLeft w₂ (assocNat z₁ z₂ t)))))

end Chain4

end BraidedMonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The seven letters of the source brick pasted in brick 4's association. -/
def srcAcrossTree4 (d : TwoDualizableData A) (T : B) :=
  compNat (compNat (compNat (compNat (srcAcrossL1 d T) (assocInvNat (𝟙 A) (𝟙 d.dual) ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 T)))
        (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ e8Ins d) (𝟙 T)))
      (whiskerNatRight (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ e8Ins d)) (𝟙 T)))
    (compNat (assocNat (𝟙 A ⊗ₘ e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 T))
      (compNat (assocNat (𝟙 A) (e8Ins d) ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 T)) (srcAcrossL7 d T)))

/-- Brick 4's pasting is brick 5's conjugated by the associator between the two associations. -/
theorem srcAcrossTree4_eq (d : TwoDualizableData A) (T : B) :
    srcAcrossTree4 d T =
      whiskerLeftIso _ (α_ _ _ _) ≪≫ (srcAcrossRest d T).symm ≪≫ whiskerRightIso (α_ _ _ _).symm _ := by
  rw [srcAcrossRest_symm_eq]; exact compNat_assoc _ _ _

/-- The generated brick 4 (`srcAcrossRest` between coherence isos) is the pasting of the letters in its association. -/
theorem g1eASrcAcross4_symm_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eASrcAcross4 d M N P).symm = srcAcrossTree4 d (d.dual ⊗ A) := by
  rw [srcAcrossTree4_eq]
  ext
  simp only [g1eASrcAcross4, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.refl_inv, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end

end TwoDualizableData

end Cattrace

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

end

end TwoDualizableData

end Cattrace
