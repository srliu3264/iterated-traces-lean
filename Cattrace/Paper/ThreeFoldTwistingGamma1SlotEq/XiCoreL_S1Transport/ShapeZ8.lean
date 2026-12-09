import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Mate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-! # `XiCoreL_S1Transport.ShapeZ8`: the Z shape, piece A — the mate at the a-letter of the last end, for a general rest

The a-letter `a(u,Z,T)` of the Z brick's last end: `squarePaste (assocNat F eZ eT) E₆` (the statement's sixth 𝕋/𝔼 squares at the idle cells)
is the a•-letter's pasted square `S₁ = squarePaste (assocInvNat F U_Z U_T) (E₁core Z T)` (zam's `core_eq` form, inside G4's `sinkRegroup F Z T`),
inverted and carried across `a ⊣ a•` by `assocUnit`, with the idle cells leaving as frames. The W brick's `ShapeW_B7_Mate` proves this at the
rest `(Z₁ ⊗ Z₂) ⊗ T`; here the same route (`xcLS1_tw_B7_assocInvNat_symm_eq_vmate`, `xcLS1_tw_B7_unmate`, `xcLS1_tw_B7_eraseTriL_symm_eq_vmate`,
the vertical-mate calculus) is run for a general rest `Y`, then at `Y := T.eval` with the two idle cells `eZ`, `eT`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section MateGen
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (W Y : B)

/-- `𝔼`'s a-letter square at the idle rest `U_Y`, for a general rest `Y`. -/
abbrev xcLS1_tz_E₆₀ :=
  ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 Y) ≪≫
    whiskerLeftIso _ (leftTwoUnitor W Y) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) (𝟙 Y)) _ ≪≫ α_ _ _ _

/-- The a•-letter's pasted square (zam's `core_eq` form) at the rest `Y`. -/
abbrev xcLS1_tz_S₁ := squarePaste (assocInvNat F (𝟙 W) (𝟙 Y)) (xcLS1_tw_E₁core W Y)

/-- `E₆₀⁻¹` is the pasting of `a_{(U_I,U_W,U_Y)}⁻¹` with `leftTwoUnitor⁻¹` (right unitor appended), then `eraseTensR⁻¹` on the strand. -/
theorem xcLS1_tz_E₆₀_symm_eq :
    (xcLS1_tz_E₆₀ W Y).symm =
      compNat (assocNat (𝟙 (unitObj B)) (𝟙 W) (𝟙 Y)).symm ((leftTwoUnitor W Y).symm ≪≫ (ρ_ (lunit W ⊗ₘ 𝟙 Y)).symm) ≪≫
        whiskerRightIso (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 Y)).symm (𝟙 (W ⊗ Y)) := by
  ext
  simp only [xcLS1_tz_E₆₀, compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [rightUnitor_inv_naturality, rightUnitor_comp_inv]
  simp only [Category.assoc, whiskerLeft_comp]

/-- `E₁core` is the vertical mate of `E₆₀` along the counit of `a_{I,W,Y}`. -/
theorem xcLS1_tz_E₁core_symm_eq_vmate :
    (xcLS1_tw_E₁core W Y).symm =
      vmate (assocCounit (unitObj B) W Y) (λ_ (𝟙 (W ⊗ Y))).symm (xcLS1_tz_E₆₀ W Y).symm := by
  rw [xcLS1_tz_E₆₀_symm_eq, vmate_trans_whiskerRightIso,
    vmate_compNat _ _ (assocUnit (unitObj B) W Y) (assocCounit (unitObj B) W Y)
      ((assocEquiv B).app (unitObj B, W, Y)).left_triangle_hom,
    ← xcLS1_tw_B7_assocInvNat_symm_eq_vmate, ← xcLS1_tw_B7_eraseTriL_symm_eq_vmate, Iso.symm_symm_eq]
  ext
  simp only [xcLS1_tw_E₁core, compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
  rw [rightUnitor_comp_inv]

/-- **The mate at `U_Y`**: the pasted square of `a_{(F,U_W,U_Y)}` with `E₆₀` is `S₁`, inverted and carried across `a ⊣ a•` by `assocUnit`. -/
theorem xcLS1_tz_mate₀ :
    squarePaste (assocNat F (𝟙 W) (𝟙 Y)) (xcLS1_tz_E₆₀ W Y) =
      ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (assocUnit (y₁ ⊗ y₂) W Y) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assoc (y₁ ⊗ y₂) W Y) ((xcLS1_tz_S₁ F W Y).symm ≪≫ ρ_ _) := by
  have hS : (xcLS1_tz_S₁ F W Y).symm =
      vmate (assocCounit (y₁ ⊗ y₂) W Y) (λ_ (𝟙 (W ⊗ Y))).symm
        (squarePaste (assocNat F (𝟙 W) (𝟙 Y)) (xcLS1_tz_E₆₀ W Y)).symm := by
    rw [xcLS1_tz_S₁, squarePaste_eq_compNat_symm, squarePaste_eq_compNat_symm, Iso.symm_symm_eq, Iso.symm_symm_eq,
      xcLS1_tw_B7_assocInvNat_symm_eq_vmate, xcLS1_tz_E₁core_symm_eq_vmate,
      ← vmate_compNat _ _ (assocUnit (unitObj B) W Y) (assocCounit (unitObj B) W Y)
        (((assocEquiv B).app (unitObj B, W, Y)).left_triangle_hom)]
  have h := xcLS1_tw_B7_unmate (assocCounit (y₁ ⊗ y₂) W Y) (assocUnit (y₁ ⊗ y₂) W Y)
    (assoc_left_triangle _ _ _) (squarePaste (assocNat F (𝟙 W) (𝟙 Y)) (xcLS1_tz_E₆₀ W Y)).symm
  rw [Iso.symm_symm_eq] at h
  rw [h, hS]

end MateGen

end

end TwoDualizableData

end Cattrace
