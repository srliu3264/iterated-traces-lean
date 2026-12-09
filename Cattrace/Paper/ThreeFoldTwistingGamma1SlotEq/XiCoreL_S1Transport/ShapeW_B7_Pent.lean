import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-! # `XiCoreL_S1Transport.ShapeW_B7_Pent`: the pentagon part of the last end of the W brick

HELPER MODULE (G1 worker, B7 taker, 2026-10-27/30; prefix `xcLS1_tw_B7_`; no `sorry`). Lemma II, pentagon part: G4's last end inserts
`srcNest ⊙ srcNestInv` by the counit `srcNestCounit` and regroups by `pentRev`; the statement's `ψ` inserts `a ⊙ a•` by `assocUnit` and
regroups by `pentVar₁`. The two are the same 2-cell `(a•_{y₁,y₂,W} ⊗ U_Y) ⊙ X ⟶ srcNest ⊙ a•_{y₁,y₂,W⊗Y} ⊙ a•_{(y₁⊗y₂),W,Y} ⊙ X`
(`xcLS1_tw_B7_pent`): both are mates of the pentagonator. The generic fact is `xcLS1_tw_B7_mates_square` (for any `Γ : s₁ ≫ s₂ ≅ g₁ ≫ g₂`
between composites of adjoint equivalences, the full mate inserted by the unit of `s₂` equals the variation (V2)-(V3) inserted by the unit of
`g₁`; only the triangle of `s₂ ⊣ t₂` is used, through `xcLS1_tw_B7_tri_whisker`), applied with `s₂ = srcNest` (`srcNestCounit_eq`, the
composite left triangle `compUnit₂_left_triangle` from `assoc_left_triangle` and `whiskerLeftEquiv_left_triangle`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory

section Mates
variable {B : Type u} [Bicategory.{w, v} B]
variable {a₀ a₁ a₂ a₃ q : B} {s₁ : a₃ ⟶ a₀} {t₁ : a₀ ⟶ a₃} {s₂ : a₀ ⟶ a₁} {t₂ : a₁ ⟶ a₀}
  {g₁ : a₃ ⟶ a₂} {g₁' : a₂ ⟶ a₃} {g₂ : a₂ ⟶ a₁} {g₂' : a₁ ⟶ a₂}

/-- The left triangle of `s₂ ⊣ t₂`, whiskered by a 1-cell `Z` and read with the unitors: the unit then the counit is the identity. -/
theorem xcLS1_tw_B7_tri_whisker (η₂ : 𝟙 a₀ ≅ s₂ ≫ t₂) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 a₁)
    (tri₂ : η₂.hom ▷ s₂ ≫ (α_ s₂ t₂ s₂).hom ≫ s₂ ◁ ε₂.hom = (λ_ s₂).hom ≫ (ρ_ s₂).inv) {Q : B} (Z : a₁ ⟶ Q) :
    (λ_ (s₂ ≫ Z)).inv ≫ η₂.hom ▷ (s₂ ≫ Z) ≫ (α_ s₂ t₂ (s₂ ≫ Z)).hom ≫
      s₂ ◁ ((α_ t₂ s₂ Z).inv ≫ ε₂.hom ▷ Z ≫ (λ_ Z).hom) = 𝟙 (s₂ ≫ Z) := by
  calc _ = 𝟙 _ ⊗≫ (η₂.hom ▷ s₂ ≫ (α_ s₂ t₂ s₂).hom ≫ s₂ ◁ ε₂.hom) ▷ Z ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ s₂).hom ≫ (ρ_ s₂).inv) ▷ Z ⊗≫ 𝟙 _ := by rw [tri₂]
    _ = 𝟙 (s₂ ≫ Z) := by bicategory

/-- **The two transposes of `Γ : s₁ ≫ s₂ ≅ g₁ ≫ g₂` agree**: the full mate (counits of `s₁`, `s₂`; units of `g₁`, `g₂`) inserted by
the unit of `s₂` equals the variation (V2)-(V3) (counit of `s₁`, unit of `g₂`) inserted by the unit of `g₁`. Only the triangle of
`s₂ ⊣ t₂` is used: the other units and counits appear on both sides. -/
theorem xcLS1_tw_B7_mates_square (ε₁ : t₁ ≫ s₁ ≅ 𝟙 a₀) (η₂ : 𝟙 a₀ ≅ s₂ ≫ t₂) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 a₁)
    (tri₂ : η₂.hom ▷ s₂ ≫ (α_ s₂ t₂ s₂).hom ≫ s₂ ◁ ε₂.hom = (λ_ s₂).hom ≫ (ρ_ s₂).inv)
    (η₁' : 𝟙 a₃ ≅ g₁ ≫ g₁') (η₂' : 𝟙 a₂ ≅ g₂ ≫ g₂') (Γ : s₁ ≫ s₂ ≅ g₁ ≫ g₂) (X : a₃ ⟶ q) :
    (λ_ (t₁ ≫ X)).symm ≪≫ whiskerRightIso η₂ (t₁ ≫ X) ≪≫ α_ s₂ t₂ (t₁ ≫ X) ≪≫
      whiskerLeftIso s₂ ((α_ t₂ t₁ X).symm ≪≫
        whiskerRightIso (fullMate (compCounit₂ ε₁ ε₂) (compUnit₂ η₁' η₂') Γ) X ≪≫ α_ g₂' g₁' X) =
    whiskerLeftIso t₁ ((λ_ X).symm ≪≫ whiskerRightIso η₁' X ≪≫ α_ g₁ g₁' X) ≪≫ (α_ t₁ g₁ (g₁' ≫ X)).symm ≪≫
      whiskerRightIso (varSrcLast η₂' (α_ t₁ g₁ g₂ ≪≫ varTgtFirst ε₁ Γ.symm)) (g₁' ≫ X) ≪≫ α_ s₂ g₂' (g₁' ≫ X) := by
  ext
  set V := whiskerLeftIso t₁ ((λ_ X).symm ≪≫ whiskerRightIso η₁' X ≪≫ α_ g₁ g₁' X) ≪≫ (α_ t₁ g₁ (g₁' ≫ X)).symm ≪≫
      whiskerRightIso (varSrcLast η₂' (α_ t₁ g₁ g₂ ≪≫ varTgtFirst ε₁ Γ.symm)) (g₁' ≫ X) ≪≫ α_ s₂ g₂' (g₁' ≫ X) with hV
  calc _ = (λ_ (t₁ ≫ X)).inv ≫ η₂.hom ▷ (t₁ ≫ X) ≫ (s₂ ≫ t₂) ◁ V.hom ≫
        (α_ s₂ t₂ (s₂ ≫ (g₂' ≫ (g₁' ≫ X)))).hom ≫
        s₂ ◁ ((α_ t₂ s₂ (g₂' ≫ (g₁' ≫ X))).inv ≫ ε₂.hom ▷ (g₂' ≫ (g₁' ≫ X)) ≫ (λ_ (g₂' ≫ (g₁' ≫ X))).hom) := by
        simp only [hV, fullMate, compCounit₂, compUnit₂, varSrcLast, varTgtFirst, Iso.trans_hom, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (λ_ (t₁ ≫ X)).inv ≫ 𝟙 a₀ ◁ V.hom ≫ η₂.hom ▷ (s₂ ≫ (g₂' ≫ (g₁' ≫ X))) ≫
        (α_ s₂ t₂ (s₂ ≫ (g₂' ≫ (g₁' ≫ X)))).hom ≫
        s₂ ◁ ((α_ t₂ s₂ (g₂' ≫ (g₁' ≫ X))).inv ≫ ε₂.hom ▷ (g₂' ≫ (g₁' ≫ X)) ≫ (λ_ (g₂' ≫ (g₁' ≫ X))).hom) := by
        rw [← whisker_exchange_assoc]
    _ = V.hom ≫ ((λ_ _).inv ≫ η₂.hom ▷ (s₂ ≫ (g₂' ≫ (g₁' ≫ X))) ≫ (α_ s₂ t₂ (s₂ ≫ (g₂' ≫ (g₁' ≫ X)))).hom ≫
        s₂ ◁ ((α_ t₂ s₂ (g₂' ≫ (g₁' ≫ X))).inv ≫ ε₂.hom ▷ (g₂' ≫ (g₁' ≫ X)) ≫ (λ_ (g₂' ≫ (g₁' ≫ X))).hom)) := by
        rw [leftUnitor_inv_naturality_assoc]
    _ = V.hom := by rw [xcLS1_tw_B7_tri_whisker η₂ ε₂ tri₂, Category.comp_id]
end Mates

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section
section Pent
variable (y₁ y₂ W Y : B) {Q : B} (X : ((y₁ ⊗ y₂) ⊗ W) ⊗ Y ⟶ Q)

/-- **The pentagon part of Lemma II.** -/
theorem xcLS1_tw_B7_pent :
    (λ_ ((assocInv y₁ y₂ W ⊗ₘ 𝟙 Y) ≫ X)).symm ≪≫
        whiskerRightIso (srcNestCounit y₁ y₂ W Y).symm ((assocInv y₁ y₂ W ⊗ₘ 𝟙 Y) ≫ X) ≪≫
        α_ (srcNest y₁ y₂ W Y) (srcNestInv y₁ y₂ W Y) ((assocInv y₁ y₂ W ⊗ₘ 𝟙 Y) ≫ X) ≪≫
        whiskerLeftIso (srcNest y₁ y₂ W Y)
          ((α_ (srcNestInv y₁ y₂ W Y) (assocInv y₁ y₂ W ⊗ₘ 𝟙 Y) X).symm ≪≫
            whiskerRightIso (α_ (𝟙 y₁ ⊗ₘ assocInv y₂ W Y) (assocInv y₁ (y₂ ⊗ W) Y) (assocInv y₁ y₂ W ⊗ₘ 𝟙 Y) ≪≫
              pentRev y₁ y₂ W Y) X ≪≫
            α_ (assocInv y₁ y₂ (W ⊗ Y)) (assocInv (y₁ ⊗ y₂) W Y) X) =
      whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ 𝟙 Y)
          ((λ_ X).symm ≪≫ whiskerRightIso (assocUnit (y₁ ⊗ y₂) W Y) X ≪≫ α_ (assoc (y₁ ⊗ y₂) W Y) (assocInv (y₁ ⊗ y₂) W Y) X) ≪≫
        (α_ (assocInv y₁ y₂ W ⊗ₘ 𝟙 Y) (assoc (y₁ ⊗ y₂) W Y) (assocInv (y₁ ⊗ y₂) W Y ≫ X)).symm ≪≫
        whiskerRightIso (pentVar₁ y₁ y₂ W Y) (assocInv (y₁ ⊗ y₂) W Y ≫ X) ≪≫
        α_ (assoc y₁ (y₂ ⊗ W) Y) ((𝟙 y₁ ⊗ₘ assoc y₂ W Y) ≫ assocInv y₁ y₂ (W ⊗ Y)) (assocInv (y₁ ⊗ y₂) W Y ≫ X) ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ W) Y)
          (α_ (𝟙 y₁ ⊗ₘ assoc y₂ W Y) (assocInv y₁ y₂ (W ⊗ Y)) (assocInv (y₁ ⊗ y₂) W Y ≫ X)) ≪≫
        (α_ (assoc y₁ (y₂ ⊗ W) Y) (𝟙 y₁ ⊗ₘ assoc y₂ W Y)
          (assocInv y₁ y₂ (W ⊗ Y) ≫ (assocInv (y₁ ⊗ y₂) W Y ≫ X))).symm := by
  have h := xcLS1_tw_B7_mates_square (whiskerRightEquivCounit (assocCounit y₁ y₂ W) Y)
    (compUnit₂ (assocUnit y₁ (y₂ ⊗ W) Y) (whiskerLeftEquivUnit y₁ (assocUnit y₂ W Y)))
    (compCounit₂ (assocCounit y₁ (y₂ ⊗ W) Y) (whiskerLeftEquivCounit y₁ (assocCounit y₂ W Y)))
    (compUnit₂_left_triangle _ _ _ _ (BraidedMonoidalBicategory.assoc_left_triangle y₁ (y₂ ⊗ W) Y)
      (whiskerLeftEquiv_left_triangle y₁ (assocUnit y₂ W Y) (assocCounit y₂ W Y) (BraidedMonoidalBicategory.assoc_left_triangle y₂ W Y)))
    (assocUnit (y₁ ⊗ y₂) W Y) (assocUnit y₁ y₂ (W ⊗ Y)) (pentagonator y₁ y₂ W Y) X
  rw [srcNestCounit_eq, Iso.symm_symm_eq, pentRev, Iso.self_symm_id_assoc, h, pentVar₁]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  bicategory

end Pent
end
end TwoDualizableData
end Cattrace
