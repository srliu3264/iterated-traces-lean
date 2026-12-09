import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b1

/-!
# Region 6f₄b₂: the slide across an inverse associator in its blocks normal form (BRK-A′ read as an iso)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; Stage 3 M-half (A), Region6f4b). LA's BRK-A′
(`braid_slide_assocInv_eq_mate X Y Z W`, hom level): the slide `braidNat (𝟙 X) (assocInv Y Z W)` is the inverse of the slide across `a_{Y,Z,W}`,
dressed by the unit of `a_{Y,Z,W} ⊗ X ⊣ a•_{Y,Z,W} ⊗ X` behind and the counit of `X ⊗ a_{Y,Z,W} ⊣ X ⊗ a•_{Y,Z,W}` in front. Here as an iso
(`slideAssocInvMate`, `braidNat_assocInv_eq_mate_iso`), and with the inverse slide in its blocks normal form `slideAssocNF` (Region6f4b₁):
`slideAssocInvNF`, `braidNat_assocInv_eq_NF`. The instance `(S, R, R', S')` is the middle associator slide of `cyclicShiftSlideZMidE` (T20b).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- BRK-A′ as an iso: `braidNat (𝟙 X) (assocInv Y Z W)` is the inverted slide across `a_{Y,Z,W}` dressed by `η_{a ⊗ X}` behind and `ε_{X ⊗ a}`
in front. -/
def slideAssocInvMate (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ≫ braid X ((Y ⊗ Z) ⊗ W) ≅ braid X (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ braid X ((Y ⊗ Z) ⊗ W)) (whiskerRightEquivUnit (assocUnit Y Z W) X) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y Z W) (whiskerRightIso (braidNat (𝟙 X) (assoc Y Z W)).symm (assocInv Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y Z W)) (braid X (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    Iso.refl _

/-- **BRK-A′ as an iso identity.** -/
theorem braidNat_assocInv_eq_mate_iso (X Y Z W : B) : braidNat (𝟙 X) (assocInv Y Z W) = slideAssocInvMate X Y Z W := by
  ext
  rw [braid_slide_assocInv_eq_mate]
  simp only [slideAssocInvMate, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The slide across `a•_{Y,Z,W}` in its **blocks normal form**: BRK-A′'s dressing with the inverted slide across `a_{Y,Z,W}` written as
`slideAssocNF⁻¹`. -/
def slideAssocInvNF (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ≫ braid X ((Y ⊗ Z) ⊗ W) ≅ braid X (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ braid X ((Y ⊗ Z) ⊗ W)) (whiskerRightEquivUnit (assocUnit Y Z W) X) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y Z W) (whiskerRightIso (slideAssocNF X Y Z W).symm (assocInv Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y Z W)) (braid X (Y ⊗ (Z ⊗ W)) ≫ (assocInv Y Z W ⊗ₘ 𝟙 X)) ≪⊗≫
    Iso.refl _

/-- **The slide across an inverse associator is its blocks normal form.** -/
theorem braidNat_assocInv_eq_NF (X Y Z W : B) : braidNat (𝟙 X) (assocInv Y Z W) = slideAssocInvNF X Y Z W := by
  rw [braidNat_assocInv_eq_mate_iso]
  unfold slideAssocInvMate slideAssocInvNF
  rw [braidNat_assoc_eq_NF]

end BraidedMonoidalBicategory
end Cattrace
