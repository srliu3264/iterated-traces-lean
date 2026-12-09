import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b8h

/-!
# Region 6f₄b₁₀a of the MIRROR mate identity: the slide block's flat chain split into head and tail

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b10a` (md5 ec6d8e2d; Stage 3 M-half (A), normal form of `Λ_Rᵐ`). `slideRHexRMidNFHead` and `slideRHexRMidFlat_eq_head_tail` (generic; twins at SU2's argument lists).
Generic declarations are twins at SU2's argument lists (`slide… ↦ slideR…`, `HexS ↦ HexR`, `bnd14… ↦ bndR14…`); generator `BB/cs/s3/gen_region.py` on
`gm.py` (objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`,
`whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`,
`braidNatSndViaBreen X Y Z ↦ braidNatFstViaBreenR Z Y X`, `breenFramedIsoMirror ↦ breenFramedIsoMirrorR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideHexSMidNFHead` (lower module Region6f4b10a). -/
def slideRHexRMidNFHead (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X) ≫ braid ((Z ⊗ Y) ⊗ W) X ≅
      assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ (𝟙 W ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y ≫ (𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y)) ≫ (𝟙 X ⊗ₘ assocInv Z Y W) :=
  Iso.refl _ ≪⊗≫ slideRC1Head X Y Z W ≪⊗≫ slideRBnd14NF X Y Z W ≪⊗≫
    slideRC4Yb X Y Z W ≪⊗≫ slideRBnd45NF X Y Z W ≪⊗≫
    slideRBnd56NF X Y Z W ≪⊗≫ slideRC6Yb X Y Z W ≪⊗≫
    slideRBnd67NF X Y Z W ≪⊗≫ Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `slideHexSMidFlat_eq_head_tail` (lower module Region6f4b10a). -/
theorem slideRHexRMidFlat_eq_head_tail (X Y Z W : B) :
    slideRHexRMidFlat X Y Z W = (Iso.refl _ ≪⊗≫ slideRHexRMidNFHead X Y Z W ≪⊗≫
      slideRC7Tail X Y Z W ≪⊗≫ Iso.refl _ : ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (hexRTgt W Z Y ⊗ₘ 𝟙 X) ≫ (assocInv Z Y W ⊗ₘ 𝟙 X)) ≫ braid ((Z ⊗ Y) ⊗ W) X ≅
      braid (W ⊗ (Z ⊗ Y)) X ≫ ((𝟙 X ⊗ₘ assocInv W Z Y) ≫ ((𝟙 X ⊗ₘ (braid W Z ⊗ₘ 𝟙 Y)) ≫ (𝟙 X ⊗ₘ assoc Z W Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid W Y))) ≫ (𝟙 X ⊗ₘ assocInv Z Y W))) := by
  rw [slideRHexRMidFlat_regroup₄, slideRBnd14_eq_NF, slideRBnd45_eq_NF, slideRBnd56_eq_NF, slideRBnd67_eq_NF]
  unfold slideRHexRMidNFHead
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

