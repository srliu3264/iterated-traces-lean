import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeakMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 20j — (M)ᵐ: the `a`-naturality through the inverted unit is the `a•`-naturality through the inverted unit

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20j` (md5 61cca25b; `P0_THETA_REGIONS.md` H2, the frame step between the chain's
`a•`-naturality of slide_Zᵐ⁻¹ and SL-Rᵐ's `a`-naturality). Generic in `[MonoidalBicategoryWeak B]`, each declaration the letterwise mirror of CR's at the
same argument list (`assoc X Y Z ↔ assocInv Z Y X`, `assocNat f g h ↔ assocInvNat h g f`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`; generator `BB/cs/s3/gen_region.py` on `gm.py`):
`assocCounit_assocUnit_left_iso X Y Z` (the left triangle of `a• ⊣ a` at `(Z, Y, X)` as an equality of isomorphisms; from the landed
`assocUnit_assocCounit_left_mirror`, ThreeBlockCells/AssocEquivTrianglesMirror), `assocInvNatUnitCell X Y h` (the inner cell of the vertical mate),
and `assocNat_symm_unit_eq X Y h` — for `h : Z ⟶ Z'`, the inverted `a`-naturality at `(h, U_Y, U_X)` followed by `(η^a)⁻¹` on the new associator pair
equals the `a•`-naturality followed by `(η^a)⁻¹` on the old one. Proof as CR's: the mate relation — here G2 hand o5's
`assocInvNat_symm_eq_vmate_weak_mirror` (ThreeBlockCells/AssocInvNatSymmVmateWeakMirror), the mirror twin of DC's lemma — unfolded (`vmate`), one
exchange (`whiskerIso_exchange_left_right`, lower Region6f3d2, generic) and the triangle.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The letterwise mirror of `assocUnit_assocCounit_left_iso` (lower module Region6fT20j). -/
theorem assocCounit_assocUnit_left_iso (X Y Z : B) :
    whiskerRightIso ((assocCounit Z Y X).symm) (assocInv Z Y X) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv Z Y X) ((assocUnit Z Y X).symm) =
      λ_ (assocInv Z Y X) ≪≫ (ρ_ (assocInv Z Y X)).symm := by
  ext
  simpa using assocUnit_assocCounit_left_mirror X Y Z

/-- The letterwise mirror of `assocNatCounitCell` (lower module Region6fT20j). -/
def assocInvNatUnitCell (X Y : B) {Z Z' : B} (h : Z ⟶ Z') :
    (assoc Z Y X ≫ (h ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ≫ assocInv Z' Y X ≅
      (h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X :=
  α_ _ _ _ ≪≫ whiskerLeftIso (assoc Z Y X) (assocInvNat h (𝟙 Y) (𝟙 X)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((assocUnit Z Y X).symm) ((h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≪≫ λ_ _

/-- The letterwise mirror of `assocInvNat_symm_counit_eq` (lower module Region6fT20j). -/
theorem assocNat_symm_unit_eq (X Y : B) {Z Z' : B} (h : Z ⟶ Z') :
    whiskerRightIso (assocNat h (𝟙 Y) (𝟙 X)).symm (assocInv Z' Y X) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ((assocUnit Z' Y X).symm) ≪≫ ρ_ _ =
      assocInvNatUnitCell X Y h := by
  rw [assocInvNat_symm_eq_vmate_weak_mirror]
  have e₁ : whiskerRightIso (vmate ((assocUnit Z Y X).symm) ((assocCounit Z' Y X).symm) (assocInvNat h (𝟙 Y) (𝟙 X)).symm) (assocInv Z' Y X) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ((h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ((assocUnit Z' Y X).symm) ≪≫ ρ_ _ = Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc Z Y X ≫ (h ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) (whiskerRightIso ((assocCounit Z' Y X).symm) (assocInv Z' Y X)) ≪⊗≫ (whiskerRightIso (assocInvNatUnitCell X Y h) (assoc Z' Y X ≫ assocInv Z' Y X) ≪≫ whiskerLeftIso ((h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ((assocUnit Z' Y X).symm)) ≪⊗≫ Iso.refl _ := by
    unfold vmate assocInvNatUnitCell
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e₁, ← BraidedMonoidalBicategory.whiskerIso_exchange_left_right]
  have e₂ : (Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc Z Y X ≫ (h ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) (whiskerRightIso ((assocCounit Z' Y X).symm) (assocInv Z' Y X)) ≪⊗≫ (whiskerLeftIso ((assoc Z Y X ≫ (h ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ≫ assocInv Z' Y X) ((assocUnit Z' Y X).symm) ≪≫ whiskerRightIso (assocInvNatUnitCell X Y h) (𝟙 _)) ≪⊗≫ Iso.refl _ : (assoc Z Y X ≫ (h ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ≫ assocInv Z' Y X ≅ (h ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) = Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc Z Y X ≫ (h ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) (whiskerRightIso ((assocCounit Z' Y X).symm) (assocInv Z' Y X) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv Z' Y X) ((assocUnit Z' Y X).symm)) ≪⊗≫ whiskerRightIso (assocInvNatUnitCell X Y h) (𝟙 _) ≪⊗≫ Iso.refl _ := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e₂, assocCounit_assocUnit_left_iso]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end MonoidalBicategory
end Cattrace

