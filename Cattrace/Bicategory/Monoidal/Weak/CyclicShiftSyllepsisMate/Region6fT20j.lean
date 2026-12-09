import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f, Θ-half, Stage 3, part 20j — (M): the `a•`-naturality through the counit is the `a`-naturality through the counit

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` H2, the frame step between the chain's
`a_{(U_R,U_S,b)}` (slide_Q⁻¹'s `assocNat`, Region6f3d1) and SL-L's `(a•)_{(U_R,U_S,b)}` (Region6fT20f)). For `h : Z ⟶ Z'`:
`(a•)_{(U_X,U_Y,h)}⁻¹ ▷ a_{Z'} ; (U_X ⊗ (U_Y ⊗ h)) ◁ ε^a_{Z'}  =  a•_Z ◁ a_{(U_X,U_Y,h)} ; ε^a_Z ▷ (U_X ⊗ (U_Y ⊗ h))` (`assocInvNat_symm_counit_eq`, as isomorphisms with
the unitors): the mate relation `assocInvNat_symm_eq_vmate_weak` (DC, AssocInvNatSymmVmateWeak) unfolded (`vmate`), one exchange
(`whiskerIso_exchange_left_right`) and the left triangle of `a ⊣ a•` (`assocUnit_assocCounit_left`, AssocEquivTriangles; here as `assocUnit_assocCounit_left_iso`).
Generic in `[MonoidalBicategoryWeak B]`; the right-hand side is named `assocNatCounitCell X Y h`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The left triangle of `a ⊣ a•` as an equality of isomorphisms. -/
theorem assocUnit_assocCounit_left_iso (X Y Z : B) :
    whiskerRightIso (assocUnit X Y Z) (assoc X Y Z) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc X Y Z) (assocCounit X Y Z) =
      λ_ (assoc X Y Z) ≪≫ (ρ_ (assoc X Y Z)).symm := by
  ext
  simpa using assocUnit_assocCounit_left X Y Z

/-- The inner cell of the vertical mate: `a•_Z ◁ a_{(U,U,h)}` followed by `ε^a_Z`. -/
def assocNatCounitCell (X Y : B) {Z Z' : B} (h : Z ⟶ Z') :
    (assocInv X Y Z ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ h)) ≫ assoc X Y Z' ≅ 𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (assocInv X Y Z) (assocNat (𝟙 X) (𝟙 Y) h) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocCounit X Y Z) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h)) ≪≫ λ_ _

/-- **(M)** the inverted `a•`-naturality followed by `ε^a` on the new associator pair equals the `a`-naturality followed by `ε^a` on the old one. -/
theorem assocInvNat_symm_counit_eq (X Y : B) {Z Z' : B} (h : Z ⟶ Z') :
    whiskerRightIso (assocInvNat (𝟙 X) (𝟙 Y) h).symm (assoc X Y Z') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h)) (assocCounit X Y Z') ≪≫ ρ_ _ =
      assocNatCounitCell X Y h := by
  rw [assocInvNat_symm_eq_vmate_weak]
  -- step 1: regroup — the vertical mate's inner cell `S'` whiskered by `a• ≫ a`, then `ε` on `a• ≫ a` (the exchange pair)
  have e₁ : whiskerRightIso (vmate (assocCounit X Y Z) (assocUnit X Y Z') (assocNat (𝟙 X) (𝟙 Y) h).symm) (assoc X Y Z') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h)) (assocCounit X Y Z') ≪≫ ρ_ _ =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ h)) (whiskerRightIso (assocUnit X Y Z') (assoc X Y Z')) ≪⊗≫
        (whiskerRightIso (assocNatCounitCell X Y h) (assocInv X Y Z' ≫ assoc X Y Z') ≪≫
          whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h)) (assocCounit X Y Z')) ≪⊗≫
        Iso.refl _ := by
    unfold vmate assocNatCounitCell
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e₁, ← BraidedMonoidalBicategory.whiskerIso_exchange_left_right]
  -- step 2: the triangle
  have e₂ : (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ h)) (whiskerRightIso (assocUnit X Y Z') (assoc X Y Z')) ≪⊗≫
        (whiskerLeftIso ((assocInv X Y Z ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ h)) ≫ assoc X Y Z') (assocCounit X Y Z') ≪≫
          whiskerRightIso (assocNatCounitCell X Y h) (𝟙 _)) ≪⊗≫
        Iso.refl _ : (assocInv X Y Z ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ h)) ≫ assoc X Y Z' ≅ 𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h)) =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ h))
          (whiskerRightIso (assocUnit X Y Z') (assoc X Y Z') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc X Y Z') (assocCounit X Y Z')) ≪⊗≫
        whiskerRightIso (assocNatCounitCell X Y h) (𝟙 _) ≪⊗≫
        Iso.refl _ := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e₂, assocUnit_assocCounit_left_iso]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end MonoidalBicategory
end Cattrace
