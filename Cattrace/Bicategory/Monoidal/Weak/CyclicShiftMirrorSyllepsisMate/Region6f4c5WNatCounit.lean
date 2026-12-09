import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h

/-!
# Region 6f4c5WNatCounit of the MIRROR mate identity: FN#2ᵐ — the window lemma `cyclicShiftMirrorA6_natCounit`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c5WNatCounit` (md5 6533d9ff; Stage 3 M-half (A), CS's P0_M_A_REGIONS, rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The statements are the letterwise images of SU3's frozen statements (the move modules cite them verbatim); the proofs are transcribed.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftA6_assocNat_eq_unit_assocInvNat_counit` (lower module Region6f4c5WNatCounit). -/
private theorem cyclicShiftMirrorA6_assocNat_eq_unit_assocInvNat_counit {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ⊗≫ (assocInvNat h g f).hom ⊗≫
      𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f)) = 𝟙 ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ⊗≫
      (assocCounit Z Y X).inv ▷ ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ⊗≫
      assocInv Z Y X ◁ ((assocNat h g f).inv ▷ assocInv Z' Y' X') ⊗≫
      (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f)) ◁ (assocUnit Z' Y' X').inv ⊗≫
      𝟙 (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f)) := by
  have hv : (assocNat h g f).inv = (ρ_ _).inv ≫ (assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ◁ (assocCounit Z' Y' X').inv ≫ (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ assoc Z Y X ◁ (assocInvNat h g f).hom ≫ (α_ _ _ _).inv ≫ (assocUnit Z Y X).inv ▷ ((h ⊗ₘ g) ⊗ₘ f) ≫ (λ_ ((h ⊗ₘ g) ⊗ₘ f)).hom) ▷ assoc Z' Y' X' := by
    have e := congrArg Iso.hom (assocInvNat_symm_eq_vmate_weak_mirror f g h)
    rw [vmate_hom] at e
    exact e
  symm
  calc _ = 𝟙 _ ⊗≫ (assocCounit Z Y X).inv ▷ ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ⊗≫
        (assocInv Z Y X ≫ assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ◁ ((assocCounit Z' Y' X').inv ▷ assocInv Z' Y' X') ⊗≫
        ((𝟙 _ ⊗≫ (assocInv Z Y X ≫ assoc Z Y X) ◁ (assocInvNat h g f).hom ⊗≫ assocInv Z Y X ◁ ((assocUnit Z Y X).inv ▷ ((h ⊗ₘ g) ⊗ₘ f)) ⊗≫ 𝟙 _ : (assocInv Z Y X ≫ assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ≫ assocInv Z' Y' X' ⟶ assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f)) ▷ (assoc Z' Y' X' ≫ assocInv Z' Y' X') ≫ (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f)) ◁ (assocUnit Z' Y' X').inv) ⊗≫
        𝟙 _ := by
        rw [hv]; bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit Z Y X).inv ▷ ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ⊗≫
          (assocInv Z Y X ≫ assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ◁ ((assocCounit Z' Y' X').inv ▷ assocInv Z' Y' X') ⊗≫
          (((assocInv Z Y X ≫ assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ≫ assocInv Z' Y' X') ◁ (assocUnit Z' Y' X').inv ≫ (𝟙 _ ⊗≫ (assocInv Z Y X ≫ assoc Z Y X) ◁ (assocInvNat h g f).hom ⊗≫ assocInv Z Y X ◁ ((assocUnit Z Y X).inv ▷ ((h ⊗ₘ g) ⊗ₘ f)) ⊗≫ 𝟙 _ : (assocInv Z Y X ≫ assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ≫ assocInv Z' Y' X' ⟶ assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f)) ▷ 𝟙 _) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocCounit Z Y X).inv ▷ ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ⊗≫
          (assocInv Z Y X ≫ assoc Z Y X ≫ (h ⊗ₘ (g ⊗ₘ f))) ◁ ((assocCounit Z' Y' X').inv ▷ assocInv Z' Y' X' ≫ (α_ (assocInv Z' Y' X') (assoc Z' Y' X') (assocInv Z' Y' X')).hom ≫ assocInv Z' Y' X' ◁ (assocUnit Z' Y' X').inv) ⊗≫
          (assocInv Z Y X ≫ assoc Z Y X) ◁ (assocInvNat h g f).hom ⊗≫
          assocInv Z Y X ◁ ((assocUnit Z Y X).inv ▷ ((h ⊗ₘ g) ⊗ₘ f)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocCounit Z Y X).inv ▷ ((h ⊗ₘ (g ⊗ₘ f)) ≫ assocInv Z' Y' X') ≫ (assocInv Z Y X ≫ assoc Z Y X) ◁ (assocInvNat h g f).hom) ⊗≫
          assocInv Z Y X ◁ ((assocUnit Z Y X).inv ▷ ((h ⊗ₘ g) ⊗ₘ f)) ⊗≫
          𝟙 _ := by
        rw [assocUnit_assocCounit_left_mirror X' Y' Z']; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (assocInvNat h g f).hom ≫ (assocCounit Z Y X).inv ▷ (assocInv Z Y X ≫ ((h ⊗ₘ g) ⊗ₘ f))) ⊗≫
          assocInv Z Y X ◁ ((assocUnit Z Y X).inv ▷ ((h ⊗ₘ g) ⊗ₘ f)) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInvNat h g f).hom ⊗≫ ((assocCounit Z Y X).inv ▷ assocInv Z Y X ≫ (α_ (assocInv Z Y X) (assoc Z Y X) (assocInv Z Y X)).hom ≫ assocInv Z Y X ◁ (assocUnit Z Y X).inv) ▷ ((h ⊗ₘ g) ⊗ₘ f) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        rw [assocUnit_assocCounit_left_mirror X Y Z]; bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA6_natCounit` (lower module Region6f4c5WNatCounit). -/
theorem cyclicShiftMirrorA6_natCounit (R R' S S' : B) :
    𝟙 ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R) ⊗≫
      (assocInvNat (braid S' S) (𝟙 R') (𝟙 R)).hom ⊗≫
      𝟙 (assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) =
      𝟙 ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R) ⊗≫
      (assocCounit (S' ⊗ S) R' R).inv ▷ ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R) ⊗≫
      (assocInv (S' ⊗ S) R' R) ◁ ((assocNat (braid S' S) (𝟙 R') (𝟙 R)).inv ▷ (assocInv (S ⊗ S') R' R)) ⊗≫
      (assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ◁ ((assocUnit (S ⊗ S') R' R).inv) ⊗≫
      𝟙 (assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) := by
  exact cyclicShiftMirrorA6_assocNat_eq_unit_assocInvNat_counit (𝟙 R) (𝟙 R') (braid S' S)

end BraidedMonoidalBicategory
end Cattrace

