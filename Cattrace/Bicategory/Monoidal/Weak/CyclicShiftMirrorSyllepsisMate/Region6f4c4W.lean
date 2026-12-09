import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillSlotMidAssocInv

/-!
# Region 6f4c4W of the MIRROR mate identity: KYB#2ᵐ — the window lemmas of region A5ᵐ

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c4W` (md5 03e3a410; Stage 3 M-half (A), CS's P0_M_A_REGIONS, rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The statements are the letterwise images of SU3's frozen statements (the move modules cite them verbatim); the proofs are transcribed.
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

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA5_pentUnit` (lower module Region6f4c4W). -/
theorem cyclicShiftMirrorA5_pentUnit (R R' S S' : B) :
    𝟙 (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) ⊗≫
      (varSrcLast (whiskerRightEquivUnit ((assocCounit R' S' S).symm) R) ((α_ (𝟙 R' ⊗ₘ assocInv S' S R) (assocInv R' (S' ⊗ S) R) (assocInv R' S' S ⊗ₘ 𝟙 R)) ≪≫ pentRev R' S' S R)).inv ⊗≫
      𝟙 ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R) =
      𝟙 (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) ⊗≫
      (pentRev R' S' S R).inv ▷ ((assoc R' S' S ⊗ₘ 𝟙 R)) ⊗≫
      ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R) ◁ ((whiskerRightEquivUnit ((assocCounit R' S' S).symm) R).inv) ⊗≫
      𝟙 ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R) := by
  simp only [varSrcLast, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA5_slMid` (lower module Region6f4c4W). -/
theorem cyclicShiftMirrorA5_slMid (R R' S S' : B) :
    𝟙 ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) ◁ ((assocInvNat (𝟙 R') (braid S' S) (𝟙 R)).inv) ⊗≫
      (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)).hom ▷ (assocInv R' (S ⊗ S') R) ⊗≫
      𝟙 (assocInv R' (S ⊗ S') R) = 𝟙 ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) ⊗≫
      (assocInvNat (𝟙 R') (braid S S') (𝟙 R)).hom ▷ (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) ⊗≫
      (assocInv R' (S ⊗ S') R) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom) ⊗≫
      𝟙 (assocInv R' (S ⊗ S') R) := by
  exact Cattrace.MonoidalBicategory.whiskerEquivCounit_mid_assocInv_eq R' (syllepsis S S') R

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA5_zigzagIns` (lower module Region6f4c4W). -/
theorem cyclicShiftMirrorA5_zigzagIns (R R' S S' : B) :
    𝟙 (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
      (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
      𝟙 ((assocInv R' S S' ⊗ₘ 𝟙 R)) = 𝟙 (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
      (whiskerRightEquivUnit ((assocCounit R' S S').symm) R).hom ▷ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
      ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
      ((assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit ((assocUnit R' S S').symm) R).hom) ⊗≫
      𝟙 ((assocInv R' S S' ⊗ₘ 𝟙 R)) := by
  symm
  calc _ = 𝟙 (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        ((whiskerRightEquivUnit ((assocCounit R' S S').symm) R).hom ▷ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit ((assocUnit R' S S').symm) R).hom ⊗≫
        𝟙 ((assocInv R' S S' ⊗ₘ 𝟙 R)) := by bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
          (𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom ≫ (whiskerRightEquivUnit ((assocCounit R' S S').symm) R).hom ▷ 𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫
          (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit ((assocUnit R' S S').symm) R).hom ⊗≫
          𝟙 ((assocInv R' S S' ⊗ₘ 𝟙 R)) := by
        rw [← whisker_exchange]
    _ = 𝟙 (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
          (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫
          ((whiskerRightEquivUnit ((assocCounit R' S S').symm) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (α_ (assocInv R' S S' ⊗ₘ 𝟙 R) (assoc R' S S' ⊗ₘ 𝟙 R) (assocInv R' S S' ⊗ₘ 𝟙 R)).hom ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit ((assocUnit R' S S').symm) R).hom) ⊗≫
          𝟙 ((assocInv R' S S' ⊗ₘ 𝟙 R)) := by bicategory
    _ = 𝟙 (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
          (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫
          ((λ_ (assocInv R' S S' ⊗ₘ 𝟙 R)).hom ≫ (ρ_ (assocInv R' S S' ⊗ₘ 𝟙 R)).inv) ⊗≫
          𝟙 ((assocInv R' S S' ⊗ₘ 𝟙 R)) := by rw [whiskerRightEquiv_left_triangle ((assocCounit R' S S').symm) ((assocUnit R' S S').symm) (assocUnit_assocCounit_left_mirror S' S R') R]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA5_kyb` (lower module Region6f4c4W). -/
theorem cyclicShiftMirrorA5_kyb (R R' S S' : B) :
    𝟙 ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR R' S' S) R).inv) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivUnit ((assocCounit R' S' S).symm) R).inv ▷ (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ⊗≫
      ((assoc R' S S' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R).hom ▷ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ⊗≫
      (whiskerRightEquivCounit ((assocUnit R' S S').symm) R).hom ▷ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ⊗≫
      𝟙 (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) =
      𝟙 ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ⊗≫
      (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit ((assocUnit S' S R').symm) R).hom ▷ (((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R))) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S S') R') R).hom ▷ ((assoc S S' R' ⊗ₘ 𝟙 R))) ⊗≫
      (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivUnit ((assocCounit S S' R').symm) R).inv) ⊗≫
      𝟙 (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) := by
  have hK := congrArg Iso.hom ((braid_killR_through_yangBaxter_eq_tensorRight R S' S R').symm)
  simp only [tensorRightIso₆₆_symm, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at hK
  refine Eq.trans ?_ (hK.trans ?_) <;> bicategory

end BraidedMonoidalBicategory
end Cattrace

