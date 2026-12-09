import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b9k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h

/-!
# Region 6f4c3WCounitNat of the MIRROR mate identity: KYB#1ᵐ — the window lemma `cyclicShiftMirrorA4_counitNat`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c3WCounitNat` (md5 4505aca3; Stage 3 M-half (A), CS's P0_M_A_REGIONS, rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The statements are the letterwise images of SU3's frozen statements (the move modules cite them verbatim); the proofs are transcribed.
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
/-- The letterwise mirror of `cyclicShiftA4_counitNat` (lower module Region6f4c3WCounitNat). -/
theorem cyclicShiftMirrorA4_counitNat (R R' S S' : B) :
    𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ◁ ((assocUnit S' R' (R ⊗ S)).inv) ⊗≫
      𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
      (tensorIdLeft S' R' (braid S R)).inv ▷ (assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
      (assocNat (𝟙 S') (𝟙 R') (braid S R)).hom ▷ (assocInv S' R' (R ⊗ S)) ⊗≫
      (assoc S' R' (S ⊗ R)) ◁ ((assocInvNat (𝟙 S') (𝟙 R') (braid S R)).hom) ⊗≫
      (assoc S' R' (S ⊗ R) ≫ assocInv S' R' (S ⊗ R)) ◁ ((tensorIdLeft S' R' (braid S R)).hom) ⊗≫
      (assocUnit S' R' (S ⊗ R)).inv ▷ ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ⊗≫
      𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
  have m1 := assocNat_eq_unitInv_unit_assocInvNat (braid S R) (𝟙 R') (𝟙 S')
  have ex₁ := whisker_exchange (tensorIdLeft S' R' (braid S R)).inv (assocUnit S' R' (R ⊗ S)).inv
  have ex₂ := whisker_exchange (assocUnit S' R' (S ⊗ R)).hom (tensorIdLeft S' R' (braid S R)).hom
  symm
  calc _ = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
        (tensorIdLeft S' R' (braid S R)).inv ▷ (assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
        (𝟙 (((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
        (assocNat (𝟙 S') (𝟙 R') (braid S R)).hom ▷ assocInv S' R' (R ⊗ S) ⊗≫
        𝟙 (assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S))) ⊗≫
        assoc S' R' (S ⊗ R) ◁ (assocInvNat (𝟙 S') (𝟙 R') (braid S R)).hom ⊗≫
        (assoc S' R' (S ⊗ R) ≫ assocInv S' R' (S ⊗ R)) ◁ (tensorIdLeft S' R' (braid S R)).hom ⊗≫
        (assocUnit S' R' (S ⊗ R)).inv ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ⊗≫
        𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
        bicategory
    _ = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          (tensorIdLeft S' R' (braid S R)).inv ▷ (assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          (𝟙 (((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ◁ (assocUnit S' R' (R ⊗ S)).inv ⊗≫
          (assocUnit S' R' (S ⊗ R)).hom ▷ ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ⊗≫
          assoc S' R' (S ⊗ R) ◁ (assocInvNat (𝟙 S') (𝟙 R') (braid S R)).inv ⊗≫
          𝟙 (assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S))) ⊗≫
          assoc S' R' (S ⊗ R) ◁ (assocInvNat (𝟙 S') (𝟙 R') (braid S R)).hom ⊗≫
          (assoc S' R' (S ⊗ R) ≫ assocInv S' R' (S ⊗ R)) ◁ (tensorIdLeft S' R' (braid S R)).hom ⊗≫
          (assocUnit S' R' (S ⊗ R)).inv ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ⊗≫
          𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
        rw [← m1]
    _ = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          (tensorIdLeft S' R' (braid S R)).inv ▷ (assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ◁ (assocUnit S' R' (R ⊗ S)).inv ⊗≫
          (assocUnit S' R' (S ⊗ R)).hom ▷ ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ⊗≫
          assoc S' R' (S ⊗ R) ◁ ((assocInvNat (𝟙 S') (𝟙 R') (braid S R)).inv ≫ (assocInvNat (𝟙 S') (𝟙 R') (braid S R)).hom) ⊗≫
          (assoc S' R' (S ⊗ R) ≫ assocInv S' R' (S ⊗ R)) ◁ (tensorIdLeft S' R' (braid S R)).hom ⊗≫
          (assocUnit S' R' (S ⊗ R)).inv ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ⊗≫
          𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
        bicategory
    _ = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          ((tensorIdLeft S' R' (braid S R)).inv ▷ (assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ≫ ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ◁ (assocUnit S' R' (R ⊗ S)).inv) ⊗≫
          ((assocUnit S' R' (S ⊗ R)).hom ▷ ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid S R) ≫ (assoc S' R' (S ⊗ R) ≫ assocInv S' R' (S ⊗ R)) ◁ (tensorIdLeft S' R' (braid S R)).hom) ⊗≫
          (assocUnit S' R' (S ⊗ R)).inv ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ⊗≫
          𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
        rw [(assocInvNat (𝟙 S') (𝟙 R') (braid S R)).inv_hom_id]; bicategory
    _ = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ◁ (assocUnit S' R' (R ⊗ S)).inv ≫ (tensorIdLeft S' R' (braid S R)).inv ▷ 𝟙 _) ⊗≫
          (𝟙 _ ◁ (tensorIdLeft S' R' (braid S R)).hom ≫ (assocUnit S' R' (S ⊗ R)).hom ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ⊗≫
          (assocUnit S' R' (S ⊗ R)).inv ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ⊗≫
          𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
        rw [← ex₁, ← ex₂]
    _ = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
          (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ◁ (assocUnit S' R' (R ⊗ S)).inv ⊗≫
          ((tensorIdLeft S' R' (braid S R)).inv ≫ (tensorIdLeft S' R' (braid S R)).hom) ⊗≫
          ((assocUnit S' R' (S ⊗ R)).hom ≫ (assocUnit S' R' (S ⊗ R)).inv) ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ⊗≫
          𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
        bicategory
    _ = _ := by
        rw [(tensorIdLeft S' R' (braid S R)).inv_hom_id, (assocUnit S' R' (S ⊗ R)).hom_inv_id]; bicategory

end BraidedMonoidalBicategory
end Cattrace

