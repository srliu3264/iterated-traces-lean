import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeakMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# Region 6f4c1WNatUnit of the MIRROR mate identity: FN#1ᵐ — the window lemma `cyclicShiftMirrorA1_natUnit`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c1WNatUnit` (md5 c17adf00; Stage 3 M-half (A), CS's P0_M_A_REGIONS, rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The statements are the letterwise images of SU3's frozen statements (the move modules cite them verbatim); the proofs are transcribed.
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
/-- The letterwise mirror of `cyclicShiftA1_natUnit` (lower module Region6f4c1WNatUnit). -/
theorem cyclicShiftMirrorA1_natUnit (R R' S S' : B) :
    𝟙 (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
      (assocInv (R' ⊗ S') R S) ◁ ((assocNat (braid R' S') (𝟙 R) (𝟙 S)).hom) ⊗≫
      (assocCounit (R' ⊗ S') R S).hom ▷ ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) ⊗≫
      𝟙 ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) = 𝟙 (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
      (assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).inv ▷ (assoc (S' ⊗ R') R S) ⊗≫
      ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) ◁ ((assocCounit (S' ⊗ R') R S).hom) ⊗≫
      𝟙 ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) := by
  have h' : (assocNat (braid R' S') (𝟙 R) (𝟙 S)).hom = (vmate ((assocUnit (R' ⊗ S') R S).symm) ((assocCounit (S' ⊗ R') R S).symm) (assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).symm).inv := by
    rw [← assocInvNat_symm_eq_vmate_weak_mirror (𝟙 S) (𝟙 R) (braid R' S')]; rfl
  have zig := assocUnit_assocCounit_right (R' ⊗ S') R S
  rw [h']
  simp only [vmate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc]
  calc _ = 𝟙 (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
        assocInv (R' ⊗ S') R S ◁ ((assocUnit (R' ⊗ S') R S).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S)) ⊗≫
        ((assocInv (R' ⊗ S') R S ≫ assoc (R' ⊗ S') R S) ◁ ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).inv ▷ assoc (S' ⊗ R') R S ≫ (α_ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S)).hom ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ◁ (assocCounit (S' ⊗ R') R S).hom) ≫ (assocCounit (R' ⊗ S') R S).hom ▷ ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ≫ 𝟙 _)) ⊗≫
        𝟙 ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) := by
          bicategory
    _ = 𝟙 (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
          assocInv (R' ⊗ S') R S ◁ ((assocUnit (R' ⊗ S') R S).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S)) ⊗≫
          ((assocCounit (R' ⊗ S') R S).hom ▷ ((assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ assoc (S' ⊗ R') R S) ≫ 𝟙 _ ◁ ((assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).inv ▷ assoc (S' ⊗ R') R S ≫ (α_ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) (assocInv (S' ⊗ R') R S) (assoc (S' ⊗ R') R S)).hom ≫ (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ◁ (assocCounit (S' ⊗ R') R S).hom)) ⊗≫
          𝟙 ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) := by
          rw [whisker_exchange (assocCounit (R' ⊗ S') R S).hom]
    _ = 𝟙 (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
          (assocInv (R' ⊗ S') R S ◁ (assocUnit (R' ⊗ S') R S).hom ≫ (α_ (assocInv (R' ⊗ S') R S) (assoc (R' ⊗ S') R S) (assocInv (R' ⊗ S') R S)).inv ≫ (assocCounit (R' ⊗ S') R S).hom ▷ assocInv (R' ⊗ S') R S) ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
          (assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).inv ▷ assoc (S' ⊗ R') R S ⊗≫
          (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ◁ (assocCounit (S' ⊗ R') R S).hom ⊗≫
          𝟙 ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) := by
          bicategory
    _ = 𝟙 (assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
          ((ρ_ (assocInv (R' ⊗ S') R S)).hom ≫ (λ_ (assocInv (R' ⊗ S') R S)).inv) ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) ⊗≫
          (assocInvNat (braid R' S') (𝟙 R) (𝟙 S)).inv ▷ assoc (S' ⊗ R') R S ⊗≫
          (braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S)) ◁ (assocCounit (S' ⊗ R') R S).hom ⊗≫
          𝟙 ((braid R' S' ⊗ₘ (𝟙 R ⊗ₘ 𝟙 S))) := by
          rw [zig]
    _ = _ := by
          bicategory

end BraidedMonoidalBicategory
end Cattrace

