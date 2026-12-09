import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# Region 6f₄c₁: FN#1 — the kill of `(R, S)` through the far move of `b_{S',R'}`; the frames in front of it opened — the window lemma `cyclicShiftA1_natUnit`

One window lemma of region A1 (`Region6f4c1W` imports this module; the move modules cite the lemma verbatim). The statement is FROZEN.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **The `a•`-naturality of `b_{S',R'}` read from the left** (STATEMENT FROZEN). `assocInvNat (𝟙 S) (𝟙 R) (braid S' R')` behind `a_{S,R,S'⊗R'}`, then the unit inverse of `a_{S,R,S'⊗R'}`, equals `(assocNat (𝟙 S) (𝟙 R) (braid S' R'))⁻¹` then the unit inverse of `a_{S,R,R'⊗S'}`. Proof: `assocInvNat f g h` is the mate of `(assocNat f g h)⁻¹` under the counit of the source pair and the unit of the target pair (`assocInvNat_symm_eq_vmate_weak`); whiskered by `a` on the left, the inserted counit pair and the unit inverse form a zigzag (`assocUnit_assocCounit_right_mirror`). The unit-side twin of `assocInvNat_eq_counit_counitInv_assocNat` (Region6f4b5k), same proof. -/
theorem cyclicShiftA1_natUnit (R R' S S' : B) :
    𝟙 (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
            (assoc S R (S' ⊗ R')) ◁ ((assocInvNat (𝟙 S) (𝟙 R) (braid S' R')).hom) ⊗≫
            (assocUnit S R (S' ⊗ R')).inv ▷ (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) ⊗≫
            𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) =
    𝟙 (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
            (assocNat (𝟙 S) (𝟙 R) (braid S' R')).inv ▷ (assocInv S R (R' ⊗ S')) ⊗≫
            (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) ◁ ((assocUnit S R (R' ⊗ S')).inv) ⊗≫
            𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) := by
  have h' : (assocInvNat (𝟙 S) (𝟙 R) (braid S' R')).hom = (vmate (assocCounit S R (S' ⊗ R')) (assocUnit S R (R' ⊗ S')) (assocNat (𝟙 S) (𝟙 R) (braid S' R')).symm).inv := by
    rw [← assocInvNat_symm_eq_vmate_weak (𝟙 S) (𝟙 R) (braid S' R')]; rfl
  have zig := assocUnit_assocCounit_right_mirror (S' ⊗ R') R S
  rw [h']
  simp only [vmate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Category.assoc]
  calc _ = 𝟙 (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
        assoc S R (S' ⊗ R') ◁ ((assocCounit S R (S' ⊗ R')).inv ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S'))) ⊗≫
        ((assoc S R (S' ⊗ R') ≫ assocInv S R (S' ⊗ R')) ◁ ((assocNat (𝟙 S) (𝟙 R) (braid S' R')).inv ▷ assocInv S R (R' ⊗ S') ≫ (α_ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') (assoc S R (R' ⊗ S')) (assocInv S R (R' ⊗ S'))).hom ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') ◁ (assocUnit S R (R' ⊗ S')).inv) ≫
          (assocUnit S R (S' ⊗ R')).inv ▷ (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') ≫ 𝟙 _)) ⊗≫
        𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) := by
          bicategory
    _ = 𝟙 (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
        assoc S R (S' ⊗ R') ◁ ((assocCounit S R (S' ⊗ R')).inv ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S'))) ⊗≫
        ((assocUnit S R (S' ⊗ R')).inv ▷ ((assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R'))) ≫ assocInv S R (R' ⊗ S')) ≫
          𝟙 _ ◁ ((assocNat (𝟙 S) (𝟙 R) (braid S' R')).inv ▷ assocInv S R (R' ⊗ S') ≫ (α_ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') (assoc S R (R' ⊗ S')) (assocInv S R (R' ⊗ S'))).hom ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') ◁ (assocUnit S R (R' ⊗ S')).inv)) ⊗≫
        𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) := by
          rw [whisker_exchange (assocUnit S R (S' ⊗ R')).inv]
    _ = 𝟙 (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
        (assoc S R (S' ⊗ R') ◁ (assocCounit S R (S' ⊗ R')).inv ≫ (α_ (assoc S R (S' ⊗ R')) (assocInv S R (S' ⊗ R')) (assoc S R (S' ⊗ R'))).inv ≫ (assocUnit S R (S' ⊗ R')).inv ▷ assoc S R (S' ⊗ R')) ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
        (assocNat (𝟙 S) (𝟙 R) (braid S' R')).inv ▷ assocInv S R (R' ⊗ S') ⊗≫
        ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') ◁ (assocUnit S R (R' ⊗ S')).inv ⊗≫
        𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) := by
          bicategory
    _ = 𝟙 (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
        ((ρ_ (assoc S R (S' ⊗ R'))).hom ≫ (λ_ (assoc S R (S' ⊗ R'))).inv) ▷ ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S')) ⊗≫
        (assocNat (𝟙 S) (𝟙 R) (braid S' R')).inv ▷ assocInv S R (R' ⊗ S') ⊗≫
        ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') ◁ (assocUnit S R (R' ⊗ S')).inv ⊗≫
        𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R')) := by
          rw [zig]
    _ = _ := by
          bicategory

end BraidedMonoidalBicategory
end Cattrace
