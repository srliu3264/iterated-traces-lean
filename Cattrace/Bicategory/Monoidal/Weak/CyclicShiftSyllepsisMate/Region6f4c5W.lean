import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c5WNatCounit

/-!
# Region 6f₄c₅: FN#2 — the kill of `(S', S)` through the far move of `b_{R,R'}`; the far move behind the second Yang–Baxter — the window lemmas

The window lemmas of regions A6/A7 (`Region6f4c5M*` cite them). Each statement is FROZEN (the move modules cite it verbatim).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **FM-L in window form.** The far move `whiskerNatLeft (braid R R') (braidNat (𝟙 S) (𝟙 S'))` is `tensorIdRight b_{R,R'} S S'`, `braidInterchange R S R' S'`, `(tensorIdRight b_{R,R'} S' S)⁻¹` (`farMoveLeft_eq R R' S S'`, Region6fT20c). -/
theorem cyclicShiftA6_farMove (R R' S S' : B) :
    𝟙 ((braid R R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) ⊗≫
            (whiskerNatLeft (braid R R') (braidNat (𝟙 S) (𝟙 S'))).hom ⊗≫
            𝟙 ((𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (braid R R' ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S))) =
    𝟙 ((braid R R' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) ⊗≫
            (tensorIdRight (braid R R') S S').hom ▷ ((𝟙 (R' ⊗ R) ⊗ₘ braid S S')) ⊗≫
            (braidInterchange R S R' S').hom ⊗≫
            ((𝟙 (R ⊗ R') ⊗ₘ braid S S')) ◁ ((tensorIdRight (braid R R') S' S).inv) ⊗≫
            𝟙 ((𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (braid R R' ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S))) := by
  rw [farMoveLeft_eq R R' S S']
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- **SL-L in window form, nested to block** (STATEMENT FROZEN). The nested kill `R ⊗ (R' ⊗ ν_{S',S})` behind the two cells that bring `𝟙_{R⊗R'} ⊗ b_{S,S'}` under `R ⊗ (R' ⊗ −)` (`tensorIdLeft⁻¹`, `assocInvNat⁻¹`) equals the block kill `𝟙_{R⊗R'} ⊗ ν_{S',S}` behind the two cells that bring `R ⊗ (R' ⊗ b_{S',S})` through `a•_{R,R',S⊗S'}` (`assocInvNat`, `tensorIdLeft`). Proof: `whiskerLeftEquivCounit_nested_eq R R' (syllepsis S' S)` (Region6fT20f), the mirror of the SL-R window of region A1. -/
theorem cyclicShiftA6_slL (R R' S S' : B) :
    𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫
            ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ◁ ((tensorIdLeft R R' (braid S S')).inv) ⊗≫
            ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).inv) ⊗≫
            (whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S' S))).hom ▷ (assocInv R R' (S' ⊗ S)) ⊗≫
            𝟙 (assocInv R R' (S' ⊗ S)) =
    𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫
            (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).hom ▷ ((𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫
            (assocInv R R' (S' ⊗ S)) ◁ ((tensorIdLeft R R' (braid S' S)).hom ▷ ((𝟙 (R ⊗ R') ⊗ₘ braid S S'))) ⊗≫
            (assocInv R R' (S' ⊗ S)) ◁ ((whiskerLeftEquivCounit (R ⊗ R') (syllepsis S' S)).hom) ⊗≫
            𝟙 (assocInv R R' (S' ⊗ S)) := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerLeftEquivCounit_nested_eq R R' (syllepsis S' S))
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at h
  calc _ = 𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫ ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ◁ (tensorIdLeft R R' (braid S S')).inv ⊗≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ◁ (assocInvNat (𝟙 R) (𝟙 R') (braid S S')).inv ⊗≫
          ((whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S' S))).hom ▷ (assocInv R R' (S' ⊗ S)) ≫ (λ_ (assocInv R R' (S' ⊗ S))).hom) ⊗≫ 𝟙 (assocInv R R' (S' ⊗ S)) := by bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫ ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ◁ (tensorIdLeft R R' (braid S S')).inv ⊗≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ◁ ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).inv ≫ (assocInvNat (𝟙 R) (𝟙 R') (braid S S')).hom) ⊗≫ (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).hom ▷ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ⊗≫
          (assocInv R R' (S' ⊗ S)) ◁ ((tensorIdLeft R R' (braid S' S)).hom ▷ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S')) ⊗≫ ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (tensorIdLeft R R' (braid S S')).hom ⊗≫ (assocInv R R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S' S)).hom ⊗≫ 𝟙 (assocInv R R' (S' ⊗ S)) := by
        rw [h]; bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫ (((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ◁ (tensorIdLeft R R' (braid S S')).inv ≫ (𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).hom ⊗≫ (assocInv R R' (S' ⊗ S)) ◁ (tensorIdLeft R R' (braid S' S)).hom ⊗≫ 𝟙 ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) : (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ⟶ (assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ▷ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S')) ⊗≫
          ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (tensorIdLeft R R' (braid S S')).hom ⊗≫ (assocInv R R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S' S)).hom ⊗≫ 𝟙 (assocInv R R' (S' ⊗ S)) := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫ ((𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).hom ⊗≫ (assocInv R R' (S' ⊗ S)) ◁ (tensorIdLeft R R' (braid S' S)).hom ⊗≫ 𝟙 ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) : (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ⟶ (assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ▷ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (tensorIdLeft R R' (braid S S')).inv) ⊗≫
          ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (tensorIdLeft R R' (braid S S')).hom ⊗≫ (assocInv R R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S' S)).hom ⊗≫ 𝟙 (assocInv R R' (S' ⊗ S)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ⊗≫ (𝟙 ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).hom ⊗≫ (assocInv R R' (S' ⊗ S)) ◁ (tensorIdLeft R R' (braid S' S)).hom ⊗≫ 𝟙 ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) : (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ⟶ (assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ▷ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ⊗≫ ((assocInv R R' (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ ((tensorIdLeft R R' (braid S S')).inv ≫ (tensorIdLeft R R' (braid S S')).hom) ⊗≫ (assocInv R R' (S' ⊗ S)) ◁ (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S' S)).hom ⊗≫ 𝟙 (assocInv R R' (S' ⊗ S)) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

set_option maxHeartbeats 1000000 in
/-- **BRK-N right at `(S', S, R, R')` in window form.** `braid_kill_through_interchange_right_eq S' S R R'` (BrickKillInterchange) read from right to left: `braidInterchange R S R' S'` then the kill under `(R ⊗ R') ⊗ −` equal `(braidInterchange R S' R' S)⁻¹` (Six's `F@2`) then the kill `whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)` (Six's last kill). -/
theorem cyclicShiftA6_brkN (R R' S S' : B) :
    𝟙 ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) ⊗≫
            ((𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ ((braidInterchange R S R' S').hom) ⊗≫
            (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S' S)).hom ▷ ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ⊗≫
            𝟙 ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) =
    𝟙 ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) ⊗≫
            (braidInterchange R S' R' S).inv ▷ ((𝟙 (R' ⊗ R) ⊗ₘ braid S S')) ⊗≫
            ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) ◁ ((whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)).hom) ⊗≫
            𝟙 ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) := by
  have hK := congrArg Iso.hom ((braid_kill_through_interchange_right_eq S' S R R').symm)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at hK
  refine Eq.trans ?_ (hK.trans ?_) <;> bicategory

end BraidedMonoidalBicategory
end Cattrace
