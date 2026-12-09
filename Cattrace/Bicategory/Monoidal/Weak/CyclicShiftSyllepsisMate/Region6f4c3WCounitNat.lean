import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b9k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h

/-!
# Region 6f₄c₃: KYB#1 — the kill of `(R, S)` through the first Yang–Baxter — the window lemma `cyclicShiftA4_counitNat`

One window lemma of region A3 (`Region6f4c3W` imports this module; the move modules cite the lemma verbatim). The statement is FROZEN.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **L2 — the counit of `a_{S⊗R,R',S'}` through `b_{R,S}`** (STATEMENT FROZEN; LOAN). On `(b_{R,S} ⊗ 𝟙_{R'⊗S'}) · a•_{S⊗R,R',S'} · a_{S⊗R,R',S'}`: the counit equals `tensorIdRight⁻¹`, `assocInvNat b_{R,S} 𝟙 𝟙`, `assocNat b_{R,S} 𝟙 𝟙`, `tensorIdRight`, the counit of `a_{R⊗S,R',S'}`. Proof: `assocInvNat_eq_counit_counitInv_assocNat (braid R S) (𝟙 R') (𝟙 S')` (Region6f4b5k) solved for the counit of the target pair, the two `tensorIdRight` cells cancelling around it. -/
theorem cyclicShiftA4_counitNat (R R' S S' : B) :
    𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
            ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ ((assocCounit (S ⊗ R) R' S').hom) ⊗≫
            𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) =
    𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
            (tensorIdRight (braid R S) R' S').inv ▷ (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
            (assocInvNat (braid R S) (𝟙 R') (𝟙 S')).hom ▷ (assoc (S ⊗ R) R' S') ⊗≫
            (assocInv (R ⊗ S) R' S') ◁ ((assocNat (braid R S) (𝟙 R') (𝟙 S')).hom) ⊗≫
            (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S') ◁ ((tensorIdRight (braid R S) R' S').hom) ⊗≫
            (assocCounit (R ⊗ S) R' S').hom ▷ ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
  have m1 := assocInvNat_eq_counit_counitInv_assocNat (braid R S) (𝟙 R') (𝟙 S')
  have ex₁ := whisker_exchange (tensorIdRight (braid R S) R' S').inv (assocCounit (S ⊗ R) R' S').hom
  have ex₂ := whisker_exchange (assocCounit (R ⊗ S) R' S').inv (tensorIdRight (braid R S) R' S').hom
  symm
  calc _ = 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (tensorIdRight (braid R S) R' S').inv ▷ (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (𝟙 ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (assocInvNat (braid R S) (𝟙 R') (𝟙 S')).hom ▷ assoc (S ⊗ R) R' S' ⊗≫
          𝟙 (assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
          assocInv (R ⊗ S) R' S' ◁ (assocNat (braid R S) (𝟙 R') (𝟙 S')).hom ⊗≫
          (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S') ◁ (tensorIdRight (braid R S) R' S').hom ⊗≫
          (assocCounit (R ⊗ S) R' S').hom ▷ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ⊗≫
          𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
        bicategory
    _ = 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (tensorIdRight (braid R S) R' S').inv ▷ (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (𝟙 ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ◁ (assocCounit (S ⊗ R) R' S').hom ⊗≫
          (assocCounit (R ⊗ S) R' S').inv ▷ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ⊗≫
          assocInv (R ⊗ S) R' S' ◁ (assocNat (braid R S) (𝟙 R') (𝟙 S')).inv ⊗≫
          𝟙 (assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')) ⊗≫
          assocInv (R ⊗ S) R' S' ◁ (assocNat (braid R S) (𝟙 R') (𝟙 S')).hom ⊗≫
          (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S') ◁ (tensorIdRight (braid R S) R' S').hom ⊗≫
          (assocCounit (R ⊗ S) R' S').hom ▷ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ⊗≫
          𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
        rw [← m1]
    _ = 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (tensorIdRight (braid R S) R' S').inv ▷ (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ◁ (assocCounit (S ⊗ R) R' S').hom ⊗≫
          (assocCounit (R ⊗ S) R' S').inv ▷ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ⊗≫
          assocInv (R ⊗ S) R' S' ◁ ((assocNat (braid R S) (𝟙 R') (𝟙 S')).inv ≫ (assocNat (braid R S) (𝟙 R') (𝟙 S')).hom) ⊗≫
          (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S') ◁ (tensorIdRight (braid R S) R' S').hom ⊗≫
          (assocCounit (R ⊗ S) R' S').hom ▷ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ⊗≫
          𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
        bicategory
    _ = 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          ((tensorIdRight (braid R S) R' S').inv ▷ (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ≫ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ◁ (assocCounit (S ⊗ R) R' S').hom) ⊗≫
          ((assocCounit (R ⊗ S) R' S').inv ▷ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S') ◁ (tensorIdRight (braid R S) R' S').hom) ⊗≫
          (assocCounit (R ⊗ S) R' S').hom ▷ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ⊗≫
          𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
        rw [(assocNat (braid R S) (𝟙 R') (𝟙 S')).inv_hom_id]; bicategory
    _ = 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ◁ (assocCounit (S ⊗ R) R' S').hom ≫ (tensorIdRight (braid R S) R' S').inv ▷ 𝟙 _) ⊗≫
          (𝟙 _ ◁ (tensorIdRight (braid R S) R' S').hom ≫ (assocCounit (R ⊗ S) R' S').inv ▷ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
          (assocCounit (R ⊗ S) R' S').hom ▷ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ⊗≫
          𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
        rw [← ex₁, ← ex₂]
    _ = 𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S') ⊗≫
          (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ◁ (assocCounit (S ⊗ R) R' S').hom ⊗≫
          ((tensorIdRight (braid R S) R' S').inv ≫ (tensorIdRight (braid R S) R' S').hom) ⊗≫
          ((assocCounit (R ⊗ S) R' S').inv ≫ (assocCounit (R ⊗ S) R' S').hom) ▷ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ⊗≫
          𝟙 ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) := by
        bicategory
    _ = _ := by
        rw [(tensorIdRight (braid R S) R' S').inv_hom_id, (assocCounit (R ⊗ S) R' S').inv_hom_id]; bicategory

end BraidedMonoidalBicategory
end Cattrace
