import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c1WNatUnit

/-!
# Region 6f₄c₁: FN#1 — the kill of `(R, S)` through the far move of `b_{S',R'}`; the frames in front of it opened — the window lemmas

The window lemmas of region A1/A2 (`Region6f4c1M*` cite them). Each statement is FROZEN (the move modules cite it verbatim).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **SL-R in window form** (STATEMENT FROZEN; proof in words). The nested kill `(ν_{R,S} ⊗ S') ⊗ R'` behind the two cells that bring `b_{S,R} ⊗ 𝟙_{S'⊗R'}` under `(− ⊗ S') ⊗ R'` (`tensorIdRight⁻¹`, `assocNat⁻¹`) equals the block kill `ν_{R,S} ⊗ 𝟙_{S'⊗R'}` behind the two cells that bring `(b_{R,S} ⊗ S') ⊗ R'` through `a_{S⊗R,S',R'}` (`assocNat`, `tensorIdRight`). Proof: `whiskerRightEquivCounit_nested_eq (syllepsis R S) S' R'` (Region6fT20g) writes the nested kill whiskered by `a_{R⊗S,S',R'}` as `assocNat (b_{S,R})`, `assocNat (b_{R,S})`, the two `tensorIdRight`, the block kill; `assocNat (b_{S,R})` and `tensorIdRight (b_{S,R})` cancel against their inverses on the left side (one exchange of `tensorIdRight (b_{S,R})⁻¹` with the cells of `b_{R,S}`, two `Iso.inv_hom_id`). -/
theorem cyclicShiftA1_slR (R R' S S' : B) :
    𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫
            (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R') ◁ ((tensorIdRight (braid S R) S' R').inv) ⊗≫
            (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ◁ ((assocNat (braid S R) (𝟙 S') (𝟙 R')).inv) ⊗≫
            (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) S') R').hom ▷ (assoc (R ⊗ S) S' R') ⊗≫
            𝟙 (assoc (R ⊗ S) S' R') =
    𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫
            (assocNat (braid R S) (𝟙 S') (𝟙 R')).hom ▷ ((braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫
            (assoc (R ⊗ S) S' R') ◁ ((tensorIdRight (braid R S) S' R').hom ▷ ((braid S R ⊗ₘ 𝟙 (S' ⊗ R')))) ⊗≫
            (assoc (R ⊗ S) S' R') ◁ ((whiskerRightEquivCounit (syllepsis R S) (S' ⊗ R')).hom) ⊗≫
            𝟙 (assoc (R ⊗ S) S' R') := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerRightEquivCounit_nested_eq (syllepsis R S) S' R')
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at h
  calc _ = 𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫ (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R') ◁ (tensorIdRight (braid S R) S' R').inv ⊗≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ◁ (assocNat (braid S R) (𝟙 S') (𝟙 R')).inv ⊗≫
          ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) S') R').hom ▷ (assoc (R ⊗ S) S' R') ≫ (λ_ (assoc (R ⊗ S) S' R')).hom) ⊗≫ 𝟙 (assoc (R ⊗ S) S' R') := by bicategory
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫ (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R') ◁ (tensorIdRight (braid S R) S' R').inv ⊗≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ◁ ((assocNat (braid S R) (𝟙 S') (𝟙 R')).inv ≫ (assocNat (braid S R) (𝟙 S') (𝟙 R')).hom) ⊗≫ (assocNat (braid R S) (𝟙 S') (𝟙 R')).hom ▷ (braid S R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R')) ⊗≫
          (assoc (R ⊗ S) S' R') ◁ ((tensorIdRight (braid R S) S' R').hom ▷ (braid S R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R'))) ⊗≫ ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ (tensorIdRight (braid S R) S' R').hom ⊗≫ (assoc (R ⊗ S) S' R') ◁ (whiskerRightEquivCounit (syllepsis R S) (S' ⊗ R')).hom ⊗≫ 𝟙 (assoc (R ⊗ S) S' R') := by
        rw [h]; bicategory
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫ ((((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R') ◁ (tensorIdRight (braid S R) S' R').inv ≫ (𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R') ⊗≫ (assocNat (braid R S) (𝟙 S') (𝟙 R')).hom ⊗≫ (assoc (R ⊗ S) S' R') ◁ (tensorIdRight (braid R S) S' R').hom ⊗≫ 𝟙 ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) : ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ⟶ (assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ▷ (braid S R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R'))) ⊗≫
          ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ (tensorIdRight (braid S R) S' R').hom ⊗≫ (assoc (R ⊗ S) S' R') ◁ (whiskerRightEquivCounit (syllepsis R S) (S' ⊗ R')).hom ⊗≫ 𝟙 (assoc (R ⊗ S) S' R') := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫ ((𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R') ⊗≫ (assocNat (braid R S) (𝟙 S') (𝟙 R')).hom ⊗≫ (assoc (R ⊗ S) S' R') ◁ (tensorIdRight (braid R S) S' R').hom ⊗≫ 𝟙 ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) : ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ⟶ (assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ▷ (braid S R ⊗ₘ 𝟙 (S' ⊗ R')) ≫ ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ (tensorIdRight (braid S R) S' R').inv) ⊗≫
          ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ (tensorIdRight (braid S R) S' R').hom ⊗≫ (assoc (R ⊗ S) S' R') ◁ (whiskerRightEquivCounit (syllepsis R S) (S' ⊗ R')).hom ⊗≫ 𝟙 (assoc (R ⊗ S) S' R') := by
        rw [whisker_exchange]
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ⊗≫ (𝟙 (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R') ⊗≫ (assocNat (braid R S) (𝟙 S') (𝟙 R')).hom ⊗≫ (assoc (R ⊗ S) S' R') ◁ (tensorIdRight (braid R S) S' R').hom ⊗≫ 𝟙 ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) : ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ⟶ (assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ▷ (braid S R ⊗ₘ 𝟙 (S' ⊗ R')) ⊗≫ ((assoc (R ⊗ S) S' R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ ((tensorIdRight (braid S R) S' R').inv ≫ (tensorIdRight (braid S R) S' R').hom) ⊗≫ (assoc (R ⊗ S) S' R') ◁ (whiskerRightEquivCounit (syllepsis R S) (S' ⊗ R')).hom ⊗≫ 𝟙 (assoc (R ⊗ S) S' R') := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

set_option maxHeartbeats 1000000 in
/-- **FM-R in window form** (STATEMENT FROZEN). The far move `whiskerNatRight (braidNat (𝟙 S) (𝟙 R)) (braid S' R')` is `tensorIdLeft S R b_{S',R'}`, `(braidInterchange S S' R R')⁻¹`, `(tensorIdLeft R S b_{S',R'})⁻¹`: `congrArg Iso.hom (farMoveRight_eq S R S' R')` (Region6fT20c) and coherence. -/
theorem cyclicShiftA1_farMove (R R' S S' : B) :
    𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            (whiskerNatRight (braidNat (𝟙 S) (𝟙 R)) (braid S' R')).hom ⊗≫
            𝟙 ((braid S R ⊗ₘ 𝟙 (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid S' R')) =
    𝟙 (((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            (tensorIdLeft S R (braid S' R')).hom ▷ ((braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            (braidInterchange S S' R R').inv ⊗≫
            ((braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ ((tensorIdLeft R S (braid S' R')).inv) ⊗≫
            𝟙 ((braid S R ⊗ₘ 𝟙 (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid S' R')) := by
  rw [farMoveRight_eq S R S' R']
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

set_option maxHeartbeats 1000000 in
/-- **BRK-N left at `(R, S, S', R')` in window form** (STATEMENT FROZEN). `congrArg Iso.hom (braid_kill_through_interchange_left_eq R S S' R')` (BrickKillInterchange), `simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]`, coherence: the left side is `(braidInterchange S S' R R')⁻¹` then the kill under `− ⊗ (S' ⊗ R')`, the right side `braidInterchange R S' S R'` then the kill under `− ⊗ (R' ⊗ S')`. -/
theorem cyclicShiftA1_brkN (R R' S S' : B) :
    𝟙 ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            ((braid R S ⊗ₘ 𝟙 (S' ⊗ R'))) ◁ ((braidInterchange S S' R R').inv) ⊗≫
            (whiskerRightEquivCounit (syllepsis R S) (S' ⊗ R')).hom ▷ ((𝟙 (R ⊗ S) ⊗ₘ braid S' R')) ⊗≫
            𝟙 ((𝟙 (R ⊗ S) ⊗ₘ braid S' R')) =
    𝟙 ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            (braidInterchange R S' S R').hom ▷ ((braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            ((𝟙 (R ⊗ S) ⊗ₘ braid S' R')) ◁ ((whiskerRightEquivCounit (syllepsis R S) (R' ⊗ S')).hom) ⊗≫
            𝟙 ((𝟙 (R ⊗ S) ⊗ₘ braid S' R')) := by
  have hK := congrArg Iso.hom (braid_kill_through_interchange_left_eq R S S' R')
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at hK
  refine Eq.trans ?_ (hK.trans ?_) <;> bicategory

set_option maxHeartbeats 1000000 in
/-- **The pentagon mate `V11c⁻¹` opened** (STATEMENT FROZEN). `(varSrcLast (assocUnit S R (S' ⊗ R')) (pentagonator S R S' R').symm).inv` is the pentagonator `π_{S,R,S',R'}` followed by the unit inverse of `a_{S,R,S'⊗R'}`: unfold `varSrcLast` (`simp only [varSrcLast, …]`) and coherence. -/
theorem cyclicShiftA1_pentUnit (R R' S S' : B) :
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ assocInv S R (S' ⊗ R')) ⊗≫
            (varSrcLast (assocUnit S R (S' ⊗ R')) ((pentagonator S R S' R').symm)).inv ⊗≫
            𝟙 (assoc (S ⊗ R) S' R') =
    𝟙 ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ assocInv S R (S' ⊗ R')) ⊗≫
            (pentagonator S R S' R').hom ▷ (assocInv S R (S' ⊗ R')) ⊗≫
            (assoc (S ⊗ R) S' R') ◁ ((assocUnit S R (S' ⊗ R')).inv) ⊗≫
            𝟙 (assoc (S ⊗ R) S' R') := by
  simp only [varSrcLast, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

set_option maxHeartbeats 1000000 in
/-- **The pentagon mate `V11` opened** (STATEMENT FROZEN). `varSrcLast (assocUnit S R (R' ⊗ S')) (pentagonator S R R' S').symm` is the unit of `a_{S,R,R'⊗S'}` inserted behind `a_{S⊗R,R',S'}` followed by `π⁻¹_{S,R,R',S'}`: unfold `varSrcLast` and coherence. -/
theorem cyclicShiftA1_unitPent (R R' S S' : B) :
    𝟙 (assoc (S ⊗ R) R' S') ⊗≫
            (varSrcLast (assocUnit S R (R' ⊗ S')) ((pentagonator S R R' S').symm)).hom ⊗≫
            𝟙 ((assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S')) =
    𝟙 (assoc (S ⊗ R) R' S') ⊗≫
            (assoc (S ⊗ R) R' S') ◁ ((assocUnit S R (R' ⊗ S')).hom) ⊗≫
            (pentagonator S R R' S').inv ▷ (assocInv S R (R' ⊗ S')) ⊗≫
            𝟙 ((assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S')) := by
  simp only [varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, 
    whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
