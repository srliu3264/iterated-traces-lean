import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h

/-!
# Region 6f₄c₄: KYB#2 — the kill of `(S', S)` through the second Yang–Baxter — the window lemmas

The window lemmas of region A5 (`Region6f4c4M*` cite them). Each statement is FROZEN (the move modules cite it verbatim).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **The pentagon mate `V8c⁻¹` opened.** `(varSrcLast (whiskerLeftEquivUnit R (assocUnit S S' R')) (α ≪≫ pentagonator R S S' R')).inv` is `π⁻¹_{R,S,S',R'}` followed by the unit inverse of `R ⊗ a_{S,S',R'}`: unfold `varSrcLast` and coherence. -/
theorem cyclicShiftA5_pentUnit (R R' S S' : B) :
    𝟙 (assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) ⊗≫
            (varSrcLast (whiskerLeftEquivUnit R (assocUnit S S' R')) ((α_ (assoc R S S' ⊗ₘ 𝟙 R') (assoc R (S ⊗ S') R') (𝟙 R ⊗ₘ assoc S S' R')) ≪≫ pentagonator R S S' R')).inv ⊗≫
            𝟙 ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R') =
    𝟙 (assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) ⊗≫
            (pentagonator R S S' R').inv ▷ ((𝟙 R ⊗ₘ assocInv S S' R')) ⊗≫
            ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R') ◁ ((whiskerLeftEquivUnit R (assocUnit S S' R')).inv) ⊗≫
            𝟙 ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R') := by
  simp only [varSrcLast, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

set_option maxHeartbeats 1000000 in
/-- **SL-mid in window form** (STATEMENT FROZEN). The mixed kill `(R ⊗ ν_{S',S}) ⊗ R'` behind the `a`-naturality that brings `R ⊗ (b_{S,S'} ⊗ R')` under `(R ⊗ −) ⊗ R'` equals the kill `R ⊗ (ν_{S',S} ⊗ R')` behind the `a`-naturality that brings `(R ⊗ b_{S',S}) ⊗ R'` through `a_{R,S⊗S',R'}`. Proof: `whiskerEquivCounit_mid_eq R (syllepsis S' S) R'` (Region6fT20g) writes the mixed kill whiskered by `a_{R,S'⊗S,R'}` as `assocNat 𝟙 b_{S,S'} 𝟙`, `assocNat 𝟙 b_{S',S} 𝟙`, the kill under `a`; the first cancels against its inverse on the left side (`Iso.inv_hom_id`). -/
theorem cyclicShiftA5_slMid (R R' S S' : B) :
    𝟙 (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ⊗≫
            (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) ◁ ((assocNat (𝟙 R) (braid S S') (𝟙 R')).inv) ⊗≫
            (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R').hom ▷ (assoc R (S' ⊗ S) R') ⊗≫
            𝟙 (assoc R (S' ⊗ S) R') =
    𝟙 (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ⊗≫
            (assocNat (𝟙 R) (braid S' S) (𝟙 R')).hom ▷ ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ⊗≫
            (assoc R (S' ⊗ S) R') ◁ ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom) ⊗≫
            𝟙 (assoc R (S' ⊗ S) R') := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerEquivCounit_mid_eq R (syllepsis S' S) R')
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at h
  calc _ = 𝟙 (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ⊗≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ◁ (assocNat (𝟙 R) (braid S S') (𝟙 R')).inv ⊗≫ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R').hom ▷ (assoc R (S' ⊗ S) R') ≫ (λ_ (assoc R (S' ⊗ S) R')).hom) ⊗≫ 𝟙 (assoc R (S' ⊗ S) R') := by bicategory
    _ = 𝟙 (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ⊗≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ◁ ((assocNat (𝟙 R) (braid S S') (𝟙 R')).inv ≫ (assocNat (𝟙 R) (braid S S') (𝟙 R')).hom) ⊗≫ (assocNat (𝟙 R) (braid S' S) (𝟙 R')).hom ▷ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ⊗≫ (assoc R (S' ⊗ S) R') ◁ (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom ⊗≫ 𝟙 (assoc R (S' ⊗ S) R') := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

set_option maxHeartbeats 1000000 in
/-- **L3′ — a unit pair inserted in front of the kill** (STATEMENT FROZEN; LOAN, the left-whiskered twin of L3). On `(R ⊗ (b_{S',S} ⊗ R')) · (R ⊗ (b_{S,S'} ⊗ R')) · (R ⊗ a_{S',S,R'})` (the last letter is context): the kill equals the unit pair of `R ⊗ a_{S',S,R'}` inserted on the left, the kill, the counit on the inserted `R ⊗ a•_{S',S,R'}` and the word's `R ⊗ a_{S',S,R'}`. Proof: exchange the insertion with the kill; the unit followed by the counit is the right zigzag of the whiskered pair (`whiskerLeftEquiv_left_triangle`, `zigzag_inv_of_left_triangle`). -/
theorem cyclicShiftA5_zigzagIns (R R' S S' : B) :
    𝟙 ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
            (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom ▷ ((𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
            𝟙 ((𝟙 R ⊗ₘ assoc S' S R')) =
    𝟙 ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
            (whiskerLeftEquivUnit R (assocUnit S' S R')).hom ▷ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫
            ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ◁ ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom ▷ ((𝟙 R ⊗ₘ assoc S' S R'))) ⊗≫
            ((𝟙 R ⊗ₘ assoc S' S R')) ◁ ((whiskerLeftEquivCounit R (assocCounit S' S R')).hom) ⊗≫
            𝟙 ((𝟙 R ⊗ₘ assoc S' S R')) := by
  symm
  calc _ = 𝟙 ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫ ((whiskerLeftEquivUnit R (assocUnit S' S R')).hom ▷ ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ◁ (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom) ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ (𝟙 R ⊗ₘ assoc S' S R') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc S' S R')) := by bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫ (𝟙 (R ⊗ ((S' ⊗ S) ⊗ R')) ◁ (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom ≫ (whiskerLeftEquivUnit R (assocUnit S' S R')).hom ▷ 𝟙 (R ⊗ ((S' ⊗ S) ⊗ R'))) ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ (𝟙 R ⊗ₘ assoc S' S R') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc S' S R')) := by
        rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫ (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ ((whiskerLeftEquivUnit R (assocUnit S' S R')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ≫ (α_ (𝟙 R ⊗ₘ assoc S' S R') (𝟙 R ⊗ₘ assocInv S' S R') (𝟙 R ⊗ₘ assoc S' S R')).hom ≫ (𝟙 R ⊗ₘ assoc S' S R') ◁ (whiskerLeftEquivCounit R (assocCounit S' S R')).hom) ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc S' S R')) := by bicategory
    _ = 𝟙 ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ⊗≫ (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom ▷ (𝟙 R ⊗ₘ assoc S' S R') ⊗≫ ((λ_ (𝟙 R ⊗ₘ assoc S' S R')).hom ≫ (ρ_ (𝟙 R ⊗ₘ assoc S' S R')).inv) ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc S' S R')) := by rw [whiskerLeftEquiv_left_triangle R (assocUnit S' S R') (assocCounit S' S R') (assocUnit_assocCounit_left S' S R')]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- **KYB#2 in window form.** `braid_kill_through_yangBaxter_eq_tensorLeft R S' S R'` (BrickKillYangBaxterTransport) read from right to left at the level of 2-cells: `R ⊗ YBi(S;S',R')`, the unit inverse of `R ⊗ a_{S,S',R'}`, the kill `R ⊗ (ν_{S',S} ⊗ R')`, the counit of `R ⊗ a_{S',S,R'}` equal `R ⊗ YB(S';S,R')` (Six's Yang–Baxter), the counit of `R ⊗ a_{R',S,S'}`, the kill `R ⊗ (R' ⊗ ν_{S',S})`, the unit inverse of `R ⊗ a_{R',S',S}`. -/
theorem cyclicShiftA5_kyb (R R' S S' : B) :
    𝟙 ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ⊗≫
            ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) ◁ ((tensorLeftIso₆₆ R (breenFramedIsoMirror S S' R')).inv) ⊗≫
            ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) ◁ ((whiskerLeftEquivUnit R (assocUnit S S' R')).inv ▷ ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ⊗≫
            ((𝟙 R ⊗ₘ assocInv S' S R')) ◁ ((whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')).hom ▷ ((𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) ⊗≫
            (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ⊗≫
            𝟙 ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) =
    𝟙 ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ (braid S R' ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ⊗≫
            (tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')).hom ▷ ((𝟙 R ⊗ₘ assoc R' S S') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ⊗≫
            ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ◁ ((whiskerLeftEquivCounit R (assocCounit R' S S')).hom ▷ ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ (𝟙 R ⊗ₘ assocInv R' S' S))) ⊗≫
            ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ◁ ((whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S' S))).hom ▷ ((𝟙 R ⊗ₘ assocInv R' S' S))) ⊗≫
            ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ◁ ((whiskerLeftEquivUnit R (assocUnit R' S' S)).inv) ⊗≫
            𝟙 ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) := by
  have hK := congrArg Iso.hom ((braid_kill_through_yangBaxter_eq_tensorLeft R S' S R').symm)
  simp only [tensorLeftIso₆₆_symm, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at hK
  refine Eq.trans ?_ (hK.trans ?_) <;> bicategory

end BraidedMonoidalBicategory
end Cattrace
