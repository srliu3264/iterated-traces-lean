import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b9k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c3WPentMate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c3WCounitNat

/-!
# Region 6f₄c₃: KYB#1 — the kill of `(R, S)` through the first Yang–Baxter — the window lemmas

The window lemmas of region A4 (`Region6f4c3M*` cite them). Each statement is FROZEN (the move modules cite it verbatim).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **SL-R in window form, block to nested** (STATEMENT FROZEN). The `a`-naturalities and unit constraints of `b_{S,R}` and of `b_{R,S}` followed by the block kill `ν_{R,S} ⊗ 𝟙_{R'⊗S'}` equal the nested kill `(ν_{R,S} ⊗ R') ⊗ S'` whiskered by `a_{R⊗S,R',S'}`: `whiskerRightEquivCounit_nested_eq (syllepsis R S) R' S'` (Region6fT20g) read from right to left, one exchange. -/
theorem cyclicShiftA4_slR (R R' S S' : B) :
    𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') ⊗≫
            (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ◁ ((assocNat (braid S R) (𝟙 R') (𝟙 S')).hom) ⊗≫
            (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ◁ ((tensorIdRight (braid S R) R' S').hom) ⊗≫
            (assocNat (braid R S) (𝟙 R') (𝟙 S')).hom ▷ ((braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫
            (assoc (R ⊗ S) R' S') ◁ ((tensorIdRight (braid R S) R' S').hom ▷ ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')))) ⊗≫
            (assoc (R ⊗ S) R' S') ◁ ((whiskerRightEquivCounit (syllepsis R S) (R' ⊗ S')).hom) ⊗≫
            𝟙 (assoc (R ⊗ S) R' S') =
    𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') ⊗≫
            (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ▷ (assoc (R ⊗ S) R' S') ⊗≫
            𝟙 (assoc (R ⊗ S) R' S') := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerRightEquivCounit_nested_eq (syllepsis R S) R' S')
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at h
  symm
  calc _ = 𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') ⊗≫ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ▷ (assoc (R ⊗ S) R' S') ≫ (λ_ (assoc (R ⊗ S) R' S')).hom) ⊗≫ 𝟙 (assoc (R ⊗ S) R' S') := by bicategory
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') ⊗≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ◁ (assocNat (braid S R) (𝟙 R') (𝟙 S')).hom ⊗≫ ((𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫ (assocNat (braid R S) (𝟙 R') (𝟙 S')).hom ⊗≫ (assoc (R ⊗ S) R' S') ◁ (tensorIdRight (braid R S) R' S').hom ⊗≫ 𝟙 ((assoc (R ⊗ S) R' S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) : ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ⟶ (assoc (R ⊗ S) R' S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ▷ (braid S R ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ ((assoc (R ⊗ S) R' S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ◁ (tensorIdRight (braid S R) R' S').hom) ⊗≫ (assoc (R ⊗ S) R' S') ◁ (whiskerRightEquivCounit (syllepsis R S) (R' ⊗ S')).hom ⊗≫ 𝟙 (assoc (R ⊗ S) R' S') := by
        rw [h]; bicategory
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') ⊗≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ◁ (assocNat (braid S R) (𝟙 R') (𝟙 S')).hom ⊗≫ ((((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ◁ (tensorIdRight (braid S R) R' S').hom ≫ (𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') ⊗≫ (assocNat (braid R S) (𝟙 R') (𝟙 S')).hom ⊗≫ (assoc (R ⊗ S) R' S') ◁ (tensorIdRight (braid R S) R' S').hom ⊗≫ 𝟙 ((assoc (R ⊗ S) R' S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) : ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ⟶ (assoc (R ⊗ S) R' S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ▷ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) ⊗≫ (assoc (R ⊗ S) R' S') ◁ (whiskerRightEquivCounit (syllepsis R S) (R' ⊗ S')).hom ⊗≫ 𝟙 (assoc (R ⊗ S) R' S') := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- **L3 — a unit pair inserted in front of the kill** (STATEMENT FROZEN; LOAN). On `((b_{R,S} ⊗ R') ⊗ S') · ((b_{S,R} ⊗ R') ⊗ S') · (a_{R,S,R'} ⊗ S')` (the last letter is context): the nested kill equals the unit pair of `a_{R,S,R'} ⊗ S'` inserted on the left, the kill, the counit on the inserted `a•_{R,S,R'} ⊗ S'` and the word's `a_{R,S,R'} ⊗ S'`. Proof: exchange the insertion with the kill; the unit followed by the counit is the right zigzag of the whiskered pair (`zigzag_inv_of_left_triangle` at `whiskerRightEquivUnit (assocUnit R S R') S'`, `whiskerRightEquivCounit (assocCounit R S R') S'`, cf. `whiskerRightEquivUnit_inv_whiskerRight_eq`, Region6f4b9k). -/
theorem cyclicShiftA4_zigzagIns (R R' S S' : B) :
    𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫
            (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ▷ ((assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫
            𝟙 ((assoc R S R' ⊗ₘ 𝟙 S')) =
    𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫
            (whiskerRightEquivUnit (assocUnit R S R') S').hom ▷ (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫
            ((assoc R S R' ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ▷ ((assoc R S R' ⊗ₘ 𝟙 S'))) ⊗≫
            ((assoc R S R' ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (assocCounit R S R') S').hom) ⊗≫
            𝟙 ((assoc R S R' ⊗ₘ 𝟙 S')) := by
  symm
  calc _ = 𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫ ((whiskerRightEquivUnit (assocUnit R S R') S').hom ▷ (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ≫ ((assoc R S R' ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) ◁ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom) ▷ (assoc R S R' ⊗ₘ 𝟙 S') ⊗≫ (assoc R S R' ⊗ₘ 𝟙 S') ◁ (whiskerRightEquivCounit (assocCounit R S R') S').hom ⊗≫ 𝟙 ((assoc R S R' ⊗ₘ 𝟙 S')) := by bicategory
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫ (𝟙 (((R ⊗ S) ⊗ R') ⊗ S') ◁ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ≫ (whiskerRightEquivUnit (assocUnit R S R') S').hom ▷ 𝟙 (((R ⊗ S) ⊗ R') ⊗ S')) ▷ (assoc R S R' ⊗ₘ 𝟙 S') ⊗≫ (assoc R S R' ⊗ₘ 𝟙 S') ◁ (whiskerRightEquivCounit (assocCounit R S R') S').hom ⊗≫ 𝟙 ((assoc R S R' ⊗ₘ 𝟙 S')) := by
        rw [← whisker_exchange]
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ▷ (assoc R S R' ⊗ₘ 𝟙 S') ⊗≫ ((whiskerRightEquivUnit (assocUnit R S R') S').hom ▷ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (α_ (assoc R S R' ⊗ₘ 𝟙 S') (assocInv R S R' ⊗ₘ 𝟙 S') (assoc R S R' ⊗ₘ 𝟙 S')).hom ≫ (assoc R S R' ⊗ₘ 𝟙 S') ◁ (whiskerRightEquivCounit (assocCounit R S R') S').hom) ⊗≫ 𝟙 ((assoc R S R' ⊗ₘ 𝟙 S')) := by bicategory
    _ = 𝟙 (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ▷ (assoc R S R' ⊗ₘ 𝟙 S') ⊗≫ ((λ_ (assoc R S R' ⊗ₘ 𝟙 S')).hom ≫ (ρ_ (assoc R S R' ⊗ₘ 𝟙 S')).inv) ⊗≫ 𝟙 ((assoc R S R' ⊗ₘ 𝟙 S')) := by rw [whiskerRightEquiv_assoc_left_triangle R S R' S']
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- **KYB#1 in window form.** `braid_kill_through_yangBaxter_eq_tensorRight R S R' S'` (BrickKillYangBaxterTransport) read from right to left at the level of 2-cells: `YBi(S;R,R') ⊗ S'`, the unit inverse of `a_{S,R,R'} ⊗ S'`, the nested kill `(ν_{R,S} ⊗ R') ⊗ S'`, the counit of `a_{R,S,R'} ⊗ S'` equal `YB(R;S,R') ⊗ S'` (Six's Yang–Baxter), the counit of `a_{R',S,R} ⊗ S'`, the kill `(R' ⊗ ν_{R,S}) ⊗ S'`, the unit inverse of `a_{R',R,S} ⊗ S'`. -/
theorem cyclicShiftA4_kyb (R R' S S' : B) :
    𝟙 ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ⊗≫
            ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror S R R').symm S').hom) ⊗≫
            ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivUnit (assocUnit S R R') S').inv ▷ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ⊗≫
            ((assocInv R S R' ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R S) R') S').hom ▷ ((assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ⊗≫
            (whiskerRightEquivCounit (assocCounit R S R') S').hom ▷ (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ⊗≫
            𝟙 (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) =
    𝟙 ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ⊗≫
            (tensorRightIso₆₆ (breenFramedIsoMirror R S R') S').hom ▷ ((assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ⊗≫
            (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (assocCounit R' S R) S').hom ▷ (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S'))) ⊗≫
            (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis R S)) S').hom ▷ ((assocInv R' R S ⊗ₘ 𝟙 S'))) ⊗≫
            (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivUnit (assocUnit R' R S) S').inv) ⊗≫
            𝟙 (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) := by
  have hK := congrArg Iso.hom ((braid_kill_through_yangBaxter_eq_tensorRight R S R' S').symm)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at hK
  refine Eq.trans ?_ (hK.trans ?_) <;> bicategory

end BraidedMonoidalBicategory
end Cattrace
