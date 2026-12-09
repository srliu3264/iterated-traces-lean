import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3GBv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃GBh: the head and tail identities of brick GB, in place

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB). The two generic identities of
Region6f3GBv at the frame letters of GB: `gb_head` for `a_{R',R,S'} ⊗ S ⊣ a•_{R',R,S'} ⊗ S` (`whiskerRightEquiv_assocInv_left_triangle R' R S' S`) and
`(blockBraidAssocFrontHalfRHead)⁻¹`, in the block shape of the S-story; `gb_tail` for `S' ⊗ a_{S,R',R} ⊣ S' ⊗ a•_{S,R',R}`
(`whiskerLeftEquiv_assocInv_left_triangle S' S R' R`) and `(blockBraidHalfRBackTailMate)⁻¹`, in the block shape of the S'-story.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (GB-head, in place) `(a•_{R',R,S'} ⊗ S) ◁ ((blockBraidAssocFrontHalfRHead)⁻¹ ▷ rest)` is the counit `ε_{R',R,S'} ⊗ S` inserted, the same cell between
its two letters, the counit again — on the word of brick GB (`whiskerLeft_iso_eq_counit_conj` for `whiskerRightEquiv_assocInv_left_triangle R' R S' S`). -/
theorem gb_head (R R' S S' : B) :
    ((assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (((blockBraidAssocFrontHalfRHead R R' S S').inv) ▷ ((braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) =
    𝟙 _ ⊗≫
      ((whiskerRightEquivCounit (assocCounit R' R S') S).inv) ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ (((blockBraidAssocFrontHalfRHead R R' S S').inv) ▷ ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S) ◁ (((whiskerRightEquivCounit (assocCounit R' R S') S).hom) ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S)) ⊗≫
      𝟙 _ := by
  have h := whiskerLeft_iso_eq_counit_conj (whiskerRightEquivUnit (assocUnit R' R S') S) (whiskerRightEquivCounit (assocCounit R' R S') S)
    (whiskerRightEquiv_assocInv_left_triangle R' R S' S) (blockBraidAssocFrontHalfRHead R R' S S').symm
  simp only [Iso.symm_hom] at h
  calc _ = 𝟙 _ ⊗≫ (((assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((blockBraidAssocFrontHalfRHead R R' S S').inv)) ▷ ((braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ 𝟙 R' ⊗ₘ braid R S) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ braid R' S ⊗ₘ 𝟙 R) ≫ blockBraidBack R' R S' S) ⊗≫ 𝟙 _ := by
          bicategory
    _ = _ := by
          rw [h]
          bicategory

/-- (GB-tail, in place) `S' ⊗ ε_{S,R',R}` on `(S' ⊗ a•_{S,R',R}) ⊙ (S' ⊗ a_{S,R',R})` followed by `(blockBraidHalfRBackTailMate)⁻¹` is the tail cell under
the two letters followed by the unit `S' ⊗ η_{S,R',R}` inverted (`counit_whiskerRight_iso_eq` for `whiskerLeftEquiv_assocInv_left_triangle S' S R' R`). -/
theorem gb_tail (R R' S S' : B) :
    ((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom) ▷ (assocInv S' S (R' ⊗ R)) ⊗≫ ((blockBraidHalfRBackTailMate R R' S S').inv) =
    ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ◁ ((blockBraidHalfRBackTailMate R R' S S').inv) ⊗≫ ((𝟙 S' ⊗ₘ assocInv S R' R)) ◁ (((whiskerLeftEquivUnit S' (assocUnit S R' R)).inv) ▷ (blockBraidBack R' R S' S)) ⊗≫ 𝟙 ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) := by
  have h := counit_whiskerRight_iso_eq (whiskerLeftEquivUnit S' (assocUnit S R' R)) (whiskerLeftEquivCounit S' (assocCounit S R' R))
    (whiskerLeftEquiv_assocInv_left_triangle S' S R' R) (blockBraidHalfRBackTailMate R R' S S').symm
  simp only [Iso.symm_hom] at h
  refine h.trans ?_
  bicategory

end BraidedMonoidalBicategory
end Cattrace
