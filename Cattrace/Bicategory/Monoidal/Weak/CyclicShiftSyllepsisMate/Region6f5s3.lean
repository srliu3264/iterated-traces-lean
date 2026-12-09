import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s0

/-!
# Region 6f₅s₃: route LAST in context is its first three slides, then its last four moves (surgery of block B1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4e; DESIGN57.md §7.6.P0 M-(B),
P0_M_B_REGIONS.md block B1). Source: the derivation `p0/deriveB.out`, `p0/order_20261202.py` (the order of the rewrites, checked in the
crossing-word model).

Proof in words. Unfold `cyclicShiftBJLast`, `triangleSlideRouteLast`, `cyclicShiftBJLastHead`, `cyclicShiftBJLastTail`: both sides are the same seven cells
(`strandSlideWhiskerRight R S R' S'`, `strandSlideAssocInv R S R' S'`, `strandSlideWhiskerLeft R S S' R'`, `strandSlideAssoc R S S' R'`,
`strandSlideWhiskerRight R S' S R'`, `strandSlideAssocInv R S' S R'`, `tensorRightIso₆₆ (breenFramedIsoMirror S' S R') R`) whiskered into the same
word; coherence (`ext; simp only […]; bicategory`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bjLast_eq_head_tail (R R' S S' : B) :
    cyclicShiftBJLast R R' S S' = cyclicShiftBJLastHead R R' S S' ≪≫ cyclicShiftBJLastTail R R' S S' := by
  ext
  simp only [cyclicShiftBJLast, triangleSlideRouteLast, cyclicShiftBJLastHead, cyclicShiftBJLastTail, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
