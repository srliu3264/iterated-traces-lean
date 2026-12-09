import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4e2f

/-!
# Region 6f₄e₂ of the MIRROR mate identity: Six as its chain of segments — the cut: part 6 of 6

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02). The mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e2` (md5 8ab8589a) is ONE statement — the 2-cell of a chain definition
is the frame cell followed by the `⊗≫` block of its named segments — proved there by one coherence call (152–179 s on the lower side).
The mirror keeps the statement (the letterwise image, hand BB's generator `gm.py`) and CUTS the proof (lead's condition of 2026-12-02; SU3's
recipe): the cells of the definition and the segments of the statement are grouped into parts — raw definitions, cut from the two texts as
they stand, so that the two regroupings are associativity only (CS2's device of Region6f5b0) —, each part is compared by the lower proof's
script on its own cells, the parts are glued in groups (a second level, coherence on opaque cells), and the statement is one coherence
call on the frame cell and the opaque groups.
This module: `sixPartMirror₆_hom` — the 2-cell of a part of the definition is the corresponding part of the statement's
block, whiskered by the g'ᵐ-block; the lower proof's script (unfold, the hom-level simp set, coherence) on 4 cells.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 2000000 in
/-- The cells 21–24 of `cyclicShiftMirrorSixV3`, as a 2-cell: the segments 21–24 of the statement, whiskered by the g'ᵐ-block. Coherence only. -/
theorem sixPartMirror₆_hom (R R' S S' : B) :
    (cyclicShiftMirrorSixPart₆ R R' S S').hom =
      𝟙 _ ⊗≫ cyclicShiftMirrorSixSeg₆ R R' S S' ▷ (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫ 𝟙 _ := by
  unfold cyclicShiftMirrorSixPart₆ cyclicShiftMirrorSixSeg₆
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
