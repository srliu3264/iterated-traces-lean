import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4e1d

/-!
# Region 6f₄e₁ of the MIRROR mate identity: the normal form of `Λ_Rᵐ` as its chain of segments — the cut: part 3 of 4

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02). The mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e1` (md5 ff077816) is ONE statement — the 2-cell of a chain definition
is the frame cell followed by the `⊗≫` block of its named segments — proved there by one coherence call (92–94 s on the lower side).
The mirror keeps the statement (the letterwise image, hand BB's generator `gm.py`) and CUTS the proof (lead's condition of 2026-12-02; SU3's
recipe): the cells of the definition and the segments of the statement are grouped into parts — raw definitions, cut from the two texts as
they stand, so that the two regroupings are associativity only (CS2's device of Region6f5b0) —, each part is compared by the lower proof's
script on its own cells, the parts are glued in groups (a second level, coherence on opaque cells), and the statement is one coherence
call on the frame cell and the opaque groups.
The definition `cyclicShiftMirrorLambdaRNF` (Region6f4b10ᵐ, landed) has eight cells behind its frame cell; the first is the slide head
`slideRHexRMidNFHead S R S' R'` (Region6f4b10aᵐ: seven cells) in its context, and the statement has the head's seven cells as its segments
1–7. Parts: the head cell with the head's cells 1–4 / 5–7 (segments 1–4, 5–7), the cells 2–5 (segments 8–11), the cells 6–8 (segments 12–14).
This module: `lambdaRNFPartMirror₃_hom` — the 2-cell of a part of the definition is the corresponding part of the statement's block, whiskered by
the g'ᵐ-block; the lower proof's script (unfold, the hom-level simp set, coherence) on 4 cells.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 2000000 in
/-- Part 3 of `cyclicShiftMirrorLambdaRNF`, as a 2-cell: the segments 8–11 of the statement, whiskered by the g'ᵐ-block. Coherence only. -/
theorem lambdaRNFPartMirror₃_hom (R R' S S' : B) :
    (cyclicShiftMirrorLambdaRNFPart₃ R R' S S').hom =
      𝟙 _ ⊗≫ cyclicShiftMirrorLambdaRNFSeg₃ R R' S S' ▷ (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫ 𝟙 _ := by
  unfold cyclicShiftMirrorLambdaRNFPart₃ cyclicShiftMirrorLambdaRNFSeg₃
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
