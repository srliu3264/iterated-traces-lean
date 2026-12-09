import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4e2h

/-!
# Region 6f₄e₂ of the MIRROR mate identity: Six as its chain of segments — the cut: the parts 4–6 together

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02). The mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e2` (md5 8ab8589a) is ONE statement — the 2-cell of a chain definition
is the frame cell followed by the `⊗≫` block of its named segments — proved there by one coherence call (152–179 s on the lower side).
The mirror keeps the statement (the letterwise image, hand BB's generator `gm.py`) and CUTS the proof (lead's condition of 2026-12-02; SU3's
recipe): the cells of the definition and the segments of the statement are grouped into parts — raw definitions, cut from the two texts as
they stand, so that the two regroupings are associativity only (CS2's device of Region6f5b0) —, each part is compared by the lower proof's
script on its own cells, the parts are glued in groups (a second level, coherence on opaque cells), and the statement is one coherence
call on the frame cell and the opaque groups.
This module: `sixHalfMirror₂_hom` — the glue of the parts 4–6 of the definition is the glue of the corresponding parts of the
statement's block, whiskered by the g'ᵐ-block: the part lemmas, then coherence on 3 opaque cells.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 2000000 in
/-- The parts 4–6 of `cyclicShiftMirrorSixV3`, as a 2-cell: the parts 4–6 of the statement's block, whiskered by the g'ᵐ-block. -/
theorem sixHalfMirror₂_hom (R R' S S' : B) :
    (cyclicShiftMirrorSixHalf₂ R R' S S').hom =
      𝟙 _ ⊗≫ cyclicShiftMirrorSixSegHalf₂ R R' S S' ▷ (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫ 𝟙 _ := by
  unfold cyclicShiftMirrorSixHalf₂ cyclicShiftMirrorSixSegHalf₂
  have hc : ∀ {a b : B} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (η : f ≅ g) (θ : h ≅ i),
      (η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom := fun _ _ => rfl
  simp only [hc, sixPartMirror₄_hom, sixPartMirror₅_hom, sixPartMirror₆_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
