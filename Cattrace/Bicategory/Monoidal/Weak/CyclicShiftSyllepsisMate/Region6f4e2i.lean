import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e2h

/-!
# Region 6f₄e₂: Six as its chain of segments — the cut: the parts 4–6 together

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand BB4, 2026-12-02: the finer cut of hand SU3's module
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e2`, md5 8ab8589a before the cut). That module is ONE statement — the 2-cell
of a chain definition is the frame cell followed by the `⊗≫` block of its named segments — proved there by one coherence call (152–179 s).
The statement is kept word for word and the proof is CUT, as in the mirror module of the same name (lead's condition of 2026-12-02; SU3's
recipe): the cells of the definition and the segments of the statement are grouped into parts — raw definitions, cut from the two texts as
they stand, so that the two regroupings are associativity only (CS2's device of Region6f5b0) —, each part is compared by the original proof's
script on its own cells, the parts are glued in groups (a second level, coherence on opaque cells), and the statement is one coherence
call on the frame cell and the opaque groups.
This module: `sixHalf₂_hom` — the glue of the parts 4–6 of the definition is the glue of the corresponding parts of the
statement's block, whiskered by the g'-block: the part lemmas, then coherence on 3 opaque cells.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 2000000 in
/-- The parts 4–6 of `cyclicShiftSixV3`, as a 2-cell: the parts 4–6 of the statement's block, whiskered by the g'-block. -/
theorem sixHalf₂_hom (R R' S S' : B) :
    (cyclicShiftSixHalf₂ R R' S S').hom =
      𝟙 _ ⊗≫ cyclicShiftSixSegHalf₂ R R' S S' ▷ (assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫ 𝟙 _ := by
  unfold cyclicShiftSixHalf₂ cyclicShiftSixSegHalf₂
  have hc : ∀ {a b : B} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (η : f ≅ g) (θ : h ≅ i),
      (η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom := fun _ _ => rfl
  simp only [hc, sixPart₄_hom, sixPart₅_hom, sixPart₆_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
