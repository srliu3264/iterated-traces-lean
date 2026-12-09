import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e2i

/-!
# Region 6f₄e₂: Six as its chain of segments — the cut: the outer coherence step

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand BB4, 2026-12-02: the finer cut of hand SU3's module
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e2`, md5 8ab8589a before the cut). That module is ONE statement — the 2-cell
of a chain definition is the frame cell followed by the `⊗≫` block of its named segments — proved there by one coherence call (152–179 s).
The statement is kept word for word and the proof is CUT, as in the mirror module of the same name (lead's condition of 2026-12-02; SU3's
recipe): the cells of the definition and the segments of the statement are grouped into parts — raw definitions, cut from the two texts as
they stand, so that the two regroupings are associativity only (CS2's device of Region6f5b0) —, each part is compared by the original proof's
script on its own cells, the parts are glued in groups (a second level, coherence on opaque cells), and the statement is one coherence
call on the frame cell and the opaque groups.
This module: `sixV3_hom_eq_segs` — the statement with the block of segments in its grouped form: the regrouping of the definition, the
2 lemmas of the groups of parts, and one coherence call on the frame cell and the groups of the block (opaque definitions).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 2000000 in
/-- `sixV3_hom_eq_segments` with the segments of its block grouped (`cyclicShiftSixSegHalf_j`). Coherence only. -/
theorem sixV3_hom_eq_segs (R R' S S' : B) :
    (cyclicShiftSixV3 R R' S S').hom = (𝟙 _ ⊗≫
      (cyclicShiftFPartFrame R R' S S').hom ▷ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
      ((𝟙 (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ⊗≫ cyclicShiftSixSegHalf₁ R R' S S' ⊗≫ cyclicShiftSixSegHalf₂ R R' S S' ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ▷ (assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)) ⊗≫
      𝟙 _ : cyclicShiftV3 R R' S S' ⟶ cyclicShiftOpenWord₅ R R' S S') := by
  rw [sixV3_eq_parts]
  have hc : ∀ {a b : B} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (η : f ≅ g) (θ : h ≅ i),
      (η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom := fun _ _ => rfl
  simp only [hc, Iso.refl_hom, whiskerRightIso_hom, sixHalf₁_hom, sixHalf₂_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
