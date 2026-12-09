import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sorting the top opening, helper: cells on disjoint factors commute (DRAFT, hand MS)

Pure bicategory. In the `≪⊗≫` chains of `kappaLower`/`omegaTop` and of the canonical level isomorphisms, a cell on an earlier
factor and a cell on a later factor appear in both orders; `whisker_exchange` says the two orders agree. The lemmas here state it
for the whiskering shapes the chains use (a common prefix `p ⊙ q ⊙ ⋯`, the cell `u` on the factor `x`, the cell `t` on the rest `s`),
as equalities of isomorphisms glued by plain `≪≫` (the endpoints coincide), so that a chain is re-ordered by `rw` after `bicategory`
has put the neighbours into these shapes.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e : B}

/-- A cell `u` on the factor `x` and a cell `t` on the rest `s`, under a prefix `p`: `u` first or `t` first. -/
theorem exchangeIso (p : a ⟶ b) {x x' : b ⟶ c} (u : x ≅ x') {s s' : c ⟶ d} (t : s ≅ s') :
    whiskerLeftIso p (whiskerRightIso u s) ≪≫ whiskerLeftIso p (whiskerLeftIso x' t) =
      whiskerLeftIso p (whiskerLeftIso x t) ≪≫ whiskerLeftIso p (whiskerRightIso u s') :=
  Iso.ext (by simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← whiskerLeft_comp, whisker_exchange])

/-- Two prefix factors `p ⊙ q`. -/
theorem exchangeIso₂ (p : a ⟶ b) (q : b ⟶ c) {x x' : c ⟶ d} (u : x ≅ x') {s s' : d ⟶ e} (t : s ≅ s') :
    whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u s)) ≪≫ whiskerLeftIso p (whiskerLeftIso q (whiskerLeftIso x' t)) =
      whiskerLeftIso p (whiskerLeftIso q (whiskerLeftIso x t)) ≪≫ whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u s')) :=
  Iso.ext (by simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← whiskerLeft_comp, whisker_exchange])

/-- A cell `u` on the factor `x`, then a cell `t` on the rest, then `u⁻¹`: `t` alone, on the rest after `x`
(the (k13) / `omegaTopOpen`-first-cell cancellation through the evaluation tail). -/
theorem exchangeCancelIso₂ (p : a ⟶ b) (q : b ⟶ c) {x x' : c ⟶ d} (u : x ≅ x') {s s' : d ⟶ e} (t : s ≅ s') :
    whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u s)) ≪≫ whiskerLeftIso p (whiskerLeftIso q (whiskerLeftIso x' t)) ≪≫
        whiskerLeftIso p (whiskerLeftIso q (whiskerRightIso u.symm s')) =
      whiskerLeftIso p (whiskerLeftIso q (whiskerLeftIso x t)) := by
  rw [← Iso.trans_assoc, exchangeIso₂]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, ← whiskerLeft_comp,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-! ### Hom forms for `rw` inside a `calc` -/

/-- Exchange under a common prefix, hom form: `p ◁ (x ◁ t) ≫ p ◁ (u ▷ s') = p ◁ (u ▷ s) ≫ p ◁ (x' ◁ t)`. -/
theorem whiskerLeft_exchange_under  (p : a ⟶ b) {x x' : b ⟶ c} (u : x ⟶ x') {s s' : c ⟶ d} (t : s ⟶ s') :
    p ◁ (x ◁ t) ≫ p ◁ (u ▷ s') = p ◁ (u ▷ s) ≫ p ◁ (x' ◁ t) := by
  simp only [← whiskerLeft_comp, whisker_exchange]

/-- Exchange-and-cancel under two prefix factors, hom form (the (k13) / `omegaTopOpen`-first-cell cancellation). -/
theorem whiskerLeft₂_exchange_cancel  (p : a ⟶ b) (q : b ⟶ c) {x x' : c ⟶ d} (u : x ≅ x') {s s' : d ⟶ e} (t : s ⟶ s') :
    p ◁ (q ◁ (u.hom ▷ s)) ≫ p ◁ (q ◁ (x' ◁ t)) ≫ p ◁ (q ◁ (u.inv ▷ s')) = p ◁ (q ◁ (x ◁ t)) := by
  simp only [← whiskerLeft_comp, ← whisker_exchange_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-! ### Chain calculus for `≪⊗≫`: re-association (pure `Category.assoc`; the glue between two neighbours is determined by their
1-cells, so both associations contain the same glue). Lemmas about the glue itself (identity between identical words, joining at an
`Iso.refl`) hold only for the instances TC finds, not for an abstract `[BicategoricalCoherence]`, so they are proven at the point of
use with concrete 1-cells (`bicategory` cannot unfold an abstract instance). -/

section Chains

variable {f g g' g'' h h' h'' i : a ⟶ b}

/-- Re-associating a `≪⊗≫` chain is `Category.assoc`: the glue between two neighbours is determined by their 1-cells. -/
theorem bicat_assoc (X : f ≅ g) (Y : g' ≅ h) (Z : h' ≅ i) [BicategoricalCoherence g g'] [BicategoricalCoherence h h'] :
    (X ≪⊗≫ Y) ≪⊗≫ Z = X ≪⊗≫ (Y ≪⊗≫ Z) :=
  Iso.ext (by simp only [bicategoricalIsoComp, Iso.trans_hom, Category.assoc])

/-- `(A ≪⊗≫ C) ≪≫ Y = A ≪⊗≫ (C ≪≫ Y)`: a plain composition after a chain moves inside. -/
theorem bicat_trans_right (A : f ≅ g) (C : g' ≅ h) (Y : h ≅ i) [BicategoricalCoherence g g'] :
    (A ≪⊗≫ C) ≪≫ Y = A ≪⊗≫ (C ≪≫ Y) :=
  Iso.ext (by simp only [bicategoricalIsoComp, Iso.trans_hom, Category.assoc])

/-- `X ≪≫ (A ≪⊗≫ C) = (X ≪≫ A) ≪⊗≫ C`. -/
theorem bicat_trans_left (X : f ≅ g) (A : g ≅ h) (C : h' ≅ i) [BicategoricalCoherence h h'] :
    X ≪≫ (A ≪⊗≫ C) = (X ≪≫ A) ≪⊗≫ C :=
  Iso.ext (by simp only [bicategoricalIsoComp, Iso.trans_hom, Category.assoc])

/-- A trailing `Iso.refl` before a plain composition. -/
theorem bicat_refl_trans (X : f ≅ g) (Y : g' ≅ h) [BicategoricalCoherence g g'] :
    (X ≪⊗≫ Iso.refl g') ≪≫ Y = X ≪⊗≫ Y :=
  Iso.ext (by simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc])

/-- A leading `Iso.refl` after a plain composition. -/
theorem trans_refl_bicat (X : f ≅ g) (Y : g' ≅ h) [BicategoricalCoherence g g'] :
    X ≪≫ (Iso.refl g ≪⊗≫ Y) = X ≪⊗≫ Y :=
  Iso.ext (by simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc])

end Chains

end Cattrace.Bicategory
