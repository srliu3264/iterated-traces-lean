import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The triangle identities of an adjunction in a bicategory, with the associator written out

Mathlib states the two triangle identities of an adjunction `adj : f ⊣ g` between 1-cells
`f : a ⟶ b`, `g : b ⟶ a` of a bicategory (`CategoryTheory.Bicategory.Adjunction`,
`Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean`) through the bicategorical composition
`⊗≫` (`CategoryTheory.bicategoricalComp`), which inserts the structural isomorphism chosen by the
class `BicategoricalCoherence`:

* `adj.left_triangle : leftZigzag adj.unit adj.counit = (λ_ f).hom ≫ (ρ_ f).inv`, where
  `leftZigzag η ε = η ▷ f ⊗≫ f ◁ ε`;
* `adj.right_triangle : rightZigzag adj.unit adj.counit = (ρ_ g).hom ≫ (λ_ g).inv`, where
  `rightZigzag η ε = g ◁ η ⊗≫ ε ▷ g`.

In the first, `⊗≫` stands for the associator `(α_ f g f).hom : (f ≫ g) ≫ f ⟶ f ≫ (g ≫ f)`; in
the second, for its inverse `(α_ g f g).inv : g ≫ (f ≫ g) ⟶ (g ≫ f) ≫ g`. The proofs of this
project rewrite with the triangle identities inside long composites of explicit 2-cells, in which
`⊗≫` does not occur, so each of them had to unfold the two abbreviations by the same six lines
(`Cattrace.Targets.PenumbraDual`, the proofs of `Penumbra.dual_evaluation_coevaluation` and
`Penumbra.dual_coevaluation_evaluation`; the proof of Theorem 5.5 in `Cattrace.Targets.MainUmbra`).
This module states the unfolded forms once, in the three shapes those proofs use.

These are the triangle identities (T1) and (T2) of a dual pair of 1-cells in the sense of
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems* (arXiv:1908.07497;
`literature/iterated_traces-src/iterated_traces.tex`), Definition 2.9, lines 287-294 ("such that
the triangle identities hold"), with the associator and unitors of `B` written out as in
May–Sigurdsson, whom the paper cites for the definition: DAG node `def_dual_pair` (the definition,
matched to `Bicategory.Adjunction`) and DAG node `lem_adjunction_triangle_explicit` (this module).
In the paper's reading (`def_dual_pair`), `f = M` is the right dualizable 1-cell, `g = N` its right
dual, `adj.unit = η : U_a → M ⊙ N` the coevaluation and `adj.counit = ε : N ⊙ M → U_b` the
evaluation; the paper's `M ⊙ N` ("`M` then `N`") is `M ≫ N`, `U_a` is `𝟙 a`, the associator `a` is
`α_` and the unitors `l`, `r` are `λ_`, `ρ_`; composition is diagrammatic.

## Main declarations

For `adj : f ⊣ g`, writing `η = adj.unit` and `ε = adj.counit`:

* `Bicategory.Adjunction.left_triangle_explicit`:
  `η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε = (λ_ f).hom ≫ (ρ_ f).inv`, Mathlib's `left_triangle` with `⊗≫`
  unfolded (E1);
* `Bicategory.Adjunction.left_triangle_rightUnitor`:
  `η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = (λ_ f).hom` (E2);
* `Bicategory.Adjunction.leftUnitor_inv_left_triangle`:
  `(λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f` (E3), the paper's (T1): the
  composite `f ≅ U_a ⊙ f → (f ⊙ g) ⊙ f ≅ f ⊙ (g ⊙ f) → f ⊙ U_b ≅ f` is the identity of `f`;
* `Bicategory.Adjunction.right_triangle_explicit`:
  `g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g = (ρ_ g).hom ≫ (λ_ g).inv` (E4), Mathlib's `right_triangle`
  with `⊗≫` unfolded;
* `Bicategory.Adjunction.right_triangle_leftUnitor`:
  `g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom = (ρ_ g).hom` (E5);
* `Bicategory.Adjunction.rightUnitor_inv_right_triangle`:
  `(ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom = 𝟙 g` (E6), the paper's (T2): the
  composite `g ≅ g ⊙ U_a → g ⊙ (f ⊙ g) ≅ (g ⊙ f) ⊙ g → U_b ⊙ g ≅ g` is the identity of `g`.

All six carry `@[reassoc]`, so that `left_triangle_explicit_assoc` and the others rewrite a
triangle that sits at the start of a longer composite.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- (E1) The first triangle identity of the adjunction `adj : f ⊣ g`, Mathlib's `adj.left_triangle`
with the bicategorical composition `⊗≫` unfolded: `η ▷ f ≫ a_{f,g,f} ≫ f ◁ ε = l_f ≫ r_f⁻¹` as
2-cells `𝟙 a ≫ f ⟶ f ≫ 𝟙 b` (Campbell–Ponto, Definition 2.9, `iterated_traces.tex` lines 287-294,
the triangle identity (T1) of a dual pair up to the unitors; DAG node
`lem_adjunction_triangle_explicit`, step 1).

**Proof.** `leftZigzag η ε` is `η ▷ f ⊗≫ f ◁ ε = η ▷ f ≫ ⊗𝟙.hom ≫ f ◁ ε` (`bicategoricalComp`),
where `⊗𝟙 : (f ≫ g) ≫ f ≅ f ≫ (g ≫ f)` is the instance `BicategoricalCoherence.assoc f g f _`
built on `BicategoricalCoherence.refl`, so `⊗𝟙.hom = (α_ f g f).hom ≫ 𝟙 _ = (α_ f g f).hom`
(`Iso.trans_hom`, `Iso.refl_hom`, `Category.comp_id`). Substituting into `adj.left_triangle` gives
the claim. ∎ -/
@[reassoc]
theorem left_triangle_explicit (adj : f ⊣ g) :
    adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
  have h := adj.left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    Bicategory.whiskerRightIso_hom, Bicategory.id_whiskerRight, Iso.trans_hom, Iso.refl_hom,
    Category.comp_id] at h
  simpa only [Category.assoc] using h

/-- (E2) The first triangle identity of `adj : f ⊣ g` with the right unitor composed on:
`η ▷ f ≫ a_{f,g,f} ≫ f ◁ ε ≫ r_f = l_f` as 2-cells `𝟙 a ≫ f ⟶ f` (DAG node
`lem_adjunction_triangle_explicit`, step 3; the form used by the proof of Lemma 5.2,
`Cattrace.Targets.PenumbraDual`).

**Proof.** Compose both sides of `left_triangle_explicit` (E1) with `(ρ_ f).hom` on the right:
the right side becomes `(λ_ f).hom ≫ (ρ_ f).inv ≫ (ρ_ f).hom = (λ_ f).hom` (`Iso.inv_hom_id`,
`Category.comp_id`). ∎ -/
@[reassoc]
theorem left_triangle_rightUnitor (adj : f ⊣ g) :
    adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom = (λ_ f).hom := by
  rw [adj.left_triangle_explicit_assoc, Iso.inv_hom_id, Category.comp_id]

/-- (E3) The first triangle identity of `adj : f ⊣ g` as the paper writes it (Campbell–Ponto,
Definition 2.9, `iterated_traces.tex` lines 287-294; DAG node `def_dual_pair`, (T1)): the
composite `f ≅ U_a ⊙ f → (f ⊙ g) ⊙ f ≅ f ⊙ (g ⊙ f) → f ⊙ U_b ≅ f`, that is
`l_f⁻¹ ≫ η ▷ f ≫ a_{f,g,f} ≫ f ◁ ε ≫ r_f`, is the identity of `f` (DAG node
`lem_adjunction_triangle_explicit`, step 3).

**Proof.** By `left_triangle_rightUnitor` (E2) the composite after `(λ_ f).inv` is `(λ_ f).hom`, and
`(λ_ f).inv ≫ (λ_ f).hom = 𝟙 f` (`Iso.inv_hom_id`). ∎ -/
@[reassoc]
theorem leftUnitor_inv_left_triangle (adj : f ⊣ g) :
    (λ_ f).inv ≫ adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom = 𝟙 f := by
  rw [adj.left_triangle_rightUnitor, Iso.inv_hom_id]

/-- (E4) The second triangle identity of the adjunction `adj : f ⊣ g`, Mathlib's
`adj.right_triangle` with the bicategorical composition `⊗≫` unfolded:
`g ◁ η ≫ a_{g,f,g}⁻¹ ≫ ε ▷ g = r_g ≫ l_g⁻¹` as 2-cells `g ≫ 𝟙 a ⟶ 𝟙 b ≫ g` (Campbell–Ponto,
Definition 2.9, `iterated_traces.tex` lines 287-294, the triangle identity (T2) of a dual pair up
to the unitors; DAG node `lem_adjunction_triangle_explicit`, step 2).

**Proof.** `rightZigzag η ε` is `g ◁ η ⊗≫ ε ▷ g = g ◁ η ≫ ⊗𝟙.hom ≫ ε ▷ g` (`bicategoricalComp`),
where `⊗𝟙 : g ≫ (f ≫ g) ≅ (g ≫ f) ≫ g` is the instance `BicategoricalCoherence.assoc' g f g _`
built on `BicategoricalCoherence.refl`, so `⊗𝟙.hom = 𝟙 _ ≫ (α_ g f g).inv = (α_ g f g).inv`
(`Iso.trans_hom`, `Iso.refl_hom`, `Iso.symm_hom`, `Category.id_comp`). Substituting into
`adj.right_triangle` gives the claim. ∎ -/
@[reassoc]
theorem right_triangle_explicit (adj : f ⊣ g) :
    g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := by
  have h := adj.right_triangle
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    Bicategory.whiskerRightIso_hom, Bicategory.id_whiskerRight, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Category.id_comp] at h
  simpa only [Category.assoc] using h

/-- (E5) The second triangle identity of `adj : f ⊣ g` with the left unitor composed on:
`g ◁ η ≫ a_{g,f,g}⁻¹ ≫ ε ▷ g ≫ l_g = r_g` as 2-cells `g ≫ 𝟙 a ⟶ g` (DAG node
`lem_adjunction_triangle_explicit`, step 4; the form used by the proof of Lemma 5.2,
`Cattrace.Targets.PenumbraDual`).

**Proof.** Compose both sides of `right_triangle_explicit` (E4) with `(λ_ g).hom` on the right:
the right side becomes `(ρ_ g).hom ≫ (λ_ g).inv ≫ (λ_ g).hom = (ρ_ g).hom` (`Iso.inv_hom_id`,
`Category.comp_id`). ∎ -/
@[reassoc]
theorem right_triangle_leftUnitor (adj : f ⊣ g) :
    g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom = (ρ_ g).hom := by
  rw [adj.right_triangle_explicit_assoc, Iso.inv_hom_id, Category.comp_id]

/-- (E6) The second triangle identity of `adj : f ⊣ g` as the paper writes it (Campbell–Ponto,
Definition 2.9, `iterated_traces.tex` lines 287-294; DAG node `def_dual_pair`, (T2)): the
composite `g ≅ g ⊙ U_a → g ⊙ (f ⊙ g) ≅ (g ⊙ f) ⊙ g → U_b ⊙ g ≅ g`, that is
`r_g⁻¹ ≫ g ◁ η ≫ a_{g,f,g}⁻¹ ≫ ε ▷ g ≫ l_g`, is the identity of `g` (DAG node
`lem_adjunction_triangle_explicit`, step 4).

**Proof.** By `right_triangle_leftUnitor` (E5) the composite after `(ρ_ g).inv` is `(ρ_ g).hom`, and
`(ρ_ g).inv ≫ (ρ_ g).hom = 𝟙 g` (`Iso.inv_hom_id`). ∎ -/
@[reassoc]
theorem rightUnitor_inv_right_triangle (adj : f ⊣ g) :
    (ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom = 𝟙 g := by
  rw [adj.right_triangle_leftUnitor, Iso.inv_hom_id]

end CategoryTheory.Bicategory.Adjunction
