import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The trace of an endomorphism of a dualizable object

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), Section 2.1, lines 254-272: for a dual pair
`(X, Y)` with coevaluation `η : 𝟙 ⟶ X ⊗ Y` and evaluation `ε : Y ⊗ X ⟶ 𝟙` (Definition 2.1,
`CategoryTheory.ExactPairing X Y`) and an endomorphism `f : X ⟶ X`, the trace of `f` is the composite
`𝟙 --η--> X ⊗ Y --f ⊗ id--> X ⊗ Y --γ--> Y ⊗ X --ε--> 𝟙`, an endomorphism of the unit: "the trace is
a *map* rather than a *number*". The paper uses it in `B(I, I)` for the outer traces of Theorems 1.1,
4.16 and 5.5 and Lemma 4.11 (Section 3, lines 426-434; the two outer traces of Figure 5.6,
`II-main_umbra_diagram.tex`). The general definition is Ponto–Shulman, *Shadows and traces in
bicategories*, Definition 2.2 (`def:twisted-comm-trace`, `traces_bicat.tex` line 287), after
Dold–Puppe; this module is its case `Q = P = 𝟙`.

## Main definitions

* `CategoryTheory.ExactPairing.trace p f`: the trace of `f : X ⟶ X` with respect to the dual pair
  `p : ExactPairing X Y`, `η_ X Y ≫ f ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y`.
* `CategoryTheory.ExactPairing.traceDual p g`: the trace of an endomorphism `g : Y ⟶ Y` of the dual,
  `η_ X Y ≫ X ◁ g ≫ (β_ X Y).hom ≫ ε_ X Y`; it is the trace of `g` with respect to the flipped dual
  pair `(Y, X)` (`CategoryTheory.BraidedCategory.exactPairing_swap`), `traceDual_eq_trace_swap`.
* `CategoryTheory.ExactPairing.dim p`: the trace of the identity, the Euler characteristic
  (dimension) of `X` (paper, lines 240-246 and 249-255).

## Design

* The dual pair is an explicit argument `p : ExactPairing X Y`, not an instance: the paper takes the
  trace "with respect to" a given dual pair, and the pairs the paper uses (Lemma 5.2, Theorem 5.5) are
  terms built from chosen duality data, with no canonical instance on their objects. With an instance in
  scope, write `ExactPairing.trace ‹_› f` or `(inferInstance : ExactPairing X Y).trace f`.
* The definitions are stated over a braided monoidal category, because the formula uses only the
  braiding, and Mathlib's `exactPairing_swap` lives there. The paper's category is symmetric
  (`SymmetricCategory`, which extends `BraidedCategory`); for it the braiding `β_ X Y` is the symmetry
  `γ`, and `trace` is the paper's composite verbatim. (In a braided category that is not symmetric, this
  is the trace that uses `β_ X Y`; the one using `(β_ Y X).inv` is another map.)
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The trace of an endomorphism `f : X ⟶ X` with respect to the dual pair `p : ExactPairing X Y`
(coevaluation `η_ X Y : 𝟙_ C ⟶ X ⊗ Y`, evaluation `ε_ X Y : Y ⊗ X ⟶ 𝟙_ C`): the composite
`𝟙_ C --η--> X ⊗ Y --f ⊗ id_Y--> X ⊗ Y --β_ X Y--> Y ⊗ X --ε--> 𝟙_ C`, an endomorphism of the unit.

Source: Campbell–Ponto, Section 2.1, lines 254-262 (`k → V ⊗ V* → V ⊗ V* ≅ V* ⊗ V → k`) and
Section 3, lines 426-434; Ponto–Shulman, Definition 2.2 with `Q = P = 𝟙`. In a symmetric monoidal
category `β_ X Y` is the symmetry `γ` and this is the paper's definition. -/
def trace {X Y : C} (p : ExactPairing X Y) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  letI := p
  η_ X Y ≫ f ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y

/-- The trace of an endomorphism `g : Y ⟶ Y` of the second member of the dual pair
`p : ExactPairing X Y`: the composite
`𝟙_ C --η--> X ⊗ Y --id_X ⊗ g--> X ⊗ Y --β_ X Y--> Y ⊗ X --ε--> 𝟙_ C`.
It is the trace of `g` with respect to the flipped dual pair `(Y, X)` with coevaluation `γ ∘ η` and
evaluation `ε ∘ γ` (`traceDual_eq_trace_swap`).

Source: Campbell–Ponto, Theorem 5.5 and Figure 5.6 (`II-main_umbra_diagram.tex`), right-hand column
`I → ⟨*M⟩ ⊗ ⟨⟨M⟩⟩ --id ⊗ tr_N(φ)--> ⟨*M⟩ ⊗ ⟨⟨M⟩⟩ --γ--> ⟨⟨M⟩⟩ ⊗ ⟨*M⟩ → I`: the trace of
`tr_N(φ) : ⟨⟨M⟩⟩ ⟶ ⟨⟨M⟩⟩` with respect to the dual pair `(⟨*M⟩, ⟨⟨M⟩⟩)` of Lemma 5.2. -/
def traceDual {X Y : C} (p : ExactPairing X Y) (g : Y ⟶ Y) : 𝟙_ C ⟶ 𝟙_ C :=
  letI := p
  η_ X Y ≫ X ◁ g ≫ (β_ X Y).hom ≫ ε_ X Y

/-- The Euler characteristic, or dimension, of `X` with respect to the dual pair `p : ExactPairing X Y`:
the trace of the identity of `X`, `η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y` up to `𝟙 X ▷ Y = 𝟙 _`.

Source: Campbell–Ponto, Section 2.1, lines 240-246 (`k → V* ⊗ V ≅ V ⊗ V* → k` is multiplication by
`dim V`) and 249-255 (`S → Σ^∞_+ X ∧ DX ≃ DX ∧ Σ^∞_+ X → S` is multiplication by the Euler
characteristic `χ(X)`); Ponto–Shulman, after Definition 2.2.
Lemma 4.11 of the paper writes it `χ(⟨M⟩)`. Not to be confused with the Euler characteristic of a
1-cell of a bicategory with a shadow (Definition 2.13). -/
abbrev dim {X Y : C} (p : ExactPairing X Y) : 𝟙_ C ⟶ 𝟙_ C :=
  p.trace (𝟙 X)

/-- Edge case: with respect to the dual pair `(𝟙_ C, 𝟙_ C)` of `exactPairingUnit` (coevaluation
`(ρ_ (𝟙_ C)).inv`, evaluation `(ρ_ (𝟙_ C)).hom`), the trace of an endomorphism `f` of the unit is `f`
itself; in particular the trace of the identity is the identity, and `dim` of the unit is `𝟙 (𝟙_ C)`. -/
@[simp]
theorem trace_unit (f : 𝟙_ C ⟶ 𝟙_ C) : (exactPairingUnit (C := C)).trace f = f := by
  change (ρ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom = f
  simp [unitors_inv_equal]

example : (exactPairingUnit (C := C)).trace (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by simp

example : (exactPairingUnit (C := C)).dim = 𝟙 (𝟙_ C) := by simp

/-- The trace of an endomorphism `g : Y ⟶ Y` of the dual, `traceDual`, is the trace of `g` with respect
to the flipped dual pair `exactPairing_swap X Y : ExactPairing Y X` (coevaluation
`η_ X Y ≫ (β_ Y X).inv`, evaluation `(β_ X Y).hom ≫ ε_ X Y`); so `traceDual` is the trace of
Theorem 5.5's right-hand side, read with the dual pair `(⟨⟨M⟩⟩, ⟨*M⟩)`. Holds in every braided
category, by naturality of the braiding. -/
theorem traceDual_eq_trace_swap {X Y : C} (p : ExactPairing X Y) (g : Y ⟶ Y) :
    p.traceDual g = (@exactPairing_swap C _ _ _ X Y p).trace g := by
  let _ := p
  change η_ X Y ≫ X ◁ g ≫ (β_ X Y).hom ≫ ε_ X Y =
    (η_ X Y ≫ (β_ Y X).inv) ≫ g ▷ X ≫ (β_ Y X).hom ≫ ((β_ X Y).hom ≫ ε_ X Y)
  simp

end CategoryTheory.ExactPairing

