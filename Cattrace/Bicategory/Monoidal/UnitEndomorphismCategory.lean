import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetric
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category `T = B(I, I)`

DAG node `def_unit_endomorphism_category`. Let `B` be a symmetric monoidal bicategory (Campbell–Ponto,
Definition 6.10, `literature/iterated_traces-src/iterated_traces.tex` line 1052;
`Cattrace.SymmetricMonoidalBicategory`) with monoidal unit 0-cell `I`. The paper's value category
`T = B(I, I)` ("there is a shadow and it takes values in `B(I, I)`", Section 3 lines 422-428; "a shadow that
takes values in the category `B(I, I)`", Proposition 6.11 lines 1085-1086; the symmetric monoidal `T` of
Definitions 5.1 and 5.3 (line 912, the symmetry `γ`) at Theorem 6.18 line 1214) is, as a symmetric monoidal
category:

* (a) the hom-category `I ⟶ I` of the bicategory: 1-cells `X : I → I`, 2-cells, vertical composition;
* (b) monoidal by **horizontal composition** `⊙`: `X ⊗ Y := X ≫ Y`, `𝟙_ := 𝟙 I`, whiskerings, associator and
  unitors those of `B` — the scoped instance `Cattrace.EndMonoidal.endMonoidalCategory I` of
  `Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`, Mathlib's `instMonoidalCategoryHom I`
  restated (DAG node `mathlib_endomorphism_monoidal_category`);
* (c) the symmetry `γ_{X,Y} : X ⊙ Y ≅ Y ⊙ X`, the Eckmann–Hilton 2-cell `unitEndSymmetryIso X Y` of
  `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry` (DAG node `def_unit_endomorphism_symmetry`): the
  Joyal–Street braiding of the multiplication `φ(X, Y) = L^•_I ⊙ (X ⊗ Y) ⊙ R_I` on `B(I, I)`, built from the
  tensor `⊗` of `B` restricted to `I`, the tensorator, the pseudonaturality 2-cells of `L` and `R`, `L_I ≅ R_I`
  and the unitors of `B`;
* (d) the axioms — naturality of `γ`, the two hexagons, `γ_{Y,X} ∘ γ_{X,Y} = id` — which are DAG node
  `lem_unit_endomorphism_symmetric_monoidal`, stated in `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetric`
  as `unitEndSymmetry_naturality_left/right`, `unitEndSymmetry_hexagon_forward/reverse`,
  `unitEndSymmetry_symmetry`.

So this module *defines* nothing new: it assembles (b), (c), (d) into Mathlib's
`CategoryTheory.BraidedCategory (I ⟶ I)` and `CategoryTheory.SymmetricCategory (I ⟶ I)`
(DAG node `mathlib_symmetric_monoidal_category`), the instances `Cattrace.EndMonoidal.unitEndBraidedCategory`
and `Cattrace.EndMonoidal.unitEndSymmetricCategory`, whose data is the 2-cell `γ` and whose proof fields are
G1's five theorems (`AGENTS.md` §5: a definition may take its data from theorems not yet proved; nothing
here is `sorry`).

## Why the product is `⊙` and not the tensor `⊗` of `B` (the node's decision and evidence)

`B(I, I)` carries two monoidal structures, by `⊙` and by `⊗` restricted to `I`; they are equivalent by the
Eckmann–Hilton argument but not equal, and the Lean statement of every target mentioning `tr` in `B(I, I)`
depends on which one is `T`. The node fixes `⊙` from the paper's figures: the circuit diagrams draw `⊙` as
horizontal concatenation and `⊗` as vertical stacking (Section 6, lines 1012, 1026-1027); in Figure
`fig:penumbra_maps_B` (`II-four_shadows_maps.tex`, local PDF Figure 6.26 (E)-(L), p. 26, `GOAL.md`'s
"Figure 19": the structure maps of the penumbra of Theorem 6.18, valued in `B(I, I)`) every tensor product in
`T` of two shadows is drawn as horizontal concatenation at one height (the target of `\spl : ⟨⟨M ⊙ N⟩ →
⟨M⟩ ⊗ ⟨⟨N⟩⟩` is the diagram of `⟨M⟩` followed on the right by that of `⟨⟨N⟩⟩`, likewise `\uspl`, `\rspl`,
`\luspl`, `\lspl`, `\ruspl`); the unit of `T` is the empty diagram, that is `U_I` (the source of `\iunit : I →
⟨⟨U_A⟩` is an empty box; line 1142: "the empty nodes in this diagram should be regarded as filled by the unit
1-cell for the monoidal unit `I`"); and the symmetry `γ` of `T` is the arrow `↔` labeled `γ` of Figures
`fig:shadow_isomorphism`, `fig:shadow_isomorphism_assoc`, `fig:shadow_isomorphism_unit`,
`fig:compare_3_shadows` (PDF 6.13, 6.14, 6.15, 7.2), sliding one side-by-side block past another through the
vertical direction, "by the naturality of the monoidal symmetry map and the unit maps" (line 1118).
Consequences for the targets: `⟨M⟩ ⊗ ⟨⟨N⟩⟩` is `⟨M⟩ ≫ ⟨⟨N⟩⟩`; a dual pair `(⟨N⟩, ⟨⟨M⟩⟩)` in `T` (Lemma 5.2)
is an `ExactPairing` for `⊙`, i.e. duality data for the 1-cells `⟨N⟩, ⟨⟨M⟩⟩ : I → I` in the sense of
Definition 2.9 at the 0-cell `I`; and `tr f : 𝟙_ T ⟶ 𝟙_ T` (Theorems 1.1, 4.16, 5.5, Lemma 4.11) is a 2-cell
`𝟙 I ⟶ 𝟙 I` of `B`.

## Hypotheses

The node assumes `B` symmetric monoidal, as the paper does. The instances are stated under the weakest
hypotheses G1's theorems give (`UnitEndomorphismSymmetric`, "Hypotheses"): the braided structure
`unitEndBraidedCategory` for `[MonoidalBicategory B]` (the naturality and hexagon theorems use only the
monoidal structure of `B`), the symmetric structure `unitEndSymmetricCategory` for
`[BraidedMonoidalBicategory B]` (`unitEndSymmetry_symmetry` uses the braiding `b` of `B` and its unit 2-cells,
neither the syllepsis nor the symmetry axiom). A `Cattrace.SymmetricMonoidalBicategory B` is sylleptic,
hence braided, hence monoidal (`extends`), so the paper's `B` gets both.

## Scoping (as in `UnitEndomorphismMultiplication`)

Both instances are **scoped** in `Cattrace.EndMonoidal`, the scope of the monoidal instance they extend:
they are active after `open scoped Cattrace.EndMonoidal` (or `attribute [local instance] ...`) and never
otherwise, so that no file gets the `◁`/`▷`/`α_`/`λ_`/`ρ_` ambiguity between `CategoryTheory.Bicategory` and
`CategoryTheory.MonoidalCategory` on the 2-cells of `B(I, I)` unasked. Users: the umbra of Theorem 6.18
is a `Cattrace.Umbra B (I ⟶ I)` (`[MonoidalCategory (I ⟶ I)] [SymmetricCategory (I ⟶ I)]`), the traces of
Theorem 5.5 are `CategoryTheory.ExactPairing.trace` in `Cattrace.Monoidal.Trace` (over
`[BraidedCategory (I ⟶ I)]`); both are stated with `open scoped Cattrace.EndMonoidal` and then find exactly
these instances. In this file only `MonoidalCategory` and `BraidedCategory` are opened (`Bicategory` is not);
G1's theorems, stated with the bicategory's `◁`, `▷`, `Bicategory.associator`, are used by name, their
statements being definitionally the monoidal fields (`Cattrace.EndMonoidal.whiskerLeft_def`,
`whiskerRight_def`, `associator_def`, all `rfl`). The `rfl` lemmas `braiding_def`, `braiding_hom_def`,
`braiding_inv_def` tie the braiding to the named 2-cell.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory
open Cattrace.MonoidalBicategory

namespace Cattrace.EndMonoidal

variable {B : Type u} [Bicategory.{w, v} B]

local notation "I" => unitObj B

section Braided

variable [MonoidalBicategory B]

/-- The braided monoidal category `(B(I, I), ⊙, U_I, γ)` of a monoidal bicategory `B` (DAG node
`def_unit_endomorphism_category` (b), (c) and the braiding part of (d)): the monoidal structure is
`Cattrace.EndMonoidal.endMonoidalCategory I` (horizontal composition; the scope of this instance), the
braiding `β_ X Y` is the Eckmann–Hilton 2-cell `unitEndSymmetryIso X Y : X ≫ Y ≅ Y ≫ X` of
`def_unit_endomorphism_symmetry`, and the axioms are the theorems of `lem_unit_endomorphism_symmetric_monoidal`
for a monoidal bicategory: `unitEndSymmetry_naturality_right` and `_left` (N), `unitEndSymmetry_hexagon_forward`
(H1), `unitEndSymmetry_hexagon_reverse` (H2), each verbatim the Mathlib field with the bicategory's `◁`, `▷`,
`Bicategory.associator` for the monoidal category's. -/
scoped instance unitEndBraidedCategory : BraidedCategory (I ⟶ I) where
  braiding X Y := unitEndSymmetryIso X Y
  braiding_naturality_right := unitEndSymmetry_naturality_right
  braiding_naturality_left := unitEndSymmetry_naturality_left
  hexagon_forward := unitEndSymmetry_hexagon_forward
  hexagon_reverse := unitEndSymmetry_hexagon_reverse

/-- The braiding of `T = B(I, I)` is the Eckmann–Hilton symmetry `γ_{X,Y}`, by definition. -/
@[simp] theorem braiding_def (X Y : I ⟶ I) : β_ X Y = unitEndSymmetryIso X Y := rfl

/-- `(β_ X Y).hom = γ_{X,Y} = unitEndSymmetry X Y`, by definition. -/
@[simp] theorem braiding_hom_def (X Y : I ⟶ I) : (β_ X Y).hom = unitEndSymmetry X Y := rfl

/-- `(β_ X Y).inv = γ_{X,Y}⁻¹ = (unitEndSymmetryIso X Y).inv`, by definition. -/
@[simp] theorem braiding_inv_def (X Y : I ⟶ I) : (β_ X Y).inv = (unitEndSymmetryIso X Y).inv := rfl

end Braided

section Symmetric

variable [BraidedMonoidalBicategory B]

/-- **The symmetric monoidal category `T = B(I, I)`** (DAG node `def_unit_endomorphism_category`; the paper's
value category of the shadow of Proposition 6.11, of the umbra of Theorem 6.18 and of the traces of Theorems
1.1, 4.16, 5.5 and Lemma 4.11, `iterated_traces.tex` lines 422-428, 1085-1086, 1214): the braided monoidal
category `unitEndBraidedCategory` (horizontal composition `⊙`, unit `U_I`, Eckmann–Hilton braiding `γ`) with
the symmetry axiom `γ_{X,Y} ; γ_{Y,X} = id_{X ⊙ Y}`, which is `unitEndSymmetry_symmetry` (S) of
`lem_unit_endomorphism_symmetric_monoidal`, stated for a braided monoidal bicategory `B`; the paper's
symmetric monoidal `B` is a case. Its `toBraidedCategory` is `unitEndBraidedCategory`
(`unitEndSymmetricCategory_toBraidedCategory`), so the two ways of obtaining `BraidedCategory (I ⟶ I)` under
`[BraidedMonoidalBicategory B]` agree by `rfl`. -/
scoped instance unitEndSymmetricCategory : SymmetricCategory (I ⟶ I) where
  toBraidedCategory := unitEndBraidedCategory
  symmetry := unitEndSymmetry_symmetry

/-- The braided structure underlying `unitEndSymmetricCategory` is `unitEndBraidedCategory`, by definition
(no diamond: the two `BraidedCategory (I ⟶ I)` instances available for a braided monoidal bicategory are the
same term). -/
theorem unitEndSymmetricCategory_toBraidedCategory :
    (unitEndSymmetricCategory (B := B)).toBraidedCategory = unitEndBraidedCategory := rfl

/-- The symmetry of `T`, read on the 2-cell `γ`: `γ_{X,Y} ≫ γ_{Y,X} = 𝟙 (X ≫ Y)` (Mathlib's
`SymmetricCategory.symmetry` for `unitEndSymmetricCategory` is `unitEndSymmetry_symmetry`), by definition. -/
theorem symmetry_def (X Y : I ⟶ I) :
    (β_ X Y).hom ≫ (β_ Y X).hom = unitEndSymmetry X Y ≫ unitEndSymmetry Y X := rfl

end Symmetric

end Cattrace.EndMonoidal
