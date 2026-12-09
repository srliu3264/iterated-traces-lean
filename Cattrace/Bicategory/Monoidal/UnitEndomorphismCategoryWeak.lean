import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetricWeak
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category `T = B(I, I)` — fully weak `B`

DAG node `def_unit_endomorphism_category_weak`, the weak twin (`dag/README.md`, the `_weak` rule for the two targets of
2026-11-11) of `def_unit_endomorphism_category` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`). Let `B` be a
symmetric monoidal bicategory in the FULLY WEAK sense of Campbell–Ponto, Definitions 6.3 and 6.10
(`literature/iterated_traces-src/iterated_traces.tex` lines 963 and 1052; Stay's definitions as the paper recalls them, no
strictness; `Cattrace.SymmetricMonoidalBicategoryWeak`, `coord/changes/weak_classes.md`) with monoidal unit 0-cell `I`. The
paper's value category `T = B(I, I)` ("there is a shadow and it takes values in `B(I, I)`", Section 3 lines 422-428; "a shadow
that takes values in the category `B(I, I)`", Proposition 6.11 lines 1085-1086; the symmetric monoidal `T` of Definitions 5.1
and 5.3 (line 912, the symmetry `γ`) at Theorem 6.18 line 1214), now for the weak `B`, is, as a symmetric monoidal category:

* (a) the hom-category `I ⟶ I` of the bicategory: 1-cells `X : I → I`, 2-cells, vertical composition;
* (b) monoidal by **horizontal composition** `⊙`: `X ⊗ Y := X ≫ Y`, `𝟙_ := 𝟙 I`, whiskerings, associator and
  unitors those of `B` — the scoped instance `Cattrace.EndMonoidal.endMonoidalCategory I` of
  `Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication` (stated over a plain bicategory, so it carries no class
  hypothesis at all), Mathlib's `instMonoidalCategoryHom I` restated (DAG node `mathlib_endomorphism_monoidal_category`);
* (c) the symmetry `γ_{X,Y} : X ⊙ Y ≅ Y ⊙ X`, the Eckmann–Hilton 2-cell `unitEndSymmetryIso X Y` of
  `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry` (DAG node `def_unit_endomorphism_symmetry`), read over the weak
  structure: the Joyal–Street braiding of the multiplication `φ(X, Y) = L^•_I ⊙ (X ⊗ Y) ⊙ R_I` on `B(I, I)`, built from the
  tensor `⊗` of `B` restricted to `I`, the tensorator `χ` and unit constraint `ι`, the pseudonaturality 2-cells of `L` and
  `R`, the 2-cell `υ : L_I ≅ R_I` of `lem_unit_equivalences_agree` and the unitors of `B` — every one a genuine cell of
  Definition 6.3, so the composite is the quasistrict node's one, with no cast (the module is generalized in place to
  `[MonoidalBicategoryWeak B]` by the set `coord/changes/weak_generalization.md`);
* (d) the axioms — naturality of `γ`, the two hexagons, `γ_{Y,X} ∘ γ_{X,Y} = id` — which are DAG node
  `lem_unit_endomorphism_symmetric_monoidal_weak`, stated in `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetricWeak` as
  `unitEndSymmetry_naturality_left_weak/_right_weak`, `unitEndSymmetry_hexagon_forward_weak/_reverse_weak`,
  `unitEndSymmetry_symmetry_weak`.

So this module *defines* nothing new: it assembles (b), (c), (d) into Mathlib's
`CategoryTheory.BraidedCategory (I ⟶ I)` and `CategoryTheory.SymmetricCategory (I ⟶ I)`
(DAG node `mathlib_symmetric_monoidal_category`), the instances `Cattrace.EndMonoidal.unitEndBraidedCategoryWeak`
and `Cattrace.EndMonoidal.unitEndSymmetricCategoryWeak`, whose data is the 2-cell `γ` and whose proof fields are the five
theorems of the twin lemma (`AGENTS.md` §5: a definition may take its data from theorems not yet proved; nothing here is
`sorry`, and nothing here is a `sorry` of its own: every proof the structure needs is a named theorem of
`lem_unit_endomorphism_symmetric_monoidal_weak`).

## Why the product is `⊙` and not the tensor `⊗` of `B`

As in the quasistrict node (`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`, "Why the product is `⊙`"): the paper's
circuit diagrams draw `⊙` as horizontal concatenation and `⊗` as vertical stacking (Section 6, lines 1012, 1026-1027); in
Figure `fig:penumbra_maps_B` every tensor product in `T` of two shadows is drawn as horizontal concatenation at one height, the
unit of `T` is the empty diagram, that is `U_I` (line 1142), and the symmetry `γ` of `T` is the arrow labeled `γ` of Figures
`fig:shadow_isomorphism`, `fig:shadow_isomorphism_assoc`, `fig:shadow_isomorphism_unit`, `fig:compare_3_shadows` (line 1118).
Consequences for the weak targets: `⟨M⟩ ⊗ ⟨⟨N⟩⟩` is `⟨M⟩ ≫ ⟨⟨N⟩⟩`; a dual pair in `T` is an `ExactPairing` for `⊙`; and the
traces of `thm_main_bzn_weak` are 2-cells `𝟙 I ⟶ 𝟙 I` of `B`.

## Hypotheses

The node assumes `B` symmetric monoidal in the fully weak sense, as the paper does. The braided structure
`unitEndBraidedCategoryWeak` is stated for `[MonoidalBicategoryWeak B]` (the naturality and hexagon theorems of the twin use
only the monoidal structure of `B`, through the multiplication `φ`); the symmetric structure `unitEndSymmetricCategoryWeak` for
`[SymmetricMonoidalBicategoryWeak B]`, the hypothesis of the twin's `unitEndSymmetry_symmetry_weak` (the quasistrict instance
is stated for `[BraidedMonoidalBicategory B]`, because the quasistrict (S) is proved from the braiding alone; the weak (S)
binds the symmetric class until `lem_braiding_unit_2cells_agree_weak` is proved from the braided axioms, see the twin's module
header — the instance can then be weakened with it). A `Cattrace.SymmetricMonoidalBicategoryWeak B` is sylleptic, hence
braided, hence monoidal (`extends`), so the paper's `B` gets both.

## Scoping, and the relation to the quasistrict instances

Both instances are **scoped** in `Cattrace.EndMonoidal`, the scope of the monoidal instance they extend: they are active after
`open scoped Cattrace.EndMonoidal` (or `attribute [local instance] ...`) and never otherwise, so that no file gets the
`◁`/`▷`/`α_`/`λ_`/`ρ_` ambiguity between `CategoryTheory.Bicategory` and `CategoryTheory.MonoidalCategory` on the 2-cells of
`B(I, I)` unasked. Users: the weak umbra of Theorem 6.18 (`thm_monoidal_to_umbra_weak`, a `Cattrace.Umbra B (I ⟶ I)` over
`[MonoidalCategory (I ⟶ I)] [SymmetricCategory (I ⟶ I)]`), the traces of the weak Theorem 1.1 (`thm_main_bzn_weak`); both are
stated with `open scoped Cattrace.EndMonoidal` and then find exactly these instances. In this file only `MonoidalCategory` and
`BraidedCategory` are opened (`Bicategory` is not); the twin's theorems, stated with the bicategory's `◁`, `▷`,
`Bicategory.associator`, are used by name, their statements being definitionally the monoidal fields
(`Cattrace.EndMonoidal.whiskerLeft_def`, `whiskerRight_def`, `associator_def`, all `rfl`). The `rfl` lemmas `braiding_def_weak`,
`braiding_hom_def_weak`, `braiding_inv_def_weak` tie the braiding to the named 2-cell.

Every declaration carries its class in its OWN binder (no `variable [… B]` line), as the twin lemma's module does: the landing's
duplicate rule compares a statement's text together with the instance binders of the `variable` commands that the statement's
identifiers pull in (`tools/leanindex.statement_key`), and a statement such as `β_ X Y = unitEndSymmetryIso X Y` over
`(X Y : I ⟶ I)` names `B` only through the local notation `I`, so with a `variable` binder its key would coincide with the
quasistrict `braiding_def` (`dup_cross.py --library` showed the four `rfl` lemmas as RAW duplicates of the quasistrict ones,
2026-11-13 20:4xZ). With the binder in the signature the text names the weak class and the two are two statements, as they are
for Lean.

Under the parent design (P) of `coord/changes/weak_classes.md` every quasistrict class extends its weak twin, so for a
quasistrict `B` (`[MonoidalBicategory B]`) a file that imports both this module and
`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory` and opens the scope sees two instances of `BraidedCategory (I ⟶ I)`,
`unitEndBraidedCategory` and `unitEndBraidedCategoryWeak`; they have the same `braiding` term (`unitEndSymmetryIso X Y`, the
twin's binder being the quasistrict instance's projection) and Prop fields, hence are definitionally equal (structure eta and
proof irrelevance): `rfl` closes `unitEndBraidedCategory = unitEndBraidedCategoryWeak`, to be stated in a bridge module that
imports both. This module imports nothing quasistrict, and a module over a weak class never sees the pair (the quasistrict
instance needs the quasistrict class). The quasistrict instances stay as they are; this twin adds the `Weak`/`_weak` names.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory
open Cattrace.MonoidalBicategory

namespace Cattrace.EndMonoidal

variable {B : Type u} [Bicategory.{w, v} B]

local notation "I" => unitObj B

section Braided

/-- The braided monoidal category `(B(I, I), ⊙, U_I, γ)` of a fully weak monoidal bicategory `B` (DAG node
`def_unit_endomorphism_category_weak` (b), (c) and the braiding part of (d); Campbell–Ponto Definition 6.3, `iterated_traces.tex`
line 963, `Cattrace.MonoidalBicategoryWeak`): the monoidal structure is `Cattrace.EndMonoidal.endMonoidalCategory I`
(horizontal composition; the scope of this instance), the braiding `β_ X Y` is the Eckmann–Hilton 2-cell
`unitEndSymmetryIso X Y : X ≫ Y ≅ Y ≫ X` of `def_unit_endomorphism_symmetry` read over the weak structure, and the axioms are
the theorems of `lem_unit_endomorphism_symmetric_monoidal_weak` for a weak monoidal bicategory:
`unitEndSymmetry_naturality_right_weak` and `_left_weak` (N), `unitEndSymmetry_hexagon_forward_weak` (H1),
`unitEndSymmetry_hexagon_reverse_weak` (H2), each verbatim the Mathlib field with the bicategory's `◁`, `▷`,
`Bicategory.associator` for the monoidal category's.

Priority 900 so that where both apply — a quasistrict `B` with this module imported — the quasistrict instance
`unitEndBraidedCategory` (priority 1000, module `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`) wins and
Theorem 6.18's terms elaborate identically in the library and in `Challenge.lean`; under a weak-only `B` the quasistrict
instance does not apply and nothing changes. -/
scoped instance (priority := 900) unitEndBraidedCategoryWeak [MonoidalBicategoryWeak B] : BraidedCategory (I ⟶ I) where
  braiding X Y := unitEndSymmetryIso X Y
  braiding_naturality_right := unitEndSymmetry_naturality_right_weak
  braiding_naturality_left := unitEndSymmetry_naturality_left_weak
  hexagon_forward := unitEndSymmetry_hexagon_forward_weak
  hexagon_reverse := unitEndSymmetry_hexagon_reverse_weak

/-- The braiding of `T = B(I, I)` (weak `B`) is the Eckmann–Hilton symmetry `γ_{X,Y}`, by definition. -/
@[simp] theorem braiding_def_weak [MonoidalBicategoryWeak B] (X Y : I ⟶ I) :
    β_ X Y = unitEndSymmetryIso X Y := rfl

/-- `(β_ X Y).hom = γ_{X,Y} = unitEndSymmetry X Y` (weak `B`), by definition. -/
@[simp] theorem braiding_hom_def_weak [MonoidalBicategoryWeak B] (X Y : I ⟶ I) :
    (β_ X Y).hom = unitEndSymmetry X Y := rfl

/-- `(β_ X Y).inv = γ_{X,Y}⁻¹ = (unitEndSymmetryIso X Y).inv` (weak `B`), by definition. -/
@[simp] theorem braiding_inv_def_weak [MonoidalBicategoryWeak B] (X Y : I ⟶ I) :
    (β_ X Y).inv = (unitEndSymmetryIso X Y).inv := rfl

end Braided

section Symmetric

/-- **The symmetric monoidal category `T = B(I, I)` of a fully weak symmetric monoidal bicategory `B`** (DAG node
`def_unit_endomorphism_category_weak`; Campbell–Ponto Definitions 6.3 and 6.10, `iterated_traces.tex` lines 963 and 1052,
`Cattrace.SymmetricMonoidalBicategoryWeak`; the paper's value category of the shadow of Proposition 6.11, of the umbra of
Theorem 6.18 and of the traces of Theorem 1.1 in their weak forms `prop_shadow_weak`, `thm_monoidal_to_umbra_weak`,
`thm_main_bzn_weak`, lines 422-428, 1085-1086, 1214): the braided monoidal category `unitEndBraidedCategoryWeak` (horizontal
composition `⊙`, unit `U_I`, Eckmann–Hilton braiding `γ`) with the symmetry axiom `γ_{X,Y} ; γ_{Y,X} = id_{X ⊙ Y}`, which is
`unitEndSymmetry_symmetry_weak` (S) of `lem_unit_endomorphism_symmetric_monoidal_weak`, stated for a weak symmetric monoidal
bicategory `B`. Its `toBraidedCategory` is `unitEndBraidedCategoryWeak` (`unitEndSymmetricCategoryWeak_toBraidedCategory`), so
the two ways of obtaining `BraidedCategory (I ⟶ I)` under `[SymmetricMonoidalBicategoryWeak B]` agree by `rfl`.

Priority 900 so that where both apply — a quasistrict `B` with this module imported — the quasistrict instance
`unitEndSymmetricCategory` (priority 1000, module `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`) wins and
Theorem 6.18's terms elaborate identically in the library and in `Challenge.lean`; under a weak-only `B` the quasistrict
instance does not apply and nothing changes. -/
scoped instance (priority := 900) unitEndSymmetricCategoryWeak [SymmetricMonoidalBicategoryWeak B] :
    SymmetricCategory (I ⟶ I) where
  toBraidedCategory := unitEndBraidedCategoryWeak
  symmetry := unitEndSymmetry_symmetry_weak

/-- The braided structure underlying `unitEndSymmetricCategoryWeak` is `unitEndBraidedCategoryWeak`, by definition (no
diamond: the two `BraidedCategory (I ⟶ I)` instances available for a weak symmetric monoidal bicategory are the same term). -/
theorem unitEndSymmetricCategoryWeak_toBraidedCategory [SymmetricMonoidalBicategoryWeak B] :
    (unitEndSymmetricCategoryWeak (B := B)).toBraidedCategory = unitEndBraidedCategoryWeak := rfl

/-- The symmetry of `T` (weak `B`), read on the 2-cell `γ`: `γ_{X,Y} ≫ γ_{Y,X} = 𝟙 (X ≫ Y)` (Mathlib's
`SymmetricCategory.symmetry` for `unitEndSymmetricCategoryWeak` is `unitEndSymmetry_symmetry_weak`), by definition. -/
theorem symmetry_def_weak [SymmetricMonoidalBicategoryWeak B] (X Y : I ⟶ I) :
    (β_ X Y).hom ≫ (β_ Y X).hom = unitEndSymmetry X Y ≫ unitEndSymmetry Y X := rfl

end Symmetric

end Cattrace.EndMonoidal
