import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison
import Cattrace.Monoidal.MultiplicationBraiding
import Cattrace.Monoidal.MultiplicationOpBraiding

/-!
# `B(I, I)` with the Eckmann–Hilton symmetry is a symmetric monoidal category

DAG node `lem_unit_endomorphism_symmetric_monoidal`. Let `B` be a symmetric monoidal bicategory
(Campbell–Ponto, Definition 6.10; `Cattrace.SymmetricMonoidalBicategory`) with unit 0-cell `I`, let
`T := B(I, I)` be the monoidal category of endomorphism 1-cells of `I` (product `⊙ = ≫`, unit `U = 𝟙 I`,
associator and unitors those of `B`; Mathlib's `EndMonoidal I`), and let `γ_{X,Y} : X ⊙ Y ⇒ Y ⊙ X` be the
Eckmann–Hilton symmetry `Cattrace.MonoidalBicategory.unitEndSymmetry X Y` (DAG node
`def_unit_endomorphism_symmetry`). Then `(T, ⊙, U, γ)` is a symmetric monoidal category:

* (N) `γ` is natural in both variables (`unitEndSymmetry_naturality_left`, `_right`);
* (H1), (H2) the two hexagon identities (`unitEndSymmetry_hexagon_forward`, `_reverse`);
* (S) `γ_{X,Y} ; γ_{Y,X} = id` (`unitEndSymmetry_symmetry`).

The paper takes this for granted: "the category `B(I, I)`" (`iterated_traces.tex` lines 422 and 1085-1086),
the symmetric monoidal `T` of Definitions 5.1 and 5.3 at line 1214, and "the naturality of the monoidal
symmetry map" at line 1118; it states no lemma. Literature: Joyal–Street 1986, *Braided monoidal
categories*, §3 Proposition 3 (`literature/joyal-street-braided-monoidal-categories-1986/JS1.pdf` p. 14)
for (N), (H1), (H2) from a multiplication; Cheng–Gurski, *The periodic table of n-categories for low
dimensions II* (`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex`), Proposition `jsprop`
(line 751), Theorem `degenmults` (line 761, stated without proof) and Corollary `degenbraids` (line 767)
for the doubly degenerate case, and lines 547-584 for the cells the braiding is built from; for (S), the
stabilization step of the periodic table (Baez–Dolan; Crans 2000), of which no written proof was found
(node `source`). The proof of this node is the agent's (`proof_source.by = agent`): steps 1-3 through
`lem_unit_endomorphism_multiplication` and `joyal_street_prop_3`, steps 4-7 through
`def_opposite_multiplication`, `lem_opposite_multiplication_braiding`,
`lem_unit_endomorphism_braiding_comparison` and `lem_braiding_of_isomorphic_multiplications`.

## Form of the statement

The library does not import Mathlib's `Mathlib.CategoryTheory.Bicategory.End` (its `MonoidalCategory (I ⟶ I)`
instance makes `◁`, `▷` ambiguous on 2-cells for every importer), so "`T` is a symmetric monoidal category"
is stated here as the five equations themselves, written with the bicategory's operations: `≫` for `⊙`,
`𝟙 I` for `U`, `Bicategory.associator` for `a`, and the whiskerings `◁`, `▷` for `X ⊙ f`, `f ⊙ Y`. They are,
word for word, the fields `braiding_naturality_left`, `braiding_naturality_right`, `hexagon_forward`,
`hexagon_reverse` of Mathlib's `CategoryTheory.BraidedCategory` and `symmetry` of
`CategoryTheory.SymmetricCategory` (`Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean`), with
`braiding X Y := unitEndSymmetryIso X Y`. The node `def_unit_endomorphism_category` builds its
`BraidedCategory (I ⟶ I)` and `SymmetricCategory (I ⟶ I)` instances from these five theorems verbatim, on
G2's scoped monoidal instance `Cattrace.EndMonoidal.endMonoidalCategory` on `I ⟶ I`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`; its `tensorObj f g := f ≫ g`,
`whiskerLeft := ◁`, `whiskerRight := ▷`, `associator := α_` are the bicategory's by definition, and it is
certified `rfl`-equal to Mathlib's `EndMonoidal` instance by `Cattrace.Bicategory.EndMonoidalCompat`); the
convention is `open scoped Cattrace.EndMonoidal` where that structure is needed (the umbra of Theorem 6.18
lives under it). The nodes of the Theorem 6.18 split (`lem_left_composite_eq_3_fold_twisting`
step 6, `lem_right_composite_eq_3_fold_twisting` step 7, `lem_unit_endomorphism_symmetry_via_braiding`
step 4) use (N) and (S) in exactly this whiskering form.

## Proof in Lean

One bridge lemma, `unitEndSymmetry_eq_jsBraiding`: `γ_{X,Y} = m.jsBraiding X Y` for `m = unitEndMultiplication`
(G2's `Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`, under its scoped instance
`Cattrace.EndMonoidal.endMonoidalCategory`), by unfolding `jsBraiding` and the two `tensorHom`s and `rfl`. Then (N) is
`jsBraiding_naturality_left/right`, (H1), (H2) are `jsBraiding_hexagon_forward/reverse` (G3's
`Cattrace.Monoidal.MultiplicationBraiding`, the hexagons still `sorry` there), and (S) is
`unitEndComp_jsBraiding_eq_op` (G3's `Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison`, node step 6)
followed by `op_jsBraiding_comp_jsBraiding` (`Cattrace.Monoidal.MultiplicationOpBraiding`, node step 4). This
module has no `sorry`; `#print axioms` shows `sorryAx` through the imported theorems that are still `sorry`
(see the DAG node's `proof_deps_pending`).

## Hypotheses

(N), (H1), (H2) hold for every monoidal bicategory (node step 3: "they use only the monoidal bicategory
structure of `B`"), so they are stated for `[MonoidalBicategory B]`, under which `unitEndSymmetry` is
defined. (S) uses the braiding `b` of `B` and its unit 2-cells (node steps 5-7) and neither the syllepsis
nor the symmetry axiom (node: "B(I, I) is symmetric for every braided monoidal bicategory, the
stabilization step of the periodic table"), so it is stated for `[BraidedMonoidalBicategory B]`. The
paper's standing hypothesis, `B` symmetric monoidal (`Cattrace.SymmetricMonoidalBicategory B`, which
extends the braided structure), gives all five.

## Conventions

As in `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`: composition is diagrammatic (`f ≫ g` is
the paper's `f ⊙ g`, `α ; β` is "`α` then `β`"); `I = unitObj B`; `γ_{X,Y} = unitEndSymmetry X Y`, with
`unitEndSymmetryIso X Y` the same 2-cell as an isomorphism; `φ = unitEndMul`, `φ_2 = unitEndMulTensor`,
`φ_0 = unitEndMulUnit`, `λ^φ = unitEndMulLambda`, `ρ^φ = unitEndMulRho`. The associator and unitors of
`B` are written by name.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

local notation "I" => unitObj B

section Braiding

variable [MonoidalBicategory B]

open scoped Cattrace.EndMonoidal in
/-- The bridge (node step 3, "comparing factor by factor"): the Eckmann–Hilton symmetry `γ_{X,Y}` of
`def_unit_endomorphism_symmetry` is the Joyal–Street braiding `c^φ_{X,Y}` of the multiplication
`m = unitEndMultiplication` (`lem_unit_endomorphism_multiplication`) on `T = B(I, I)` with G2's scoped
monoidal instance `Cattrace.EndMonoidal.endMonoidalCategory`: the six factors of `unitEndSymmetryIso`
(`ρ^φ⁻¹ ⊙ λ^φ⁻¹` as `(ρ⁻¹ ▷ _) ≫ (_ ◁ λ⁻¹)`, `φ_2`, `φ(r, l)`, `φ(l⁻¹, r⁻¹)`, `φ_2⁻¹`, `λ^φ ⊙ ρ^φ`) are the six
factors of `Multiplication.jsBraiding` (`tensorHom_def'`, `unitEndMul_μ`, `unitEndMul_map`,
`CoreMonoidal.toMonoidal`'s `δ = μIso.inv`, `unitEndLambdaIso_inv_app`, ...), up to the associativity of
composition in `B(I, I)`. -/
theorem unitEndSymmetry_eq_jsBraiding (X Y : I ⟶ I) :
    unitEndSymmetry X Y = (unitEndMultiplication (B := B)).jsBraiding X Y := by
  unfold Multiplication.jsBraiding
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

open scoped Cattrace.EndMonoidal in
/-- (N), first variable (DAG node `lem_unit_endomorphism_symmetric_monoidal`, step 3; Mathlib's
`BraidedCategory.braiding_naturality_left`): for a 2-cell `α : X ⇒ X'` of `B(I, I)` and `Y ∈ B(I, I)`,
`(α ⊙ Y) ; γ_{X',Y} = γ_{X,Y} ; (Y ⊙ α)`.

**Proof** (node steps 1-3). *Step 1 (setting).* `T = B(I, I)` is the monoidal category with product `⊙`,
unit `U = 𝟙 I`, associator and unitors those of `B` (Mathlib `EndMonoidal I`,
`mathlib_endomorphism_monoidal_category`); the data `φ, φ_2, φ_0, λ^φ, ρ^φ, γ` are those of
`def_unit_endomorphism_symmetry` (`unitEndMul`, `unitEndMulTensor`, `unitEndMulUnit`, `unitEndMulLambda`,
`unitEndMulRho`, `unitEndSymmetry`). *Step 2 (`φ` is a multiplication).* By
`lem_unit_endomorphism_multiplication`, `(φ, φ_2, φ_0, λ^φ, ρ^φ)` is a multiplication on `T` in the sense
of Joyal–Street / Cheng–Gurski (`cheng_gurski_defn_2`, a term `m : Cattrace.Multiplication (I ⟶ I)` over
Mathlib's `EndMonoidal` structure with `m.φ = unitEndMul`, `μ m.φ = (unitEndMulTensor _ _ _ _).hom`,
`ε m.φ = unitEndMulUnit.hom`, `m.lambda.hom.app X = (unitEndMulLambda X).hom`,
`m.rho.hom.app X = (unitEndMulRho X).hom`). *Step 3 ((N), (H1), (H2)).* By Joyal–Street's Proposition 3
(`joyal_street_prop_3`, `Cattrace.Multiplication.jsBraiding_naturality_left/right`,
`jsBraiding_hexagon_forward/reverse`) applied to `m`, the family
`c^φ_{X,Y} = ((ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹) ; φ_{2,(X,U),(U,Y)} ; φ(r_X, l_Y) ; φ(l_X⁻¹, r_Y⁻¹) ; φ_{2,(U,Y),(X,U)}⁻¹ ; (λ^φ_Y ⊙ ρ^φ_X)`
(`m.jsBraiding X Y`) is a braiding on `T`. Comparing factor by factor, `m.jsBraiding X Y` is exactly
`unitEndSymmetry X Y` (`def_unit_endomorphism_symmetry` (2): the same six factors, with `⊗ := ≫`,
`A := X`, `B := Y`; in `T`, `(ρ^φ_X)⁻¹ ⊗ (λ^φ_Y)⁻¹` is `((ρ^φ_X)⁻¹ ▷ φ(U, Y)) ≫ (φ(X, U) ◁ (λ^φ_Y)⁻¹)`,
which is how `unitEndSymmetryIso` writes it, Mathlib's `tensorHom_def`). Hence this equation is
`m.jsBraiding_naturality_left α Y` read in the bicategory: Mathlib's `EndMonoidal` has `α ▷ Y` and `Y ◁ α`
as its whiskerings by definition (`instMonoidalCategoryHom_whiskerRight`, `_whiskerLeft`, `rfl`). In Lean:
build `m`, rewrite `unitEndSymmetry` as `m.jsBraiding`, apply the Mathlib-level lemma, unfold the
`EndMonoidal` operations by `rfl`. -/
theorem unitEndSymmetry_naturality_left {X X' : I ⟶ I} (α : X ⟶ X') (Y : I ⟶ I) :
    α ▷ Y ≫ unitEndSymmetry X' Y = unitEndSymmetry X Y ≫ Y ◁ α := by
  rw [unitEndSymmetry_eq_jsBraiding, unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_naturality_left α Y

open scoped Cattrace.EndMonoidal in
/-- (N), second variable (node step 3; Mathlib's `BraidedCategory.braiding_naturality_right`): for
`X ∈ B(I, I)` and a 2-cell `β : Y ⇒ Y'`, `(X ⊙ β) ; γ_{X,Y'} = γ_{X,Y} ; (β ⊙ X)`.

**Proof**: as `unitEndSymmetry_naturality_left`, from `Cattrace.Multiplication.jsBraiding_naturality_right`
for the multiplication `m` of step 2 (`lem_unit_endomorphism_multiplication`), after identifying
`m.jsBraiding` with `unitEndSymmetry` (step 3) and Mathlib's `EndMonoidal` whiskerings with `◁`, `▷`. -/
theorem unitEndSymmetry_naturality_right (X : I ⟶ I) {Y Y' : I ⟶ I} (β : Y ⟶ Y') :
    X ◁ β ≫ unitEndSymmetry X Y' = unitEndSymmetry X Y ≫ β ▷ X := by
  rw [unitEndSymmetry_eq_jsBraiding, unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_naturality_right X β

open scoped Cattrace.EndMonoidal in
/-- (H1), the first hexagon (node step 3; Mathlib's `BraidedCategory.hexagon_forward`):
`a_{X,Y,Z} ; γ_{X, Y ⊙ Z} ; a_{Y,Z,X} = (γ_{X,Y} ⊙ Z) ; a_{Y,X,Z} ; (Y ⊙ γ_{X,Z})` as 2-cells
`(X ⊙ Y) ⊙ Z ⇒ Y ⊙ (Z ⊙ X)`, with `a` the associator of `B`.

**Proof**: `Cattrace.Multiplication.jsBraiding_hexagon_forward X Y Z` for the multiplication `m` of step 2
(`lem_unit_endomorphism_multiplication`, `joyal_street_prop_3`), after identifying `m.jsBraiding` with
`unitEndSymmetry` (step 3); Mathlib's `EndMonoidal` associator is `α_ X Y Z` of `B` by definition
(`instMonoidalCategoryHom_associator`). -/
theorem unitEndSymmetry_hexagon_forward (X Y Z : I ⟶ I) :
    (Bicategory.associator X Y Z).hom ≫ unitEndSymmetry X (Y ≫ Z) ≫
        (Bicategory.associator Y Z X).hom =
      unitEndSymmetry X Y ▷ Z ≫ (Bicategory.associator Y X Z).hom ≫ Y ◁ unitEndSymmetry X Z := by
  rw [unitEndSymmetry_eq_jsBraiding, unitEndSymmetry_eq_jsBraiding, unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_hexagon_forward X Y Z

open scoped Cattrace.EndMonoidal in
/-- (H2), the second hexagon (node step 3; Mathlib's `BraidedCategory.hexagon_reverse`):
`a_{X,Y,Z}⁻¹ ; γ_{X ⊙ Y, Z} ; a_{Z,X,Y}⁻¹ = (X ⊙ γ_{Y,Z}) ; a_{X,Z,Y}⁻¹ ; (γ_{X,Z} ⊙ Y)` as 2-cells
`X ⊙ (Y ⊙ Z) ⇒ (Z ⊙ X) ⊙ Y`.

**Proof**: `Cattrace.Multiplication.jsBraiding_hexagon_reverse X Y Z` for the multiplication `m` of step 2,
after identifying `m.jsBraiding` with `unitEndSymmetry` (step 3), as for `unitEndSymmetry_hexagon_forward`. -/
theorem unitEndSymmetry_hexagon_reverse (X Y Z : I ⟶ I) :
    (Bicategory.associator X Y Z).inv ≫ unitEndSymmetry (X ≫ Y) Z ≫
        (Bicategory.associator Z X Y).inv =
      X ◁ unitEndSymmetry Y Z ≫ (Bicategory.associator X Z Y).inv ≫ unitEndSymmetry X Z ▷ Y := by
  rw [unitEndSymmetry_eq_jsBraiding, unitEndSymmetry_eq_jsBraiding, unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_hexagon_reverse X Y Z

end Braiding

section Symmetry

variable [BraidedMonoidalBicategory B]

open scoped Cattrace.EndMonoidal in
/-- (S), the symmetry (DAG node `lem_unit_endomorphism_symmetric_monoidal`, steps 4-7; Mathlib's
`SymmetricCategory.symmetry`): `γ_{X,Y} ; γ_{Y,X} = id_{X ⊙ Y}` for all `X, Y ∈ B(I, I)`. Stated for a
braided monoidal bicategory `B`: the proof uses the braiding `b` of `B` and its unit 2-cells and neither
the syllepsis nor the symmetry axiom (the node: "B(I, I) is symmetric for every braided monoidal
bicategory"); the paper's symmetric monoidal `B` (`Cattrace.SymmetricMonoidalBicategory`) is a case.

**Proof** (node steps 4-7, with steps 1-3 as in `unitEndSymmetry_naturality_left`: `m` is the
multiplication `(φ, φ_2, φ_0, λ^φ, ρ^φ)` on `T = B(I, I)` with `m.jsBraiding X Y = unitEndSymmetry X Y`).
*Step 4 (the opposite multiplication).* `m.op` (`def_opposite_multiplication`,
`Cattrace.Multiplication.op`) is the multiplication `φ^op = φ ∘ swap`: `φ^op(X, Y) = φ(Y, X)`,
`φ^op_2` is `φ_2` with the pairs swapped, `λ^op = ρ^φ`, `ρ^op = λ^φ`; by
`lem_opposite_multiplication_braiding` (`Cattrace.Multiplication.op_jsBraiding`,
`op_jsBraiding_comp_jsBraiding`) its Joyal–Street braiding is the reverse of that of `φ`:
`c^{φ^op}_{X,Y} = (c^φ_{Y,X})⁻¹`, i.e. `m.op.jsBraiding X Y ≫ m.jsBraiding Y X = 𝟙 (X ⊙ Y)`.
*Step 5 (the comparison `τ : φ ⇒ φ^op` from the braiding of `B`).* By `lem_braiding_unit`
(`Cattrace.BraidedMonoidalBicategory.braidUnitUIso`: the modification `u : b_{I,−} ⊙ R ⇛ L` with
components `u_X : b_{I,X} ⊙ R_X ⇒ L_X`, and the 2-cell `β_I : b_{I,I} ⇒ 𝟙 (I ⊗ I)` (`braidUnitBetaIso`)
derived from `u_I` and `υ : L_I ⇒ R_I`, `lem_unit_equivalences_agree`, `unitorsAgreeIso`), by
`lem_braiding_unit_modifications` (D1) (`braidUnitZetaIso`: the modification `ζ : b_{−,I} ⊙ L ⇛ R` with
components `ζ_X : b_{X,I} ⊙ L_X ⇒ R_X`) and by `lem_braiding_unit_2cells_agree` ((D3): `u_I ; υ =
(b_{I,I} ◁ υ⁻¹) ; ζ_I`, one and the same `β_I` trivializes `b_{I,I}` against both unit 2-cells),
`lem_unit_endomorphism_braiding_comparison` defines `β := β_I⁻¹ : 𝟙 (I ⊗ I) ⇒ b_{I,I}` and, for
`X, Y ∈ T`, `τ_{X,Y} : φ(X, Y) ⇒ φ(Y, X)` as "insert `b_{I,I}` after `X ⊗ Y` by `β`, slide it to the front
by the pseudonaturality 2-cell `b_{(X,Y)} : (X ⊗ Y) ⊙ b_{I,I} ⇒ b_{I,I} ⊙ (Y ⊗ X)`, remove it by `β⁻¹`, all
inside `L_I^• ⊙ − ⊙ R_I`", and proves (C1) `τ` is a natural isomorphism `φ ≅ φ^op` of functors
`T × T ⥤ T`, (C2) `(τ_{X,Y} ⊙ τ_{X',Y'}) ; φ^op_{2,(X,Y),(X',Y')} = φ_{2,(X,Y),(X',Y')} ; τ_{X⊙X',Y⊙Y'}`,
(C3) `τ_{U,X} ; ρ^φ_X = λ^φ_X` (by the modification axiom of `u` at `X`) and `τ_{X,U} ; λ^φ_X = ρ^φ_X`
(by the modification axiom of `ζ` at `X` and (D3)). (C2) and (C3) are the hypotheses `hτ_tensor`,
`hτ_lambda`, `hτ_rho` of `Cattrace.Multiplication.jsBraiding_eq_of_iso` for `m`, `m.op`, `τ`
(`λ^op = ρ^φ` and `ρ^op = λ^φ` by `op_lambda_hom_app`, `op_rho_hom_app`).
*Step 6 (the two braidings coincide).* By `lem_braiding_of_isomorphic_multiplications`
(`jsBraiding_eq_of_iso m m.op τ hτ_tensor hτ_lambda hτ_rho`), `m.jsBraiding X Y = m.op.jsBraiding X Y`
for all `X, Y`.
*Step 7 ((S)).* `γ_{X,Y} ≫ γ_{Y,X} = m.jsBraiding X Y ≫ m.jsBraiding Y X` (step 3)
`= m.op.jsBraiding X Y ≫ m.jsBraiding Y X` (step 6) `= 𝟙 (X ≫ Y)` (step 4,
`op_jsBraiding_comp_jsBraiding`). Together with (N), (H1), (H2), `(T, ⊙, U, γ)` is a symmetric monoidal
category (`mathlib_symmetric_monoidal_category`: a braided monoidal category whose braiding is an
involution). ∎ -/
theorem unitEndSymmetry_symmetry (X Y : I ⟶ I) :
    unitEndSymmetry X Y ≫ unitEndSymmetry Y X = 𝟙 (X ≫ Y) := by
  rw [unitEndSymmetry_eq_jsBraiding, unitEndSymmetry_eq_jsBraiding,
    BraidedMonoidalBicategory.unitEndComp_jsBraiding_eq_op X Y]
  exact (unitEndMultiplication (B := B)).op_jsBraiding_comp_jsBraiding X Y

end Symmetry

end Cattrace.MonoidalBicategory

