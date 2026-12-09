import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison
import Cattrace.Monoidal.MultiplicationBraiding
import Cattrace.Monoidal.MultiplicationOpBraiding

/-!
# `B(I, I)` with the Eckmann–Hilton symmetry is a symmetric monoidal category — fully weak `B`

DAG node `lem_unit_endomorphism_symmetric_monoidal_weak`, the weak twin (`dag/README.md`, the `_weak` rule for the
two targets of 2026-11-11) of `lem_unit_endomorphism_symmetric_monoidal` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetric`).

Let `B` be a symmetric monoidal bicategory in the FULLY WEAK sense of Campbell–Ponto, Definitions 6.3 and 6.10
(`literature/iterated_traces-src/iterated_traces.tex` lines 961-983 and 1052-1083, Stay's definitions as the paper recalls
them, no strictness; `Cattrace.SymmetricMonoidalBicategoryWeak`, `coord/changes/weak_classes.md`), with unit 0-cell `I`. Let
`T := B(I, I)` be the monoidal category of endomorphism 1-cells of `I` by horizontal composition (product `⊙ = ≫`, unit
`U = 𝟙 I`, associator and unitors `a°, l°, r°` those of `B`; Mathlib's `EndMonoidal I`, DAG node
`mathlib_endomorphism_monoidal_category`), and let `γ_{X,Y} : X ⊙ Y ⇒ Y ⊙ X` be the Eckmann–Hilton symmetry
`Cattrace.MonoidalBicategory.unitEndSymmetry X Y` of `def_unit_endomorphism_symmetry`, read over the weak structure: the
invertible 2-cell built from the multiplication `φ(X, Y) = L_I^• ⊙ (X ⊗ Y) ⊙ R_I`, the tensorator `χ` and unit constraint `ι`
of `⊗`, the pseudonaturality 2-cells of `L` and `R`, the 2-cell `υ : L_I ≅ R_I` of `lem_unit_equivalences_agree` (built from
the 2-unitors `λ`, `μ`) and the unitors of `B` — every one a genuine cell of Definition 6.3, so the composite is exactly the
quasistrict node's and exists unchanged in the weak structure. Then `(T, ⊙, U, a°, l°, r°, γ)` is a symmetric monoidal
category (`mathlib_symmetric_monoidal_category`):

* (N) `γ` is natural in both variables (`unitEndSymmetry_naturality_left_weak`, `_right_weak`);
* (H1), (H2) the two hexagon identities (`unitEndSymmetry_hexagon_forward_weak`, `_reverse_weak`);
* (S) `γ_{X,Y} ; γ_{Y,X} = id` (`unitEndSymmetry_symmetry_weak`).

The paper takes this for granted ("the category `B(I, I)`", `iterated_traces.tex` lines 422 and 1085-1086; the symmetric
monoidal `T` of Definitions 5.1 and 5.3 at line 1214); it is the value category of the umbra of Theorem 6.18 in weak form
(`thm_monoidal_to_umbra_weak`) and of the traces of the weak Theorem 1.1 (`thm_main_bzn_weak`), and
`def_unit_endomorphism_category_weak` takes its `SymmetricCategory (I ⟶ I)` structure from these five theorems
(`AGENTS.md` §5: a definition may take its data from a theorem not yet proved). Literature: Joyal–Street 1986, *Braided
monoidal categories*, §3 Proposition 3 (`literature/joyal-street-braided-monoidal-categories-1986/JS1.pdf` p. 14) for
(N), (H1), (H2) from a multiplication; Cheng–Gurski, *The periodic table of n-categories for low dimensions II*
(`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex`), Proposition `jsprop` (line 751), Theorem `degenmults`
(line 761) and Corollary `degenbraids` (line 767); for (S) the stabilization step of the periodic table (`degen2.tex`
lines 61-66, 256), of which no written proof exists in `literature/` (node `source`, `proof_source.by = agent`).

## Form of the statement

As in the quasistrict module: "`T` is a symmetric monoidal category" is stated as the five equations themselves, written
with the bicategory's operations (`≫` for `⊙`, `𝟙 I` for `U`, `Bicategory.associator` for `a°`, the whiskerings `◁`, `▷`
for `X ⊙ f`, `f ⊙ Y`), which are word for word the fields `braiding_naturality_left`, `braiding_naturality_right`,
`hexagon_forward`, `hexagon_reverse` of Mathlib's `CategoryTheory.BraidedCategory` and `symmetry` of
`CategoryTheory.SymmetricCategory` with `braiding X Y := unitEndSymmetryIso X Y`, on the scoped monoidal instance
`Cattrace.EndMonoidal.endMonoidalCategory` of `I ⟶ I` (`⊗ = ≫`, `◁`, `▷`, `α_` the bicategory's by definition). The
instances `BraidedCategory (I ⟶ I)`, `SymmetricCategory (I ⟶ I)` belong to `def_unit_endomorphism_category_weak`, not here.

## The classes, and the relation to the quasistrict module

Each theorem carries its class in its own binder, so that the statement text names the weak class (the landing check
compares statement texts, and the quasistrict module states the same equations under `variable [MonoidalBicategory B]`):

* (N), (H1), (H2) hold for every weak MONOIDAL bicategory (node step 3: they use only the monoidal structure of `B`, through
  the multiplication `φ`; Cheng–Gurski Corollary `degenbraids` transposed), so they bind `[MonoidalBicategoryWeak B]`
  (`Cattrace.Bicategory.Monoidal.Weak.Basic`, node `def_monoidal_bicategory_weak`).
* (S) binds `[SymmetricMonoidalBicategoryWeak B]`, the hypothesis of the node's statement and of its users
  (`thm_monoidal_to_umbra_weak`, `def_unit_endomorphism_category_weak`). The proof planned in the node (steps 4-7) uses of
  the braided structure only the braiding `b` with its pseudonaturality 2-cells, the hexagon modifications `R`, `S` through
  the unit 2-cells `u`, `ζ`, and the agreement (D3) of the two — so the hypothesis can be weakened to
  `[BraidedMonoidalBicategoryWeak B]` (the stabilization step of the periodic table, as the quasistrict module did) as soon as
  `lem_braiding_unit_2cells_agree_weak` is proved from the braided axioms alone; it is stated for the symmetric class because
  the routes for (D3) that rest on a coherence result (Gurski–Osorno) need `B` symmetric, and no user needs less.

Under the parent design (P) of `coord/changes/weak_classes.md` every quasistrict class extends its weak twin, so each
theorem here specializes to the corresponding theorem of `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetric` through
the projections `MonoidalBicategory.toMonoidalBicategoryWeak`, `SymmetricMonoidalBicategory.toSymmetricMonoidalBicategoryWeak`;
conversely the quasistrict proofs of (N), (H1), (H2) (`unitEndSymmetry_eq_jsBraiding` and `Multiplication.jsBraiding_*`)
carry over to the weak statements verbatim once `Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`
(`lem_unit_endomorphism_multiplication_weak`) is generalized in place to `[MonoidalBicategoryWeak B]`, while the quasistrict
proof of (S) is a cast computation (`BraidingUnitAgree`, `IsCast.ext` under `MonoidalBicategory.strict`) and does not: that
is why this node is a twin and not an in-place generalization (ruling of 2026-11-12 in `dag/README.md`).

## Proof in Lean

Stage 3 (G4 hand P1, 2026-11-14): the five theorems are proved by the quasistrict module's proofs under the weak binders —
(N), (H1), (H2) by Joyal–Street's Proposition 3 (`Cattrace.Monoidal.MultiplicationBraiding`) for `unitEndMultiplication`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication`, generalized in place to `[MonoidalBicategoryWeak B]`), through
the private bridge `p1_unitEndSymmetry_eq_jsBraiding`; (S) by `unitEndComp_jsBraiding_eq_op`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison`, generalized in place to `[BraidedMonoidalBicategoryWeak B]`) and
`op_jsBraiding_comp_jsBraiding`. Each docstring carries the complete proof of the node in words, with the Lean names of the
weak chain it uses. What is open in the chain is exactly one lemma, from which (S) inherits its `sorryAx`: (D3) =
`lem_braiding_unit_2cells_agree_weak` (`u_I ; υ = (b_{I,I} ◁ υ⁻¹) ; ζ_I`), a genuine coherence statement about the two hexagon
modifications at the unit, with the routes and estimates in its node.

## Conventions

As in `Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`: composition is diagrammatic (`f ≫ g` is the paper's
`f ⊙ g`, `α ; β` is "`α` then `β`"); `I = unitObj B`; `γ_{X,Y} = unitEndSymmetry X Y`, with `unitEndSymmetryIso X Y` the same
2-cell as an isomorphism; `φ = unitEndMul`, `φ_2 = unitEndMulTensor`, `φ_0 = unitEndMulUnit`, `λ^φ = unitEndMulLambda`,
`ρ^φ = unitEndMulRho`; `υ = unitorsAgreeIso`. The associator and unitors of `B` are written by name. Nothing identifies
`L_I` with `R_I`: in the weak class they are distinct 1-cells, related only by `υ`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

local notation "I" => unitObj B

section Braiding

open scoped Cattrace.EndMonoidal in
/-- The bridge of node step 3 over the weak class ("comparing factor by factor"): the Eckmann–Hilton symmetry `γ_{X,Y}` is
the Joyal–Street braiding `c^φ_{X,Y}` of the multiplication `m = unitEndMultiplication` on `T = B(I, I)` with the scoped
monoidal instance `Cattrace.EndMonoidal.endMonoidalCategory` — the weak form of `unitEndSymmetry_eq_jsBraiding`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetric`), with the same proof: `rfl` after unfolding `jsBraiding` and
`tensorHom`, a proof that does not see the class. -/
private theorem p1_unitEndSymmetry_eq_jsBraiding [MonoidalBicategoryWeak B] (X Y : I ⟶ I) :
    unitEndSymmetry X Y = (unitEndMultiplication (B := B)).jsBraiding X Y := by
  unfold Multiplication.jsBraiding
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

open scoped Cattrace.EndMonoidal in
/-- (N), first variable, for a fully weak monoidal bicategory `B` (DAG node
`lem_unit_endomorphism_symmetric_monoidal_weak`, step 3; Mathlib's `BraidedCategory.braiding_naturality_left`): for a 2-cell
`α : X ⇒ X'` of `B(I, I)` and `Y ∈ B(I, I)`, `(α ⊙ Y) ; γ_{X',Y} = γ_{X,Y} ; (Y ⊙ α)`.

**Proof** (node steps 1-3). *Step 1 (setting, weak).* `T = B(I, I)` is the monoidal category with product `⊙`, unit `U = 𝟙 I`,
associator and unitors those of `B` (Mathlib `EndMonoidal I`, `mathlib_endomorphism_monoidal_category`), built from the
bicategory `B` alone. The data `φ, φ_2, φ_0, λ^φ, ρ^φ, γ` are those of `def_unit_endomorphism_symmetry` (`unitEndMul`,
`unitEndMulTensor`, `unitEndMulUnit`, `unitEndMulLambda`, `unitEndMulRho`, `unitEndSymmetry`), written from the genuine cells
`L_I^•`, `η^L`, `ε^L`, `L_f`, `R_f`, `χ`, `ι`, `υ` (`lem_unit_equivalences_agree`, Kelly's argument from `λ_{I,I}`, `μ_{I,I}`,
`L_{L_I}`, `R_{L_I}`, `R_{R_I}`) and the associator and unitors of `B`; no normalization field enters. *Step 2 (`φ` is a
multiplication).* By `lem_unit_endomorphism_multiplication_weak` (the weak twin of `lem_unit_endomorphism_multiplication`,
whose fourteen steps use the pseudofunctor axioms of `⊗` for `χ`, `ι`, the pseudonaturality axioms of `L`, `R`, the triangle
identities of `L_I ⊣ L_I^•` and of the transported adjunction `R_I ⊣ L_I^•` (`lem_adjunction_of_iso_left`), `υ`, the interchange
law and the coherence of `B`, and never that any cell is a cast), `(φ, φ_2, φ_0, λ^φ, ρ^φ)` is a multiplication on `T` in the
sense of Joyal–Street / Cheng–Gurski (`cheng_gurski_defn_2`; a term `m : Cattrace.Multiplication (I ⟶ I)` over the scoped
instance `Cattrace.EndMonoidal.endMonoidalCategory`, `unitEndMultiplication`). *Step 3 ((N), (H1), (H2)).* By Joyal–Street's
Proposition 3 (`joyal_street_prop_3`, 1-categorical: `Cattrace.Multiplication.jsBraiding_naturality_left`), the family
`c^φ_{X,Y} = ((ρ^φ_X)⁻¹ ⊙ (λ^φ_Y)⁻¹) ; φ_{2,(X,U),(U,Y)} ; φ(r°_X, l°_Y) ; φ(l°_X⁻¹, r°_Y⁻¹) ; φ_{2,(U,Y),(X,U)}⁻¹ ; (λ^φ_Y ⊙ ρ^φ_X)`
(`m.jsBraiding X Y`) is a braiding on `T`; factor by factor it is `unitEndSymmetry X Y` (the bridge
`unitEndSymmetry_eq_jsBraiding`, `rfl` after unfolding `jsBraiding` and `tensorHom`, a proof that does not see the class).
Hence this equation is `m.jsBraiding_naturality_left α Y` read in the bicategory, Mathlib's `EndMonoidal` whiskerings being
`α ▷ Y`, `Y ◁ α` by definition. In Lean, once `UnitEndomorphismMultiplication` is over the weak class: `rw` the bridge twice
and `exact (unitEndMultiplication (B := B)).jsBraiding_naturality_left α Y`, as in the quasistrict module. -/
theorem unitEndSymmetry_naturality_left_weak [MonoidalBicategoryWeak B] {X X' : I ⟶ I} (α : X ⟶ X')
    (Y : I ⟶ I) :
    α ▷ Y ≫ unitEndSymmetry X' Y = unitEndSymmetry X Y ≫ Y ◁ α := by
  rw [p1_unitEndSymmetry_eq_jsBraiding, p1_unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_naturality_left α Y

open scoped Cattrace.EndMonoidal in
/-- (N), second variable, for a fully weak monoidal bicategory `B` (node step 3; Mathlib's
`BraidedCategory.braiding_naturality_right`): for `X ∈ B(I, I)` and a 2-cell `β : Y ⇒ Y'`,
`(X ⊙ β) ; γ_{X,Y'} = γ_{X,Y} ; (β ⊙ X)`.

**Proof**: as `unitEndSymmetry_naturality_left_weak`, from `Cattrace.Multiplication.jsBraiding_naturality_right` for the
multiplication `m = unitEndMultiplication` of step 2 (`lem_unit_endomorphism_multiplication_weak`), after identifying
`m.jsBraiding` with `unitEndSymmetry` (step 3, `unitEndSymmetry_eq_jsBraiding`) and Mathlib's `EndMonoidal` whiskerings with
`◁`, `▷`. -/
theorem unitEndSymmetry_naturality_right_weak [MonoidalBicategoryWeak B] (X : I ⟶ I) {Y Y' : I ⟶ I}
    (β : Y ⟶ Y') :
    X ◁ β ≫ unitEndSymmetry X Y' = unitEndSymmetry X Y ≫ β ▷ X := by
  rw [p1_unitEndSymmetry_eq_jsBraiding, p1_unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_naturality_right X β

open scoped Cattrace.EndMonoidal in
/-- (H1), the first hexagon, for a fully weak monoidal bicategory `B` (node step 3; Mathlib's
`BraidedCategory.hexagon_forward`): `a°_{X,Y,Z} ; γ_{X, Y ⊙ Z} ; a°_{Y,Z,X} = (γ_{X,Y} ⊙ Z) ; a°_{Y,X,Z} ; (Y ⊙ γ_{X,Z})` as
2-cells `(X ⊙ Y) ⊙ Z ⇒ Y ⊙ (Z ⊙ X)`, with `a°` the associator of `B`.

**Proof**: `Cattrace.Multiplication.jsBraiding_hexagon_forward X Y Z` for the multiplication `m` of step 2
(`lem_unit_endomorphism_multiplication_weak`, `joyal_street_prop_3`: Joyal–Street 1986 §3 Proposition 3, whose hexagons
follow from the associativity axiom MF3 of `φ_2`, the naturality of `φ_2`, `λ^φ`, `ρ^φ` and the monoidality (P1), (P2) of
`λ^φ`, `ρ^φ`, all 1-categorical in `T`), after identifying `m.jsBraiding` with `unitEndSymmetry` (step 3); Mathlib's
`EndMonoidal` associator is `α_ X Y Z` of `B` by definition. -/
theorem unitEndSymmetry_hexagon_forward_weak [MonoidalBicategoryWeak B] (X Y Z : I ⟶ I) :
    (Bicategory.associator X Y Z).hom ≫ unitEndSymmetry X (Y ≫ Z) ≫
        (Bicategory.associator Y Z X).hom =
      unitEndSymmetry X Y ▷ Z ≫ (Bicategory.associator Y X Z).hom ≫ Y ◁ unitEndSymmetry X Z := by
  rw [p1_unitEndSymmetry_eq_jsBraiding, p1_unitEndSymmetry_eq_jsBraiding, p1_unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_hexagon_forward X Y Z

open scoped Cattrace.EndMonoidal in
/-- (H2), the second hexagon, for a fully weak monoidal bicategory `B` (node step 3; Mathlib's
`BraidedCategory.hexagon_reverse`): `a°_{X,Y,Z}⁻¹ ; γ_{X ⊙ Y, Z} ; a°_{Z,X,Y}⁻¹ = (X ⊙ γ_{Y,Z}) ; a°_{X,Z,Y}⁻¹ ; (γ_{X,Z} ⊙ Y)`
as 2-cells `X ⊙ (Y ⊙ Z) ⇒ (Z ⊙ X) ⊙ Y`.

**Proof**: `Cattrace.Multiplication.jsBraiding_hexagon_reverse X Y Z` for the multiplication `m` of step 2, after
identifying `m.jsBraiding` with `unitEndSymmetry` (step 3), as for `unitEndSymmetry_hexagon_forward_weak`. -/
theorem unitEndSymmetry_hexagon_reverse_weak [MonoidalBicategoryWeak B] (X Y Z : I ⟶ I) :
    (Bicategory.associator X Y Z).inv ≫ unitEndSymmetry (X ≫ Y) Z ≫
        (Bicategory.associator Z X Y).inv =
      X ◁ unitEndSymmetry Y Z ≫ (Bicategory.associator X Z Y).inv ≫ unitEndSymmetry X Z ▷ Y := by
  rw [p1_unitEndSymmetry_eq_jsBraiding, p1_unitEndSymmetry_eq_jsBraiding, p1_unitEndSymmetry_eq_jsBraiding]
  exact (unitEndMultiplication (B := B)).jsBraiding_hexagon_reverse X Y Z

end Braiding

section Symmetry

open scoped Cattrace.EndMonoidal in
/-- (S), the symmetry, for a fully weak symmetric monoidal bicategory `B` (DAG node
`lem_unit_endomorphism_symmetric_monoidal_weak`, steps 4-7; Mathlib's `SymmetricCategory.symmetry`):
`γ_{X,Y} ; γ_{Y,X} = id_{X ⊙ Y}` for all `X, Y ∈ B(I, I)`. Of the symmetric structure the proof uses the braiding `b` and
its unit 2-cells only, neither the syllepsis nor the symmetry axiom (see the module header for the hypothesis).

**Proof** (node steps 4-7, with steps 1-3 as in `unitEndSymmetry_naturality_left_weak`: `m = unitEndMultiplication` is the
multiplication `(φ, φ_2, φ_0, λ^φ, ρ^φ)` on `T = B(I, I)` and `m.jsBraiding X Y = unitEndSymmetry X Y`).
*Step 4 (the opposite multiplication; 1-categorical, used unchanged).* `m.op` (`def_opposite_multiplication`,
`Cattrace.Multiplication.op`) is `φ^op = φ ∘ swap`: `φ^op(X, Y) = φ(Y, X)`, `φ^op_2` is `φ_2` with the pairs swapped,
`λ^op = ρ^φ`, `ρ^op = λ^φ`; by `lem_opposite_multiplication_braiding` (`Cattrace.Multiplication.op_jsBraiding`,
`op_jsBraiding_comp_jsBraiding`, `Cattrace.Monoidal.MultiplicationOpBraiding`) its Joyal–Street braiding is the reverse of
that of `φ`: `m.op.jsBraiding X Y ≫ m.jsBraiding Y X = 𝟙 (X ⊙ Y)`.
*Step 5 (the comparison `τ : φ ⇒ φ^op` from the braiding of `B` — where the braided structure enters).* (i) The unit 2-cells
of the braiding at `I`, genuine here: `lem_braiding_unit_weak` gives the invertible modification `u : (b ∘ (I, 1)) ⊙ R ⇛ L`
with components `u_X : b_{I,X} ⊙ R_X ⇒ L_X` (the left cancellation along `L_{I⊗X}` of the eleven-cell composite from
`S_{I,I,X}`, `ρ_{I,X}`, `ρ_{X,I}`, `μ_{I,X}`, `R_{b^•_{I,X}}`, `b_{(R_I,U_X)}`, `L_{b_{I,X} ⊙ R_X}`, `L_{L_X}`, three counits
of `a`, the units of `b_{I,X}` and `b_{I,X} ⊗ I`, the compositor of `I ⊗ −`) and, at `X = I`, the invertible
`β_I : b_{I,I} ⇒ U_{I⊗I}` (the right cancellation along `R_I` of `u_I ; υ ; l°⁻¹`); `lem_braiding_unit_modifications_weak`
(D1) gives the mirror modification `ζ : (b ∘ (1, I)) ⊙ L ⇛ R` with `ζ_X : b_{X,I} ⊙ L_X ⇒ R_X` (from `R_{X,I,I}`, `λ_{X,I}`,
`λ_{I,X}`, `μ_{X,I}`, `L_{b^•_{X,I}}`, `b_{(U_X,L_I)}`, `R_{b_{X,I} ⊙ L_X}`, `R_{R_X}`, `η^a`, `ε^a`, the units of `b_{X,I}`
and `I ⊗ b_{X,I}`, the compositor of `− ⊗ I`, cancelled along `R_{X⊗I}`). Their modification axioms are proved in
`Bicat_ps(B, B)` from the generic lemmas `lem_modification_whisker_pseudofunctor`,
`lem_pseudonaturality_interchanger_modification`, `lem_post_whisker_compositor_modification`, `lem_variation_of_modification`
(`BraidingUnit`, `BraidingLeftUnitor`, `ModificationAxioms`, over the weak braided classes). (ii) (D3),
`lem_braiding_unit_2cells_agree_weak`: `u_I ; υ = (b_{I,I} ◁ υ⁻¹) ; ζ_I` as 2-cells `b_{I,I} ⊙ R_I ⇒ R_I` — one and the same
`β_I` trivializes `b_{I,I}` against both unit 2-cells. In the weak class this is a genuine coherence statement relating the
hexagon modifications `R_{I,I,I}` and `S_{I,I,I}` (the quasistrict proof, `IsCast.ext`, does not apply); it is the one open
lemma of this proof, with its routes (α) a coherence result (Gurski 2011 Corollary 26 through `F_br(*)`, or, `B` being
symmetric here, Gurski–Osorno's Corollary `coherenceset`), (β) a direct derivation from Stay's braided axioms (3)-(6) at
`(I, I, I, I)` with (U1)-(U4), (γ) the syllepsis trade `ν_{I,I} = β_I ⊙ β_I`, in its node. It cannot be dropped: `τ` inserts
and removes `b_{I,I}` by one 2-cell `β`; (C3)'s first equation converts `R_X` into `L_X` through `b_{(U,X)}`, governed by `u`
(hexagon `S`), and forces `β` to be normalized by `u_I`; the second converts `L_X` into `R_X` through `b_{(X,U)}`, governed by
`ζ` (hexagon `R`), and forces `β` to be normalized by `ζ_I`; the two agree exactly when (D3) holds. (iii) `τ`:
`lem_unit_endomorphism_braiding_comparison_weak` (`UnitEndomorphismComparison` over the weak classes) defines
`β := β_I⁻¹ : U_{I⊗I} ⇒ b_{I,I}`, normalized by `(β ▷ R_I) ; u_I ; υ = l°_{R_I}` (the left triangle identity of the adjoint
equivalence `R_I`), and for `X, Y ∈ T`
`τ_{X,Y} := L^• ◁ [ r°⁻¹ ; ((X ⊗ Y) ◁ β) ; b_{(X,Y)} ; (β⁻¹ ▷ (Y ⊗ X)) ; l° ] ▷ R : φ(X, Y) ⇒ φ(Y, X)` (insert `b_{I,I}` after
`X ⊗ Y` by `β`, slide it to the front by the pseudonaturality 2-cell `b_{(X,Y)} : (X ⊗ Y) ⊙ b_{I,I} ⇒ b_{I,I} ⊙ (Y ⊗ X)`,
remove it by `β⁻¹`), and proves (C1) `τ` is a natural isomorphism `φ ≅ φ^op` (the naturality of `b_{(f,g)}` in 2-cells,
Mathlib `StrongTrans.naturality_naturality`, `lem_braiding_naturality_2cell_natural`), (C2)
`(τ_{X,Y} ⊙ τ_{X',Y'}) ; φ^op_{2} = φ_2 ; τ_{X⊙X',Y⊙Y'}` (the composition axiom `StrongTrans.naturality_comp` of `b` at
`((X,Y),(X',Y'))` with the genuine tensorators `χ_{(X,Y),(X',Y')}`, `χ_{(Y,X),(Y',X')}`, the cancellation of `β` against
`β⁻¹` in the middle slot, `θ` of `φ_2` commuting by the interchange law), (C3) `τ_{U,X} ; ρ^φ_X = λ^φ_X` (the modification
axiom of `u` at `X` and the normalization of `β`) and `τ_{X,U} ; λ^φ_X = ρ^φ_X` (the modification axiom of `ζ` at `X`,
where (D3) is used). (C2) and (C3) are the hypotheses `hτ_tensor`, `hτ_lambda`, `hτ_rho` of
`Cattrace.Multiplication.jsBraiding_eq_of_iso` for `m`, `m.op`, `τ` (`λ^op = ρ^φ`, `ρ^op = λ^φ` by `op_lambda_hom_app`,
`op_rho_hom_app`).
*Step 6 (the two braidings coincide; 1-categorical).* By `lem_braiding_of_isomorphic_multiplications`
(`jsBraiding_eq_of_iso m m.op τ hτ_tensor hτ_lambda hτ_rho`, `Cattrace.Monoidal.IsomorphicMultiplications`),
`m.jsBraiding X Y = m.op.jsBraiding X Y` for all `X, Y` (`unitEndComp_jsBraiding_eq_op`).
*Step 7 ((S)).* `γ_{X,Y} ≫ γ_{Y,X} = m.jsBraiding X Y ≫ m.jsBraiding Y X` (step 3) `= m.op.jsBraiding X Y ≫ m.jsBraiding Y X`
(step 6) `= 𝟙 (X ≫ Y)` (step 4). With (N), (H1), (H2), `(T, ⊙, U, γ)` is a symmetric monoidal category. Not used: `π` and
the unit equations (U1)-(U4), the braided axioms (3)-(6) (both only inside a direct proof of (D3)), the syllepsis `ν`, the
symmetry axiom. ∎ -/
theorem unitEndSymmetry_symmetry_weak [SymmetricMonoidalBicategoryWeak B] (X Y : I ⟶ I) :
    unitEndSymmetry X Y ≫ unitEndSymmetry Y X = 𝟙 (X ≫ Y) := by
  rw [p1_unitEndSymmetry_eq_jsBraiding, p1_unitEndSymmetry_eq_jsBraiding,
    BraidedMonoidalBicategory.unitEndComp_jsBraiding_eq_op X Y]
  exact (unitEndMultiplication (B := B)).op_jsBraiding_comp_jsBraiding X Y

end Symmetry

end Cattrace.MonoidalBicategory
