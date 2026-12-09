import Cattrace.Paper.Umbra
import Cattrace.Paper.PenumbraDualPair
import Cattrace.Monoidal.Trace
import Cattrace.Bicategory.TwistedTrace
import Cattrace.Bicategory.TwistedTraceLeftDual
import Cattrace.Bicategory.UnitInterchange

/-!
# Theorem 5.5: the two iterated traces agree (umbra version)

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Theorem 5.5
(`thm:main_umbra`, "Umbra version of Theorem 1.1"), Section 5, lines 936-940; its proof, lines
942-951, is the diagram of Figure 5.6 (`fig:commuting_traces`,
`literature/iterated_traces-src/II-main_umbra_diagram.tex`), whose central square is equation (5.4)
(`eq:big_square`, lines 918-933, condition (2) of an umbra). PDF `literature/1908.07497.pdf`,
Section 5. DAG node `thm_main_umbra`; a target of `GOAL.md` (row "Theorem 5.5").

The paper's statement, word for word (lines 937-940):

> **Theorem 5.5.** If `(⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩)` is an umbra on a bicategory `B`, `M` is left
> dualizable and `N` is right dualizable in `B(A, A)` and `φ : M ⊙ N → N ⊙ M` is a 2-cell in `B`
> then `tr(⟨N⟩ --tr_M(φ)--> ⟨N⟩) = tr(⟨⟨M⟩⟩ --tr_N(φ)--> ⟨⟨M⟩⟩)`.

## The statement in Lean

Hypotheses, exactly the paper's. `B` is a bicategory; `T` a symmetric monoidal category
(`[MonoidalCategory T] [SymmetricCategory T]`, as Definition 5.3 requires and `Cattrace.Umbra` has
it); `U : Umbra B T` an umbra (Definition 5.3, `Cattrace.Paper.Umbra`: a penumbra `U.toPenumbra`
with shadow structures `U.shShadow` on `⟨−⟩ = U.sh` and `U.dshShadow` on `⟨⟨−⟩⟩ = U.dsh`, and the
square (5.4)); `A` a 0-cell; `M N : A ⟶ A` two 1-cells of `B(A, A)`. "`M` is left dualizable" is
the dual pair `(*M, M)` of Definition 2.9 with chosen duality data: `adjM : Mstar ⊣ M`, Mathlib's
`CategoryTheory.Bicategory.Adjunction Mstar M` (DAG node `def_dual_pair`), where `Mstar` is the
paper's `*M`, `adjM.unit = η_M : 𝟙 A ⟶ Mstar ≫ M` and `adjM.counit = ε_M : M ≫ Mstar ⟶ 𝟙 A`.
"`N` is right dualizable" is the dual pair `(N, N*)`: `adjN : N ⊣ Nstar`, `Nstar` the paper's `N*`,
`adjN.unit = η_N : 𝟙 A ⟶ N ≫ Nstar`, `adjN.counit = ε_N : Nstar ≫ N ⟶ 𝟙 A`. The duals lie in
`B(A, A)` because the functors of the umbra are defined on `B(A, A)` only (as in Lemma 5.2). The
theorem quantifies over the duality data, so it holds for every choice of `*M, η_M, ε_M` and
`N*, η_N, ε_N`, which is what the paper asserts (its traces are formed from chosen data, and the
DAG node records "for every choice"). `φ : M ≫ N ⟶ N ≫ M` is the 2-cell `φ : M ⊙ N → N ⊙ M`.

Both sides are morphisms `𝟙_ T ⟶ 𝟙_ T`, the paper's `T(I, I)`.

* **Left side**, `tr(⟨N⟩ --tr_M(φ)--> ⟨N⟩)`. `tr_M(φ)` is the twisted trace of `φ` with respect to the
  left dualizable `M` (the paper's line 353, the left-dual counterpart of Definition 2.14; DAG node
  `def_twisted_trace_left_dual`): `U.shShadow.twistedTraceLeft adjM φ : (U.sh A).obj N ⟶ (U.sh A).obj N`,
  formed with the first shadow `⟨−⟩`, the dual pair `(*M, M)` and `P = Q = N`; it is the composite
  `⟨N⟩ → ⟨U_A ⊙ N⟩ --⟨η_M ⊙ id⟩--> ⟨*M ⊙ M ⊙ N⟩ --⟨id ⊙ φ⟩--> ⟨*M ⊙ N ⊙ M⟩ --θ--> ⟨N ⊙ M ⊙ *M⟩
  --⟨id ⊙ ε_M⟩--> ⟨N ⊙ U_A⟩ → ⟨N⟩`, the left column of Figure 5.6. The outer `tr` is the trace in
  `T` (Section 2.1, Ponto–Shulman Definition 2.2; `CategoryTheory.ExactPairing.trace` in
  `Cattrace.Monoidal.Trace`, DAG node `def_symmetric_monoidal_trace`) of this endomorphism of `⟨N⟩`
  with respect to the dual pair `(⟨N⟩, ⟨⟨N*⟩⟩)` that Lemma 5.2 gives for `(N, N*)`,
  `penumbraDualPair U.toPenumbra adjN` (`Cattrace.Paper.PenumbraDualPair`, DAG node `lem_penumbra_dual`),
  with coevaluation `c_N = ι_⟨⟨ ; ⟨⟨η_N⟩ ; κ_⟨⟨` and evaluation `e_N = λ_⟩⟩ ; ⟨ε_N⟩⟩ ; ι_⟩⟩`:
  `c_N ≫ (tr_M(φ) ▷ ⟨⟨N*⟩⟩) ≫ γ ≫ e_N`, i.e. `e_N ∘ γ ∘ (tr_M(φ) ⊗ id) ∘ c_N`, the outer left
  column of Figure 5.6 (`I ⇢ ⟨N⟩ ⊗ ⟨⟨N*⟩⟩ ⇢ ⟨N⟩ ⊗ ⟨⟨N*⟩⟩ --γ--> ⟨⟨N*⟩⟩ ⊗ ⟨N⟩ ⇢ I`).
* **Right side**, `tr(⟨⟨M⟩⟩ --tr_N(φ)--> ⟨⟨M⟩⟩)`. `tr_N(φ)` is the twisted trace of Definition 2.14
  with respect to the right dualizable `N` (DAG node `def_twisted_trace`):
  `U.dshShadow.twistedTrace adjN φ : (U.dsh A).obj M ⟶ (U.dsh A).obj M`, formed with the second
  shadow `⟨⟨−⟩⟩`, the dual pair `(N, N*)` and `P = Q = M`; it is the composite
  `⟨⟨M⟩⟩ → ⟨⟨M ⊙ U_A⟩⟩ --⟨⟨id ⊙ η_N⟩⟩--> ⟨⟨M ⊙ N ⊙ N*⟩⟩ --⟨⟨φ ⊙ id⟩⟩--> ⟨⟨N ⊙ M ⊙ N*⟩⟩ --θ-->
  ⟨⟨N* ⊙ N ⊙ M⟩⟩ --⟨⟨ε_N ⊙ id⟩⟩--> ⟨⟨U_A ⊙ M⟩⟩ → ⟨⟨M⟩⟩`, the right column of Figure 5.6. The
  outer `tr` is the trace in `T` of this endomorphism of `⟨⟨M⟩⟩` with respect to the dual pair
  `(⟨*M⟩, ⟨⟨M⟩⟩)` that Lemma 5.2 gives for `(*M, M)`, `penumbraDualPair U.toPenumbra adjM`, with
  `c_M = ι_⟨⟨ ; ⟨⟨η_M⟩ ; κ_⟨⟨` and `e_M = λ_⟩⟩ ; ⟨ε_M⟩⟩ ; ι_⟩⟩`. Here `⟨⟨M⟩⟩` is the *second* member
  of the pair, so the trace of its endomorphism is `c_M ≫ (⟨*M⟩ ◁ tr_N(φ)) ≫ γ ≫ e_M`, i.e.
  `e_M ∘ γ ∘ (id ⊗ tr_N(φ)) ∘ c_M`, the outer right column of Figure 5.6
  (`I ⇢ ⟨*M⟩ ⊗ ⟨⟨M⟩⟩ --id ⊗ tr_N(φ)--> ⟨*M⟩ ⊗ ⟨⟨M⟩⟩ --γ--> ⟨⟨M⟩⟩ ⊗ ⟨*M⟩ ⇢ I`). This composite is
  `CategoryTheory.ExactPairing.traceDual (penumbraDualPair U.toPenumbra adjM) (tr_N(φ))` verbatim,
  and by `ExactPairing.traceDual_eq_trace_swap` it is the trace of `tr_N(φ)` with respect to the
  flipped dual pair `(⟨⟨M⟩⟩, ⟨*M⟩, γ ∘ c_M, e_M ∘ γ)` (`CategoryTheory.exactPairing_swap`, DAG node
  `mathlib_exact_pairing_swap`): the trace of Definition 2.2 for the dualizable object `⟨⟨M⟩⟩` of
  `T` with dual `⟨*M⟩`, as the DAG node reads the paper. So `traceDual`, not `trace`, is the
  right-hand side; `trace` would need `⟨⟨M⟩⟩` to be the first member of the pair, which Lemma 5.2
  does not provide.

## Translation

As in `Cattrace.Paper.Penumbra`, `Cattrace.Paper.Umbra` and `Cattrace.Paper.PenumbraDualPair`: the
paper's `B(A, A)` is `A ⟶ A`, `M ⊙ N` (first `M`, then `N`) is `M ≫ N`, `U_A` is `𝟙 A`; the four
functors `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩` are `U.sh A`, `U.dsh A`, `U.csh A`, `U.esh A`; the structure
maps `κ_⟨⟨` (tex `\spl`), `λ_⟩⟩` (tex `\uspl`), `ι_⟨⟨`, `ι_⟩⟩` are `U.kappa_csh`, `U.lambda_esh`,
`U.iota_csh`, `U.iota_esh`; the shadow isomorphisms `θ` of `⟨−⟩` and of `⟨⟨−⟩⟩` are `U.shShadow.θ`
and `U.dshShadow.θ`; in `T`, `I` is `𝟙_ T`, `f ⊗ id` is `f ▷ X`, `id ⊗ g` is `X ◁ g`, and the
symmetry `γ` is the braiding `(β_ X Y).hom`. Composition is diagrammatic, `f ≫ g` = "`f` then `g`";
the paper's `∘` composites above are read right to left. The associators and unitors of `B` and of
`T`, which the paper suppresses, are inserted by the library definitions where the typing requires.

## Design

* The duality data are explicit arguments `adjM`, `adjN`, as `Cattrace.penumbraDualPair` and the
  traces of `Cattrace.Monoidal.Trace` take theirs: the twisted traces and the outer dual pairs are
  formed from them, as in the paper's proof, which names `*M` and `N*`.
* The identifiers `Mstar` and `Nstar` are the paper's `*M` (left dual of `M`) and `N*` (right dual
  of `N`); Lean identifiers cannot carry the asterisk.
* No helper definition: the statement is the equality of two library-defined morphisms.
* The two regions of Figure 5.6 that the paper's text does not name (steps 8 and 12 of the proof
  below: two 2-cells out of, resp. into, the unit 1-cell interchange up to coherence) are general
  facts about bicategories, proved in `Cattrace.Bicategory.UnitInterchange`
  (`CategoryTheory.Bicategory.unitCells_interchange`, `counitCells_interchange`; DAG node
  `lem_unit_cell_interchange`) and imported here.
-/

universe w v u v' u'

open CategoryTheory Bicategory MonoidalCategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
  [SymmetricCategory T]

/-- **Theorem 5.5** (Campbell–Ponto, `thm:main_umbra`, `iterated_traces.tex` lines 936-940; DAG node
`thm_main_umbra`; target of `GOAL.md`): for an umbra `U` on `B` valued in the symmetric monoidal
category `T`, a 0-cell `A`, `M` left dualizable with left dual `*M` (`adjM : Mstar ⊣ M`), `N` right
dualizable with right dual `N*` (`adjN : N ⊣ Nstar`), all in `B(A, A)`, and a 2-cell
`φ : M ⊙ N → N ⊙ M`,

`tr(⟨N⟩ --tr_M(φ)--> ⟨N⟩) = tr(⟨⟨M⟩⟩ --tr_N(φ)--> ⟨⟨M⟩⟩)` in `T(I, I)`,

where `tr_M(φ) = U.shShadow.twistedTraceLeft adjM φ` is the twisted trace with respect to the left
dualizable `M` formed with `⟨−⟩`, `tr_N(φ) = U.dshShadow.twistedTrace adjN φ` the twisted trace of
Definition 2.14 with respect to `N` formed with `⟨⟨−⟩⟩`, and the outer traces are the traces in `T`
with respect to Lemma 5.2's dual pairs `(⟨N⟩, ⟨⟨N*⟩⟩)` (`penumbraDualPair U.toPenumbra adjN`,
`trace`: `e_N ∘ γ ∘ (tr_M(φ) ⊗ id) ∘ c_N`) and `(⟨*M⟩, ⟨⟨M⟩⟩)` (`penumbraDualPair U.toPenumbra adjM`,
`traceDual`, the trace through the second member: `e_M ∘ γ ∘ (id ⊗ tr_N(φ)) ∘ c_M`); see the
module docstring for why the right side is `traceDual`.

**Proof** (the 13 steps of the DAG node; the paper: "All regions with a dashed arrow commute since
the dashed arrow is defined to be the composite of the remaining arrows. The remaining small squares
commute by naturality of the penumbra structure maps. The large central square is (5.4)"). Write
`η_M, ε_M, η_N, ε_N` for the units and counits of `adjM`, `adjN`; `κ` for `κ_⟨⟨ = U.kappa_csh`,
`λ` for `λ_⟩⟩ = U.lambda_esh`, `ι` for `ι_⟨⟨ = U.iota_csh A`, `ι'` for `ι_⟩⟩ = U.iota_esh A`; `θ`, `θ'`
for the shadow isomorphisms of `U.shShadow`, `U.dshShadow`; `γ` for the braiding of `T`; `a, l, r`
for the associator and unitors of `B`. Composites of coherence isomorphisms (of `B` or of `T`) with
the same source and target are equal, by coherence (Mathlib's `bicategory` and `monoidal` tactics).

1. *Data* (`def_umbra`, `def_penumbra`, `def_dual_pair`). The dual pairs are `adjM : Mstar ⊣ M`
   (`η_M : U_A → *M ⊙ M`, `ε_M : M ⊙ *M → U_A`) and `adjN : N ⊣ Nstar` (`η_N : U_A → N ⊙ N*`,
   `ε_N : N* ⊙ N → U_A`); all 1-cells lie in `B(A, A)`.
2. *Outer dual pairs* (`lem_penumbra_dual`). `c_N = ι ≫ ⟨⟨η_N⟩ ≫ κ_{N,N*}`,
   `e_N = λ_{N*,N} ≫ ⟨ε_N⟩⟩ ≫ ι'` (`penumbraDualPair adjN`) and `c_M = ι ≫ ⟨⟨η_M⟩ ≫ κ_{*M,M}`,
   `e_M = λ_{M,*M} ≫ ⟨ε_M⟩⟩ ≫ ι'` (`penumbraDualPair adjM`); the four dashed arrows `I ⇢ ⟨N⟩ ⊗ ⟨⟨N*⟩⟩`,
   `I ⇢ ⟨*M⟩ ⊗ ⟨⟨M⟩⟩`, `⟨⟨N*⟩⟩ ⊗ ⟨N⟩ ⇢ I`, `⟨⟨M⟩⟩ ⊗ ⟨*M⟩ ⇢ I` of Figure 5.6, by definition.
3. *Twisted traces* (`def_twisted_trace_left_dual`, `def_twisted_trace`, `def_shadow`). Unfolding,
   `tr_M(φ) = ⟨l_N⁻¹⟩ ≫ ⟨η_M ▷ N⟩ ≫ ⟨a⟩ ≫ ⟨*M ◁ φ⟩ ≫ θ_{*M, N ⊙ M} ≫ ⟨a⟩ ≫ ⟨N ◁ ε_M⟩ ≫ ⟨r_N⟩` and
   `tr_N(φ) = ⟨⟨r_M⁻¹⟩⟩ ≫ ⟨⟨M ◁ η_N⟩⟩ ≫ ⟨⟨a⁻¹⟩⟩ ≫ ⟨⟨φ ▷ N*⟩⟩ ≫ θ'_{N ⊙ M, N*} ≫ ⟨⟨a⁻¹⟩⟩ ≫ ⟨⟨ε_N ▷ M⟩⟩ ≫ ⟨⟨l_M⟩⟩`;
   the dashed arrows `tr_M(φ) ⊗ id` and `id ⊗ tr_N(φ)`, by definition.
4. *Outer traces* (`def_symmetric_monoidal_trace`, `mathlib_exact_pairing_swap`,
   `mathlib_symmetric_monoidal_category`). `LHS = c_N ≫ (tr_M(φ) ▷ ⟨⟨N*⟩⟩) ≫ γ ≫ e_N`
   (`ExactPairing.trace`) and `RHS = c_M ≫ (⟨*M⟩ ◁ tr_N(φ)) ≫ γ ≫ e_M` (`ExactPairing.traceDual`),
   which by `traceDual_eq_trace_swap` is the trace of `tr_N(φ)` with respect to the flipped pair
   `(⟨⟨M⟩⟩, ⟨*M⟩, c_M ≫ γ, γ ≫ e_M)`, using `γ ≫ γ = id` and the naturality of `γ`.
5. *Expansion* (`mathlib_monoidal_category`). Whiskering is functorial
   (`MonoidalCategory.comp_whiskerRight`, `whiskerLeft_comp`), so `tr_M(φ) ▷ ⟨⟨N*⟩⟩` is the
   composite of the eight factors of step 3 each `▷ ⟨⟨N*⟩⟩`, and `⟨*M⟩ ◁ tr_N(φ)` likewise.
6. *Naturality of `κ`, six squares* (`def_penumbra`: `kappa_csh_natural_left`, `_right`). In the first
   variable at `l_N⁻¹`, `η_M ▷ N`, `a`: `(⟨l_N⁻¹⟩ ▷ id) ≫ (⟨η_M ▷ N⟩ ▷ id) ≫ (⟨a⟩ ▷ id)` after
   `κ_{N,N*}` equals `⟨⟨l_N⁻¹ ▷ N*⟩ ≫ ⟨⟨(η_M ▷ N) ▷ N*⟩ ≫ ⟨⟨a ▷ N*⟩` before `κ_{*M ⊙ (M ⊙ N), N*}`. In the
   second variable at `r_M⁻¹`, `M ◁ η_N`, `a⁻¹`: `(id ◁ ⟨⟨r_M⁻¹⟩⟩) ≫ (id ◁ ⟨⟨M ◁ η_N⟩⟩) ≫ (id ◁ ⟨⟨a⁻¹⟩⟩)`
   after `κ_{*M,M}` equals `⟨⟨*M ◁ r_M⁻¹⟩ ≫ ⟨⟨*M ◁ (M ◁ η_N)⟩ ≫ ⟨⟨*M ◁ a⁻¹⟩` before `κ_{*M, (M ⊙ N) ⊙ N*}`.
7. *Naturality of `κ` at `φ`, two squares* (`def_penumbra`). `(⟨*M ◁ φ⟩ ▷ id)` after `κ` equals
   `⟨⟨(*M ◁ φ) ▷ N*⟩` before `κ`; `(id ◁ ⟨⟨φ ▷ N*⟩⟩)` after `κ` equals `⟨⟨*M ◁ (φ ▷ N*)⟩` before `κ`.
8. *The bottom interchange region* (`mathlib_bicategory`, `def_penumbra`, `def_dual_pair`; not named in
   the paper's text). As 2-cells `U_A → *M ⊙ ((N ⊙ M) ⊙ N*)` of `B(A, A)`,
   `η_N ≫ (l_N⁻¹ ▷ N*) ≫ ((η_M ▷ N) ▷ N*) ≫ (a ▷ N*) ≫ ((*M ◁ φ) ▷ N*) ≫ a` equals
   `η_M ≫ (*M ◁ r_M⁻¹) ≫ (*M ◁ (M ◁ η_N)) ≫ (*M ◁ a⁻¹) ≫ (*M ◁ (φ ▷ N*))`: by naturality of `a` the
   `φ` factors agree, and both remainders equal `l_{U_A}⁻¹ ≫ (η_M ⊙ η_N) ≫ (coherence)` by naturality
   of `a`, `l`, `r`, the interchange law `whisker_exchange` (`η_M` against `η_N`), `l_{U_A} = r_{U_A}`
   (`unitors_equal`) and coherence. Applying the functor `⟨⟨−⟩`: `⟨⟨a⟩` after the bottom part of `LHS`
   (steps 6-7, first halves) equals the bottom part of `RHS` (second halves).
9. *The central square* (`def_umbra`): `U.big_square Mstar (N ≫ M) Nstar`, with `⟨a⟩⟩` moved to the
   other side as `⟨a⁻¹⟩⟩`: `⟨a⁻¹⟩⟩ ∘ λ ∘ γ ∘ (θ_{*M, N ⊙ M} ⊗ id) ∘ κ = λ ∘ γ ∘ (id ⊗ θ'_{N ⊙ M, N*}) ∘ κ ∘ ⟨⟨a⟩`
   as maps `⟨⟨(*M ⊙ (N ⊙ M)) ⊙ N*⟩ → ⟨(N* ⊙ (N ⊙ M)) ⊙ *M⟩⟩`.
10. *Naturality of `γ`, two squares* (`mathlib_symmetric_monoidal_category`:
    `braiding_naturality_left/right`): `(f ▷ id) ≫ γ = γ ≫ (id ◁ f)` for `f = ⟨a⟩, ⟨N ◁ ε_M⟩, ⟨r_N⟩`,
    and `(id ◁ g) ≫ γ = γ ≫ (g ▷ id)` for `g = ⟨⟨a⁻¹⟩⟩, ⟨⟨ε_N ▷ M⟩⟩, ⟨⟨l_M⟩⟩`.
11. *Naturality of `λ`, six squares* (`def_penumbra`: `lambda_esh_natural_left`, `_right`). In the second
    variable: `(id ◁ ⟨g⟩) ≫ λ = λ ≫ ⟨N* ◁ g⟩⟩` for `g = a, N ◁ ε_M, r_N`; in the first:
    `(⟨⟨f⟩⟩ ▷ id) ≫ λ = λ ≫ ⟨f ▷ *M⟩⟩` for `f = a⁻¹, ε_N ▷ M, l_M`.
12. *The top interchange region* (`mathlib_bicategory`, `def_penumbra`, `def_dual_pair`; not named in
    the paper's text). As 2-cells `(N* ⊙ (N ⊙ M)) ⊙ *M → U_A`,
    `a⁻¹ ≫ (N* ◁ a) ≫ (N* ◁ (N ◁ ε_M)) ≫ (N* ◁ r_N) ≫ ε_N` equals
    `(a⁻¹ ▷ *M) ≫ ((ε_N ▷ M) ▷ *M) ≫ (l_M ▷ *M) ≫ ε_M`: both equal `(coherence) ≫ (ε_N ⊙ ε_M) ≫ l_{U_A}`
    by naturality of `a`, `l`, `r`, the interchange law (`ε_N` against `ε_M`), `l_{U_A} = r_{U_A}` and
    coherence. Applying `⟨−⟩⟩`: the top part of `LHS` (steps 10-11, first halves) after `⟨a⁻¹⟩⟩` equals
    the top part of `RHS` (second halves).
13. *Assembly* (elementary). By steps 5-7 and 10-11, `LHS = ι ≫ (bottom_L) ≫ κ ≫ (θ ▷ id) ≫ γ ≫ λ ≫ (top_L) ≫ ι'`
    and `RHS = ι ≫ (bottom_R) ≫ κ ≫ (id ◁ θ') ≫ γ ≫ λ ≫ (top_R) ≫ ι'`. Insert `⟨⟨a⟩ ≫ ⟨⟨a⁻¹⟩ = id` and
    `⟨a⟩⟩ ≫ ⟨a⁻¹⟩⟩ = id` into `LHS` around its central part; by step 8, `(bottom_L) ≫ ⟨⟨a⟩ = (bottom_R)`;
    by step 9 the central part of `LHS` between `⟨⟨a⁻¹⟩` and `⟨a⟩⟩` is the central part of `RHS`; by
    step 12, `⟨a⁻¹⟩⟩ ≫ (top_L) = (top_R)`. Hence `LHS = RHS`. ∎ -/
theorem umbra_iteratedTrace_comm (U : Umbra B T) {A : B} {M N Mstar Nstar : A ⟶ A}
    (adjM : Mstar ⊣ M) (adjN : N ⊣ Nstar) (φ : M ≫ N ⟶ N ≫ M) :
    (penumbraDualPair U.toPenumbra adjN).trace (U.shShadow.twistedTraceLeft adjM φ) =
      (penumbraDualPair U.toPenumbra adjM).traceDual (U.dshShadow.twistedTrace adjN φ) := by
  -- steps 2-5: the outer traces, the dual pairs of Lemma 5.2 and the twisted traces written out,
  -- whiskering being functorial
  simp only [ExactPairing.trace, ExactPairing.traceDual, ExactPairing.coevaluation,
    ExactPairing.evaluation, penumbraDualPair_coevaluation', penumbraDualPair_evaluation',
    Penumbra.dualCoevaluation, Penumbra.dualEvaluation, ShadowStructure.twistedTraceLeft,
    ShadowStructure.twistedTrace, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- steps 6-7: naturality of κ_⟨⟨ in both variables, eight squares
  simp only [Penumbra.kappa_csh_natural_left_assoc, Penumbra.kappa_csh_natural_right_assoc]
  -- step 10: naturality of the symmetry γ, three factors on each side (not past θ, θ')
  rw [BraidedCategory.braiding_naturality_left_assoc ((U.sh A).map (Bicategory.rightUnitor N).hom),
    BraidedCategory.braiding_naturality_left_assoc ((U.sh A).map (N ◁ adjM.counit)),
    BraidedCategory.braiding_naturality_left_assoc
      ((U.sh A).map (Bicategory.associator N M Mstar).hom),
    BraidedCategory.braiding_naturality_right_assoc _ ((U.dsh A).map (Bicategory.leftUnitor M).hom),
    BraidedCategory.braiding_naturality_right_assoc _ ((U.dsh A).map (adjN.counit ▷ M)),
    BraidedCategory.braiding_naturality_right_assoc _
      ((U.dsh A).map (Bicategory.associator Nstar N M).inv)]
  -- step 11: naturality of λ_⟩⟩ in both variables, six squares
  simp only [Penumbra.lambda_esh_natural_right_assoc, Penumbra.lambda_esh_natural_left_assoc]
  -- step 9: the central square (5.4) at (*M, N ⊙ M, N*)
  rw [U.big_square_assoc Mstar (N ≫ M) Nstar]
  -- steps 8, 12, 13: functoriality of ⟨⟨−⟩ and ⟨−⟩⟩ gathers each side's bottom and top parts into
  -- one 2-cell of B; naturality of a moves φ out of the way; the two interchange regions
  simp only [← Functor.map_comp_assoc]
  rw [Bicategory.associator_naturality_middle,
    Bicategory.unitCells_interchange_assoc adjM.unit adjN.unit,
    Bicategory.counitCells_interchange adjN.counit adjM.counit]

end Cattrace
