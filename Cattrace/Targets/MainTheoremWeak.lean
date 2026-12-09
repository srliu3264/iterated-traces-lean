import Cattrace.Targets.MainUmbra
import Cattrace.Paper.MonoidalToUmbraWeak

/-!
# Theorem 1.1, weak form: the two iterated traces agree in a fully weak symmetric monoidal bicategory with 2-dualizable 0-cells

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Theorem 1.1 (`thm:main_bzn`),
Section 1 "Introduction", lines 122-127, stated with the reference "[Theorems 5.5, 6.18]" and proved by them:
Section 5, line 770 ("It follows from Theorem 5.5 in this section and Theorem 6.18 in the next section"),
Section 6, lines 957-958 and 1212 ("complete the proof of Theorem 1.1"); read with the **fully weak** Definitions 6.3
(line 963) and 6.10 (line 1052), "[Stay] A monoidal bicategory consists of …", "[Stay] A symmetric monoidal bicategory
consists of …", as the paper recalls them from Stay (`literature/stay-compact-closed-bicategories/src/ccb.tex`), with no
strictness. DAG node `thm_main_bzn_weak`; a target of `GOAL.md` (row "Theorem 1.1 (`thm:main_bzn`), weak form": "The
statement of Theorem 1.1 for every symmetric monoidal bicategory in the fully weak sense of the previous row, all of
whose 0-cells are 2-dualizable"), added by the human on 2026-11-11 (`SETUP.md`: "Theorem 1.1 holds for every weak
symmetric monoidal bicategory all of whose 0-cells are 2-dualizable", so that it applies to the Morita bicategory,
`thm_morita_symmetric_monoidal`, which is not quasistrict). The quasistrict form is `Cattrace.iteratedTrace_comm`
(`Cattrace.Targets.MainTheorem`, node `thm_main_bzn`), the ruling of 2026-10-30 reading the class quasistrict; this
module is that theorem word for word with the class read weakly, the node's decision (A) of 2026-11-12.

The paper's statement, word for word (lines 123-126):

> **Theorem 1.1.** Let `X, Y` be endomorphism 1-cells in a symmetric monoidal bicategory `B` where all
> 0-cells are 2-dualizable (Definition 6.16). If `φ : X ⊙ Y → Y ⊙ X` is a 2-morphism and the traces of `φ`
> with respect to `X` and `Y` are defined then `tr_X(tr_Y(φ)) = tr_Y(tr_X(φ))`.

## The statement in Lean

Hypotheses, exactly the paper's as `GOAL.md` reads them, the class weak. `B` is a symmetric monoidal bicategory in the
fully weak sense (`Cattrace.SymmetricMonoidalBicategoryWeak`, `Cattrace.Bicategory.Monoidal.Weak.Symmetric`: Stay's
data and axioms of Definitions 6.3 and 6.10 — the tensor pseudofunctor with its tensorator and unit constraint, the
pseudonatural adjoint equivalences `a`, `L`, `R`, `b`, the invertible modifications `π`, `λ`, `μ`, `ρ`, `R`, `S`, `ν`
and their equations — and nothing else: no strict 2-category, no equation of 1-cells, none of the 42 normalization
fields of the quasistrict `Cattrace.SymmetricMonoidalBicategory`, which `extends` this class, DAG node
`def_symmetric_monoidal_bicategory_weak`); "all 0-cells are 2-dualizable" is 2-dualizability data
`data A : TwoDualizableDataWeak A` for every 0-cell `A` (Definition 6.16, condition (3), Definition 6.4's
1-dualizability data `(A*, C, E, △_A, △_{A*})` with right duals `C*`, `E*` and their dual pairs, over the weak monoidal
class: `Cattrace.Bicategory.Monoidal.TwoDualizableWeak`, an abbreviation of `TwoDualizableData A`, whose fields ask
only `MonoidalBicategoryStruct`, DAG node `def_2_dualizable_weak`); `X, Y : A ⟶ A` are endomorphism 1-cells of a
0-cell `A`; "the traces of `φ` with respect to `X` and `Y` are defined" is, as `GOAL.md` and the DAG node read it and
as Theorem 5.5 needs, `X` left dualizable and `Y` right dualizable in `B(A, A)` (Definition 2.9, Mathlib's
`Bicategory.Adjunction`, a notion of the underlying bicategory, unchanged by the weak reading; DAG node
`def_dual_pair`): a left dual `*X` with `adjX : Xstar ⊣ X` (`η_X : U_A → *X ⊙ X`, `ε_X : X ⊙ *X → U_A`) and a right
dual `Y*` with `adjY : Y ⊣ Ystar` (`η_Y : U_A → Y ⊙ Y*`, `ε_Y : Y* ⊙ Y → U_A`), the duality data from which the traces
are formed, quantified as in Theorem 5.5 (`Cattrace.umbra_iteratedTrace_comm`, `Cattrace.Targets.MainUmbra`);
`φ : X ≫ Y ⟶ Y ≫ X` is the 2-morphism `φ : X ⊙ Y → Y ⊙ X`.

Conclusion: Theorem 5.5 at the umbra of Theorem 6.18 for weak `B`. The shadows are those of that umbra
(`UmbraOfSymmetricMonoidal.umbra_weak data`, `Cattrace.Paper.MonoidalToUmbraWeak`, DAG node
`thm_monoidal_to_umbra_weak`, the paper's construction over the weak class with the same data): `⟨−⟩ = sh data`,
`⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E`, with the shadow structure `shShadowStructure_weak data` (Proposition 6.11's
`θ`, `prop_shadow_weak`), and `⟨⟨−⟩⟩ = dsh data`, `⟨⟨M⟩⟩ = E* ⊙ b_{A*,A} ⊙ (M ⊗ U_{A*}) ⊙ C*`, with
`dshShadowStructure_weak data` (`θ'` from `△*`, `lem_dual_shadow_weak`). Here every associativity and unit 1-cell of
`⊗` that the paper suppresses (line 1048) and every interchange 2-cell is a genuine cell of the weak structure, written
where the definitions put it (`Cattrace.Paper.ShadowEitherSide`, `PenumbraFunctorsB`, `PenumbraMapsB`,
`TriangleStar`). The paper's `tr_Y(tr_X(φ))` is the trace in `T = B(I, I)` of the twisted trace of `φ` with respect to
the left dualizable `X`, `tr_X(φ) : ⟨Y⟩ → ⟨Y⟩` (the left-dual counterpart of Definition 2.14, line 353,
`(shShadowStructure_weak data).twistedTraceLeft adjX φ`, DAG node `def_twisted_trace_left_dual`), taken with respect
to Lemma 5.2's dual pair `(⟨Y⟩, ⟨⟨Y*⟩⟩)` for `(Y, Y*)` (`penumbraDualPair (umbra_weak data).toPenumbra adjY`,
`Cattrace.Paper.PenumbraDualPair`, DAG node `lem_penumbra_dual`; `ExactPairing.trace`, DAG node
`def_symmetric_monoidal_trace`); the paper's `tr_X(tr_Y(φ))` is the trace of the twisted trace of `φ` with respect to
the right dualizable `Y`, `tr_Y(φ) : ⟨⟨X⟩⟩ → ⟨⟨X⟩⟩` (Definition 2.14, `(dshShadowStructure_weak data).twistedTrace
adjY φ`, DAG node `def_twisted_trace`), taken with respect to Lemma 5.2's dual pair `(⟨*X⟩, ⟨⟨X⟩⟩)` for `(*X, X)`
(`penumbraDualPair (umbra_weak data).toPenumbra adjX`), of which `⟨⟨X⟩⟩` is the second member: `ExactPairing.traceDual`
(see `Cattrace.Targets.MainUmbra` for why). Both sides are 2-cells `U_I ⇒ U_I` of `B`, the paper's "in `B(I, I)`" (DAG
node step 1): `T` carries the symmetric monoidal structure `Cattrace.EndMonoidal` (product `⊙`, unit `U_I`, the
Eckmann–Hilton symmetry `γ`), its symmetry over the weak class being `unitEndSymmetricCategoryWeak`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`, DAG node `def_unit_endomorphism_category_weak`). The
statement is Theorem 5.5's, verbatim, with `U := umbra_weak data`, `M := X`, `N := Y`, and the two shadow structures
and the penumbra of the umbra named; nothing folded there is unfolded here. It is the quasistrict
`Cattrace.iteratedTrace_comm` with `SymmetricMonoidalBicategory → SymmetricMonoidalBicategoryWeak`,
`TwoDualizableData → TwoDualizableDataWeak`, `umbra → umbra_weak`, `shShadowStructure → shShadowStructure_weak`,
`dshShadowStructure → dshShadowStructure_weak`, and no other change.

## Translation

As in `Cattrace.Targets.MainUmbra` and `Cattrace.Paper.MonoidalToUmbraWeak`: `B(A, A)` is `A ⟶ A`, `M ⊙ N` is
`M ≫ N`, `U_A` is `𝟙 A`, `I` is `unitObj B`; `T = B(I, I)` carries the symmetric monoidal structure
`Cattrace.EndMonoidal` (product `≫`, unit `𝟙 I`, symmetry `β_`); `Xstar`, `Ystar` are the paper's `*X`, `Y*`.

## Proof (DAG node `thm_main_bzn_weak`, 5 steps)

1. Theorem 6.18 for weak `B` (`thm_monoidal_to_umbra_weak`, `UmbraOfSymmetricMonoidal.umbra_weak`): `B` carries the
   umbra `umbra_weak data` valued in `T = B(I, I)` (the symmetric monoidal category of
   `def_unit_endomorphism_category_weak`), whose two shadows are `⟨−⟩` with `θ` and `⟨⟨−⟩⟩` with `θ'`.
2. The duality data `adjX`, `adjY` (Definition 2.9, unchanged by the weak reading) define the twisted traces
   `tr_X(φ) : ⟨Y⟩ → ⟨Y⟩` and `tr_Y(φ) : ⟨⟨X⟩⟩ → ⟨⟨X⟩⟩`, from the shadow functors and `θ`, `θ'` alone.
3. Lemma 5.2 (proved for every penumbra on every bicategory valued in every monoidal category) at the penumbra of
   `umbra_weak data` gives the dual pairs `(⟨Y⟩, ⟨⟨Y*⟩⟩)` and `(⟨*X⟩, ⟨⟨X⟩⟩)` in `T`, with respect to which the outer
   traces are taken.
4. Theorem 5.5 (`Cattrace.umbra_iteratedTrace_comm`, proved for every umbra on every bicategory valued in every
   symmetric monoidal category) at `umbra_weak data`, `M := X`, `N := Y`, `adjM := adjX`, `adjN := adjY`, `φ`.
5. Its conclusion is the statement, the umbra's shadow structures being `shShadowStructure_weak data`,
   `dshShadowStructure_weak data` by definition (`umbra_weak_shShadow`, `umbra_weak_dshShadow`, `rfl`). Everything
   specific to the weak setting is inside `thm_monoidal_to_umbra_weak`. ∎
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.EndMonoidal
open Cattrace.UmbraOfSymmetricMonoidal

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Theorem 1.1, weak form** (Campbell–Ponto, `thm:main_bzn`, `iterated_traces.tex` lines 122-127, read with the fully
weak Definitions 6.3 and 6.10, lines 963 and 1052, as Stay states them; DAG node `thm_main_bzn_weak`; target of `GOAL.md`,
the human's row of 2026-11-11): "Let `X, Y` be endomorphism 1-cells in a symmetric monoidal bicategory `B` where all
0-cells are 2-dualizable. If `φ : X ⊙ Y → Y ⊙ X` is a 2-morphism and the traces of `φ` with respect to `X` and `Y` are
defined then `tr_X(tr_Y(φ)) = tr_Y(tr_X(φ))`" — for `B` a symmetric monoidal bicategory in the fully weak sense
(`SymmetricMonoidalBicategoryWeak B`: Stay's structure, nothing strict), with 2-dualizability data `data A` chosen for
every 0-cell `A` (Definition 6.16, `TwoDualizableDataWeak`), `X` left dualizable with left dual `*X` (`adjX : Xstar ⊣ X`)
and `Y` right dualizable with right dual `Y*` (`adjY : Y ⊣ Ystar`) in `B(A, A)` (Definition 2.9; "the traces are defined",
as `GOAL.md` reads it), and `φ : X ≫ Y ⟶ Y ≫ X`:

`tr(⟨Y⟩ --tr_X(φ)--> ⟨Y⟩) = tr(⟨⟨X⟩⟩ --tr_Y(φ)--> ⟨⟨X⟩⟩)` in `B(I, I)`,

Theorem 5.5 (`Cattrace.umbra_iteratedTrace_comm`) at the umbra of Theorem 6.18 for weak `B`
(`UmbraOfSymmetricMonoidal.umbra_weak data`, `Cattrace.Paper.MonoidalToUmbraWeak`, node `thm_monoidal_to_umbra_weak`):
`⟨−⟩ = sh data` with Proposition 6.11's `θ` (`shShadowStructure_weak data`), `⟨⟨−⟩⟩ = dsh data` with `θ'` from `△*`
(`dshShadowStructure_weak data`); `tr_X(φ) = (shShadowStructure_weak data).twistedTraceLeft adjX φ`, the twisted trace
with respect to the left dualizable `X` (the left-dual counterpart of Definition 2.14); `tr_Y(φ) = (dshShadowStructure_weak
data).twistedTrace adjY φ`, the twisted trace of Definition 2.14 with respect to `Y`; the outer traces in the symmetric
monoidal category `T = B(I, I)` (`Cattrace.EndMonoidal`, its symmetry `unitEndSymmetricCategoryWeak`) are taken with
respect to Lemma 5.2's dual pairs for the penumbra of the umbra, `(⟨Y⟩, ⟨⟨Y*⟩⟩) = penumbraDualPair (umbra_weak
data).toPenumbra adjY` (`trace`, through the first member) and `(⟨*X⟩, ⟨⟨X⟩⟩) = penumbraDualPair (umbra_weak
data).toPenumbra adjX` (`traceDual`, through the second member), exactly as Theorem 5.5 states them. The quasistrict
`Cattrace.iteratedTrace_comm` word for word, the class read weakly.

Proof (the 5 steps of the DAG node, in the module docstring): `umbra_iteratedTrace_comm (umbra_weak data) adjX adjY φ`;
the umbra's shadow structures are `shShadowStructure_weak data` and `dshShadowStructure_weak data` by definition. -/
theorem iteratedTrace_comm_weak (data : ∀ A : B, TwoDualizableDataWeak A) {A : B} {X Y Xstar Ystar : A ⟶ A}
    (adjX : Xstar ⊣ X) (adjY : Y ⊣ Ystar) (φ : X ≫ Y ⟶ Y ≫ X) :
    (penumbraDualPair (umbra_weak data).toPenumbra adjY).trace
        ((shShadowStructure_weak data).twistedTraceLeft adjX φ) =
      (penumbraDualPair (umbra_weak data).toPenumbra adjX).traceDual
        ((dshShadowStructure_weak data).twistedTrace adjY φ) :=
  umbra_iteratedTrace_comm (umbra_weak data) adjX adjY φ

end Cattrace
