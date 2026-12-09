import Cattrace.Targets.MainUmbra
import Cattrace.Paper.UmbraOfSymmetricMonoidalData

/-!
# Theorem 1.1: the two iterated traces agree in a symmetric monoidal bicategory with 2-dualizable 0-cells

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Theorem 1.1 (`thm:main_bzn`),
Section 1 "Introduction", lines 122-127, stated with the reference "[Theorems 5.5, 6.18]" and proved by them:
Section 5, line 770 ("It follows from Theorem 5.5 in this section and Theorem 6.18 in the next section"),
Section 6, lines 957-958 and 1212 ("complete the proof of Theorem 1.1"). DAG node `thm_main_bzn`; a target of
`GOAL.md` (row "Theorem 1.1 (`thm:main_bzn`)": "In a symmetric monoidal bicategory with all 0-cells
2-dualizable, for endomorphism 1-cells `X` (left dualizable) and `Y` (right dualizable) of a 0-cell and a
2-cell `φ : X ⊙ Y → Y ⊙ X`, the two iterated traces agree, `tr(tr_X(φ)) = tr(tr_Y(φ))` in `B(I, I)`:
Theorem 5.5 for the umbra of Theorem 6.18").

The paper's statement, word for word (lines 123-126):

> **Theorem 1.1.** Let `X, Y` be endomorphism 1-cells in a symmetric monoidal bicategory `B` where all
> 0-cells are 2-dualizable (Definition 6.16). If `φ : X ⊙ Y → Y ⊙ X` is a 2-morphism and the traces of `φ`
> with respect to `X` and `Y` are defined then `tr_X(tr_Y(φ)) = tr_Y(tr_X(φ))`.

## The statement in Lean

Hypotheses, exactly the paper's as `GOAL.md` reads them. `B` is a symmetric monoidal bicategory
(`Cattrace.SymmetricMonoidalBicategory`, Definitions 6.3 and 6.10); "all 0-cells are 2-dualizable" is
2-dualizability data `data A : TwoDualizableData A` for every 0-cell `A` (Definition 6.16, condition (3), as in
`Cattrace.Targets.MonoidalToUmbra`); `X, Y : A ⟶ A` are endomorphism 1-cells of a 0-cell `A`; "the traces of `φ`
with respect to `X` and `Y` are defined" is, as `GOAL.md` and the DAG node read it and as Theorem 5.5 needs,
`X` left dualizable and `Y` right dualizable in `B(A, A)` (Definition 2.9, Mathlib's `Bicategory.Adjunction`,
DAG node `def_dual_pair`): a left dual `*X` with `adjX : Xstar ⊣ X` (`η_X : U_A → *X ⊙ X`,
`ε_X : X ⊙ *X → U_A`) and a right dual `Y*` with `adjY : Y ⊣ Ystar` (`η_Y : U_A → Y ⊙ Y*`,
`ε_Y : Y* ⊙ Y → U_A`), the duality data from which the traces are formed, quantified as in Theorem 5.5
(`Cattrace.umbra_iteratedTrace_comm`, `Cattrace.Targets.MainUmbra`); `φ : X ≫ Y ⟶ Y ≫ X` is the 2-morphism
`φ : X ⊙ Y → Y ⊙ X`.

Conclusion: Theorem 5.5 at the umbra of Theorem 6.18. The shadows are those of that umbra
(`UmbraOfSymmetricMonoidal.umbra data`, `Cattrace.Paper.UmbraOfSymmetricMonoidalData`): `⟨−⟩ = sh data`,
`⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E`, with the shadow structure `shShadowStructure data` (Proposition 6.11's
`θ`), and `⟨⟨−⟩⟩ = dsh data`, `⟨⟨M⟩⟩ = E* ⊙ b_{A*,A} ⊙ (M ⊗ U_{A*}) ⊙ C*`, with `dshShadowStructure data` (`θ'`
from `△*`). The paper's `tr_Y(tr_X(φ))` is the trace in `T = B(I, I)` of the twisted trace of `φ` with respect
to the left dualizable `X`, `tr_X(φ) : ⟨Y⟩ → ⟨Y⟩` (the left-dual counterpart of Definition 2.14, line 353,
`(shShadowStructure data).twistedTraceLeft adjX φ`, DAG node `def_twisted_trace_left_dual`), taken with respect to
Lemma 5.2's dual pair `(⟨Y⟩, ⟨⟨Y*⟩⟩)` for `(Y, Y*)` (`penumbraDualPair (umbra data).toPenumbra adjY`,
`Cattrace.Paper.PenumbraDualPair`, DAG node `lem_penumbra_dual`; `ExactPairing.trace`, DAG node
`def_symmetric_monoidal_trace`); the paper's `tr_X(tr_Y(φ))` is the trace of the twisted trace of `φ` with
respect to the right dualizable `Y`, `tr_Y(φ) : ⟨⟨X⟩⟩ → ⟨⟨X⟩⟩` (Definition 2.14,
`(dshShadowStructure data).twistedTrace adjY φ`, DAG node `def_twisted_trace`), taken with respect to Lemma 5.2's
dual pair `(⟨*X⟩, ⟨⟨X⟩⟩)` for `(*X, X)` (`penumbraDualPair (umbra data).toPenumbra adjX`), of which `⟨⟨X⟩⟩` is the
second member: `ExactPairing.traceDual` (see `Cattrace.Targets.MainUmbra` for why). Both sides are 2-cells
`U_I ⇒ U_I` of `B`, the paper's "in `B(I, I)`" (DAG node step 1). The statement is Theorem 5.5's, verbatim, with
`U := umbra data`, `M := X`, `N := Y`, and the two shadow structures and the penumbra of the umbra named;
nothing folded there is unfolded here.

## Translation

As in `Cattrace.Targets.MainUmbra` and `Cattrace.Paper.UmbraOfSymmetricMonoidalData`: `B(A, A)` is `A ⟶ A`,
`M ⊙ N` is `M ≫ N`, `U_A` is `𝟙 A`, `I` is `unitObj B`; `T = B(I, I)` carries the symmetric monoidal structure
`Cattrace.EndMonoidal` (product `≫`, unit `𝟙 I`, symmetry `β_`); `Xstar`, `Ystar` are the paper's `*X`, `Y*`.

## Proof (DAG node `thm_main_bzn`, 5 steps)

1. Theorem 6.18 (`Cattrace.umbraOfSymmetricMonoidal`): `B` carries the umbra `umbra data` valued in `T = B(I, I)`,
   whose two shadows are `⟨−⟩` with `θ` and `⟨⟨−⟩⟩` with `θ'`.
2. The duality data `adjX`, `adjY` define the twisted traces `tr_X(φ) : ⟨Y⟩ → ⟨Y⟩` and `tr_Y(φ) : ⟨⟨X⟩⟩ → ⟨⟨X⟩⟩`.
3. Lemma 5.2 at the penumbra of `umbra data` gives the dual pairs `(⟨Y⟩, ⟨⟨Y*⟩⟩)` and `(⟨*X⟩, ⟨⟨X⟩⟩)` in `T`, with
   respect to which the outer traces are taken.
4. Theorem 5.5 (`Cattrace.umbra_iteratedTrace_comm`) at `umbra data`, `M := X`, `N := Y`, `adjM := adjX`,
   `adjN := adjY`, `φ`.
5. Its conclusion is the statement, the umbra's shadow structures being `shShadowStructure data`,
   `dshShadowStructure data` by definition (`umbra_shShadow`, `umbra_dshShadow`, `rfl`). ∎
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.EndMonoidal
open Cattrace.UmbraOfSymmetricMonoidal

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Theorem 1.1** (Campbell–Ponto, `thm:main_bzn`, `iterated_traces.tex` lines 122-127; DAG node `thm_main_bzn`;
target of `GOAL.md`): "Let `X, Y` be endomorphism 1-cells in a symmetric monoidal bicategory `B` where all 0-cells
are 2-dualizable. If `φ : X ⊙ Y → Y ⊙ X` is a 2-morphism and the traces of `φ` with respect to `X` and `Y` are
defined then `tr_X(tr_Y(φ)) = tr_Y(tr_X(φ))`" — with 2-dualizability data `data A` chosen for every 0-cell `A`
(Definition 6.16), `X` left dualizable with left dual `*X` (`adjX : Xstar ⊣ X`) and `Y` right dualizable with right
dual `Y*` (`adjY : Y ⊣ Ystar`) in `B(A, A)` (Definition 2.9; "the traces are defined", as `GOAL.md` reads it), and
`φ : X ≫ Y ⟶ Y ≫ X`:

`tr(⟨Y⟩ --tr_X(φ)--> ⟨Y⟩) = tr(⟨⟨X⟩⟩ --tr_Y(φ)--> ⟨⟨X⟩⟩)` in `B(I, I)`,

Theorem 5.5 (`Cattrace.umbra_iteratedTrace_comm`) at the umbra of Theorem 6.18 (`UmbraOfSymmetricMonoidal.umbra data`,
`Cattrace.umbraOfSymmetricMonoidal`): `⟨−⟩ = sh data` with Proposition 6.11's `θ` (`shShadowStructure data`),
`⟨⟨−⟩⟩ = dsh data` with `θ'` from `△*` (`dshShadowStructure data`); `tr_X(φ) = (shShadowStructure data).twistedTraceLeft
adjX φ`, the twisted trace with respect to the left dualizable `X` (the left-dual counterpart of Definition 2.14);
`tr_Y(φ) = (dshShadowStructure data).twistedTrace adjY φ`, the twisted trace of Definition 2.14 with respect to `Y`;
the outer traces in the symmetric monoidal category `T = B(I, I)` (`Cattrace.EndMonoidal`) are taken with respect to
Lemma 5.2's dual pairs for the penumbra of the umbra, `(⟨Y⟩, ⟨⟨Y*⟩⟩) = penumbraDualPair (umbra data).toPenumbra adjY`
(`trace`, through the first member) and `(⟨*X⟩, ⟨⟨X⟩⟩) = penumbraDualPair (umbra data).toPenumbra adjX` (`traceDual`,
through the second member), exactly as Theorem 5.5 states them.

Proof (the 5 steps of the DAG node, in the module docstring): `umbra_iteratedTrace_comm (umbra data) adjX adjY φ`;
the umbra's shadow structures are `shShadowStructure data` and `dshShadowStructure data` by definition. -/
theorem iteratedTrace_comm (data : ∀ A : B, TwoDualizableData A) {A : B} {X Y Xstar Ystar : A ⟶ A}
    (adjX : Xstar ⊣ X) (adjY : Y ⊣ Ystar) (φ : X ≫ Y ⟶ Y ≫ X) :
    (penumbraDualPair (umbra data).toPenumbra adjY).trace
        ((shShadowStructure data).twistedTraceLeft adjX φ) =
      (penumbraDualPair (umbra data).toPenumbra adjX).traceDual
        ((dshShadowStructure data).twistedTrace adjY φ) :=
  umbra_iteratedTrace_comm (umbra data) adjX adjY φ

end Cattrace
