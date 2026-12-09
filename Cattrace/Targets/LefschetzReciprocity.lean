import Cattrace.Paper.UmbraOfSymmetricMonoidalData
import Cattrace.Paper.PenumbraDualPair
import Cattrace.Monoidal.Trace
import Cattrace.Bicategory.TwistedTrace
import Cattrace.Bicategory.TwistedTraceLeftDual
import Cattrace.Bicategory.TraceWithDual
import Cattrace.Targets.MainUmbra
import Cattrace.Targets.MonoidalToUmbra

/-!
# Theorem 4.16: Lefschetz reciprocity

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Theorem 4.16 (`thm:mate`,
Section 4.2 "Lefschetz reciprocity", lines 709-713; proof lines 717-721), PDF `literature/1908.07497.pdf`
p. 13. DAG node `thm_mate`; a target of `GOAL.md` (row "Theorem 4.16").

The paper's statement, word for word (lines 709-713):

> **Theorem 4.16.** If `(M, N)` is a dual pair in a monoidal bicategory `B` where all objects are
> 2-dualizable, `Q` is left dualizable and `f : Q ⊙ M → M ⊙ Q` then
> `tr_⟨M⟩(⟨M⟩ --tr_Q(f)--> ⟨M⟩) = tr_⟨Q⟩(⟨Q⟩ --tr_N(f*)--> ⟨Q⟩)`.
>
> Here `f*` is the dual of `f` as in Proposition 2.19.

Its proof (lines 717-721): "By Theorem 1.1, `tr_⟨M⟩(tr_Q(f)) = tr_⟨Q⟩(tr_M(f))`. Proposition 2.19 implies
`tr_⟨Q⟩(tr_M(f)) = tr_⟨Q⟩(tr_N(f*))`."

## The statement in Lean, and its reading

Hypotheses, exactly the node's (`thm_mate`, which fixes the reading of the paper's text as `GOAL.md` does):

* `B` is a **symmetric** monoidal bicategory (`[SymmetricMonoidalBicategory B]`,
  `Cattrace.Bicategory.Monoidal.Symmetric`, Definitions 6.3 and 6.10) in which every 0-cell is 2-dualizable
  with chosen data, `data : ∀ A : B, TwoDualizableData A` (Definition 6.16, condition (3); the same datum as
  Theorem 6.18's target `Cattrace.umbraOfSymmetricMonoidal`). The paper's text says "monoidal bicategory";
  its proof applies Theorem 1.1, which needs symmetry, so the hypothesis is read as symmetric monoidal
  (`GOAL.md`, node note (1)). Quantifying over the chosen data states the theorem for every choice of the
  2-dualizability data, which is what the paper's proof gives (its umbra is built from chosen data).
* The umbra is **the umbra of Theorem 6.18** for that data, `U := UmbraOfSymmetricMonoidal.umbra data :
  Umbra B (I ⟶ I)` (`Cattrace.Paper.UmbraOfSymmetricMonoidalData`), valued in the symmetric monoidal
  category `T = B(I, I)` (`unitObj B ⟶ unitObj B` with the scoped instances `Cattrace.EndMonoidal.endMonoidalCategory`
  and `unitEndSymmetricCategory`, `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`; DAG node
  `def_unit_endomorphism_category`). Its first shadow `⟨−⟩ = U.sh` is the shadow of Proposition 6.11 built from
  `(C, E)` and its second shadow `⟨⟨−⟩⟩ = U.dsh` the one built from `(E*, C*)` (Figure 6.26).
* `A` a 0-cell; `(M, N)` a dual pair of 1-cells of `B(A, A)`: `adj : M ⊣ N`, Mathlib's
  `CategoryTheory.Bicategory.Adjunction M N` (Definition 2.9, DAG node `def_dual_pair`), `adj.unit = η : U_A → M ⊙ N`,
  `adj.counit = ε : N ⊙ M → U_A`; so `M` is right dualizable with right dual `N`, and `N` is left dualizable
  with left dual `M`.
* `Q` left dualizable with a chosen left dual `*Q`: the dual pair `(*Q, Q)`, `adjQ : Qstar ⊣ Q`
  (`adjQ.unit = η_Q : U_A → *Q ⊙ Q`, `adjQ.counit = ε_Q : Q ⊙ *Q → U_A`); `Qstar` is the paper's `*Q` (Lean
  identifiers cannot carry the asterisk). The theorem quantifies over the duality data, as `MainUmbra` does.
* `f : Q ≫ M ⟶ M ≫ Q`, the paper's 2-cell `f : Q ⊙ M → M ⊙ Q`.
* `f* : N ⊙ Q → Q ⊙ N` is the mate of `f` (Definition 2.18, DAG node `def_mate`):
  `f* = (ε ⊙ id_{Q ⊙ N}) ∘ (id_N ⊙ f ⊙ id_N) ∘ (id_{N ⊙ Q} ⊙ η)`, which is Mathlib's
  `CategoryTheory.Bicategory.mateEquiv adj adj f` (both adjunctions `adj`, `g = h = Q`;
  `mateEquiv_apply'` unfolds it to the paper's composite, as `Cattrace.Bicategory.TraceWithDual` records
  for Proposition 2.19).

Both sides are morphisms `𝟙_ T ⟶ 𝟙_ T`, i.e. 2-cells `U_I ⇒ U_I` of `B(I, I)`, the paper's `tr_⟨M⟩(…)`,
`tr_⟨Q⟩(…)`.

* **Left side**, `tr(⟨M⟩ --tr_Q(f)--> ⟨M⟩)`. `tr_Q(f)` is the twisted trace of `f` with respect to the left
  dualizable `Q` (the left-dual counterpart of Definition 2.14, line 353; DAG node `def_twisted_trace_left_dual`),
  formed with the first shadow `⟨−⟩`: `U.shShadow.twistedTraceLeft adjQ f : ⟨M⟩ ⟶ ⟨M⟩`, the composite
  `⟨M⟩ → ⟨U_A ⊙ M⟩ --⟨η_Q ⊙ id⟩--> ⟨*Q ⊙ Q ⊙ M⟩ --⟨id ⊙ f⟩--> ⟨*Q ⊙ M ⊙ Q⟩ --θ--> ⟨M ⊙ Q ⊙ *Q⟩
  --⟨id ⊙ ε_Q⟩--> ⟨M ⊙ U_A⟩ → ⟨M⟩`. The outer `tr` is the trace in `T` (Section 2.1; Ponto–Shulman
  Definition 2.2 with `Q = P = I`; `CategoryTheory.ExactPairing.trace`, `Cattrace.Monoidal.Trace`, DAG node
  `def_symmetric_monoidal_trace`) with respect to the dual pair `(⟨M⟩, ⟨⟨N⟩⟩)` that Lemma 5.2 gives for
  `(M, N)`, `penumbraDualPair U.toPenumbra adj` (`Cattrace.Paper.PenumbraDualPair`, DAG node `lem_penumbra_dual`):
  `e' ∘ γ ∘ (tr_Q(f) ⊗ id) ∘ c'` with `c' : I → ⟨M⟩ ⊗ ⟨⟨N⟩⟩`, `e' : ⟨⟨N⟩⟩ ⊗ ⟨M⟩ → I`.
* **Right side**, `tr(⟨⟨Q⟩⟩ --tr_N(f*)--> ⟨⟨Q⟩⟩)`. **Reading of the shadow.** The paper's Section 4 writes one
  shadow `⟨−⟩` on both sides; its proof applies Theorem 1.1, i.e. Theorem 5.5 for the umbra of Theorem 6.18, and
  Theorem 5.5 forms the trace with respect to the right dualizable 1-cell (here `M`) with the **second** shadow
  `⟨⟨−⟩⟩` of the left dualizable one (here `Q`) and takes its outer trace with Lemma 5.2's dual pair
  `(⟨*Q⟩, ⟨⟨Q⟩⟩)`, while `⟨Q⟩` with the first shadow is not known to be dualizable in `B(I, I)` when `Q` is only
  left dualizable; so the right-hand side is read with `⟨⟨−⟩⟩`, as the node (note (2)) and `thm_main_bzn` read
  Theorem 1.1 (`coord/HUMAN.md`, question of 02:26Z, recommendation (A); the maintainer locks the statement).
  `tr_N(f*)` is the twisted trace of `f*` with respect to the left dualizable `N` (left dual `M`), formed with
  `⟨⟨−⟩⟩` (Proposition 2.19 is applied to that shadow, node note (3)):
  `U.dshShadow.twistedTraceLeft adj (mateEquiv adj adj f) : ⟨⟨Q⟩⟩ ⟶ ⟨⟨Q⟩⟩`, the composite
  `⟨⟨Q⟩⟩ → ⟨⟨U_A ⊙ Q⟩⟩ --⟨⟨η ⊙ id⟩⟩--> ⟨⟨M ⊙ N ⊙ Q⟩⟩ --⟨⟨id ⊙ f*⟩⟩--> ⟨⟨M ⊙ Q ⊙ N⟩⟩ --θ'--> ⟨⟨Q ⊙ N ⊙ M⟩⟩
  --⟨⟨id ⊙ ε⟩⟩--> ⟨⟨Q ⊙ U_A⟩⟩ → ⟨⟨Q⟩⟩`. The outer `tr` is the trace in `T` with respect to the dual pair
  `(⟨*Q⟩, ⟨⟨Q⟩⟩)` of Lemma 5.2 for `(*Q, Q)`, `penumbraDualPair U.toPenumbra adjQ`, of which `⟨⟨Q⟩⟩` is the
  *second* member: `e'' ∘ γ ∘ (id ⊗ tr_N(f*)) ∘ c''` with `c'' : I → ⟨*Q⟩ ⊗ ⟨⟨Q⟩⟩`, `e'' : ⟨⟨Q⟩⟩ ⊗ ⟨*Q⟩ → I`,
  which is `CategoryTheory.ExactPairing.traceDual` verbatim and, by `ExactPairing.traceDual_eq_trace_swap`,
  the trace of `tr_N(f*)` for the dualizable object `⟨⟨Q⟩⟩` with dual `⟨*Q⟩` through the flipped pair
  `(⟨⟨Q⟩⟩, ⟨*Q⟩, γ ∘ c'', e'' ∘ γ)` (`CategoryTheory.exactPairing_swap`, DAG node `mathlib_exact_pairing_swap`) —
  exactly as the right-hand side of Theorem 5.5 (`Cattrace.Targets.MainUmbra`).

Nothing is added or dropped: the two readings above (symmetry; the second shadow on the right) are the node's
and `GOAL.md`'s, and the duality data over which the statement quantifies are the data the paper's traces are
formed from.

## Translation

As in `Cattrace.Targets.MainUmbra`: the paper's `B(A, A)` is `A ⟶ A`, `M ⊙ N` ("first `M`, then `N`") is
`M ≫ N`, `U_A` is `𝟙 A`; `⟨−⟩`, `⟨⟨−⟩⟩` are `U.sh A`, `U.dsh A`; `θ`, `θ'` are `U.shShadow.θ`,
`U.dshShadow.θ`; in `T = B(I, I)`, `I` is `𝟙_ T = 𝟙 (unitObj B)`, `⊗` is `⊙`, `f ⊗ id` is `f ▷ X`, `id ⊗ g` is
`X ◁ g`, and the symmetry `γ` is the Eckmann–Hilton braiding `(β_ X Y).hom`. Composition is diagrammatic.

## Proof (the seven steps of the DAG node)

1. *Setting.* `U` is an umbra on `B` valued in the symmetric monoidal category `T = B(I, I)` (Theorem 6.18,
   `thm_monoidal_to_umbra`; `Cattrace.umbraOfSymmetricMonoidal` and the bundled `UmbraOfSymmetricMonoidal.umbra`),
   so `⟨−⟩` and `⟨⟨−⟩⟩` are shadows on `B` (Definition 2.12).
2. *Dualizability.* `adj : M ⊣ N` makes `M` right dualizable with right dual `N` and `N` left dualizable with
   left dual `M`; `adjQ : Qstar ⊣ Q` makes `Q` left dualizable with left dual `*Q` (Definition 2.9).
3. *The left side is defined*: `tr_Q(f) = U.shShadow.twistedTraceLeft adjQ f : ⟨M⟩ ⟶ ⟨M⟩`; Lemma 5.2 for
   `(M, N)` gives the dual pair `(⟨M⟩, ⟨⟨N⟩⟩)` in `T`, and the outer trace is `ExactPairing.trace` for it.
4. *The right side is defined*: `f* = mateEquiv adj adj f : N ⊙ Q → Q ⊙ N`;
   `tr_N(f*) = U.dshShadow.twistedTraceLeft adj f* : ⟨⟨Q⟩⟩ ⟶ ⟨⟨Q⟩⟩`; Lemma 5.2 for `(*Q, Q)` gives
   `(⟨*Q⟩, ⟨⟨Q⟩⟩)`, and since `T` is symmetric `⟨⟨Q⟩⟩` is dualizable with dual `⟨*Q⟩`
   (`exactPairing_swap`), its trace being `ExactPairing.traceDual` (`traceDual_eq_trace_swap`, using
   `γ ∘ γ = id` and the naturality of `γ`).
5. *Theorem 1.1* (the paper's first sentence), i.e. Theorem 5.5 for `U` (`Cattrace.umbra_iteratedTrace_comm U`
   with `(M, N, *M, N*) := (Q, M, *Q, N)`, `φ := f : Q ⊙ M → M ⊙ Q`): `tr(tr_Q(f) : ⟨M⟩ → ⟨M⟩) =
   tr(tr_M(f) : ⟨⟨Q⟩⟩ → ⟨⟨Q⟩⟩)`, where `tr_M(f) = U.dshShadow.twistedTrace adj f` is the twisted trace of
   Definition 2.14 with respect to the right dualizable `M`, formed with `⟨⟨−⟩⟩`, and the outer traces are those of
   steps 3 and 4.
6. *Proposition 2.19* (the paper's second sentence; `Cattrace.ShadowStructure.twistedTrace_eq_twistedTraceLeft_mate
   U.dshShadow adj f`, `Cattrace.Bicategory.TraceWithDual`, [PS13, Proposition 7.6]) for the shadow `⟨⟨−⟩⟩`:
   `tr_M(f) = tr_N(f*)` as morphisms `⟨⟨Q⟩⟩ → ⟨⟨Q⟩⟩`.
7. *Conclusion.* The trace in `T` for a fixed dual pair is a function of the endomorphism, so step 6 substituted
   into the right side of step 5 gives `tr(tr_Q(f)) = tr(tr_N(f*))`. In Lean the proof is exactly the two rewrites
   `rw [umbra_iteratedTrace_comm, ShadowStructure.twistedTrace_eq_twistedTraceLeft_mate]`; the theorem therefore
   rests on whatever `sorry` the statements of Theorem 5.5, Proposition 2.19 and the umbra of Theorem 6.18 still
   carry, and on nothing else.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.EndMonoidal

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Theorem 4.16, Lefschetz reciprocity** (Campbell–Ponto, `thm:mate`, `iterated_traces.tex` lines 709-713;
DAG node `thm_mate`; target of `GOAL.md`): in a symmetric monoidal bicategory `B` with chosen 2-dualizability
data `data` for every 0-cell, for the umbra `U = UmbraOfSymmetricMonoidal.umbra data` of Theorem 6.18, a 0-cell
`A`, a dual pair `(M, N)` (`adj : M ⊣ N`), `Q` left dualizable with left dual `*Q` (`adjQ : Qstar ⊣ Q`), all in
`B(A, A)`, and a 2-cell `f : Q ⊙ M → M ⊙ Q`,

`tr(⟨M⟩ --tr_Q(f)--> ⟨M⟩) = tr(⟨⟨Q⟩⟩ --tr_N(f*)--> ⟨⟨Q⟩⟩)` in `B(I, I)`,

where `f* = mateEquiv adj adj f : N ⊙ Q → Q ⊙ N` is the mate of `f` (Definition 2.18),
`tr_Q(f) = U.shShadow.twistedTraceLeft adjQ f` the twisted trace with respect to the left dualizable `Q`
formed with the first shadow `⟨−⟩`, `tr_N(f*) = U.dshShadow.twistedTraceLeft adj f*` the twisted trace with
respect to the left dualizable `N` formed with the second shadow `⟨⟨−⟩⟩`, and the outer traces are the traces
in `B(I, I)` with respect to Lemma 5.2's dual pairs `(⟨M⟩, ⟨⟨N⟩⟩)` (`penumbraDualPair U.toPenumbra adj`, `trace`)
and `(⟨*Q⟩, ⟨⟨Q⟩⟩)` (`penumbraDualPair U.toPenumbra adjQ`, `traceDual`, the trace through the second member).
The right-hand side is read with the second shadow `⟨⟨−⟩⟩`, as Theorem 1.1 (Theorem 5.5 for this umbra) gives
it; the paper's text writes `⟨−⟩` on both sides (see the module docstring).

**Proof**: Theorem 5.5 for `U` with `(M, N) := (Q, M)` (`umbra_iteratedTrace_comm`) gives
`tr(tr_Q(f)) = tr(tr_M(f))` with `tr_M(f) = U.dshShadow.twistedTrace adj f`, and Proposition 2.19 for `⟨⟨−⟩⟩`
(`ShadowStructure.twistedTrace_eq_twistedTraceLeft_mate`) gives `tr_M(f) = tr_N(f*)` (the seven steps of the
module docstring); no `sorry` of its own. -/
theorem lefschetzReciprocity (data : ∀ A : B, TwoDualizableData A) {A : B} {M N Q Qstar : A ⟶ A}
    (adj : M ⊣ N) (adjQ : Qstar ⊣ Q) (f : Q ≫ M ⟶ M ≫ Q) :
    (penumbraDualPair (UmbraOfSymmetricMonoidal.umbra data).toPenumbra adj).trace
        ((UmbraOfSymmetricMonoidal.umbra data).shShadow.twistedTraceLeft adjQ f) =
      (penumbraDualPair (UmbraOfSymmetricMonoidal.umbra data).toPenumbra adjQ).traceDual
        ((UmbraOfSymmetricMonoidal.umbra data).dshShadow.twistedTraceLeft adj (mateEquiv adj adj f)) := by
  -- step 5: Theorem 5.5 for the umbra of Theorem 6.18 at (M, N) := (Q, M); step 6: Proposition 2.19 for ⟨⟨−⟩⟩
  rw [umbra_iteratedTrace_comm, ShadowStructure.twistedTrace_eq_twistedTraceLeft_mate]

end Cattrace
