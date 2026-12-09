import Cattrace.Paper.UmbraOfSymmetricMonoidalData
import Cattrace.Paper.PenumbraDualPair
import Cattrace.Monoidal.Trace
import Cattrace.Bicategory.EulerCharacteristic
import Cattrace.Bicategory.TwistedTraceUnit
import Cattrace.Targets.MainTheorem
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Lemma 4.11: the Euler characteristic of a shadow is the trace of the Euler characteristic

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Lemma 4.11 (`thm:lunts_1`),
Section 4 "Applications: generalized Lefschetz theorems", line 634; its proof, lines 638-650. PDF
`literature/1908.07497.pdf`, Section 4. DAG node `thm_lunts_1`; a target of `GOAL.md` (row "Lemma 4.11").

The paper's statement, word for word (lines 634-636):

> **Lemma 4.11.** Let `B` be a symmetric monoidal bicategory where all zero cells are 2-dualizable. If
> `M ∈ B(A, A)` is right dualizable then `χ(⟨M⟩) = tr_{⟨U_A⟩}(⟨U_A⟩ --χ(M)--> ⟨U_A⟩)`.

## The statement in Lean

**Hypotheses**, exactly the paper's. `B` is a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`,
DAG node `def_symmetric_monoidal_bicategory`); every 0-cell is 2-dualizable, with chosen data
`data : ∀ A, TwoDualizableData A` (Definition 6.16, `Cattrace.TwoDualizableData`, node `def_2_dualizable`: the
dual `A*`, `C`, `E`, their adjoints `C*`, `E*` and the adjunctions), the same hypothesis in the same form as
Theorem 6.18 (`Cattrace.umbraOfSymmetricMonoidal`); `A` a 0-cell; `M ∈ B(A, A)` right dualizable, that is a
1-cell `M : A ⟶ A` with a right dual `N : A ⟶ A` and the dual pair `adj : M ⊣ N` of Definition 2.9
(`CategoryTheory.Bicategory.Adjunction M N`, node `def_dual_pair`: coevaluation `adj.unit = η : 𝟙 A ⟶ M ≫ N`,
evaluation `adj.counit = ε : N ≫ M ⟶ 𝟙 A`, the triangle identities), as `Cattrace.umbra_iteratedTrace_comm`
writes "`N` right dualizable" (`adjN : N ⊣ Nstar`). The theorem quantifies over the dual, so it holds for
every choice of `N, η, ε`, which is what the paper asserts.

**The umbra.** By Theorem 6.18 (node `thm_monoidal_to_umbra`) `B` carries the umbra
`umbra data : Umbra B (unitObj B ⟶ unitObj B)` (`Cattrace.UmbraOfSymmetricMonoidal.umbra`,
`Cattrace.Paper.UmbraOfSymmetricMonoidalData`; Definition 5.3, `Cattrace.Umbra`, node `def_umbra`) valued in the
symmetric monoidal category `T = B(I, I)`, the hom-category `unitObj B ⟶ unitObj B` with the monoidal and
symmetric structure of `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory` (scoped instances
`Cattrace.EndMonoidal`, node `def_unit_endomorphism_category`). Its first shadow `⟨−⟩ = (umbra data).sh A =
PenumbraFunctorsB.sh data A`, `⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ b ⊙ E` (Proposition 6.11, built from `(C, E)`), with the
shadow structure `(umbra data).shShadow` (node `def_shadow`); its second shadow `⟨⟨−⟩⟩ = (umbra data).dsh A`
(built from `(E*, C*)`) enters only through the dual pairs of Lemma 5.2. `U_A` is `𝟙 A`; `M ⊙ N` is `M ≫ N`;
composition is diagrammatic, `f ≫ g` = "`f` then `g`"; in `T`, `I` is `𝟙_ T`, `⊗`, `γ = β_` as in Mathlib.

**The two sides**, both morphisms `𝟙_ T ⟶ 𝟙_ T` (the paper's `T(I, I)`, 2-cells `U_I ⇒ U_I` of `B`).

* `χ(M) : ⟨U_A⟩ → ⟨U_A⟩` is the Euler characteristic of Definition 2.13 for the first shadow `⟨−⟩` and the dual
  pair `(M, N)`: `(umbra data).shShadow.eulerChar adj = ⟨η⟩ ; θ_{M,N} ; ⟨ε⟩`
  (`Cattrace.ShadowStructure.eulerChar`, `Cattrace.Bicategory.EulerCharacteristic`, node `def_euler_characteristic`).
* The dual pairs in `T` are those of Lemma 5.2 (`Cattrace.penumbra_dualPair`, node `lem_penumbra_dual`; the
  bundle `Cattrace.penumbraDualPair`, `Cattrace.Paper.PenumbraDualPair`): applied to `(M, N)` it gives the dual
  pair `(⟨M⟩, ⟨⟨N⟩⟩)`, `penumbraDualPair (umbra data).toPenumbra adj`, with coevaluation
  `c_M : I → ⟨M⟩ ⊗ ⟨⟨N⟩⟩` and evaluation `e_M : ⟨⟨N⟩⟩ ⊗ ⟨M⟩ → I`; applied to the dual pair `(U_A, U_A)` of the
  unit, `Bicategory.Adjunction.id A` (`η_U = r_U⁻¹`, `ε_U = r_U`; node `mathlib_identity_adjunction`, the paper's
  "the unit `U_A` is left dualizable", line 638), it gives `(⟨U_A⟩, ⟨⟨U_A⟩⟩)`,
  `penumbraDualPair (umbra data).toPenumbra (Bicategory.Adjunction.id A)`, with `c_U`, `e_U`.
* **Left side** `χ(⟨M⟩)`: the Euler characteristic of the object `⟨M⟩` of `T` with respect to the dual pair
  `(⟨M⟩, ⟨⟨N⟩⟩)`, the trace of its identity (Section 2.1, Ponto–Shulman Definition 2.2; node
  `def_symmetric_monoidal_trace`, `CategoryTheory.ExactPairing.trace`, `Cattrace.Monoidal.Trace`):
  `(penumbraDualPair _ adj).dim`, which is `(penumbraDualPair _ adj).trace (𝟙 ⟨M⟩) = c_M ; (id_{⟨M⟩} ⊗ id) ; γ ; e_M`
  by definition (`ExactPairing.dim` is an abbreviation for the trace of the identity).
* **Right side** `tr_{⟨U_A⟩}(χ(M))`: the trace in `T` of the endomorphism `χ(M)` of `⟨U_A⟩` with respect to the
  dual pair `(⟨U_A⟩, ⟨⟨U_A⟩⟩)`: `(penumbraDualPair _ (Adjunction.id A)).trace (eulerChar adj) =
  c_U ; (χ(M) ⊗ id_{⟨⟨U_A⟩⟩}) ; γ ; e_U`. (The paper's subscript `⟨U_A⟩` names the dualizable object of `T`.)

Nothing is added and nothing dropped: the statement is the node's `statement_reading`, with the dual pairs of
`T` made explicit as the paper's proof uses them (line 639, "by definition the trace of this map is `χ(⟨M⟩)`";
lines 641-649, the trace with respect to `⟨U_A⟩`).

## Why the proof departs from the paper's text (the node's note (1))

The paper applies Theorem 1.1 to the unit isomorphism `i : U_A ⊙ M → M ⊙ U_A` with `X = U_A`, `Y = M`. With
Theorem 1.1 as the library states it (`Cattrace.umbra_iteratedTrace_comm`, Theorem 5.5:
`tr(tr_X(φ) : ⟨Y⟩ → ⟨Y⟩) = tr(tr_Y(φ) : ⟨⟨X⟩⟩ → ⟨⟨X⟩⟩)`), the right side is formed with the **second** shadow
`⟨⟨−⟩⟩`, so the paper's route proves `χ(⟨M⟩) = tr(χ^{⟨⟨−⟩⟩}(M) : ⟨⟨U_A⟩⟩ → ⟨⟨U_A⟩⟩)`, while the statement fixed by
`GOAL.md` has `χ(M) : ⟨U_A⟩ → ⟨U_A⟩` for the first shadow; the two shadows are different functors in general
(for algebras and bimodules, `⟨U_A⟩ = HH(A)` and `⟨⟨U_A⟩⟩` its dual). The proof recorded in the node therefore
applies Theorem 1.1 to the mirror-image unit isomorphism `j : N ⊙ U_A → U_A ⊙ N`, `j = r_N ; l_N⁻¹`, with
`X = N` (left dualizable, left dual `M`) and `Y = U_A`: the first shadow `⟨U_A⟩` then appears on the left, where
the mirror image of the paper's diagram identifies `tr_N(j)` with `χ(M)`, and the right side is
`tr(id_{⟨⟨N⟩⟩}) = χ(⟨M⟩)` by [PS13, 7.4]. Every ingredient is the paper's; only the roles of the two 1-cells in
the application of Theorem 1.1 are exchanged (`HUMAN.md`, question 2, records this; the target does not wait on
it). A target module holds its target theorem and nothing else (`dag/README.md` § Modules).
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open Cattrace.UmbraOfSymmetricMonoidal
open scoped Cattrace.EndMonoidal

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Lemma 4.11** (Campbell–Ponto, `thm:lunts_1`, `iterated_traces.tex` lines 634-636; DAG node `thm_lunts_1`;
target of `GOAL.md`): in a symmetric monoidal bicategory `B` all of whose 0-cells are 2-dualizable (`data`), for a
right dualizable `M ∈ B(A, A)` with right dual `N` (`adj : M ⊣ N`), `χ(⟨M⟩) = tr_{⟨U_A⟩}(⟨U_A⟩ --χ(M)--> ⟨U_A⟩)` in
`T = B(I, I)`: the Euler characteristic of `⟨M⟩` with respect to the dual pair `(⟨M⟩, ⟨⟨N⟩⟩)` of Lemma 5.2
(`dim = trace (𝟙 ⟨M⟩)`) equals the trace, with respect to the dual pair `(⟨U_A⟩, ⟨⟨U_A⟩⟩)` of Lemma 5.2 for the
unit's self-duality `Bicategory.Adjunction.id A`, of the Euler characteristic `χ(M) = ⟨η⟩ ; θ_{M,N} ; ⟨ε⟩` of
Definition 2.13 for the first shadow `⟨−⟩` of the umbra of Theorem 6.18 (`(umbra data).shShadow.eulerChar adj`).

**Proof** (the node's thirteen steps; the mirror route, see the module docstring). Write `U := 𝟙 A`,
`η = adj.unit`, `ε = adj.counit`, `⟨−⟩ = (umbra data).sh A`, `⟨⟨−⟩⟩ = (umbra data).dsh A`, `θ` for both shadow
isomorphisms. (1) `B` carries the umbra `umbra data` (Theorem 6.18, `Cattrace.umbraOfSymmetricMonoidal`); both
`⟨−⟩` and `⟨⟨−⟩⟩` are shadows; `(M, N)` is a dual pair, so `N` is left dualizable with left dual `M`. (2) The unit is
self-dual: `(U, U)` with `η_U = r_U⁻¹`, `ε_U = r_U` (`Bicategory.Adjunction.id A`); all twisted traces with respect
to `U` use this pair. (3) Lemma 5.2 (`penumbraDualPair`) gives the dual pairs `(⟨M⟩, ⟨⟨N⟩⟩)`, with `c_M`, `e_M`,
and `(⟨U⟩, ⟨⟨U⟩⟩)`, with `c_U`, `e_U`, in `T`: those of the statement and of the outer traces below. (4) Apply
Theorem 1.1 (`thm_main_bzn`, `Cattrace.iteratedTrace_comm` in `Cattrace.Targets.MainTheorem`; its umbra form is
`Cattrace.umbra_iteratedTrace_comm`) to the unit isomorphism `j := r_N ; l_N⁻¹ : N ⊙ U → U ⊙ N` with
`X := N` (left dualizable, `adjM := adj : M ⊣ N`), `Y := U` (right dualizable, `adjN := Adjunction.id A`),
`φ := j : X ⊙ Y → Y ⊙ X`: `tr(tr_N(j) : ⟨U⟩ → ⟨U⟩) = tr(tr_U(j) : ⟨⟨N⟩⟩ → ⟨⟨N⟩⟩)`, with
`tr_N(j) = shShadow.twistedTraceLeft adj j` (the first shadow, `P = Q = U`), `tr_U(j) = dshShadow.twistedTrace
(Adjunction.id A) j` (the second shadow, `P = Q = N`), the left outer trace `(penumbraDualPair _ (Adjunction.id A)).trace`
and the right one `(penumbraDualPair _ adj).traceDual`. (5) Right side, inner trace: by [PS13, 7.4]
(`ShadowStructure.twistedTrace_adjunctionId`, node `ps_bicat_7_4`) for `⟨⟨−⟩⟩`, `tr_U(j) = ⟨⟨r_N⁻¹ ; j ; l_N⟩⟩ =
⟨⟨r_N⁻¹ ; r_N ; l_N⁻¹ ; l_N⟩⟩ = ⟨⟨id_N⟩⟩ = id_{⟨⟨N⟩⟩}` (functoriality). (6) Right side, outer trace:
`traceDual (id_{⟨⟨N⟩⟩}) = c_M ; γ ; e_M = trace (id_{⟨M⟩}) = χ(⟨M⟩)` (`ExactPairing.trace`, `traceDual`:
`id ⊗ id = id`). (7) Left side, inner trace, `tr_N(j) = χ(M)`: unfold `twistedTraceLeft` with the associators,
`tr_N(j) = ⟨l_U⁻¹⟩ ; ⟨η ⊙ id_U⟩ ; ⟨a⟩ ; ⟨id_M ⊙ j⟩ ; θ_{M,U⊙N} ; ⟨a⟩ ; ⟨id_U ⊙ ε⟩ ; ⟨r_U⟩`, against
`χ(M) = ⟨η⟩ ; θ_{M,N} ; ⟨ε⟩`, through the diagram with verticals `⟨r_U⟩`, `⟨r_{M⊙N}⟩`, `⟨id_M ⊙ l_N⟩`,
`⟨l_N ⊙ id_M⟩`, `⟨l_U⟩` (the mirror image, `⊙`-order reversed and `l`, `r` exchanged, of the paper's diagram at
lines 641-649); its four squares: (8) `(η ⊙ id_U) ; r_{M⊙N} = r_U ; η` (`rightUnitor_naturality`);
(9) `a ; (id_M ⊙ j) ; (id_M ⊙ l_N) = a ; (id_M ⊙ r_N) = r_{M⊙N}` (`j ; l_N = r_N`, `whiskerLeft_comp`,
`rightUnitor_comp`); (10) `⟨id_M ⊙ l_N⟩ ; θ_{M,N} = θ_{M,U⊙N} ; ⟨l_N ⊙ id_M⟩` (naturality of `θ` in its second
variable, `θ_naturality_right` at `l_N`); (11) `a ; (id_U ⊙ ε) ; l_U = a ; l_{N⊙M} ; ε = (l_N ⊙ id_M) ; ε`
(`leftUnitor_naturality`, `leftUnitor_comp`). (12) Hence `(top row) ; ⟨l_U⟩ = ⟨r_U⟩ ; χ(M)` and, with
`l_U = r_U` (`unitors_equal`) twice and functoriality, `tr_N(j) = ⟨l_U⁻¹⟩ ; ⟨r_U⟩ ; χ(M) = χ(M)`. (13) Combine:
Theorem 1.1 reads `tr(χ(M) : ⟨U⟩ → ⟨U⟩) = χ(⟨M⟩)`, the left trace with respect to `(⟨U⟩, ⟨⟨U⟩⟩)` and `χ(⟨M⟩)` with
respect to `(⟨M⟩, ⟨⟨N⟩⟩)`, which is the statement. ∎ -/
theorem eulerChar_shadow_eq_trace_eulerChar (data : ∀ A : B, TwoDualizableData A) {A : B} {M N : A ⟶ A}
    (adj : M ⊣ N) :
    (penumbraDualPair (umbra data).toPenumbra adj).dim =
      (penumbraDualPair (umbra data).toPenumbra (Bicategory.Adjunction.id A)).trace
        ((umbra data).shShadow.eulerChar adj) := by
  -- Step 4: Theorem 1.1 at `j := r_N ; l_N⁻¹ : N ⊙ U → U ⊙ N`, `X := N` (`adj : M ⊣ N`), `Y := U` (`Adjunction.id A`).
  have key := iteratedTrace_comm data adj (Bicategory.Adjunction.id A)
    ((Bicategory.rightUnitor N).hom ≫ (Bicategory.leftUnitor N).inv)
  -- Step 5: the right inner trace is `⟨⟨r_N⁻¹ ; j ; l_N⟩⟩ = id` ([PS13, 7.4], `twistedTrace_adjunctionId`).
  rw [ShadowStructure.twistedTrace_adjunctionId] at key
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id] at key
  -- Steps 7-12: the left inner trace is `χ(M)`: the two outer parts of `tr_N(j)` are structural
  -- (naturality of the unitors and associator in `η`, `ε`; `l_U = r_U`), and `θ` is natural in `l_N`.
  have h₁ : (Bicategory.leftUnitor (𝟙 A)).inv ≫ Bicategory.whiskerRight adj.unit (𝟙 A) ≫
      (Bicategory.associator M N (𝟙 A)).hom ≫
      Bicategory.whiskerLeft M ((Bicategory.rightUnitor N).hom ≫ (Bicategory.leftUnitor N).inv) =
      adj.unit ≫ Bicategory.whiskerLeft M (Bicategory.leftUnitor N).inv := by
    bicategory
  have h₂ : Bicategory.whiskerRight (Bicategory.leftUnitor N).inv M ≫
      ((Bicategory.associator (𝟙 A) N M).hom ≫ Bicategory.whiskerLeft (𝟙 A) adj.counit ≫
        (Bicategory.rightUnitor (𝟙 A)).hom) = adj.counit := by
    bicategory
  have hL : (shShadowStructure data).twistedTraceLeft adj
      ((Bicategory.rightUnitor N).hom ≫ (Bicategory.leftUnitor N).inv) =
      (umbra data).shShadow.eulerChar adj := by
    simp only [ShadowStructure.twistedTraceLeft, ShadowStructure.eulerChar, ← Functor.map_comp_assoc,
      ← Functor.map_comp]
    rw [h₁, Functor.map_comp, Category.assoc, ShadowStructure.θ_naturality_right_assoc,
      ← Functor.map_comp, h₂]
    rfl
  rw [hL] at key
  -- Step 13: assemble; the trace of the identity through the second member is the dimension.
  rw [key]
  simp [ExactPairing.dim, ExactPairing.trace, ExactPairing.traceDual]

end Cattrace
