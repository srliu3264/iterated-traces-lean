import Cattrace.Bicategory.Shadow
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The Euler characteristic of a dualizable 1-cell

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Definition 2.13 (unlabeled),
Section 2.2, lines 335-340: "The Euler characteristic of a (right) dualizable 1-cell `M ∈ B(A, B)` is
the map `⟨U_A⟩ → ⟨M ⊙ N⟩ ≅ ⟨N ⊙ M⟩ → ⟨U_B⟩`", for a bicategory `B` with a shadow `⟨−⟩` valued in a
category `T` (Definition 2.12, `Cattrace.ShadowStructure`) and a dual pair `(M, N)` with coevaluation
`η : U_A → M ⊙ N` and evaluation `ε : N ⊙ M → U_B` (Definition 2.9, `CategoryTheory.Bicategory.Adjunction`).
The three maps are `⟨η⟩`, the shadow isomorphism `θ_{M,N}`, and `⟨ε⟩`. DAG node `def_euler_characteristic`.
In Ponto–Shulman, *Shadows and traces in bicategories* (`traces_bicat.tex` lines 1378-1400), it is the
bicategorical trace of the identity 2-cell of `M`, with `Q = U_A` and `P = U_B`.

## Main definitions

* `Cattrace.ShadowStructure.eulerChar S adj`: the Euler characteristic `χ(M)` of the 1-cell `M` with
  respect to the shadow structure `S` on the functors `sh` and the dual pair `adj : M ⊣ N`, the
  composite `(sh A).map adj.unit ≫ (S.θ M N).hom ≫ (sh B').map adj.counit`, an arrow
  `(sh A).obj (𝟙 A) ⟶ (sh B').obj (𝟙 B')` of `T`.

The edge case of the DAG node, that `χ(U_A)` is the identity for the dual pair `(U_A, U_A)` of
`Bicategory.Adjunction.id A`, is `Cattrace.ShadowStructure.eulerChar_id` in the module
`Cattrace.Bicategory.EulerCharacteristicUnit` (DAG node `lem_euler_char_unit`).

## Translation

As in `Cattrace.Bicategory.Shadow`: the paper's `B(A, B')` is `A ⟶ B'`, `M ⊙ N` (first `M`, then `N`)
is `M ≫ N`, `U_A` is `𝟙 A`, the unitors `l`, `r` are `λ_`, `ρ_`, and composition in `T` is written in
diagrammatic order, `f ≫ g` = "`f` then `g`", as the paper's composite reads along its arrows. The
paper's dual pair `(M, N)`, `M` right dualizable with right dual `N` (Definition 2.9), is Mathlib's
`Bicategory.Adjunction M N` with `unit = η : 𝟙 A ⟶ M ≫ N` and `counit = ε : N ≫ M ⟶ 𝟙 B'`: the right
dualizable 1-cell is the left adjoint (DAG node `def_dual_pair`).

## Design

* The shadow is taken unbundled, as a `ShadowStructure S` on a given family of functors `sh`, which
  is the primary notion of `Cattrace.Bicategory.Shadow`: Lemma 4.11 of the paper (`thm_lunts_1`) forms
  `χ(M)` for the first shadow `⟨−⟩` of an umbra (Definition 5.3), which is a shadow structure on one of
  the four functors of a penumbra. For a bundled `Sh : Cattrace.Shadow B T`, write `Sh.str.eulerChar adj`.
* The dual pair is an explicit argument `adj : Bicategory.Adjunction M N`, as `Cattrace.Monoidal.Trace`
  takes its `ExactPairing`: the paper takes `χ(M)` "with respect to" chosen duality data, and
  Ponto–Shulman note (line 1398) that the result does not depend on the choice of `N`, `η`, `ε`; that
  independence is a theorem about this definition, not part of it. Likewise the paper's Example 2.15
  (lines 356-358), that `χ(M)` is the twisted trace of the unit isomorphism `U_A ⊙ M → M ⊙ U_B'`, is a
  statement about this definition.
* Not to be confused with `CategoryTheory.ExactPairing.dim` (`Cattrace.Monoidal.Trace`), the Euler
  characteristic of a dualizable object of a symmetric monoidal category, which Lemma 4.11 writes
  `χ(⟨M⟩)`; this module's `χ(M)` is an endomorphism of `⟨U_A⟩` when `M ∈ B(A, A)`.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace

namespace ShadowStructure

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
  {sh : ∀ R : B, (R ⟶ R) ⥤ T}

/-- The **Euler characteristic** `χ(M)` of a right dualizable 1-cell `M ∈ B(A, B')` with respect to
the shadow structure `S` on the functors `sh = ⟨−⟩` and the dual pair `adj : M ⊣ N`, with
coevaluation `η = adj.unit : U_A → M ⊙ N` and evaluation `ε = adj.counit : N ⊙ M → U_B'`
(Campbell–Ponto, Definition 2.13, `iterated_traces.tex` lines 335-340; DAG node
`def_euler_characteristic`): the composite
`⟨U_A⟩ --⟨η⟩--> ⟨M ⊙ N⟩ --θ_{M,N}--> ⟨N ⊙ M⟩ --⟨ε⟩--> ⟨U_B'⟩` in `T`, read in diagrammatic order.

For an endomorphism 1-cell `M ∈ B(A, A)` it is an endomorphism of `⟨U_A⟩`, the shadow of the unit
(Lemma 4.11, with the first shadow of the umbra). It depends on the chosen dual pair only in
appearance (Ponto–Shulman, `traces_bicat.tex` line 1398); for the dual pair `(U_A, U_A)` of
`Bicategory.Adjunction.id A` it is the identity (`eulerChar_id`, in
`Cattrace.Bicategory.EulerCharacteristicUnit`). -/
def eulerChar (S : ShadowStructure sh) {A B' : B} {M : A ⟶ B'} {N : B' ⟶ A}
    (adj : Bicategory.Adjunction M N) : (sh A).obj (𝟙 A) ⟶ (sh B').obj (𝟙 B') :=
  (sh A).map adj.unit ≫ (S.θ M N).hom ≫ (sh B').map adj.counit

end ShadowStructure

end Cattrace
