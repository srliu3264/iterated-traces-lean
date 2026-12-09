import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Cattrace.Bicategory.Shadow

/-!
# Twisted traces

The *twisted trace* of a 2-cell `φ : P ⊙ M → M ⊙ Q` with respect to a right dualizable 1-cell `M`,
in a bicategory `B` with a shadow `⟨−⟩` valued in a category `T` (Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems*, Definition 2.14, `defn:twisted_trace`,
`literature/iterated_traces-src/iterated_traces.tex` lines 344-350; it is the trace of
Ponto–Shulman, *Shadows and traces in bicategories*, the Definition at
`literature/ponto-shulman-shadows-traces-bicategories/src/traces_bicat.tex` lines 1378-1387, of a
2-cell `f : Q ⊙ M → M ⊙ P` there).

Let `M ∈ B(A, B')` be right dualizable with right dual `N ∈ B(B', A)`: `(M, N)` is a dual pair with
`η : U_A → M ⊙ N` and `ε : N ⊙ M → U_B'` (Definition 2.9), which is Mathlib's
`CategoryTheory.Bicategory.Adjunction M N`, notation `M ⊣ N`, with `η = adj.unit` and
`ε = adj.counit` (DAG node `def_dual_pair`). Let `P ∈ B(A, A)`, `Q ∈ B(B', B')` and
`φ : P ⊙ M → M ⊙ Q`. The twisted trace of `φ` is the composite

`⟨P⟩ ≅ ⟨P ⊙ U_A⟩ → ⟨P ⊙ M ⊙ N⟩ → ⟨M ⊙ Q ⊙ N⟩ ≅ ⟨N ⊙ M ⊙ Q⟩ → ⟨U_B' ⊙ Q⟩ ≅ ⟨Q⟩`

of `⟨r_P⁻¹⟩`, `⟨P ◁ η⟩`, `⟨φ ▷ N⟩`, `θ_{M ⊙ Q, N}`, `⟨ε ▷ Q⟩` and `⟨l_Q⟩`, with the associators of
`B`, which the paper suppresses, inserted where the typing requires; their exact places are in the
docstring of `Cattrace.ShadowStructure.twistedTrace`.

Notation as in `Cattrace.Bicategory.Shadow`: `B(R, S)` is `R ⟶ S`, `M ⊙ N` is `M ≫ N`, `U_A` is
`𝟙 A`, the associator `a` is `α_`, the unitors `l`, `r` are `λ_`, `ρ_`, and `P ◁ η`, `φ ▷ N` are the
whiskerings `id_P ⊙ η`, `φ ⊙ id_N`.

## Main definitions

* `Cattrace.ShadowStructure.twistedTrace S adj φ`: the twisted trace `tr_M(φ) : ⟨P⟩ → ⟨Q⟩` for a
  shadow structure `S` on the functors `sh`, so that it applies to each of the two shadows of an
  umbra (Definition 5.3).
* `Cattrace.Shadow.twistedTrace`: the same for a bundled shadow.

The counterpart with respect to a left dualizable 1-cell (the paper's line 353, "a corresponding
construction for twisted endomorphisms of `N`") is `Cattrace.ShadowStructure.twistedTraceLeft` in
`Cattrace.Bicategory.TwistedTraceLeftDual` (node `def_twisted_trace_left_dual`).
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
  {sh : ∀ R : B, (R ⟶ R) ⥤ T}

namespace ShadowStructure

/-- The twisted trace `tr_M(φ) : ⟨P⟩ → ⟨Q⟩` of a 2-cell `φ : P ⊙ M → M ⊙ Q` with respect to the
right dualizable 1-cell `M ∈ B(A, B')`, with right dual `N ∈ B(B', A)` given by `adj : M ⊣ N`
(`η = adj.unit : U_A → M ⊙ N`, `ε = adj.counit : N ⊙ M → U_B'`), for the shadow structure `S` on
the functors `sh` (Definition 2.14 of Campbell–Ponto, `iterated_traces.tex` lines 344-350). It is
the paper's composite with the associators of `B` made explicit:

`⟨P⟩ --⟨r_P⁻¹⟩--> ⟨P ⊙ U_A⟩ --⟨P ◁ η⟩--> ⟨P ⊙ (M ⊙ N)⟩ --⟨a⁻¹_{P,M,N}⟩--> ⟨(P ⊙ M) ⊙ N⟩
--⟨φ ▷ N⟩--> ⟨(M ⊙ Q) ⊙ N⟩ --θ_{M ⊙ Q, N}--> ⟨N ⊙ (M ⊙ Q)⟩ --⟨a⁻¹_{N,M,Q}⟩--> ⟨(N ⊙ M) ⊙ Q⟩
--⟨ε ▷ Q⟩--> ⟨U_B' ⊙ Q⟩ --⟨l_Q⟩--> ⟨Q⟩`,

where `a_{X,Y,Z} : (X ⊙ Y) ⊙ Z → X ⊙ (Y ⊙ Z)` is the associator `α_ X Y Z` of `B`,
`r_P : P ⊙ U_A → P` and `l_Q : U_B' ⊙ Q → Q` are the unitors `ρ_ P` and `λ_ Q`, and `⟨−⟩` is the
functor `sh A : B(A, A) → T` on the first four arrows and `sh B' : B(B', B') → T` on the last three.
The shadow isomorphism is `θ_{M ⊙ Q, N}` (first variable `M ⊙ Q ∈ B(A, B')`, second `N`), as in the
paper and in Ponto–Shulman. -/
def twistedTrace (S : ShadowStructure sh) {A B' : B} {M : A ⟶ B'} {N : B' ⟶ A} (adj : M ⊣ N)
    {P : A ⟶ A} {Q : B' ⟶ B'} (φ : P ≫ M ⟶ M ≫ Q) : (sh A).obj P ⟶ (sh B').obj Q :=
  (sh A).map (ρ_ P).inv ≫ (sh A).map (P ◁ adj.unit) ≫ (sh A).map (α_ P M N).inv ≫
    (sh A).map (φ ▷ N) ≫ (S.θ (M ≫ Q) N).hom ≫ (sh B').map (α_ N M Q).inv ≫
    (sh B').map (adj.counit ▷ Q) ≫ (sh B').map (λ_ Q).hom

end ShadowStructure

/-- The twisted trace `tr_M(φ) : ⟨P⟩ → ⟨Q⟩` of `φ : P ⊙ M → M ⊙ Q` with respect to `M ⊣ N` for a
bundled shadow `S` (Definition 2.14): `Cattrace.ShadowStructure.twistedTrace` for `S.str`. -/
abbrev Shadow.twistedTrace (S : Shadow B T) {A B' : B} {M : A ⟶ B'} {N : B' ⟶ A} (adj : M ⊣ N)
    {P : A ⟶ A} {Q : B' ⟶ B'} (φ : P ≫ M ⟶ M ≫ Q) : (S.sh A).obj P ⟶ (S.sh B').obj Q :=
  S.str.twistedTrace adj φ

end Cattrace
