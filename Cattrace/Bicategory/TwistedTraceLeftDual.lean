import Cattrace.Bicategory.Shadow
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The twisted trace with respect to a left dualizable 1-cell

The left-dual counterpart of Definition 2.14 of Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`, line 353: "There is a
corresponding construction for twisted endomorphisms of `N`"; `GOAL.md`: "Definition 2.14 and its
left-dual counterpart"). Its explicit form is the left column of the proof diagram of Theorem 5.5,
Figure 5.6 (`literature/iterated_traces-src/II-main_umbra_diagram.tex`, nodes `D1 → E1 → F1 → G1 → H1`,
the dashed arrow `tr_M(φ) ⊗ id`): `⟨η_M ⊙ id⟩`, `⟨id ⊙ φ⟩`, `θ`, `⟨id ⊙ ε_M⟩`.

Let `B` be a bicategory with a shadow `(⟨−⟩, θ)` valued in a category `T` (Definition 2.12,
`Cattrace.ShadowStructure`), `(M, N)` a dual pair (Definition 2.9) with `M ∈ B(A, B')`,
`N ∈ B(B', A)`, `η : U_A → M ⊙ N` and `ε : N ⊙ M → U_B'`, so that `N` is left dualizable with left dual
`M`, `P ∈ B(A, A)`, `Q ∈ B(B', B')`, and `φ : N ⊙ P → Q ⊙ N` a 2-cell (a twisted endomorphism of `N`).
The twisted trace of `φ` with respect to `N` is the map `tr_N(φ) : ⟨P⟩ → ⟨Q⟩` of `T`

`⟨P⟩ ≅ ⟨U_A ⊙ P⟩ → ⟨(M ⊙ N) ⊙ P⟩ ≅ ⟨M ⊙ (N ⊙ P)⟩ → ⟨M ⊙ (Q ⊙ N)⟩ --θ--> ⟨(Q ⊙ N) ⊙ M⟩ ≅ ⟨Q ⊙ (N ⊙ M)⟩ → ⟨Q ⊙ U_B'⟩ ≅ ⟨Q⟩`,

the paper's composite with the associators of `B` inserted where the typing requires.

## Main definitions

* `Cattrace.ShadowStructure.twistedTraceLeft S adj φ`: the twisted trace above, for a shadow
  structure `S`, the dual pair `adj : M ⊣ N` and the 2-cell `φ : N ≫ P ⟶ Q ≫ N`.

## Conventions

As in `Cattrace.Bicategory.Shadow` and the DAG nodes `mathlib_bicategory`, `def_dual_pair`: `B(R, S)`
is `R ⟶ S`, `M ⊙ N` (first `M`, then `N`) is `M ≫ N`, `U_R` is `𝟙 R`, the associator `a` is `α_`, the
unitors `l`, `r` are `λ_`, `ρ_`, whiskerings `f ⊙ N`, `M ⊙ g` are `f ▷ N`, `M ◁ g`. The dual pair
`(M, N)` with `η : U_A → M ⊙ N`, `ε : N ⊙ M → U_B'` is Mathlib's `adj : M ⊣ N`
(`CategoryTheory.Bicategory.Adjunction M N`, `adj.unit = η`, `adj.counit = ε`): the right dualizable
1-cell `M` is the left adjoint, the left dualizable 1-cell `N` the right adjoint.

Definition 2.14 itself, the twisted trace with respect to the right dualizable `M` of a 2-cell
`φ : P ⊙ M → M ⊙ Q`, is `Cattrace.ShadowStructure.twistedTrace` (module
`Cattrace.Bicategory.TwistedTrace`); this definition is its mirror image. Contracting `N ⊙ M` by `ε`
on the right of `Q` after `θ_{M, Q ⊙ N}`, as here, equals contracting it on the left of `Q` after
`θ_{M ⊙ Q, N}` (the DAG node `lem_shadow_contract_either_side`); the paper's Figure 5.6 uses the form
written here.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace.ShadowStructure

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
  {sh : ∀ R : B, (R ⟶ R) ⥤ T}

/-- The twisted trace `tr_N(φ) : ⟨P⟩ ⟶ ⟨Q⟩` of a 2-cell `φ : N ⊙ P → Q ⊙ N` with respect to the left
dualizable 1-cell `N ∈ B(B', A)`, whose left dual `M ∈ B(A, B')` and duality data `η : U_A → M ⊙ N`,
`ε : N ⊙ M → U_B'` are given by `adj : M ⊣ N` (Definition 2.9); the left-dual counterpart of
Definition 2.14 (Campbell–Ponto, line 353; Figure 5.6, column `D1 → E1 → F1 → G1 → H1`). It is the
composite of the eight maps

1. `⟨l_P⁻¹⟩ : ⟨P⟩ → ⟨U_A ⊙ P⟩`, i.e. `(sh A).map (λ_ P).inv`;
2. `⟨η ⊙ id_P⟩ : ⟨U_A ⊙ P⟩ → ⟨(M ⊙ N) ⊙ P⟩`, i.e. `(sh A).map (adj.unit ▷ P)`;
3. `⟨a_{M,N,P}⟩ : ⟨(M ⊙ N) ⊙ P⟩ → ⟨M ⊙ (N ⊙ P)⟩`, i.e. `(sh A).map (α_ M N P).hom`;
4. `⟨id_M ⊙ φ⟩ : ⟨M ⊙ (N ⊙ P)⟩ → ⟨M ⊙ (Q ⊙ N)⟩`, i.e. `(sh A).map (M ◁ φ)`;
5. `θ_{M, Q ⊙ N} : ⟨M ⊙ (Q ⊙ N)⟩ → ⟨(Q ⊙ N) ⊙ M⟩`, i.e. `(S.θ M (Q ≫ N)).hom`;
6. `⟨a_{Q,N,M}⟩ : ⟨(Q ⊙ N) ⊙ M⟩ → ⟨Q ⊙ (N ⊙ M)⟩`, i.e. `(sh B').map (α_ Q N M).hom`;
7. `⟨id_Q ⊙ ε⟩ : ⟨Q ⊙ (N ⊙ M)⟩ → ⟨Q ⊙ U_B'⟩`, i.e. `(sh B').map (Q ◁ adj.counit)`;
8. `⟨r_Q⟩ : ⟨Q ⊙ U_B'⟩ → ⟨Q⟩`, i.e. `(sh B').map (ρ_ Q).hom`.

Steps 1 and 8 are the isomorphisms `⟨P⟩ ≅ ⟨U_A ⊙ P⟩` and `⟨Q ⊙ U_B'⟩ ≅ ⟨Q⟩` at the ends of the paper's
composite, steps 3 and 6 the associators the paper suppresses. Theorems 5.5 and 1.1 use it with
`A = B'`, `N := X` left dualizable with left dual `M := X*`, `P = Q := Y` and `φ : X ⊙ Y → Y ⊙ X`,
giving `tr_X(φ) : ⟨Y⟩ ⟶ ⟨Y⟩`. -/
def twistedTraceLeft (S : ShadowStructure sh) {A B' : B} {M : A ⟶ B'} {N : B' ⟶ A} (adj : M ⊣ N)
    {P : A ⟶ A} {Q : B' ⟶ B'} (φ : N ≫ P ⟶ Q ≫ N) : (sh A).obj P ⟶ (sh B').obj Q :=
  (sh A).map (λ_ P).inv ≫ (sh A).map (adj.unit ▷ P) ≫ (sh A).map (α_ M N P).hom ≫
    (sh A).map (M ◁ φ) ≫ (S.θ M (Q ≫ N)).hom ≫ (sh B').map (α_ Q N M).hom ≫
    (sh B').map (Q ◁ adj.counit) ≫ (sh B').map (ρ_ Q).hom

end Cattrace.ShadowStructure
