import Cattrace.Bicategory.TwistedTrace
import Cattrace.Bicategory.TwistedTraceLeftDual
import Cattrace.Bicategory.ShadowContract
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The trace of a mate

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Proposition 2.19
(`trace_with_dual`, lines 394-397): "Let `f : P ⊙ M → M ⊙ Q` be a twisted endomorphism where `M` is
right dualizable. Then `tr(f) = tr(f*)`", cited from Ponto–Shulman, *Shadows and traces in
bicategories*, Proposition 7.6 (`thm:tr-dual`,
`literature/ponto-shulman-shadows-traces-bicategories/src/traces_bicat.tex` lines 1968-1971, in their
letters `f : Q ⊙ M → M ⊙ P`), whose proof is the string diagram of Figure `fig:trmate`, "The trace of a
mate" (lines 1975-2021; PDF p. 25). DAG node `prop_trace_with_dual`.

Here `tr(f) = tr_M(f)` is the twisted trace of `f` with respect to the right dualizable `M`
(Definition 2.14, `Cattrace.ShadowStructure.twistedTrace`), `f* : N ⊙ P → Q ⊙ N` is the mate of `f`
(Definition 2.18, Mathlib's `CategoryTheory.Bicategory.mateEquiv adj adj f`, DAG node `def_mate`), and
`tr(f*) = tr_N(f*)` is the twisted trace of `f*` with respect to the left dualizable `N`, whose left
dual is `M` (the paper's line 353, `Cattrace.ShadowStructure.twistedTraceLeft`). Both traces are formed
with the same shadow and the same duality data `η = adj.unit`, `ε = adj.counit`.

## Main statement

* `Cattrace.ShadowStructure.twistedTrace_eq_twistedTraceLeft_mate`:
  `S.twistedTrace adj f = S.twistedTraceLeft adj (mateEquiv adj adj f)`, as morphisms
  `(sh A).obj P ⟶ (sh B').obj Q` of `T`, proved along the six steps of the DAG node (its docstring):
  the mate against the coevaluation (`mate_unit_pasting`, step 3, Mathlib's `mateEquiv_eq_iff`), the
  functoriality of `⟨−⟩` (step 4) and the contraction of `N ⊙ M` on either side of `Q`
  (`contract_either_side`, step 5, `Cattrace.Bicategory.ShadowContract`).
* `Cattrace.ShadowStructure.mate_unit_pasting`: step 3 as a 2-cell identity of `B(A, A)`,
  `l_P⁻¹ ; (η ▷ P) ; a ; (M ◁ f*) ; a⁻¹ = r_P⁻¹ ; (P ◁ η) ; a⁻¹ ; (f ▷ N)` (DAG node `mathlib_mate_unit_pasting`).

## Conventions

As in `Cattrace.Bicategory.Shadow`, `TwistedTrace` and `TwistedTraceLeftDual`: `B(R, S)` is `R ⟶ S`,
`M ⊙ N` (first `M`, then `N`) is `M ≫ N`, `U_R` is `𝟙 R`, the associator `a` is `α_`, the unitors
`l`, `r` are `λ_`, `ρ_`, whiskerings are `◁`, `▷`, and composition is diagrammatic, `f ≫ g` = "`f` then
`g`". The dual pair `(M, N)` with `η : U_A → M ⊙ N`, `ε : N ⊙ M → U_B'` is `adj : M ⊣ N`
(`CategoryTheory.Bicategory.Adjunction M N`); the right dualizable 1-cell `M` is the left adjoint (DAG
node `def_dual_pair`). The mate of Definition 2.18,
`N ⊙ P --id ⊙ η--> N ⊙ P ⊙ M ⊙ N --id ⊙ f ⊙ id--> N ⊙ M ⊙ Q ⊙ N --ε ⊙ id--> Q ⊙ N`, is
`mateEquiv adj adj f` with both adjunctions equal to `adj`, `g := P`, `h := Q`
(`CategoryTheory.Bicategory.mateEquiv_apply'` unfolds it to the paper's composite).

The two library definitions place `θ` and the associators exactly where the DAG node's unfolding does
(steps 1 and 2 of its proof): `twistedTrace` uses `θ_{M ⊙ Q, N}` with `ε ▷ Q`, and `twistedTraceLeft`
uses `θ_{M, Q ⊙ N}` with `Q ◁ ε`; so the statement is the plain equality of the two.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace.ShadowStructure

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
  {sh : ∀ R : B, (R ⟶ R) ⥤ T}

/-- **Step 3 of the DAG node `prop_trace_with_dual`: the mate against the coevaluation** (DAG node
`mathlib_mate_unit_pasting`; the left half of Ponto–Shulman's Figure `fig:trmate`, the `M`-string from the
mate's coevaluation pulled straight). For the dual pair `adj : M ⊣ N` (`η = adj.unit`, `ε = adj.counit`),
`P : A ⟶ A`, `Q : B' ⟶ B'`, a 2-cell `f : P ⊙ M → M ⊙ Q` and its mate `f* = mateEquiv adj adj f : N ⊙ P → Q ⊙ N`
(Definition 2.18), the two 2-cells `P ⇒ M ⊙ (Q ⊙ N)` of `B(A, A)`

`α := l_P⁻¹ ; (η ▷ P) ; a_{M,N,P} ; (M ◁ f*)` and `β := r_P⁻¹ ; (P ◁ η) ; a⁻¹_{P,M,N} ; (f ▷ N) ; a_{M,Q,N}`

are equal; stated here as `α ; a⁻¹_{M,Q,N} = r_P⁻¹ ; (P ◁ η) ; a⁻¹_{P,M,N} ; (f ▷ N)`, the form the proof of
Proposition 2.19 uses.

**Proof.** Mathlib's `CategoryTheory.Bicategory.mateEquiv_eq_iff adj adj f f*` says that `f* = mateEquiv adj adj f`
holds iff `adj.homEquiv₁.symm f* = adj.homEquiv₂ f ≫ a_{M,Q,N}`; applied to `f* := mateEquiv adj adj f` itself
(the left side is `rfl`), and with `Adjunction.homEquiv₁_symm_apply` (`homEquiv₁.symm β = l⁻¹ ; (η ▷ _) ; a ; (M ◁ β)`)
and `Adjunction.homEquiv₂_apply` (`homEquiv₂ α = r⁻¹ ; (_ ◁ η) ; a⁻¹ ; (α ▷ N)`), it reads `α = β`; composing
with `a⁻¹_{M,Q,N}` and cancelling `a ; a⁻¹` gives the claim. (Inside Mathlib's proof of `homEquiv₁.right_inv` and
`mateEquiv_eq_iff` this is one interchange law of `η` with `β` and the triangle identity `adj.left_triangle`,
as the DAG node records.) -/
theorem mate_unit_pasting {A B' : B} {M : A ⟶ B'} {N : B' ⟶ A} (adj : M ⊣ N) {P : A ⟶ A} {Q : B' ⟶ B'}
    (f : P ≫ M ⟶ M ≫ Q) :
    (λ_ P).inv ≫ adj.unit ▷ P ≫ (α_ M N P).hom ≫ M ◁ mateEquiv adj adj f ≫ (α_ M Q N).inv =
      (ρ_ P).inv ≫ P ◁ adj.unit ≫ (α_ P M N).inv ≫ f ▷ N := by
  have h := (mateEquiv_eq_iff adj adj f (mateEquiv adj adj f)).mp rfl
  rw [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply] at h
  rw [reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- **Proposition 2.19** of Campbell–Ponto (`trace_with_dual`, `iterated_traces.tex` lines 394-397;
Ponto–Shulman, Proposition 7.6, `traces_bicat.tex` lines 1968-1971): the twisted trace of a 2-cell
`f : P ⊙ M → M ⊙ Q` with respect to the right dualizable `M` equals the twisted trace of its mate
`f* : N ⊙ P → Q ⊙ N` with respect to the left dualizable `N`, as morphisms `⟨P⟩ → ⟨Q⟩`:
`tr_M(f) = tr_N(f*)`. Here `adj : M ⊣ N` is the dual pair `(M, N)` with `η = adj.unit`,
`ε = adj.counit` (Definition 2.9), `S` the shadow structure on the functors `sh = ⟨−⟩`
(Definition 2.12), `f* = mateEquiv adj adj f` (Definition 2.18), `tr_M` is
`Cattrace.ShadowStructure.twistedTrace` (Definition 2.14) and `tr_N` is
`Cattrace.ShadowStructure.twistedTraceLeft` (its left-dual counterpart). DAG node
`prop_trace_with_dual`.

Proof (the DAG node's steps, writing [PS13]'s string diagram `fig:trmate` as equations):

1. Unfold `tr_M(f)` (`twistedTrace`): `⟨r_P⁻¹⟩ ; ⟨P ◁ η⟩ ; ⟨a⁻¹_{P,M,N}⟩ ; ⟨f ▷ N⟩ ; θ_{M ⊙ Q, N} ;
   ⟨a⁻¹_{N,M,Q}⟩ ; ⟨ε ▷ Q⟩ ; ⟨l_Q⟩`, through `⟨P⟩, ⟨P ⊙ U_A⟩, ⟨P ⊙ (M ⊙ N)⟩, ⟨(P ⊙ M) ⊙ N⟩,
   ⟨(M ⊙ Q) ⊙ N⟩, ⟨N ⊙ (M ⊙ Q)⟩, ⟨(N ⊙ M) ⊙ Q⟩, ⟨U_B' ⊙ Q⟩, ⟨Q⟩`.
2. Unfold `tr_N(f*)` (`twistedTraceLeft`): `⟨l_P⁻¹⟩ ; ⟨η ▷ P⟩ ; ⟨a_{M,N,P}⟩ ; ⟨M ◁ f*⟩ ; θ_{M, Q ⊙ N} ;
   ⟨a_{Q,N,M}⟩ ; ⟨Q ◁ ε⟩ ; ⟨r_Q⟩`, through `⟨P⟩, ⟨U_A ⊙ P⟩, ⟨(M ⊙ N) ⊙ P⟩, ⟨M ⊙ (N ⊙ P)⟩,
   ⟨M ⊙ (Q ⊙ N)⟩, ⟨(Q ⊙ N) ⊙ M⟩, ⟨Q ⊙ (N ⊙ M)⟩, ⟨Q ⊙ U_B'⟩, ⟨Q⟩`.
3. The mate against the coevaluation (the left half of the figure, the `M`-string from the mate's `η`
   pulled straight): in `B(A, A)`, `α := l_P⁻¹ ; (η ▷ P) ; a_{M,N,P} ; (M ◁ f*)` equals
   `β := r_P⁻¹ ; (P ◁ η) ; a⁻¹_{P,M,N} ; (f ▷ N) ; a_{M,Q,N}`, both `P → M ⊙ (Q ⊙ N)`. This is Mathlib's
   `CategoryTheory.Bicategory.mateEquiv_eq_iff adj adj f _` (DAG node `mathlib_mate_unit_pasting`),
   unfolded with `Adjunction.homEquiv₁_symm_apply` and `Adjunction.homEquiv₂_apply`; its content is
   one interchange law (`whisker_exchange`) of `η` with `β` and the triangle identity
   `adj.left_triangle`.
4. Shadows of `α` and `β`: `⟨−⟩ : B(A, A) → T` is a functor, so the first four maps of step 2 compose
   to `⟨α⟩`, and the first four maps of step 1 compose to `⟨β⟩ ; ⟨a⁻¹_{M,Q,N}⟩` (inserting
   `⟨a_{M,Q,N}⟩ ; ⟨a⁻¹_{M,Q,N}⟩ = id`, `Functor.map_comp`, `Iso.hom_inv_id`, `Functor.map_id`). By
   step 3, `⟨α⟩ = ⟨β⟩`. Hence `tr_N(f*) = ⟨β⟩ ; θ_{M, Q ⊙ N} ; ⟨a_{Q,N,M}⟩ ; ⟨Q ◁ ε⟩ ; ⟨r_Q⟩` and
   `tr_M(f) = ⟨β⟩ ; ⟨a⁻¹_{M,Q,N}⟩ ; θ_{M ⊙ Q, N} ; ⟨a⁻¹_{N,M,Q}⟩ ; ⟨ε ▷ Q⟩ ; ⟨l_Q⟩`.
5. Contracting `N ⊙ M` on either side of `Q` (the right half of the figure):
   `θ_{M, Q ⊙ N} ; ⟨a_{Q,N,M}⟩ ; ⟨Q ◁ ε⟩ ; ⟨r_Q⟩ = ⟨a⁻¹_{M,Q,N}⟩ ; θ_{M ⊙ Q, N} ; ⟨a⁻¹_{N,M,Q}⟩ ;
   ⟨ε ▷ Q⟩ ; ⟨l_Q⟩` as morphisms `⟨M ⊙ (Q ⊙ N)⟩ → ⟨Q⟩`: this is
   `Cattrace.ShadowStructure.contract_either_side S Q adj.counit` (DAG node
   `lem_shadow_contract_either_side`; from the hexagon axiom with `(M, Q, N)`, the naturality of
   `θ_{Q, −}` at `ε` and the unit axiom `θ_{Q, U_B'} ; ⟨l_Q⟩ = ⟨r_Q⟩`).
6. Precompose the identity of step 5 with `⟨β⟩` and use the two expressions of step 4:
   `tr_N(f*) = ⟨β⟩ ; (left side of 5) = ⟨β⟩ ; (right side of 5) = tr_M(f)`. -/
theorem twistedTrace_eq_twistedTraceLeft_mate (S : ShadowStructure sh) {A B' : B} {M : A ⟶ B'}
    {N : B' ⟶ A} (adj : M ⊣ N) {P : A ⟶ A} {Q : B' ⟶ B'} (f : P ≫ M ⟶ M ≫ Q) :
    S.twistedTrace adj f = S.twistedTraceLeft adj (mateEquiv adj adj f) := by
  -- steps 1-2: both twisted traces as their eight-fold composites
  unfold twistedTrace twistedTraceLeft
  -- step 5: contract `N ⊙ M` on either side of `Q` (`lem_shadow_contract_either_side`) on the right side,
  -- whose tail `θ_{M, Q ⊙ N} ; ⟨a_{Q,N,M}⟩ ; ⟨Q ◁ ε⟩ ; ⟨r_Q⟩` becomes `⟨a⁻¹_{M,Q,N}⟩ ; θ_{M ⊙ Q, N} ; ⟨a⁻¹_{N,M,Q}⟩ ; ⟨ε ▷ Q⟩ ; ⟨l_Q⟩`
  rw [S.contract_either_side Q adj.counit]
  -- step 4: `⟨−⟩ : B(A, A) → T` is a functor; the heads of both sides become one `⟨−⟩` of a 2-cell of `B(A, A)`
  simp only [← Functor.map_comp_assoc]
  -- step 3 (and 6): the two 2-cells agree by the mate against the coevaluation
  rw [mate_unit_pasting adj f]

end Cattrace.ShadowStructure
