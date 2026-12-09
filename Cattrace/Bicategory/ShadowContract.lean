import Cattrace.Bicategory.Shadow

/-!
# Contracting a 1-cell on either side of a shadow

Let `B` be a bicategory with a shadow `(⟨−⟩, θ)` valued in a category `T` (Campbell–Ponto, *Iterated
traces in 2-categories and Lefschetz theorems*, Definition 2.12, `Cattrace.ShadowStructure`), let
`M ∈ B(A, B')`, `N ∈ B(B', A)`, `Q ∈ B(B', B')` be 1-cells and `e : N ⊙ M → U_B'` any 2-cell (for
instance the evaluation `ε` of a dual pair `(M, N)`; no duality is assumed). Then, as maps
`⟨M ⊙ (Q ⊙ N)⟩ → ⟨Q⟩` of `T`,

`θ_{M, Q⊙N} ; ⟨a_{Q,N,M}⟩ ; ⟨Q ◁ e⟩ ; ⟨r_Q⟩ = ⟨a⁻¹_{M,Q,N}⟩ ; θ_{M⊙Q, N} ; ⟨a⁻¹_{N,M,Q}⟩ ; ⟨e ▷ Q⟩ ; ⟨l_Q⟩`:

contracting `N ⊙ M` to the unit by `e` on the right of `Q`, after the cyclic rotation `θ_{M, Q⊙N}`,
equals contracting it on the left of `Q` after the rotation `θ_{M⊙Q, N}`.

The identity is stated in neither paper. With `e := ε` it is the right half of the string diagram of
Ponto–Shulman, *Shadows and traces in bicategories*, Figure `fig:trmate` (the cylinder read two ways;
`literature/ponto-shulman-shadows-traces-bicategories/src/traces_bicat.tex` lines 1975-2021, the proof
of Proposition 7.6 `thm:tr-dual`, PDF p. 25). It follows from the axioms of a shadow alone, the hexagon
(axiom (i)), the unit triangle (axiom (ii)) and the naturality of `θ`, in the manner of Ponto–Shulman's
proof of Proposition `shadow-symm` (`traces_bicat.tex` lines 1148-1158); the proof in the docstring of
the theorem is the DAG node's (`lem_shadow_contract_either_side`).

It shows that the twisted trace with respect to a left dualizable 1-cell
(`Cattrace.ShadowStructure.twistedTraceLeft`, the left-dual counterpart of Definition 2.14) is the same
whether it is formed with `θ_{M, Q⊙N}` and `Q ◁ ε` or with `θ_{M⊙Q, N}` and `ε ▷ Q`.

## Main results

* `Cattrace.ShadowStructure.contract_either_side`: the identity above.

## Conventions

As in `Cattrace.Bicategory.Shadow` and the DAG node `mathlib_bicategory`: `B(R, S)` is `R ⟶ S`, `M ⊙ N`
(first `M`, then `N`) is `M ≫ N`, `U_R` is `𝟙 R`, the associator `a_{X,Y,Z} : (X ⊙ Y) ⊙ Z → X ⊙ (Y ⊙ Z)`
is `(α_ X Y Z).hom`, the unitors `l_X : U ⊙ X → X`, `r_X : X ⊙ U → X` are `(λ_ X).hom`, `(ρ_ X).hom`,
the whiskerings `X ◁ φ = id_X ⊙ φ`, `φ ▷ Y = φ ⊙ id_Y` are Mathlib's `X ◁ φ`, `φ ▷ Y`, and `⟨φ⟩` for a
2-cell `φ` of `B(R, R)` is `(sh R).map φ`. Composition `f ; g` is diagrammatic, Mathlib's `f ≫ g`. The
0-cells `R, S` of the DAG node are `A, B'` here, as in the twisted trace modules.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace.ShadowStructure

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
  {sh : ∀ R : B, (R ⟶ R) ⥤ T}

/-- Contracting `N ⊙ M` by a 2-cell `e : N ⊙ M → U_B'` on either side of `Q` gives the same map
`⟨M ⊙ (Q ⊙ N)⟩ → ⟨Q⟩` (DAG node `lem_shadow_contract_either_side`; with `e := ε` the right half of
Ponto–Shulman's Figure `fig:trmate`, `traces_bicat.tex` lines 1975-2021, stated in neither paper). For
`M ∈ B(A, B')`, `N ∈ B(B', A)`, `Q ∈ B(B', B')` and any 2-cell `e : N ⊙ M → U_B'`:

* the left side is `⟨M ⊙ (Q ⊙ N)⟩ --θ_{M, Q⊙N}--> ⟨(Q ⊙ N) ⊙ M⟩ --⟨a_{Q,N,M}⟩--> ⟨Q ⊙ (N ⊙ M)⟩
  --⟨Q ◁ e⟩--> ⟨Q ⊙ U_B'⟩ --⟨r_Q⟩--> ⟨Q⟩`;
* the right side is `⟨M ⊙ (Q ⊙ N)⟩ --⟨a⁻¹_{M,Q,N}⟩--> ⟨(M ⊙ Q) ⊙ N⟩ --θ_{M⊙Q, N}--> ⟨N ⊙ (M ⊙ Q)⟩
  --⟨a⁻¹_{N,M,Q}⟩--> ⟨(N ⊙ M) ⊙ Q⟩ --⟨e ▷ Q⟩--> ⟨U_B' ⊙ Q⟩ --⟨l_Q⟩--> ⟨Q⟩`.

No duality is assumed: `e` is any 2-cell. With `e := adj.counit` for a dual pair `adj : M ⊣ N` it
shows that the twisted trace with respect to the left dualizable `N`
(`Cattrace.ShadowStructure.twistedTraceLeft`, the left-dual counterpart of Definition 2.14) is the same
whether it is formed with `θ_{M, Q⊙N}` and `Q ◁ ε`, as there, or with `θ_{M⊙Q, N}` and `ε ▷ Q`.

**Proof** (the DAG node's, from the axioms of Definition 2.12 alone; `a`, `l`, `r` are the associator and
unitors of `B`, `⟨−⟩` the functor `sh _` applied to 2-cells).

1. The hexagon, axiom (i), with `(M, N, P) := (M, Q, N)`, i.e. `S.θ_hexagon M Q N`:
   `θ_{M⊙Q, N} ; ⟨a⁻¹_{N,M,Q}⟩ = ⟨a_{M,Q,N}⟩ ; θ_{M, Q⊙N} ; ⟨a_{Q,N,M}⟩ ; θ_{Q, N⊙M}` as maps
   `⟨(M ⊙ Q) ⊙ N⟩ → ⟨(N ⊙ M) ⊙ Q⟩`; in Lean,
   `(S.θ (M ≫ Q) N).hom ≫ (sh B').map (α_ N M Q).inv =
     (sh A).map (α_ M Q N).hom ≫ (S.θ M (Q ≫ N)).hom ≫ (sh B').map (α_ Q N M).hom ≫
       (S.θ Q (N ≫ M)).hom`
   (the paper's `⟨a⟩ : ⟨N ⊙ (M ⊙ Q)⟩ → ⟨(N ⊙ M) ⊙ Q⟩` is `⟨a⁻¹_{N,M,Q}⟩` in the direction
   `a_{X,Y,Z} : (X ⊙ Y) ⊙ Z → X ⊙ (Y ⊙ Z)` of Mathlib's `α_`).
2. Precompose both sides of step 1 with `⟨a⁻¹_{M,Q,N}⟩ : ⟨M ⊙ (Q ⊙ N)⟩ → ⟨(M ⊙ Q) ⊙ N⟩`. Since `⟨−⟩`
   is a functor and `a_{M,Q,N}` is an isomorphism of `B(A, A)`,
   `⟨a⁻¹_{M,Q,N}⟩ ; ⟨a_{M,Q,N}⟩ = ⟨a⁻¹_{M,Q,N} ; a_{M,Q,N}⟩ = ⟨id⟩ = id`
   (`Functor.map_comp`, `Iso.inv_hom_id`, `Functor.map_id`; in one step `Iso.inv_hom_id_map_assoc`).
   Hence `⟨a⁻¹_{M,Q,N}⟩ ; θ_{M⊙Q, N} ; ⟨a⁻¹_{N,M,Q}⟩ = θ_{M, Q⊙N} ; ⟨a_{Q,N,M}⟩ ; θ_{Q, N⊙M}` as maps
   `⟨M ⊙ (Q ⊙ N)⟩ → ⟨(N ⊙ M) ⊙ Q⟩`.
3. Naturality of `θ` in its second variable, with `Q` fixed and `e : N ⊙ M → U_B'` in the second
   variable, i.e. `S.θ_naturality_right Q e`:
   `⟨Q ◁ e⟩ ; θ_{Q, U_B'} = θ_{Q, N⊙M} ; ⟨e ▷ Q⟩` as maps `⟨Q ⊙ (N ⊙ M)⟩ → ⟨U_B' ⊙ Q⟩`; in Lean,
   `(sh B').map (Q ◁ e) ≫ (S.θ Q (𝟙 B')).hom = (S.θ Q (N ≫ M)).hom ≫ (sh B').map (e ▷ Q)`.
4. The unit triangle, axiom (ii), for `Q ∈ B(B', B')`, i.e. `S.θ_leftUnitor Q`:
   `θ_{Q, U_B'} ; ⟨l_Q⟩ = ⟨r_Q⟩` as maps `⟨Q ⊙ U_B'⟩ → ⟨Q⟩`; in Lean,
   `(S.θ Q (𝟙 B')).hom ≫ (sh B').map (λ_ Q).hom = (sh B').map (ρ_ Q).hom`.
5. Chain, by associativity of composition in `T` (the `_assoc` forms of the lemmas above):
   `⟨a⁻¹_{M,Q,N}⟩ ; θ_{M⊙Q, N} ; ⟨a⁻¹_{N,M,Q}⟩ ; ⟨e ▷ Q⟩ ; ⟨l_Q⟩
     = θ_{M, Q⊙N} ; ⟨a_{Q,N,M}⟩ ; θ_{Q, N⊙M} ; ⟨e ▷ Q⟩ ; ⟨l_Q⟩` (step 2)
   ` = θ_{M, Q⊙N} ; ⟨a_{Q,N,M}⟩ ; ⟨Q ◁ e⟩ ; θ_{Q, U_B'} ; ⟨l_Q⟩` (step 3, read from right to left)
   ` = θ_{M, Q⊙N} ; ⟨a_{Q,N,M}⟩ ; ⟨Q ◁ e⟩ ; ⟨r_Q⟩` (step 4),
   which is the claim read from right to left. -/
@[reassoc]
theorem contract_either_side (S : ShadowStructure sh) {A B' : B} {M : A ⟶ B'} {N : B' ⟶ A}
    (Q : B' ⟶ B') (e : N ≫ M ⟶ 𝟙 B') :
    (S.θ M (Q ≫ N)).hom ≫ (sh B').map (α_ Q N M).hom ≫ (sh B').map (Q ◁ e) ≫
        (sh B').map (ρ_ Q).hom =
      (sh A).map (α_ M Q N).inv ≫ (S.θ (M ≫ Q) N).hom ≫ (sh B').map (α_ N M Q).inv ≫
        (sh B').map (e ▷ Q) ≫ (sh B').map (λ_ Q).hom := by
  rw [S.θ_hexagon_assoc M Q N, Iso.inv_hom_id_map_assoc, ← S.θ_naturality_right_assoc Q e,
    S.θ_leftUnitor Q]

end Cattrace.ShadowStructure
