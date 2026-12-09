import Cattrace.Paper.Penumbra
import Cattrace.Bicategory.Shadow
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Umbras

The structure of an *umbra* on a bicategory `B` valued in a symmetric monoidal category `T`,
Definition 5.3 (`defn:umbra`) of J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and
Lefschetz theorems* (arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`,
lines 912-933, with the diagram `eq:big_square`, lines 918-932; PDF Definition 5.3 and equation
(5.4)). DAG node `def_umbra`.

An umbra is a penumbra `(⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩)` on `B` valued in `T` (Definition 5.1,
`Cattrace.Penumbra`) such that

1. `⟨−⟩` and `⟨⟨−⟩⟩` are shadows (Definition 2.12, `Cattrace.ShadowStructure`), with shadow
   isomorphisms both written `θ` in the paper (here `shShadow.θ` and `dshShadow.θ`), and
2. the diagram `eq:big_square` relating the symmetry `γ` of `T` and the shadow isomorphisms commutes
   (`big_square`): for `M, N, P ∈ B(A, A)`, the two ways to pass from `⟨⟨(M ⊙ N) ⊙ P⟩` to
   `⟨P ⊙ (N ⊙ M)⟩⟩`, one through `⟨N ⊙ M⟩ ⊗ ⟨⟨P⟩⟩` using `θ` of `⟨−⟩`, the other through
   `⟨M⟩ ⊗ ⟨⟨P ⊙ N⟩⟩` using `θ` of `⟨⟨−⟩⟩`, agree.

## Translation

As in `Cattrace.Paper.Penumbra`: `M ⊙ N` is `M ≫ N`, `U_A` is `𝟙 A`, the paper's structure maps
`κ_⟨⟨` (tex `\spl`) and `λ_⟩⟩` (tex `\uspl`) are the fields `kappa_csh` and `lambda_esh` of the
penumbra, `θ ⊗ id` and `id ⊗ θ` are `θ.hom ▷ X` and `X ◁ θ.hom`, and the symmetry `γ` of `T` is
Mathlib's braiding `(β_ X Y).hom`. The two isomorphisms the paper writes as `≅` in the middle row
of `eq:big_square` are the associator of `B` under `⟨⟨−⟩` and under `⟨−⟩⟩`; the DAG node places
them as `⟨⟨a_B⟩` at the start of the second composite and `⟨a_B⟩⟩` at its end, and so does
`big_square`. The bicategory's associator is written by name, `Bicategory.associator`, for the
reason given in `Cattrace.Paper.Penumbra` (it prints as `α_ M N P`).

The square uses only the braiding of `T`, but the paper assumes `T` symmetric, and so does this
structure (`[SymmetricCategory T]`); the symmetry is used by Theorem 5.5.
-/

universe w v u v' u'

open CategoryTheory Bicategory MonoidalCategory

namespace Cattrace

/-- An **umbra** on a bicategory `B` valued in a symmetric monoidal category `(T, ⊗, I, γ)`
(Campbell–Ponto, Definition 5.3, `defn:umbra`, `iterated_traces.tex` lines 912-933; DAG node
`def_umbra`): a penumbra `(⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩)` on `B` valued in `T` (Definition 5.1,
`Cattrace.Penumbra`) such that (1) `⟨−⟩` and `⟨⟨−⟩⟩` are shadows (Definition 2.12,
`Cattrace.ShadowStructure`; fields `shShadow`, `dshShadow`) and (2) the diagram `eq:big_square`
relating the symmetry of `T` and the two shadow isomorphisms commutes (field `big_square`). -/
structure Umbra (B : Type u) [Bicategory.{w, v} B] (T : Type u') [Category.{v'} T]
    [MonoidalCategory T] [SymmetricCategory T] extends Penumbra B T where
  /-- Condition (1) of Definition 5.3 (line 915) for `⟨−⟩`: a shadow structure on the functors
  `sh = ⟨−⟩` of the penumbra (Definition 2.12); its isomorphism `θ_{M,N} : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩` is
  the `θ` of the left column of `eq:big_square`. -/
  shShadow : ShadowStructure sh
  /-- Condition (1) of Definition 5.3 (line 915) for `⟨⟨−⟩⟩`: a shadow structure on the functors
  `dsh = ⟨⟨−⟩⟩` of the penumbra (Definition 2.12); its isomorphism `θ_{N,P} : ⟨⟨N ⊙ P⟩⟩ → ⟨⟨P ⊙ N⟩⟩`
  is the `θ` of the right column of `eq:big_square`. -/
  dshShadow : ShadowStructure dsh
  /-- Condition (2) of Definition 5.3: the diagram `eq:big_square` (lines 918-932; PDF equation
  (5.4)) commutes. For every 0-cell `A` and all `M, N, P ∈ B(A, A)`, the left column of the
  diagram, read from its top vertex `⟨⟨(M ⊙ N) ⊙ P⟩`,
  `κ_⟨⟨ ; (θ ⊗ id) ; γ ; λ_⟩⟩ : ⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨M ⊙ N⟩ ⊗ ⟨⟨P⟩⟩ → ⟨N ⊙ M⟩ ⊗ ⟨⟨P⟩⟩ → ⟨⟨P⟩⟩ ⊗ ⟨N ⊙ M⟩
  → ⟨P ⊙ (N ⊙ M)⟩⟩`, with `κ_⟨⟨` at `(M ⊙ N, P)`, `θ = θ_{M,N}` the shadow isomorphism of `⟨−⟩`
  and `λ_⟩⟩` at `(P, N ⊙ M)`, equals the right column, read from the same vertex through the
  paper's `≅`'s,
  `⟨⟨a_B⟩ ; κ_⟨⟨ ; (id ⊗ θ) ; γ ; λ_⟩⟩ ; ⟨a_B⟩⟩ : ⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨⟨M ⊙ (N ⊙ P)⟩ → ⟨M⟩ ⊗ ⟨⟨N ⊙ P⟩⟩
  → ⟨M⟩ ⊗ ⟨⟨P ⊙ N⟩⟩ → ⟨⟨P ⊙ N⟩⟩ ⊗ ⟨M⟩ → ⟨(P ⊙ N) ⊙ M⟩⟩ → ⟨P ⊙ (N ⊙ M)⟩⟩`, with `κ_⟨⟨` at
  `(M, N ⊙ P)`, `θ = θ_{N,P}` the shadow isomorphism of `⟨⟨−⟩⟩`, `λ_⟩⟩` at `(P ⊙ N, M)`, and
  `a_B : (M ⊙ N) ⊙ P → M ⊙ (N ⊙ P)`, `a_B : (P ⊙ N) ⊙ M → P ⊙ (N ⊙ M)` the associators of `B`
  (the DAG node's placement). -/
  big_square : ∀ {A : B} (M N P : A ⟶ A),
    kappa_csh (M ≫ N) P ≫ (shShadow.θ M N).hom ▷ (dsh A).obj P ≫
        (β_ ((sh A).obj (N ≫ M)) ((dsh A).obj P)).hom ≫ lambda_esh P (N ≫ M) =
      (csh A).map (Bicategory.associator M N P).hom ≫ kappa_csh M (N ≫ P) ≫
        (sh A).obj M ◁ (dshShadow.θ N P).hom ≫
        (β_ ((sh A).obj M) ((dsh A).obj (P ≫ N))).hom ≫ lambda_esh (P ≫ N) M ≫
        (esh A).map (Bicategory.associator P N M).hom

attribute [reassoc] Umbra.big_square

end Cattrace
