import Cattrace.Monoidal.Multiplication
import Cattrace.Monoidal.MultiplicationBraiding

/-!
# Isomorphic multiplications have the same Joyal–Street braiding

DAG node `lem_braiding_of_isomorphic_multiplications`. Let `(φ, φ_2, φ_0, λ, ρ)` and
`(ψ, ψ_2, ψ_0, λ', ρ')` be multiplications on a monoidal category `(M, ⊗, 1, a, l, r)`
(`Cattrace.Multiplication`, DAG node `cheng_gurski_defn_2`) and `τ : φ ≅ ψ` a natural isomorphism of
functors `M × M ⥤ M` (DAG node `mathlib_nat_iso`) such that

* (a) `τ` is compatible with the tensor constraints: `(τ_X ⊗ τ_Y) ≫ ψ_{2,X,Y} = φ_{2,X,Y} ≫ τ_{X ⊗ Y}`
  for all objects `X, Y` of `M × M` (the `tensor` equation of a monoidal natural transformation,
  `CategoryTheory.NatTrans.IsMonoidal`, DAG node `mathlib_monoidal_nat_trans`; its `unit` equation
  `φ_0 ≫ τ_{(1,1)} = ψ_0` is *not* assumed), and
* (b) `τ` is compatible with the unit constraints: `τ_{(1,A)} ≫ λ'_A = λ_A` and `τ_{(A,1)} ≫ ρ'_A = ρ_A`
  for all objects `A`.

Then the Joyal–Street braidings (`Cattrace.Multiplication.jsBraiding`, DAG node `joyal_street_prop_3`)
of `φ` and `ψ` coincide: `c^φ_{A,B} = c^ψ_{A,B}` for all `A, B`. The theorem is
`Cattrace.Multiplication.jsBraiding_eq_of_iso`, proved; its docstring carries the node's proof.

## Source

No document states or proves this lemma; the statement and the proof are the DAG node's (by an
agent, 2026-10-25). The related statements of the literature: Joyal–Street, *Braided monoidal
categories*, Macquarie Math. Reports 860081 (1986), §3, the two sentences after Proposition 3, printed
p. 14 = PDF p. 23 (`literature/joyal-street-braided-monoidal-categories-1986/JS1.txt` lines 991-993:
"The multiplication obtained from this `c` via Proposition 2 is isomorphic (in the obvious sense) to
`(φ, λ, ρ)`. If `c'` is any braiding for `V` and `(φ, λ, ρ)` is obtained from `c'` via Proposition 2
then `c = c'`"), called "straightforward" on p. 15 (PDF p. 24) without proof; Cheng–Gurski, *The
periodic table of n-categories for low dimensions II*
(`literature/cheng-gurski-degenerate-tricategories/src/degen2.tex` lines 745-757, Definition `defmult`
and Proposition `jsprop`), say nothing on isomorphic multiplications.

## Where it is used

`lem_unit_endomorphism_symmetric_monoidal` (step 6) and `lem_unit_endomorphism_braiding_comparison`
(step 9) apply it with `ψ := φ^op` (`Cattrace.Multiplication.op`, DAG node
`def_opposite_multiplication`: `φ^op(A, B) = φ(B, A)`, `ψ_{2,(A,B),(A',B')} = φ_{2,(B,A),(B',A')}`,
`λ' = ρ`, `ρ' = λ`; simp lemmas `op_μ`, `op_lambda_hom_app`, `op_rho_hom_app`), where the
hypotheses read `(τ_{(A,B)} ⊗ τ_{(A',B')}) ≫ φ_{2,(B,A),(B',A')} = φ_{2,(A,B),(A',B')} ≫ τ_{(A⊗A',B⊗B')}`,
`τ_{(1,A)} ≫ ρ_A = λ_A`, `τ_{(A,1)} ≫ λ_A = ρ_A`; combined with `lem_opposite_multiplication_braiding`
(`c^{φ^op}_{A,B} = (c^φ_{B,A})⁻¹`) the conclusion `c^φ = c^{φ^op}` says that `c^φ` is a symmetry.

## Conventions

As in `Cattrace.Monoidal.Multiplication` and `Cattrace.Monoidal.MultiplicationBraiding`: maps
compose diagrammatically, `f ≫ g` = "`f` then `g`"; `φ = m.φ`, `φ_2 = μ m.φ`, `φ_2⁻¹ = δ m.φ`,
`λ_A = m.lambda.hom.app A : φ(1, A) ⟶ A`, `ρ_A = m.rho.hom.app A : φ(A, 1) ⟶ A` (Cheng–Gurski's
direction; Joyal–Street's `λ, ρ` are their inverses); `M × M` carries the componentwise monoidal
structure (`prodMonoidal`), so `(A, 1) ⊗ (1, B) = (A ⊗ 1, 1 ⊗ B)` and `(1, B) ⊗ (A, 1) = (1 ⊗ A, B ⊗ 1)`;
a morphism of `M × M` is `f ×ₘ g`. The components of `τ` are `τ.hom.app (A, B) : φ(A, B) ⟶ ψ(A, B)`,
those of its inverse `t = τ.inv.app (A, B)`.

## Remarks (the node's, not part of the claim)

* The invertibility of `τ` is in fact redundant ((b) makes `τ_{(1,A)}`, `τ_{(A,1)}` isomorphisms, (a)
  at `((A,1),(1,B))` then `τ_{(A⊗1,1⊗B)}`, naturality at `(r_A, l_B)` then `τ_{(A,B)}`), but it is kept
  since the application supplies it and the proof uses `τ⁻¹` freely.
* The axioms MF1-MF3 of `φ`, `ψ`, the axioms (P1), (P2) of `λ, ρ, λ', ρ'` and the unit constraints
  `φ_0`, `ψ_0` are not used: the lemma holds for "pre-multiplications". It is stated for
  `Cattrace.Multiplication` because that is what `jsBraiding` takes.
* By-product, not claimed here (see the node): for `ψ = φ^op` such a `τ` satisfies
  `τ_{(A,B)} ≫ τ_{(B,A)} = 𝟙`.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Cattrace

namespace Multiplication

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- **Isomorphic multiplications have the same Joyal–Street braiding** (DAG node
`lem_braiding_of_isomorphic_multiplications`; the statement and proof are the node's, no document
states them, cf. Joyal–Street 1986 §3, the two sentences after Proposition 3, printed p. 14 = PDF p. 23).
Let `m = (φ, φ_2, φ_0, λ, ρ)` and `m' = (ψ, ψ_2, ψ_0, λ', ρ')` be multiplications on `M`
(`Cattrace.Multiplication`) and `τ : m.φ ≅ m'.φ` a natural isomorphism `M × M ⥤ M` with

* `hτ_tensor` (a): `(τ_X ⊗ₘ τ_Y) ≫ μ ψ X Y = μ φ X Y ≫ τ_{X ⊗ Y}` for all `X Y : M × M`
  (the `tensor` equation of `NatTrans.IsMonoidal τ.hom`; the `unit` equation is not assumed), and
* `hτ_lambda`, `hτ_rho` (b): `τ_{(1,A)} ≫ λ'_A = λ_A` and `τ_{(A,1)} ≫ ρ'_A = ρ_A` for all `A`.

Then `c^φ_{A,B} = c^ψ_{A,B}`, i.e. `m.jsBraiding A B = m'.jsBraiding A B`, for all `A B : M`.

**Proof** (the node's steps 1-10, a telescoping through the six factors). Write `t_X := τ.inv.app X`.

1. *Data and goal.* Let `F1 := ρ_A⁻¹ ⊗ₘ λ_B⁻¹ : A ⊗ B ⟶ φ(A, 1) ⊗ φ(1, B)`,
   `F2 := μ φ (A, 1) (1, B) : φ(A, 1) ⊗ φ(1, B) ⟶ φ(A ⊗ 1, 1 ⊗ B)`,
   `F3 := φ(r_A, l_B) = m.φ.map ((ρ_ A).hom ×ₘ (λ_ B).hom) : φ(A ⊗ 1, 1 ⊗ B) ⟶ φ(A, B)`,
   `F4 := φ(l_A⁻¹, r_B⁻¹) = m.φ.map ((λ_ A).inv ×ₘ (ρ_ B).inv) : φ(A, B) ⟶ φ(1 ⊗ A, B ⊗ 1)`,
   `F5 := δ φ (1, B) (A, 1) : φ(1 ⊗ A, B ⊗ 1) ⟶ φ(1, B) ⊗ φ(A, 1)`,
   `F6 := λ_B ⊗ₘ ρ_A : φ(1, B) ⊗ φ(A, 1) ⟶ B ⊗ A`; by definition (`jsBraiding`)
   `c^φ_{A,B} = F1 ≫ F2 ≫ F3 ≫ F4 ≫ F5 ≫ F6`. Let `G1, …, G6` be the same six maps for `m'`
   (`ρ', λ', μ ψ, ψ.map, δ ψ`), so `c^ψ_{A,B} = G1 ≫ … ≫ G6`. Every factor is defined: `λ, ρ, λ', ρ'`
   are isomorphisms (components of `Iso`s), `μ`, `δ` are the tensor constraint of a strong monoidal
   functor and its inverse (`Functor.Monoidal`), `r_A, l_B, l_A⁻¹, r_B⁻¹` are unitors of `M`. Steps 4-9
   prove `F1 = G1 ≫ (t_{(A,1)} ⊗ₘ t_{(1,B)})`, `(t_{(A,1)} ⊗ₘ t_{(1,B)}) ≫ F2 = G2 ≫ t_{(A⊗1,1⊗B)}`,
   `t_{(A⊗1,1⊗B)} ≫ F3 = G3 ≫ t_{(A,B)}`, `t_{(A,B)} ≫ F4 = G4 ≫ t_{(1⊗A,B⊗1)}`,
   `t_{(1⊗A,B⊗1)} ≫ F5 = G5 ≫ (t_{(1,B)} ⊗ₘ t_{(A,1)})`, `(t_{(1,B)} ⊗ₘ t_{(A,1)}) ≫ F6 = G6`, and step 10
   chains them.
2. *Laws used throughout.* `⊗` is a functor `M × M ⥤ M`: `(f ≫ f') ⊗ₘ (g ≫ g') = (f ⊗ₘ g) ≫ (f' ⊗ₘ g')`
   (`MonoidalCategory.tensorHom_comp_tensorHom`) and `𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y)` (`id_tensorHom_id`); so for
   isomorphisms `(f ⊗ₘ g)⁻¹ = f⁻¹ ⊗ₘ g⁻¹` (`tensorIso`) and `(f ≫ g)⁻¹ = g⁻¹ ≫ f⁻¹`. For an isomorphism
   `u`, `u ≫ x = y ↔ x = u⁻¹ ≫ y` and `x ≫ u = y ↔ x = y ≫ u⁻¹` (`Iso.inv_comp_eq`, `Iso.comp_inv_eq`).
3. *The hypotheses transported to `t = τ.inv`.* (N') Naturality of `t`:
   `t_X ≫ φ.map f = ψ.map f ≫ t_Y` for `f : X ⟶ Y` in `M × M` (`τ.inv.naturality`; equivalently
   `NatIso.naturality_1/2` with `Iso.hom_inv_id_app`, `Iso.inv_hom_id_app`). (a') Transported tensor
   compatibility: `(t_X ⊗ₘ t_Y) ≫ μ φ X Y = μ ψ X Y ≫ t_{X ⊗ Y}`: precompose (a) with `t_X ⊗ₘ t_Y` and
   postcompose with `t_{X ⊗ Y}`; the left side becomes `((t_X ≫ τ_X) ⊗ₘ (t_Y ≫ τ_Y)) ≫ μ ψ ≫ t_{X⊗Y} =
   μ ψ X Y ≫ t_{X ⊗ Y}` (step 2), the right side `(t_X ⊗ₘ t_Y) ≫ μ φ X Y ≫ τ_{X⊗Y} ≫ t_{X⊗Y} =
   (t_X ⊗ₘ t_Y) ≫ μ φ X Y`. (In Mathlib this is the `tensor` equation of the instance
   `NatTrans.IsMonoidal e.inv`, `Mathlib/CategoryTheory/Monoidal/NaturalTransformation.lean` line 119,
   whose proof does not use the unit equation.) (a'') Inverse form:
   `δ ψ X Y ≫ (t_X ⊗ₘ t_Y) = t_{X ⊗ Y} ≫ δ φ X Y`, by inverting both sides of (a) (step 2; `δ = μ⁻¹`,
   `Functor.Monoidal.μ_δ`, `δ_μ`).
4. *First factor, by (b).* From `hτ_lambda`, `hτ_rho`: `λ_B = τ_{(1,B)} ≫ λ'_B`, `ρ_A = τ_{(A,1)} ≫ ρ'_A`;
   inverting, `λ_B⁻¹ = λ'_B⁻¹ ≫ t_{(1,B)}`, `ρ_A⁻¹ = ρ'_A⁻¹ ≫ t_{(A,1)}`. By `tensorHom_comp_tensorHom`,
   `F1 = (ρ'_A⁻¹ ≫ t_{(A,1)}) ⊗ₘ (λ'_B⁻¹ ≫ t_{(1,B)}) = G1 ≫ (t_{(A,1)} ⊗ₘ t_{(1,B)})`.
5. *Second factor, by (a).* In `M × M`, `(A, 1) ⊗ (1, B) = (A ⊗ 1, 1 ⊗ B)` (`prodMonoidal`), so (a') at
   `X = (A, 1)`, `Y = (1, B)` is `(t_{(A,1)} ⊗ₘ t_{(1,B)}) ≫ F2 = G2 ≫ t_{(A⊗1,1⊗B)}`.
6. *Third factor, by naturality.* (N') at `(ρ_ A).hom ×ₘ (λ_ B).hom : (A ⊗ 1, 1 ⊗ B) ⟶ (A, B)` is
   `t_{(A⊗1,1⊗B)} ≫ F3 = G3 ≫ t_{(A,B)}`.
7. *Fourth factor, by naturality.* (N') at `(λ_ A).inv ×ₘ (ρ_ B).inv : (A, B) ⟶ (1 ⊗ A, B ⊗ 1)` is
   `t_{(A,B)} ≫ F4 = G4 ≫ t_{(1⊗A,B⊗1)}`.
8. *Fifth factor, by (a).* In `M × M`, `(1, B) ⊗ (A, 1) = (1 ⊗ A, B ⊗ 1)`, so (a'') at `X = (1, B)`,
   `Y = (A, 1)` is `t_{(1⊗A,B⊗1)} ≫ F5 = G5 ≫ (t_{(1,B)} ⊗ₘ t_{(A,1)})`.
9. *Sixth factor, by (b).* `F6 = (τ_{(1,B)} ≫ λ'_B) ⊗ₘ (τ_{(A,1)} ≫ ρ'_A) = (τ_{(1,B)} ⊗ₘ τ_{(A,1)}) ≫ G6`
   (`tensorHom_comp_tensorHom`), hence `(t_{(1,B)} ⊗ₘ t_{(A,1)}) ≫ F6 = ((t_{(1,B)} ≫ τ_{(1,B)}) ⊗ₘ (t_{(A,1)} ≫ τ_{(A,1)})) ≫ G6
   = (𝟙 ⊗ₘ 𝟙) ≫ G6 = G6` (`Iso.inv_hom_id_app`, `id_tensorHom_id`).
10. *Telescoping.* `c^φ_{A,B} = F1 ≫ F2 ≫ F3 ≫ F4 ≫ F5 ≫ F6 = G1 ≫ (t ⊗ₘ t) ≫ F2 ≫ … (step 4)
    = G1 ≫ G2 ≫ t_{(A⊗1,1⊗B)} ≫ F3 ≫ … (step 5) = G1 ≫ G2 ≫ G3 ≫ t_{(A,B)} ≫ F4 ≫ … (step 6)
    = G1 ≫ G2 ≫ G3 ≫ G4 ≫ t_{(1⊗A,B⊗1)} ≫ F5 ≫ F6 (step 7) = G1 ≫ … ≫ G5 ≫ (t ⊗ₘ t) ≫ F6 (step 8)
    = G1 ≫ … ≫ G6 = c^ψ_{A,B}` (step 9), by associativity of composition. ∎

Only the invertibility of the factors, the naturality of `τ` and the hypotheses (a), (b) are used; the
axioms of `m`, `m'` and their unit constraints `φ_0`, `ψ_0` are not. In Lean the proof is the rewriting
chain of steps 4-10: unfold `jsBraiding`, rewrite with `hτ_lambda`, `hτ_rho` (inverted through
`Iso.inv_comp_eq` on the components), `tensorHom_comp_tensorHom`, the transported (a') and (a'') (from `hτ_tensor`
by `Iso.inv_comp_eq` / `Iso.comp_inv_eq`, or the instance `NatTrans.IsMonoidal e.inv`) at the two pairs
of objects, and `τ.inv.naturality` at the two morphisms, then `Category.assoc`. -/
theorem jsBraiding_eq_of_iso (m m' : Multiplication M) (τ : m.φ ≅ m'.φ)
    (hτ_tensor : ∀ X Y : M × M,
      (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ μ m'.φ X Y = μ m.φ X Y ≫ τ.hom.app (X ⊗ Y))
    (hτ_lambda : ∀ A : M, τ.hom.app (𝟙_ M, A) ≫ m'.lambda.hom.app A = m.lambda.hom.app A)
    (hτ_rho : ∀ A : M, τ.hom.app (A, 𝟙_ M) ≫ m'.rho.hom.app A = m.rho.hom.app A)
    (A B : M) : m.jsBraiding A B = m'.jsBraiding A B := by
  -- (b) inverted (steps 4, 9): `λ_A⁻¹ = λ'_A⁻¹ ≫ t_{(1,A)}`, `ρ_A⁻¹ = ρ'_A⁻¹ ≫ t_{(A,1)}`. `erw`: the
  -- components of `lambda`, `rho` are typed through `(Prod.sectR 1 M ⋙ φ).obj A`, which unfolds to
  -- `φ.obj (1, A)` only at default transparency.
  have hli : ∀ A : M, m.lambda.inv.app A = m'.lambda.inv.app A ≫ τ.inv.app (𝟙_ M, A) := by
    intro A
    erw [← cancel_mono (m.lambda.hom.app A), Iso.inv_hom_id_app, Category.assoc, ← hτ_lambda A,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  have hri : ∀ A : M, m.rho.inv.app A = m'.rho.inv.app A ≫ τ.inv.app (A, 𝟙_ M) := by
    intro A
    erw [← cancel_mono (m.rho.hom.app A), Iso.inv_hom_id_app, Category.assoc, ← hτ_rho A,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  -- (a) solved for `μ φ` (step 3, (a')) and for `δ φ` (step 3, (a''))
  have hμ : ∀ X Y : M × M,
      μ m.φ X Y = (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ μ m'.φ X Y ≫ τ.inv.app (X ⊗ Y) := by
    intro X Y
    rw [← Category.assoc, hτ_tensor X Y, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hδ : ∀ X Y : M × M,
      δ m.φ X Y = τ.hom.app (X ⊗ Y) ≫ δ m'.φ X Y ≫ (τ.inv.app X ⊗ₘ τ.inv.app Y) := by
    intro X Y
    rw [← cancel_epi (μ m.φ X Y), Functor.Monoidal.μ_δ, hμ X Y]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.Monoidal.μ_δ_assoc,
      tensorHom_comp_tensorHom, Iso.hom_inv_id_app, id_tensorHom_id]
  -- the naturality of `τ` (step 3, (N')): `φ.map f = τ_X ≫ ψ.map f ≫ t_Y`
  have hmap : ∀ {X Y : M × M} (f : X ⟶ Y), m.φ.map f = τ.hom.app X ≫ m'.φ.map f ≫ τ.inv.app Y :=
    fun f => (NatIso.naturality_2 τ f).symm
  -- (a'') at `((1, B), (A, 1))` with the object written as the codomain of `φ(l_A⁻¹, r_B⁻¹)` (step 8)
  have hδ' : δ m.φ (𝟙_ M, B) (A, 𝟙_ M) =
      τ.hom.app (𝟙_ M ⊗ A, B ⊗ 𝟙_ M) ≫ δ m'.φ (𝟙_ M, B) (A, 𝟙_ M) ≫
        (τ.inv.app (𝟙_ M, B) ⊗ₘ τ.inv.app (A, 𝟙_ M)) :=
    hδ _ _
  -- substitute the six factors (steps 4-9)
  unfold jsBraiding
  rw [hri, hli, hμ, hmap, hmap, hδ', ← hτ_lambda B, ← hτ_rho A]
  simp only [Category.assoc]
  -- telescope (step 10): merge the first two tensor factors, cancel `t ≫ τ` in each component, merge the
  -- last two, cancel the five remaining `t ≫ τ`. `erw` throughout: at the two tensor factors the target
  -- is type-correct only at default transparency (`Prod.sectL/R`), which also stops `simp`'s `assoc`.
  erw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app, Category.comp_id, Category.comp_id,
    tensorHom_comp_tensorHom, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
  -- the two sides agree up to `(Prod.sectL M 1).obj A = (A, 1)`, `(Prod.sectR 1 M).obj B = (1, B)`
  rfl

/-- Edge case (the node's check): for `m' = m` and `τ` the identity, the hypotheses (a), (b) hold
(`𝟙 ⊗ₘ 𝟙 = 𝟙`, `𝟙 ≫ λ_A = λ_A`, `𝟙 ≫ ρ_A = ρ_A`) and the conclusion is `c^φ = c^φ`; this checks that the
hypotheses are stated with the right types. -/
example (m : Multiplication M) (A B : M) : m.jsBraiding A B = m.jsBraiding A B :=
  jsBraiding_eq_of_iso m m (Iso.refl m.φ) (fun X Y => by simp) (fun A => Category.id_comp _)
    (fun A => Category.id_comp _) A B

end Multiplication

end Cattrace
