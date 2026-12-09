import Cattrace.Paper.ShadowOfSymmetricMonoidalData

/-!
# Proposition 6.11: the shadow of a symmetric monoidal bicategory with 1-dualizable 0-cells

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Proposition 6.11
(`prop:shadow`), Section 6 "Monoidal bicategories to umbras", line 1085; its proof, lines 1090-1111,
with the circuit after line 1091 (the shadow functor) and Figure `fig:shadow_isomorphism`
(`II-shadow_isomorphism.tex`; PDF Figure 6.13, p. 21, GOAL.md's "Figure 10"; the associativity and unit
axioms are Figures 6.14 and 6.15). DAG node `prop_shadow`; a target of `GOAL.md` (row "Proposition 6.11").

The paper's statement, word for word (lines 1086-1088):

> **Proposition 6.11.** If `B` is a symmetric monoidal bicategory and all 0-cells of `B` are
> 1-dualizable, `B` has a shadow that takes values in the category `B(I, I)`.

## The statement in Lean

Hypotheses, exactly the paper's. `B` is a symmetric monoidal bicategory (Definitions 6.3 and 6.10,
`Cattrace.SymmetricMonoidalBicategory`, DAG node `def_symmetric_monoidal_bicategory`). "All 0-cells of
`B` are 1-dualizable" is, for every 0-cell `A`, a 1-dualizability datum of Definition 6.4
(`Cattrace.OneDualizableData A`, DAG node `def_1_dualizable`): a dual `A*`, 1-cells `C_A : I → A ⊗ A*`
and `E_A : A* ⊗ A → I`, and the two invertible triangle 2-cells `△_A` and `△_{A*}`. The shadow the paper
constructs depends on this choice (its functors are built from `C_A`, `E_A`, its isomorphism from `△_A`),
so the statement quantifies it, `data : ∀ A : B, OneDualizableData A`: the paper's hypothesis is the
existence of such data, and the conclusion holds for every choice.

Conclusion: the paper's shadow is a shadow. The functors `⟨−⟩_A = ShadowOfSymmetricMonoidal.sh data A :
B(A, A) → B(I, I)`, `⟨M⟩_A = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A` (the circuit after line 1091; `sh_obj`),
with the isomorphisms `θ_{M,N} = ShadowOfSymmetricMonoidal.theta data M N : ⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S` of Figure
6.13 (`theta_hom`: insert the triangle `△_S` after `M`, rearrange by `γ`, remove the triangle `△_R` before
`M`), satisfy the axioms of a shadow valued in the hom-category `B(I, I) = (unitObj B ⟶ unitObj B)`
(Definition 2.12, DAG node `def_shadow`, `Cattrace.ShadowStructure`): the five conjuncts are, in order,
the five axiom fields of `ShadowStructure` for `sh := sh data` and `θ := theta data` —
(1) naturality of `θ` in `M`, (2) naturality in `N`, (3) the hexagon, axiom (i), (4) the left unit
triangle, axiom (ii), `θ_{M,U} ; ⟨l⟩ = ⟨r⟩`, (5) the right unit triangle, `θ_{U,M} ; ⟨r⟩ = ⟨l⟩`.

The target is a theorem (a `Prop`) rather than the construction itself, so that its type says *which*
shadow: `GOAL.md` asks for the shadow "given on `M ∈ B(A, A)` by the composite of `C`, `M ⊗ U` and `E`
with the shadow isomorphism of Figure 10", and a `def ... : Shadow B (I ⟶ I)` would have a type satisfied
by any shadow (the comparator compares types). The construction — the functors, `θ`, the
`ShadowStructure` and the bundled `Shadow` — is `Cattrace.Paper.ShadowOfSymmetricMonoidalData`, as the data
of Lemma 5.2 are `Cattrace.Paper.PenumbraDualPair`; this module holds the target theorem only
(`dag/README.md` § Modules). The theorem is proved from the axiom fields of that structure, which is
`lem_shadow_either_side` at the lower data; the proofs still to be given are the named theorems of the
sibling nodes (`thetaLower_naturality_left/right`, `thetaLower_hexagon`, `thetaLower_leftUnitor/rightUnitor`).

## Translation

As in `Cattrace.Paper.ShadowEitherSide`: `B(A, A)` is `A ⟶ A`, `M ⊙ N` (first `M`, then `N`) is `M ≫ N`,
`U_A` is `𝟙 A`, `I` is `unitObj B`, `X ⊗ Y` the tensor of the monoidal bicategory, `b_{X,Y} = braid X Y`
the braiding; `α_`, `λ_`, `ρ_` the associator and unitors of `B` for `⊙`; `◁`, `▷` its whiskerings;
composition is diagrammatic, `f ≫ g` = "`f` then `g`". `(data A).toShadowDatum` is the datum of `A` read as
a lower one-sided datum, field for field (`OneDualizableData.toShadowDatum`, every field `rfl`).

## Proof (DAG node `prop_shadow`, 4 steps)

1. *Hypotheses* (`def_symmetric_monoidal_bicategory`, `def_1_dualizable`, `def_shadow_functor_either_side`):
   `B` symmetric monoidal, and for every `A` the datum `data A = (A*, C_A, E_A, △_A, △_{A*})`, literally a
   lower one-sided datum `(data A).toShadowDatum` with `△' = △_{A*}`.
2. *The shadow functor* (`def_shadow_functor_either_side`): the paper's composite
   `C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A` is `ShadowDatum.shadowFunctor (data A).toShadowDatum = sh data A`, a
   functor `B(A, A) → B(I, I)`.
3. *The shadow isomorphism* (`def_shadow_isomorphism_either_side`, `def_shadow_rearrangement_either_side`):
   Figure 6.13's `Z2 →△ Z3 ↔γ Y3 →△⁻¹ X5` is `thetaLower (data R).toShadowDatum (data S).toShadowDatum M N =
   theta data M N`, with `γ` the explicit rearrangement `gammaLower`.
4. *The axioms* (`lem_shadow_either_side`, `def_shadow`): the general theorem for the lower side at the
   data of step 1, `ShadowDatum.shadowStructure (fun A => (data A).toShadowDatum) =
   ShadowOfSymmetricMonoidal.shadowStructure data`, whose `θ` is `theta data` by definition, gives the five
   axioms for `sh` and `theta`; so they form a shadow on `B` valued in `B(I, I)`, which is the proposition.
-/

universe w v u

open CategoryTheory Bicategory
open Cattrace.ShadowOfSymmetricMonoidal

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Proposition 6.11** (Campbell–Ponto, `prop:shadow`, `iterated_traces.tex` line 1085; DAG node
`prop_shadow`; target of `GOAL.md`): "If `B` is a symmetric monoidal bicategory and all 0-cells of `B` are
1-dualizable, `B` has a shadow that takes values in the category `B(I, I)`" — namely the paper's: for a
1-dualizability datum `data A = (A*, C_A, E_A, △_A, △_{A*})` (Definition 6.4) chosen for every 0-cell `A`,
the functors `⟨−⟩_A = sh data A : B(A, A) → B(I, I)`, `⟨M⟩_A = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A`
(the circuit of the proof, line 1091), with the isomorphisms `θ_{M,N} = theta data M N : ⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S`
of Figure 6.13 (insert the triangle `△_S` after `M`, rearrange by `γ`, remove the triangle `△_R` before
`M`), satisfy the five axioms of a shadow (Definition 2.12, the fields of `Cattrace.ShadowStructure`):
(1) `⟨f ▷ N⟩ ; θ_{M',N} = θ_{M,N} ; ⟨N ◁ f⟩` (naturality in `M`), (2) `⟨M ◁ g⟩ ; θ_{M,N'} = θ_{M,N} ; ⟨g ▷ M⟩`
(naturality in `N`), (3) `θ_{M ⊙ N, P} ; ⟨a⁻¹⟩ = ⟨a⟩ ; θ_{M, N ⊙ P} ; ⟨a⟩ ; θ_{N, P ⊙ M}` (the hexagon, axiom
(i)), (4) `θ_{M, U} ; ⟨l⟩ = ⟨r⟩` and (5) `θ_{U, M} ; ⟨r⟩ = ⟨l⟩` (the unit triangles, axiom (ii)).

Proof: the four steps of the DAG node, in the module docstring; in Lean, the five fields of
`ShadowOfSymmetricMonoidal.shadowStructure data`, the general theorem of `lem_shadow_either_side`
(`ShadowDatum.shadowStructure`) at the lower data `fun A => (data A).toShadowDatum`, whose `θ` is `theta data`
by definition. -/
theorem shadowOfSymmetricMonoidal (data : ∀ A : B, OneDualizableData A) :
    (∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
        (sh data R).map (f ▷ N) ≫ (theta data M' N).hom =
          (theta data M N).hom ≫ (sh data S).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        (sh data R).map (M ◁ g) ≫ (theta data M N').hom =
          (theta data M N).hom ≫ (sh data S).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (theta data (M ≫ N) P).hom ≫ (sh data T').map (α_ P M N).inv =
          (sh data R).map (α_ M N P).hom ≫ (theta data M (N ≫ P)).hom ≫
            (sh data S).map (α_ N P M).hom ≫ (theta data N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta data M (𝟙 C)).hom ≫ (sh data C).map (λ_ M).hom = (sh data C).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta data (𝟙 C) M).hom ≫ (sh data C).map (ρ_ M).hom = (sh data C).map (λ_ M).hom) :=
  ⟨fun {_ _} {_ _} f N => (shadowStructure data).θ_naturality_left f N,
    fun {_ _} M {_ _} g => (shadowStructure data).θ_naturality_right M g,
    fun {_ _ _} M N P => (shadowStructure data).θ_hexagon M N P,
    fun {_} M => (shadowStructure data).θ_leftUnitor M,
    fun {_} M => (shadowStructure data).θ_rightUnitor M⟩

end Cattrace
