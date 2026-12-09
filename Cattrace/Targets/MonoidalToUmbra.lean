import Cattrace.Paper.UmbraOfSymmetricMonoidalData

/-!
# Theorem 6.18: a symmetric monoidal bicategory with 2-dualizable 0-cells is an umbra

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`), Theorem 6.18
(`thm:monoidal_to_umbra`), Section 6 "Monoidal bicategories to umbras", line 1214; its proof, lines 1218-1292,
with Figures `fig:dual_triangle_2`, `fig:triangle_star_invertible`, `fig:dual_triangle_compare`,
`fig:penumbra_functors_B`, `fig:penumbra_maps_B`, `fig:symmetric_shadow`, `fig:compare_3_shadows` (PDF pp. 22-27,
Figures 6.23-6.26, 7.1, 7.2; GOAL.md's "Figure 19" is the PDF's Figure 6.26). DAG node `thm_monoidal_to_umbra`;
a target of `GOAL.md` (row "Theorem 6.18").

The paper's statement, word for word (line 1214):

> **Theorem 6.18.** If `B` is a symmetric monoidal bicategory where each 0-cell is 2-dualizable then `B` is an
> umbra.

## The statement in Lean

Hypotheses, exactly the paper's. `B` is a symmetric monoidal bicategory (Definitions 6.3 and 6.10,
`Cattrace.SymmetricMonoidalBicategory`, DAG node `def_symmetric_monoidal_bicategory`). "Each 0-cell is
2-dualizable" is, for every 0-cell `A`, 2-dualizability data in the form of condition (3) of Definition 6.16
(`Cattrace.TwoDualizableData A`, DAG node `def_2_dualizable`): the 1-dualizability data of Definition 6.4 — a dual
`A*`, `C_A : I → A ⊗ A*`, `E_A : A* ⊗ A → I`, the invertible triangle 2-cells `△_A`, `△_{A*}` — and right duals
`(C*_A, I_C, P_C)` of `C_A` and `(E*_A, C_E, L_E)` of `E_A` (Definition 2.9, Mathlib's `Bicategory.Adjunction`).
The umbra the paper constructs depends on this choice (its functors are built from `C, E, C*, E*`, its structure
maps from `P_C, C_E, I_C, L_E`, its shadow isomorphisms from `△_A` and `△*_A`), so the statement quantifies it,
`data : ∀ A : B, TwoDualizableData A`: the paper's hypothesis is the existence of such data, and the conclusion
holds for every choice.

Conclusion: "`B` is an umbra" means "`B` carries the umbra built from the chosen data" (the node's note), valued in
the symmetric monoidal category `T = (B(I, I), ⊙, U_I, γ)` (DAG node `def_unit_endomorphism_category`,
`Cattrace.EndMonoidal`: product `≫`, unit `𝟙 I`, whiskerings, associator and unitors those of `B`, symmetry `β_`
the Eckmann–Hilton 2-cell). Its data are those named in the node's statement (`Cattrace.Paper.UmbraOfSymmetricMonoidalData`,
`UmbraOfSymmetricMonoidal.umbra data`):

* the four functors `B(A, A) → B(I, I)` of Figure 6.26 (A)-(D) (`Cattrace.Paper.PenumbraFunctorsB`):
  `⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E` (`sh data A`, the shadow of Proposition 6.11),
  `⟨⟨M⟩⟩ = E* ⊙ b_{A*,A} ⊙ (M ⊗ U_{A*}) ⊙ C*` (`dsh data A`, the shadow built from the duals `(E*, C*)`),
  `⟨⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ C*` (`csh data A`) and `⟨M⟩⟩ = E* ⊙ (U_{A*} ⊗ M) ⊙ E` (`esh data A`);
* the structure maps of Figure 6.26 (E)-(L) (`Cattrace.Paper.PenumbraMapsB`): `λ_dsh, λ_esh, λ_sh` by `P_C`,
  `κ_dsh, κ_csh, κ_sh` by `C_E`, `ι_csh` by `I_C`, `ι_esh` by `L_E`, each with the coherence 2-cells of `B`
  (`lambda_dsh data`, ..., `iota_esh data`);
* the shadow isomorphism `θ` of `⟨−⟩` (`theta data M N`, Proposition 6.11's, Figure 6.13) and the shadow isomorphism
  `θ'` of `⟨⟨−⟩⟩` (`thetaDsh data M N`, built from `△*_A` exactly as `θ` is built from `△_A`).

The theorem asserts that these satisfy every axiom of an umbra (Definitions 5.1 and 5.3, the fields of
`Cattrace.Penumbra` and `Cattrace.Umbra`): the thirty-one conjuncts are, in the order of the fields, (1)-(12) the
naturality of the six binary maps in each variable, (13)-(20) the penumbra axioms (P1)-(P8), (21)-(25) the five
shadow axioms of Definition 2.12 for `⟨−⟩` with `θ` (naturality in `M`, in `N`, the hexagon, the two unit triangles),
(26)-(30) the same for `⟨⟨−⟩⟩` with `θ'`, and (31) the umbra axiom `eq:big_square` relating `θ`, `θ'` and the symmetry
`γ` of `T`.

The target is a theorem (a `Prop`) rather than the construction itself, so that its type says *which* umbra: `GOAL.md`
asks for the umbra "whose two shadows are those of Proposition 6.11 built from `(C, E)` and from their duals `(E*, C*)`,
and whose other two functors and structure maps are those of Figure 19", and a `def ... : Umbra B (I ⟶ I)` would
have a type satisfied by any umbra (the comparator compares types). The construction is
`Cattrace.Paper.UmbraOfSymmetricMonoidalData`, as the data of Proposition 6.11 are
`Cattrace.Paper.ShadowOfSymmetricMonoidalData`; this module holds the target theorem only (`dag/README.md` § Modules).
The theorem is proved from the fields of `UmbraOfSymmetricMonoidal.umbra data`; the proofs still to be given are the
`sorry` theorems those fields name (the penumbra squares, the shadow axioms of either side, and
`UmbraOfSymmetricMonoidal.big_square`, DAG node `lem_umbra_square_B`).

## Translation

As in `Cattrace.Paper.PenumbraMapsB`: `B(A, A)` is `A ⟶ A`, `M ⊙ N` (first `M`, then `N`) is `M ≫ N`, `U_A` is `𝟙 A`,
`I` is `unitObj B`; `α_`, `λ_`, `ρ_`, `◁`, `▷` are the associator, unitors and whiskerings of `B`, which on
`B(I, I)` are the associator, unitors and whiskerings of the monoidal category `T` (by `rfl`); `(β_ X Y).hom` is the
symmetry `γ_{X,Y}` of `T`; composition is diagrammatic, `f ≫ g` = "`f` then `g`".

## Proof (DAG node `thm_monoidal_to_umbra`, 14 steps)

Steps 1-10 build the data and prove the axioms (the child nodes named in `Cattrace.Paper.UmbraOfSymmetricMonoidalData`);
steps 11-14 assemble them: the penumbra (step 11, `def_penumbra`), umbra condition (1), the two shadows
(step 12, `prop_shadow`, `lem_dual_shadow`), umbra condition (2), the big square (step 13, `lem_umbra_square_B`),
hence the umbra (step 14). In Lean the thirty-one conjuncts are the thirty-one proof fields of
`UmbraOfSymmetricMonoidal.umbra data`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.EndMonoidal
open Cattrace.PenumbraFunctorsB Cattrace.PenumbraMapsB Cattrace.UmbraOfSymmetricMonoidal

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Theorem 6.18** (Campbell–Ponto, `thm:monoidal_to_umbra`, `iterated_traces.tex` line 1214; DAG node
`thm_monoidal_to_umbra`; target of `GOAL.md`): "If `B` is a symmetric monoidal bicategory where each 0-cell is
2-dualizable then `B` is an umbra" — namely the paper's: for 2-dualizability data `data A` (Definitions 6.4 and 6.16)
chosen for every 0-cell `A`, the functors `⟨−⟩ = sh data`, `⟨⟨−⟩⟩ = dsh data`, `⟨⟨−⟩ = csh data`, `⟨−⟩⟩ = esh data`
(Figure 6.26 (A)-(D)), the structure maps `λ_dsh, κ_dsh, λ_esh, κ_csh, λ_sh, κ_sh, ι_csh, ι_esh` (Figure 6.26
(E)-(L)) and the shadow isomorphisms `θ = theta data` of `⟨−⟩` and `θ' = thetaDsh data` of `⟨⟨−⟩⟩` satisfy the axioms
of an umbra on `B` valued in the symmetric monoidal category `T = B(I, I)` (Definitions 5.1 and 5.3, the fields of
`Cattrace.Umbra`): (1)-(12) the six binary maps are natural in each variable; (13)-(20) the penumbra axioms (P1)-(P8);
(21)-(25) `⟨−⟩` with `θ` is a shadow (naturality in `M`, in `N`, the hexagon, `θ_{M,U} ; ⟨l⟩ = ⟨r⟩`,
`θ_{U,M} ; ⟨r⟩ = ⟨l⟩`); (26)-(30) `⟨⟨−⟩⟩` with `θ'` is a shadow; (31) the square `eq:big_square`,
`κ_csh ; (θ ⊗ id) ; γ ; λ_esh = ⟨⟨a⟩ ; κ_csh ; (id ⊗ θ') ; γ ; λ_esh ; ⟨a⟩⟩`.

Proof: the fourteen steps of the DAG node, in the module docstring; in Lean, the thirty-one proof fields of
`UmbraOfSymmetricMonoidal.umbra data` (`Cattrace.Paper.UmbraOfSymmetricMonoidalData`), whose data are these
functors, maps and isomorphisms by definition. -/
theorem umbraOfSymmetricMonoidal (data : ∀ A : B, TwoDualizableData A) :
    -- (1)-(12): the six binary maps are natural in each variable (Definition 5.1)
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        (dsh data A).map f ▷ (csh data A).obj N ≫ lambda_dsh data M' N =
          lambda_dsh data M N ≫ (dsh data A).map (f ▷ N)) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        (dsh data A).obj M ◁ (csh data A).map g ≫ lambda_dsh data M N' =
          lambda_dsh data M N ≫ (dsh data A).map (M ◁ g)) ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        kappa_dsh data M N ≫ (esh data A).map f ▷ (dsh data A).obj N =
          (dsh data A).map (f ▷ N) ≫ kappa_dsh data M' N) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        kappa_dsh data M N ≫ (esh data A).obj M ◁ (dsh data A).map g =
          (dsh data A).map (M ◁ g) ≫ kappa_dsh data M N') ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        (dsh data A).map f ▷ (sh data A).obj N ≫ lambda_esh data M' N =
          lambda_esh data M N ≫ (esh data A).map (f ▷ N)) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        (dsh data A).obj M ◁ (sh data A).map g ≫ lambda_esh data M N' =
          lambda_esh data M N ≫ (esh data A).map (M ◁ g)) ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        kappa_csh data M N ≫ (sh data A).map f ▷ (dsh data A).obj N =
          (csh data A).map (f ▷ N) ≫ kappa_csh data M' N) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        kappa_csh data M N ≫ (sh data A).obj M ◁ (dsh data A).map g =
          (csh data A).map (M ◁ g) ≫ kappa_csh data M N') ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        (csh data A).map f ▷ (sh data A).obj N ≫ lambda_sh data M' N =
          lambda_sh data M N ≫ (sh data A).map (f ▷ N)) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        (csh data A).obj M ◁ (sh data A).map g ≫ lambda_sh data M N' =
          lambda_sh data M N ≫ (sh data A).map (M ◁ g)) ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        kappa_sh data M N ≫ (sh data A).map f ▷ (esh data A).obj N =
          (sh data A).map (f ▷ N) ≫ kappa_sh data M' N) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        kappa_sh data M N ≫ (sh data A).obj M ◁ (esh data A).map g =
          (sh data A).map (M ◁ g) ≫ kappa_sh data M N') ∧
    -- (13)-(20): the penumbra axioms (P1)-(P8) (Definition 5.1, figure `def:penumbra`)
    (∀ {A : B} (M N P : A ⟶ A),
        kappa_csh data M N ▷ (sh data A).obj P ≫
            (α_ ((sh data A).obj M) ((dsh data A).obj N) ((sh data A).obj P)).hom ≫
            (sh data A).obj M ◁ lambda_esh data N P =
          lambda_sh data (M ≫ N) P ≫ (sh data A).map (α_ M N P).hom ≫ kappa_sh data M (N ≫ P)) ∧
    (∀ {A : B} (M N P : A ⟶ A),
        (dsh data A).obj M ◁ kappa_csh data N P ≫
            (α_ ((dsh data A).obj M) ((sh data A).obj N) ((dsh data A).obj P)).inv ≫
            lambda_esh data M N ▷ (dsh data A).obj P =
          lambda_dsh data M (N ≫ P) ≫ (dsh data A).map (α_ M N P).inv ≫ kappa_dsh data (M ≫ N) P) ∧
    (∀ {A : B} (M N P : A ⟶ A),
        (csh data A).map (α_ M N P).hom ≫ kappa_csh data M (N ≫ P) ≫
            (sh data A).obj M ◁ kappa_dsh data N P =
          kappa_csh data (M ≫ N) P ≫ kappa_sh data M N ▷ (dsh data A).obj P ≫
            (α_ ((sh data A).obj M) ((esh data A).obj N) ((dsh data A).obj P)).hom) ∧
    (∀ {A : B} (P N M : A ⟶ A),
        lambda_dsh data P N ▷ (sh data A).obj M ≫ lambda_esh data (P ≫ N) M =
          (α_ ((dsh data A).obj P) ((csh data A).obj N) ((sh data A).obj M)).hom ≫
            (dsh data A).obj P ◁ lambda_sh data N M ≫ lambda_esh data P (N ≫ M) ≫
            (esh data A).map (α_ P N M).inv) ∧
    (∀ {A : B} (M : A ⟶ A),
        iota_csh data A ▷ (sh data A).obj M ≫ lambda_sh data (𝟙 A) M ≫ (sh data A).map (λ_ M).hom =
          (λ_ ((sh data A).obj M)).hom) ∧
    (∀ {A : B} (M : A ⟶ A),
        (dsh data A).obj M ◁ iota_csh data A ≫ lambda_dsh data M (𝟙 A) ≫ (dsh data A).map (ρ_ M).hom =
          (ρ_ ((dsh data A).obj M)).hom) ∧
    (∀ {A : B} (M : A ⟶ A),
        kappa_sh data M (𝟙 A) ≫ (sh data A).obj M ◁ iota_esh data A ≫ (ρ_ ((sh data A).obj M)).hom =
          (sh data A).map (ρ_ M).hom) ∧
    (∀ {A : B} (M : A ⟶ A),
        kappa_dsh data (𝟙 A) M ≫ iota_esh data A ▷ (dsh data A).obj M ≫ (λ_ ((dsh data A).obj M)).hom =
          (dsh data A).map (λ_ M).hom) ∧
    -- (21)-(25): `⟨−⟩` with `θ` is a shadow (Definition 2.12; umbra condition (1), Proposition 6.11)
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
        (theta data (𝟙 C) M).hom ≫ (sh data C).map (ρ_ M).hom = (sh data C).map (λ_ M).hom) ∧
    -- (26)-(30): `⟨⟨−⟩⟩` with `θ'` is a shadow (umbra condition (1), the second shadow)
    (∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
        (dsh data R).map (f ▷ N) ≫ (thetaDsh data M' N).hom =
          (thetaDsh data M N).hom ≫ (dsh data S).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        (dsh data R).map (M ◁ g) ≫ (thetaDsh data M N').hom =
          (thetaDsh data M N).hom ≫ (dsh data S).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (thetaDsh data (M ≫ N) P).hom ≫ (dsh data T').map (α_ P M N).inv =
          (dsh data R).map (α_ M N P).hom ≫ (thetaDsh data M (N ≫ P)).hom ≫
            (dsh data S).map (α_ N P M).hom ≫ (thetaDsh data N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaDsh data M (𝟙 C)).hom ≫ (dsh data C).map (λ_ M).hom = (dsh data C).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaDsh data (𝟙 C) M).hom ≫ (dsh data C).map (ρ_ M).hom = (dsh data C).map (λ_ M).hom) ∧
    -- (31): the umbra axiom `eq:big_square` (Definition 5.3, condition (2))
    (∀ {A : B} (M N P : A ⟶ A),
        kappa_csh data (M ≫ N) P ≫ (theta data M N).hom ▷ (dsh data A).obj P ≫
            (β_ ((sh data A).obj (N ≫ M)) ((dsh data A).obj P)).hom ≫ lambda_esh data P (N ≫ M) =
          (csh data A).map (α_ M N P).hom ≫ kappa_csh data M (N ≫ P) ≫
            (sh data A).obj M ◁ (thetaDsh data N P).hom ≫
            (β_ ((sh data A).obj M) ((dsh data A).obj (P ≫ N))).hom ≫ lambda_esh data (P ≫ N) M ≫
            (esh data A).map (α_ P N M).hom) :=
  ⟨fun {_} {_ _} f N => (umbra data).lambda_dsh_natural_left f N,
    fun {_} M {_ _} g => (umbra data).lambda_dsh_natural_right M g,
    fun {_} {_ _} f N => (umbra data).kappa_dsh_natural_left f N,
    fun {_} M {_ _} g => (umbra data).kappa_dsh_natural_right M g,
    fun {_} {_ _} f N => (umbra data).lambda_esh_natural_left f N,
    fun {_} M {_ _} g => (umbra data).lambda_esh_natural_right M g,
    fun {_} {_ _} f N => (umbra data).kappa_csh_natural_left f N,
    fun {_} M {_ _} g => (umbra data).kappa_csh_natural_right M g,
    fun {_} {_ _} f N => (umbra data).lambda_sh_natural_left f N,
    fun {_} M {_ _} g => (umbra data).lambda_sh_natural_right M g,
    fun {_} {_ _} f N => (umbra data).kappa_sh_natural_left f N,
    fun {_} M {_ _} g => (umbra data).kappa_sh_natural_right M g,
    fun {_} M N P => (umbra data).associativity_sh M N P,
    fun {_} M N P => (umbra data).associativity_dsh M N P,
    fun {_} M N P => (umbra data).associativity_csh M N P,
    fun {_} P N M => (umbra data).associativity_esh P N M,
    fun {_} M => (umbra data).left_unitality_sh M,
    fun {_} M => (umbra data).right_unitality_dsh M,
    fun {_} M => (umbra data).right_unitality_sh M,
    fun {_} M => (umbra data).left_unitality_dsh M,
    fun {_ _} {_ _} f N => (umbra data).shShadow.θ_naturality_left f N,
    fun {_ _} M {_ _} g => (umbra data).shShadow.θ_naturality_right M g,
    fun {_ _ _} M N P => (umbra data).shShadow.θ_hexagon M N P,
    fun {_} M => (umbra data).shShadow.θ_leftUnitor M,
    fun {_} M => (umbra data).shShadow.θ_rightUnitor M,
    fun {_ _} {_ _} f N => (umbra data).dshShadow.θ_naturality_left f N,
    fun {_ _} M {_ _} g => (umbra data).dshShadow.θ_naturality_right M g,
    fun {_ _ _} M N P => (umbra data).dshShadow.θ_hexagon M N P,
    fun {_} M => (umbra data).dshShadow.θ_leftUnitor M,
    fun {_} M => (umbra data).dshShadow.θ_rightUnitor M,
    fun {_} M N P => (umbra data).big_square M N P⟩

end Cattrace
