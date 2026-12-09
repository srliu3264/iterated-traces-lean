import Cattrace.Paper.Umbra
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.PenumbraB.P1
import Cattrace.Paper.PenumbraB_P2
import Cattrace.Paper.PenumbraB_P3
import Cattrace.Paper.PenumbraBP4
import Cattrace.Paper.PenumbraBP5
import Cattrace.Paper.PenumbraBP6
import Cattrace.Paper.PenumbraBP7
import Cattrace.Paper.PenumbraBP8
import Cattrace.Paper.PenumbraMapsBNatural
import Cattrace.Paper.DualShadowWeak
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Paper.UmbraSquareBWeak

/-!
# Theorem 6.18 over a WEAK symmetric monoidal bicategory: the umbra and its axioms

DAG node `thm_monoidal_to_umbra_weak` (G4; not a target: `GOAL.md`'s weak rows are the Morita bicategory and Theorem 1.1 only, so the
module lives under `Paper/`): Theorem 6.18 of J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`, `thm:monoidal_to_umbra`, line 1214; proof lines 1218-1292 with
Figures `fig:dual_triangle_2`, `fig:triangle_star_invertible`, `fig:dual_triangle_compare`, `fig:penumbra_functors_B`, `fig:penumbra_maps_B`,
`fig:symmetric_shadow`, `fig:compare_3_shadows`; PDF pp. 22-27, Figures 6.23-6.26, 7.1, 7.2) read with the FULLY WEAK Definitions 6.3
(line 963) and 6.10 (line 1052) — Stay's definitions as the paper recalls them (`literature/stay-compact-closed-bicategories/src/ccb.tex`),
every constraint a genuine cell — as `GOAL.md`'s row "Theorem 1.1, weak form" requires (the human's direction of 2026-11-11, `SETUP.md`).
It is the weak twin (`dag/README.md`, the `_weak` rule) of the target `thm_monoidal_to_umbra` (`Cattrace.Targets.MonoidalToUmbra`) with its
data module `Cattrace.Paper.UmbraOfSymmetricMonoidalData`; the umbra it builds is the one the weak Theorem 1.1 (`thm_main_bzn_weak`,
`Cattrace.Targets.MainTheoremWeak`) is stated at.

The paper's statement, word for word (line 1214):

> **Theorem 6.18.** If `B` is a symmetric monoidal bicategory where each 0-cell is 2-dualizable then `B` is an umbra.

## The statement in Lean

Hypotheses, exactly the paper's with "symmetric monoidal bicategory" read weakly. `B` is a symmetric monoidal bicategory in the fully weak
sense (`Cattrace.SymmetricMonoidalBicategoryWeak`, node `def_symmetric_monoidal_bicategory_weak`, with `def_monoidal_bicategory_weak`
through its parents: tensor pseudofunctor with tensorator `χ` and unit constraint `ι`, associator and unitor adjoint equivalences `a, L, R`
with their pseudonaturality cells, the modifications `π, λ, μ, ρ`, the braiding `b` with `b_{(f,g)}`, the hexagon modifications `R, S`,
the syllepsis `ν` and Stay's symmetry axiom). "Each 0-cell is 2-dualizable" is, for every 0-cell `A`, 2-dualizability data in the form of
condition (3) of Definition 6.16 over the weak class (`Cattrace.TwoDualizableDataWeak A`, node `def_2_dualizable_weak`, built on
`def_1_dualizable_weak`): a dual `A*`, `C_A : I → A ⊗ A*`, `E_A : A* ⊗ A → I`, the invertible triangle 2-cells `△_A`, `△_{A*}` (whose words
carry the genuine `L_A⁻¹`, `a`, `R_A`), and right duals `(C*_A, I_C, P_C)` of `C_A` and `(E*_A, C_E, L_E)` of `E_A` (Definition 2.9,
Mathlib's `Bicategory.Adjunction`). The umbra depends on this choice, so the statement quantifies it, `data : ∀ A : B, TwoDualizableDataWeak A`.

Conclusion: "`B` is an umbra" means "`B` carries the umbra built from the chosen data", valued in the symmetric monoidal category
`T = (B(I, I), ⊙, U_I, γ)` of `def_unit_endomorphism_category_weak` (`Cattrace.EndMonoidal`: product `≫`, unit `𝟙 I`, whiskerings, associator
and unitors those of `B`, symmetry `β_` the Eckmann–Hilton 2-cell; `unitEndSymmetricCategoryWeak`,
`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`). Its data are those of the quasistrict construction, whose Lean is written over
the structure's data and was generalized in place to the weak class (G2's Defs/re-bind set of 2026-11-14, `PLAN.md` finding F1):

* the four functors `B(A, A) → B(I, I)` of Figure 6.26 (A)-(D) (`Cattrace.Paper.PenumbraFunctorsB`, node `def_penumbra_functors_B`):
  `⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E` (`sh data A`, the shadow of Proposition 6.11), `⟨⟨M⟩⟩ = E* ⊙ b_{A*,A} ⊙ (M ⊗ U_{A*}) ⊙ C*`
  (`dsh data A`, the second shadow), `⟨⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ C*` (`csh data A`) and `⟨M⟩⟩ = E* ⊙ (U_{A*} ⊗ M) ⊙ E` (`esh data A`);
  no associator or unitor of `⊗` occurs in these four words;
* the structure maps of Figure 6.26 (E)-(L) (`Cattrace.Paper.PenumbraMapsB`, node `def_penumbra_maps_B`): `λ_dsh, λ_esh, λ_sh` by `P_C`,
  `κ_dsh, κ_csh, κ_sh` by `C_E`, `ι_csh` by `I_C`, `ι_esh` by `L_E`, each with the coherence 2-cells of `B` — `χ`, `ι`, `ν`, the unitors —
  now genuine (`lambda_dsh data`, ..., `iota_esh data`);
* the shadow isomorphism `θ` of `⟨−⟩` (`theta_weak data M N`, Proposition 6.11's in weak form, `prop_shadow_weak`, Figure 6.13) and the
  shadow isomorphism `θ'` of `⟨⟨−⟩⟩` (`thetaDsh_weak data M N`, built from `△*_A` exactly as `θ` is from `△_A`, `lem_dual_shadow_weak`),
  both declared in `Cattrace.Paper.UmbraSquareBWeak`.

The theorem `Cattrace.umbraOfSymmetricMonoidal_weak` asserts that these satisfy every axiom of an umbra (Definitions 5.1 and 5.3, the fields
of `Cattrace.Penumbra` and `Cattrace.Umbra`): the thirty-one conjuncts are, in the order of the fields, (1)-(12) the naturality of the six
binary maps in each variable, (13)-(20) the penumbra axioms (P1)-(P8), (21)-(25) the five shadow axioms of Definition 2.12 for `⟨−⟩` with `θ`
(naturality in `M`, in `N`, the hexagon, the two unit triangles), (26)-(30) the same for `⟨⟨−⟩⟩` with `θ'`, and (31) the umbra axiom
`eq:big_square` relating `θ`, `θ'` and the symmetry `γ` of `T`. Its text is that of the target `Cattrace.umbraOfSymmetricMonoidal`
(`Cattrace.Targets.MonoidalToUmbra`, lines 97-247) verbatim with the weak names (`TwoDualizableDataWeak`, `theta_weak`, `thetaDsh_weak`,
`umbra_weak`) and the class read weakly.

The construction is the bundled umbra `UmbraOfSymmetricMonoidal.umbra_weak data : Umbra B (unitObj B ⟶ unitObj B)` below (the weak twin of
`UmbraOfSymmetricMonoidal.umbra`), and the theorem is proved from its thirty-one proof fields, whose data are these functors, maps and
isomorphisms by definition.

## Where each axiom comes from

Every proof field of `umbra_weak data` is a theorem of the library or a named `sorry` of a node (no `sorry` inside the data, `AGENTS.md` §5):

* the twelve naturalities of the six binary maps: `Cattrace.PenumbraFunctorsB.lambda_dsh_natural_left`, ..., `kappa_sh_natural_right`
  (`Cattrace.Paper.PenumbraMapsBNatural`, node `lem_penumbra_maps_B_natural`, cast-free, generalized in place);
* (P1) `(data A).associativity_sh_B` (`Cattrace.Paper.PenumbraB.P1`, `lem_penumbra_B_P1`); (P2) `PenumbraMapsB.associativity_dsh`
  (`Cattrace.Paper.PenumbraB_P2`, `lem_penumbra_B_P2`); (P3) `PenumbraMapsB.associativity_csh` (`Cattrace.Paper.PenumbraB_P3`,
  `lem_penumbra_B_P3`); (P4) `PenumbraFunctorsB.associativity_esh` (`PenumbraBP4`); (P5) `left_unitality_sh` (`PenumbraBP5`);
  (P6) `right_unitality_dsh` (`PenumbraBP6`); (P7) `right_unitality_sh` (`PenumbraBP7`); (P8) `left_unitality_dsh` (`PenumbraBP8`)
  (nodes `lem_penumbra_B_P4`-`P8`) — all generalized in place by the same set, with `χ`, `ι`, `ν` genuine in their words;
* the shadow structure of `⟨−⟩` with `θ`: `shShadowStructure_weak data` below, i.e. `TwoDualizableData.shShadowStructure_weak data` of
  `Cattrace.Paper.DualShadowWeak` (`ShadowOfSymmetricMonoidal.shadowStructure_weak` at the 1-dualizability parts,
  `Cattrace.Paper.ShadowOfSymmetricMonoidalWeak`, node `prop_shadow_weak`; `ShadowDatum.shadowStructure_weak` of
  `Cattrace.Paper.ShadowEitherSideShadowWeak`, node `lem_shadow_either_side_lower_weak`), whose axiom fields are the named theorems
  `thetaLower_naturality_left/right`, `thetaLower_hexagon_weak`, `thetaLower_leftUnitor_weak`, `thetaLower_rightUnitor_weak` of their nodes;
* the shadow structure of `⟨⟨−⟩⟩` with `θ'`: `dshShadowStructure_weak data` below, i.e. `TwoDualizableData.dshShadowStructure_weak data` of
  `Cattrace.Paper.DualShadowWeak` (node `lem_dual_shadow_weak`: `ShadowDatum.shadowStructureUpper_weak` at the upper data,
  `Cattrace.Paper.ShadowEitherSideShadowUpperWeak`, node `lem_shadow_either_side_upper_weak`), whose fields are
  `thetaUpper_naturality_left/right`, `thetaUpper_hexagon_weak`, `thetaUpper_leftUnitor_weak`, `thetaUpper_rightUnitor_weak`;
* the big square `eq:big_square`: `UmbraOfSymmetricMonoidal.big_square_weak` (`Cattrace.Paper.UmbraSquareBWeak`, node
  `lem_umbra_square_B_weak`), a named `sorry` whose proof — both columns equal the weak 3-fold twisting map, Figure 7.2 region by region —
  waits for its six piece nodes, three of them blocked on the human's (A)/(B) (`coord/HUMAN.md`); so `#print axioms` shows `sorryAx`
  through it and through the shadow twins' named sorries.

## Proof of the theorem (DAG node `thm_monoidal_to_umbra_weak`, 14 steps)

Steps 1-10 build the data and prove the axioms (the nodes named above: the data and `△*` (steps 1-3: `def_triangle_star`,
`lem_triangle_star_invertible`, kit-free Lean over `MonoidalBicategoryStruct`), the two shadows (steps 4-5), the functors and maps (6-7),
the naturalities and (P1)-(P8) (8-10)); steps 11-14 assemble them: the penumbra (step 11, `def_penumbra`), umbra condition (1), the two
shadows (step 12, `prop_shadow_weak`, `lem_dual_shadow_weak`), umbra condition (2), the big square (step 13, `lem_umbra_square_B_weak`),
hence the umbra (step 14). In Lean the thirty-one conjuncts are the thirty-one proof fields of `umbra_weak data`.

## Conventions

As in `Cattrace.Paper.PenumbraMapsB` and the quasistrict modules: `B(A, A)` is `A ⟶ A`, `M ⊙ N` (first `M`, then `N`) is `M ≫ N`, `U_A` is
`𝟙 A`, `I` is `unitObj B`; `α_`, `λ_`, `ρ_`, `◁`, `▷` are the associator, unitors and whiskerings of `B`, which on `B(I, I)` are those of
the monoidal category `T` (by `rfl`, `Cattrace.EndMonoidal.endMonoidalCategory`); `(β_ X Y).hom` is the symmetry `γ_{X,Y}` of `T`
(`unitEndSymmetricCategoryWeak`); composition is diagrammatic, `f ≫ g` = "`f` then `g`". `TwoDualizableDataWeak A` is
`TwoDualizableData A` by definition. The two shadow structures are restated in this namespace typed over `PenumbraFunctorsB.sh/dsh data`
(the same terms as `DualShadowWeak`'s, whose types are written over `shadowFunctor` of the data), as the quasistrict
`UmbraOfSymmetricMonoidalData` does (l. 137 / 152), so that `Cattrace.Targets.MainTheoremWeak` is the quasistrict `MainTheorem` word for word.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal

namespace Cattrace

open MonoidalBicategory

namespace UmbraOfSymmetricMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- The shadow structure of the first shadow `⟨−⟩ = PenumbraFunctorsB.sh data` with `θ = theta_weak data` over weak `B` (umbra condition
(1), Definition 5.3, for `⟨−⟩`; the paper's "Proposition 6.11", step 4 of the DAG node; the weak twin of
`UmbraOfSymmetricMonoidal.shShadowStructure`): `TwoDualizableData.shShadowStructure_weak data` of `Cattrace.Paper.DualShadowWeak`
(`ShadowOfSymmetricMonoidal.shadowStructure_weak` at the 1-dualizability parts, `prop_shadow_weak`), whose type
`ShadowStructure (fun A => ((data A).toOneDualizableData.toShadowDatum).shadowFunctor)` is this one by `rfl`
(`TwoDualizableData.sh_eq_shadowFunctor`). Its `θ` is `theta_weak data` (`shShadowStructure_weak_θ`); its axiom fields are the named
theorems of `Cattrace.Paper.ShadowEitherSideShadowWeak` and its sibling twins. -/
def shShadowStructure_weak : ShadowStructure (PenumbraFunctorsB.sh data) :=
  TwoDualizableData.shShadowStructure_weak data

@[simp] theorem shShadowStructure_weak_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shShadowStructure_weak data).θ M N = theta_weak data M N :=
  rfl

/-- The shadow structure of the second shadow `⟨⟨−⟩⟩ = PenumbraFunctorsB.dsh data` with `θ' = thetaDsh_weak data` over weak `B` (umbra
condition (1) for `⟨⟨−⟩⟩`; the paper's "Proposition 6.11 implies", line 1244; step 5 of the DAG node, `lem_dual_shadow_weak`; the weak twin
of `UmbraOfSymmetricMonoidal.dshShadowStructure`): `TwoDualizableData.dshShadowStructure_weak data` of `Cattrace.Paper.DualShadowWeak`
(`ShadowDatum.shadowStructureUpper_weak` at the upper data `fun A => (data A).upperShadowDatum = (A*, E*, C*, △*_A, △*_{A*})` of
`def_triangle_star`), whose type `ShadowStructure (fun A => ShadowDatum.shadowFunctor (data A).upperShadowDatum)` is this one by `rfl`
(`TwoDualizableData.dsh_eq_upper_shadowFunctor`). Its `θ` is `thetaDsh_weak data` (`dshShadowStructure_weak_θ`); its axiom fields are the
named theorems of `Cattrace.Paper.ShadowEitherSideShadowUpperWeak` and the modules it imports. -/
def dshShadowStructure_weak : ShadowStructure (PenumbraFunctorsB.dsh data) :=
  TwoDualizableData.dshShadowStructure_weak data

@[simp] theorem dshShadowStructure_weak_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (dshShadowStructure_weak data).θ M N = thetaDsh_weak data M N :=
  rfl

/-- **The umbra of Theorem 6.18 over a WEAK symmetric monoidal bicategory** as a bundled umbra on `B` valued in `T = B(I, I)`
(`Cattrace.Umbra`; Campbell–Ponto, `thm:monoidal_to_umbra`, line 1214, proof lines 1218-1292, with Definitions 6.3 and 6.10 fully weak;
DAG node `thm_monoidal_to_umbra_weak`, steps 11-14; the weak twin of `UmbraOfSymmetricMonoidal.umbra`): the penumbra functors
`⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩` of `PenumbraFunctorsB`, the structure maps of `PenumbraMapsB`, the shadow structures `shShadowStructure_weak data`
(`θ`) and `dshShadowStructure_weak data` (`θ'`), and the big square `big_square_weak`; every proof field is the theorem named in the module
docstring (the naturalities and (P1)-(P8) proved, generalized in place; the shadow axioms and the big square the named sorries of their
weak nodes). -/
def umbra_weak : Umbra B (unitObj B ⟶ unitObj B) where
  sh := PenumbraFunctorsB.sh data
  dsh := PenumbraFunctorsB.dsh data
  csh := PenumbraFunctorsB.csh data
  esh := PenumbraFunctorsB.esh data
  lambda_dsh M N := PenumbraMapsB.lambda_dsh data M N
  kappa_dsh M N := PenumbraMapsB.kappa_dsh data M N
  lambda_esh M N := PenumbraMapsB.lambda_esh data M N
  kappa_csh M N := PenumbraMapsB.kappa_csh data M N
  lambda_sh M N := PenumbraMapsB.lambda_sh data M N
  kappa_sh M N := PenumbraMapsB.kappa_sh data M N
  lambda_dsh_natural_left f N := PenumbraFunctorsB.lambda_dsh_natural_left data f N
  lambda_dsh_natural_right M _ _ g := PenumbraFunctorsB.lambda_dsh_natural_right data M g
  kappa_dsh_natural_left f N := PenumbraFunctorsB.kappa_dsh_natural_left data f N
  kappa_dsh_natural_right M _ _ g := PenumbraFunctorsB.kappa_dsh_natural_right data M g
  lambda_esh_natural_left f N := PenumbraFunctorsB.lambda_esh_natural_left data f N
  lambda_esh_natural_right M _ _ g := PenumbraFunctorsB.lambda_esh_natural_right data M g
  kappa_csh_natural_left f N := PenumbraFunctorsB.kappa_csh_natural_left data f N
  kappa_csh_natural_right M _ _ g := PenumbraFunctorsB.kappa_csh_natural_right data M g
  lambda_sh_natural_left f N := PenumbraFunctorsB.lambda_sh_natural_left data f N
  lambda_sh_natural_right M _ _ g := PenumbraFunctorsB.lambda_sh_natural_right data M g
  kappa_sh_natural_left f N := PenumbraFunctorsB.kappa_sh_natural_left data f N
  kappa_sh_natural_right M _ _ g := PenumbraFunctorsB.kappa_sh_natural_right data M g
  iota_csh A := PenumbraMapsB.iota_csh data A
  iota_esh A := PenumbraMapsB.iota_esh data A
  associativity_sh M N P := (data _).associativity_sh_B M N P
  associativity_dsh M N P := PenumbraMapsB.associativity_dsh data M N P
  associativity_csh M N P := PenumbraMapsB.associativity_csh data M N P
  associativity_esh P N M := PenumbraFunctorsB.associativity_esh data P N M
  left_unitality_sh M := PenumbraFunctorsB.left_unitality_sh data M
  right_unitality_dsh M := PenumbraFunctorsB.right_unitality_dsh data M
  right_unitality_sh M := PenumbraFunctorsB.right_unitality_sh data M
  left_unitality_dsh M := PenumbraFunctorsB.left_unitality_dsh data M
  shShadow := shShadowStructure_weak data
  dshShadow := dshShadowStructure_weak data
  big_square M N P := big_square_weak data M N P

@[simp] theorem umbra_weak_sh : (umbra_weak data).sh = PenumbraFunctorsB.sh data := rfl
@[simp] theorem umbra_weak_dsh : (umbra_weak data).dsh = PenumbraFunctorsB.dsh data := rfl
@[simp] theorem umbra_weak_csh : (umbra_weak data).csh = PenumbraFunctorsB.csh data := rfl
@[simp] theorem umbra_weak_esh : (umbra_weak data).esh = PenumbraFunctorsB.esh data := rfl
@[simp] theorem umbra_weak_shShadow : (umbra_weak data).shShadow = shShadowStructure_weak data := rfl
@[simp] theorem umbra_weak_dshShadow : (umbra_weak data).dshShadow = dshShadowStructure_weak data := rfl

/-- The two shadow isomorphisms of the weak umbra are `θ = theta_weak data` and `θ' = thetaDsh_weak data`, by definition. -/
theorem umbra_weak_shShadow_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (umbra_weak data).shShadow.θ M N = theta_weak data M N := rfl

theorem umbra_weak_dshShadow_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (umbra_weak data).dshShadow.θ M N = thetaDsh_weak data M N := rfl

end UmbraOfSymmetricMonoidal

open Cattrace.PenumbraFunctorsB Cattrace.PenumbraMapsB Cattrace.UmbraOfSymmetricMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Theorem 6.18 over a WEAK symmetric monoidal bicategory** (Campbell–Ponto, `thm:monoidal_to_umbra`, `iterated_traces.tex` line 1214,
with Definitions 6.3 and 6.10 fully weak; DAG node `thm_monoidal_to_umbra_weak`, the weak twin of the target `thm_monoidal_to_umbra`; not a
target): "If `B` is a symmetric monoidal bicategory where each 0-cell is 2-dualizable then `B` is an umbra" — namely the paper's: for
2-dualizability data `data A` (Definitions 6.4 and 6.16 over the weak class, `TwoDualizableDataWeak`) chosen for every 0-cell `A`, the
functors `⟨−⟩ = sh data`, `⟨⟨−⟩⟩ = dsh data`, `⟨⟨−⟩ = csh data`, `⟨−⟩⟩ = esh data` (Figure 6.26 (A)-(D)), the structure maps
`λ_dsh, κ_dsh, λ_esh, κ_csh, λ_sh, κ_sh, ι_csh, ι_esh` (Figure 6.26 (E)-(L), their coherence cells genuine) and the shadow isomorphisms
`θ = theta_weak data` of `⟨−⟩` and `θ' = thetaDsh_weak data` of `⟨⟨−⟩⟩` satisfy the axioms of an umbra on `B` valued in the symmetric
monoidal category `T = B(I, I)` (Definitions 5.1 and 5.3, the fields of `Cattrace.Umbra`): (1)-(12) the six binary maps are natural in each
variable; (13)-(20) the penumbra axioms (P1)-(P8); (21)-(25) `⟨−⟩` with `θ` is a shadow (naturality in `M`, in `N`, the hexagon,
`θ_{M,U} ; ⟨l⟩ = ⟨r⟩`, `θ_{U,M} ; ⟨r⟩ = ⟨l⟩`); (26)-(30) `⟨⟨−⟩⟩` with `θ'` is a shadow; (31) the square `eq:big_square`,
`κ_csh ; (θ ⊗ id) ; γ ; λ_esh = ⟨⟨a⟩ ; κ_csh ; (id ⊗ θ') ; γ ; λ_esh ; ⟨a⟩⟩`. The text of the target `Cattrace.umbraOfSymmetricMonoidal`
verbatim with the weak names.

Proof: the fourteen steps of the DAG node, in the module docstring; in Lean, the thirty-one proof fields of
`UmbraOfSymmetricMonoidal.umbra_weak data`, whose data are these functors, maps and isomorphisms by definition. -/
theorem umbraOfSymmetricMonoidal_weak (data : ∀ A : B, TwoDualizableDataWeak A) :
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
        (sh data R).map (f ▷ N) ≫ (theta_weak data M' N).hom =
          (theta_weak data M N).hom ≫ (sh data S).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        (sh data R).map (M ◁ g) ≫ (theta_weak data M N').hom =
          (theta_weak data M N).hom ≫ (sh data S).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (theta_weak data (M ≫ N) P).hom ≫ (sh data T').map (α_ P M N).inv =
          (sh data R).map (α_ M N P).hom ≫ (theta_weak data M (N ≫ P)).hom ≫
            (sh data S).map (α_ N P M).hom ≫ (theta_weak data N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta_weak data M (𝟙 C)).hom ≫ (sh data C).map (λ_ M).hom = (sh data C).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta_weak data (𝟙 C) M).hom ≫ (sh data C).map (ρ_ M).hom = (sh data C).map (λ_ M).hom) ∧
    -- (26)-(30): `⟨⟨−⟩⟩` with `θ'` is a shadow (umbra condition (1), the second shadow)
    (∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
        (dsh data R).map (f ▷ N) ≫ (thetaDsh_weak data M' N).hom =
          (thetaDsh_weak data M N).hom ≫ (dsh data S).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        (dsh data R).map (M ◁ g) ≫ (thetaDsh_weak data M N').hom =
          (thetaDsh_weak data M N).hom ≫ (dsh data S).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (thetaDsh_weak data (M ≫ N) P).hom ≫ (dsh data T').map (α_ P M N).inv =
          (dsh data R).map (α_ M N P).hom ≫ (thetaDsh_weak data M (N ≫ P)).hom ≫
            (dsh data S).map (α_ N P M).hom ≫ (thetaDsh_weak data N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaDsh_weak data M (𝟙 C)).hom ≫ (dsh data C).map (λ_ M).hom = (dsh data C).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaDsh_weak data (𝟙 C) M).hom ≫ (dsh data C).map (ρ_ M).hom = (dsh data C).map (λ_ M).hom) ∧
    -- (31): the umbra axiom `eq:big_square` (Definition 5.3, condition (2))
    (∀ {A : B} (M N P : A ⟶ A),
        kappa_csh data (M ≫ N) P ≫ (theta_weak data M N).hom ▷ (dsh data A).obj P ≫
            (β_ ((sh data A).obj (N ≫ M)) ((dsh data A).obj P)).hom ≫ lambda_esh data P (N ≫ M) =
          (csh data A).map (α_ M N P).hom ≫ kappa_csh data M (N ≫ P) ≫
            (sh data A).obj M ◁ (thetaDsh_weak data N P).hom ≫
            (β_ ((sh data A).obj M) ((dsh data A).obj (P ≫ N))).hom ≫ lambda_esh data (P ≫ N) M ≫
            (esh data A).map (α_ P N M).hom) :=
  ⟨fun {_} {_ _} f N => (umbra_weak data).lambda_dsh_natural_left f N,
    fun {_} M {_ _} g => (umbra_weak data).lambda_dsh_natural_right M g,
    fun {_} {_ _} f N => (umbra_weak data).kappa_dsh_natural_left f N,
    fun {_} M {_ _} g => (umbra_weak data).kappa_dsh_natural_right M g,
    fun {_} {_ _} f N => (umbra_weak data).lambda_esh_natural_left f N,
    fun {_} M {_ _} g => (umbra_weak data).lambda_esh_natural_right M g,
    fun {_} {_ _} f N => (umbra_weak data).kappa_csh_natural_left f N,
    fun {_} M {_ _} g => (umbra_weak data).kappa_csh_natural_right M g,
    fun {_} {_ _} f N => (umbra_weak data).lambda_sh_natural_left f N,
    fun {_} M {_ _} g => (umbra_weak data).lambda_sh_natural_right M g,
    fun {_} {_ _} f N => (umbra_weak data).kappa_sh_natural_left f N,
    fun {_} M {_ _} g => (umbra_weak data).kappa_sh_natural_right M g,
    fun {_} M N P => (umbra_weak data).associativity_sh M N P,
    fun {_} M N P => (umbra_weak data).associativity_dsh M N P,
    fun {_} M N P => (umbra_weak data).associativity_csh M N P,
    fun {_} P N M => (umbra_weak data).associativity_esh P N M,
    fun {_} M => (umbra_weak data).left_unitality_sh M,
    fun {_} M => (umbra_weak data).right_unitality_dsh M,
    fun {_} M => (umbra_weak data).right_unitality_sh M,
    fun {_} M => (umbra_weak data).left_unitality_dsh M,
    fun {_ _} {_ _} f N => (umbra_weak data).shShadow.θ_naturality_left f N,
    fun {_ _} M {_ _} g => (umbra_weak data).shShadow.θ_naturality_right M g,
    fun {_ _ _} M N P => (umbra_weak data).shShadow.θ_hexagon M N P,
    fun {_} M => (umbra_weak data).shShadow.θ_leftUnitor M,
    fun {_} M => (umbra_weak data).shShadow.θ_rightUnitor M,
    fun {_ _} {_ _} f N => (umbra_weak data).dshShadow.θ_naturality_left f N,
    fun {_ _} M {_ _} g => (umbra_weak data).dshShadow.θ_naturality_right M g,
    fun {_ _ _} M N P => (umbra_weak data).dshShadow.θ_hexagon M N P,
    fun {_} M => (umbra_weak data).dshShadow.θ_leftUnitor M,
    fun {_} M => (umbra_weak data).dshShadow.θ_rightUnitor M,
    fun {_} M N P => (umbra_weak data).big_square M N P⟩

end Cattrace
