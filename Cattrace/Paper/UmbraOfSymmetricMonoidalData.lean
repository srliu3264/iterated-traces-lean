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
import Cattrace.Paper.DualShadow
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting

/-!
# The umbra of Theorem 6.18: the data

The construction behind Theorem 6.18 of J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and
Lefschetz theorems* (arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`,
`thm:monoidal_to_umbra`, line 1214; proof lines 1218-1292 with Figures `fig:dual_triangle_2`,
`fig:triangle_star_invertible`, `fig:dual_triangle_compare`, `fig:penumbra_functors_B`,
`fig:penumbra_maps_B`, `fig:symmetric_shadow`, `fig:compare_3_shadows`; PDF pp. 22-27, Figures 6.23-6.26,
7.1, 7.2): for a symmetric monoidal bicategory `B` with 2-dualizability data
`data A = (A*, C_A, E_A, △_A, △_{A*}, C*_A, E*_A, I_C, P_C, C_E, L_E)` (Definitions 6.4 and 6.16, condition
(3); `Cattrace.TwoDualizableData A`) chosen for every 0-cell `A`, the umbra (Definition 5.3, `Cattrace.Umbra`)
on `B` valued in the symmetric monoidal category `T = (B(I, I), ⊙, U_I, γ)` (`Cattrace.EndMonoidal`,
DAG node `def_unit_endomorphism_category`; product `≫`, unit `𝟙 I`, Eckmann–Hilton symmetry `β_`):

* its four functors are the penumbra functors of `Cattrace.Paper.PenumbraFunctorsB` (DAG node
  `def_penumbra_functors_B`; Figure 6.26 (A)-(D)): `⟨−⟩ = PenumbraFunctorsB.sh data`,
  `⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E` (the shadow of Proposition 6.11), `⟨⟨−⟩⟩ = PenumbraFunctorsB.dsh data`,
  `⟨⟨M⟩⟩ = E* ⊙ b_{A*,A} ⊙ (M ⊗ U_{A*}) ⊙ C*` (the second shadow, from the duals `(E*, C*)`),
  `⟨⟨−⟩ = PenumbraFunctorsB.csh data`, `⟨⟨M⟩ = C ⊙ (M ⊗ U_{A*}) ⊙ C*`, and `⟨−⟩⟩ = PenumbraFunctorsB.esh data`,
  `⟨M⟩⟩ = E* ⊙ (U_{A*} ⊗ M) ⊙ E`;
* its structure maps are those of Figure 6.26 (E)-(L), `Cattrace.Paper.PenumbraMapsB` (DAG node
  `def_penumbra_maps_B`): `λ_dsh, λ_esh, λ_sh` by the evaluation `P_C`, `κ_dsh, κ_csh, κ_sh` by the coevaluation
  `C_E`, `ι_csh` by `I_C`, `ι_esh` by `L_E`, each with the coherence 2-cells of `B`
  (`PenumbraMapsB.lambda_dsh data`, ..., `PenumbraMapsB.iota_esh data`);
* its two shadow isomorphisms are `θ = UmbraOfSymmetricMonoidal.theta data`, the `θ` of Proposition 6.11
  (`ShadowDatum.thetaLower` at the lower data `(data A).toOneDualizableData.toShadowDatum = (A*, C, E, △_A, △_{A*})`,
  DAG node `def_shadow_isomorphism_either_side_lower`, Figure 6.13), and `θ' = UmbraOfSymmetricMonoidal.thetaDsh data`,
  built from `△*_A` exactly as `θ` is built from `△_A` (`ShadowDatum.thetaUpper` at the upper data
  `(data A).upperShadowDatum = (A*, E*, C*, △*_A, △*')` of `def_triangle_star`, DAG node
  `def_shadow_isomorphism_either_side_upper`; the paper's "Proposition 6.11 implies", line 1244, `lem_dual_shadow`).

The bundled umbra is `UmbraOfSymmetricMonoidal.umbra data : Umbra B (unitObj B ⟶ unitObj B)`. The target theorem
`Cattrace.umbraOfSymmetricMonoidal` (`Cattrace.Targets.MonoidalToUmbra`, DAG node `thm_monoidal_to_umbra`) asserts
its axioms for these named functors, maps and isomorphisms; this module holds the data, as
`Cattrace.Paper.ShadowOfSymmetricMonoidalData` holds the data of Proposition 6.11 (a target module holds its target
theorem only, `dag/README.md` § Modules).

## Where each axiom comes from

Every proof field of `umbra data` is a landed theorem (no `sorry` inside the data, AGENTS.md §5):

* the twelve naturalities of the six binary maps: `Cattrace.PenumbraFunctorsB.lambda_dsh_natural_left`, ...,
  `kappa_sh_natural_right` (`Cattrace.Paper.PenumbraMapsBNatural`, DAG node `lem_penumbra_maps_B_natural`);
* (P1) `(data A).associativity_sh_B` (`Cattrace.Paper.PenumbraB.P1`, `lem_penumbra_B_P1`); (P2)
  `PenumbraMapsB.associativity_dsh` (`Cattrace.Paper.PenumbraB_P2`, `lem_penumbra_B_P2`); (P3)
  `PenumbraMapsB.associativity_csh` (`Cattrace.Paper.PenumbraB_P3`, `lem_penumbra_B_P3`); (P4)
  `PenumbraFunctorsB.associativity_esh` (`PenumbraBP4`); (P5) `left_unitality_sh` (`PenumbraBP5`); (P6)
  `right_unitality_dsh` (`PenumbraBP6`); (P7) `right_unitality_sh` (`PenumbraBP7`); (P8) `left_unitality_dsh`
  (`PenumbraBP8`) (DAG nodes `lem_penumbra_B_P4`-`P8`);
* the shadow structure of `⟨−⟩` with `θ`: `TwoDualizableData.shShadowStructure data` of `Cattrace.Paper.DualShadow`
  (`ShadowDatum.shadowStructure` at the lower data, `Cattrace.Paper.ShadowEitherSideShadow`, DAG nodes
  `lem_shadow_either_side`, `prop_shadow`, as in `Cattrace.Paper.ShadowOfSymmetricMonoidalData`);
* the shadow structure of `⟨⟨−⟩⟩` with `θ'`: `TwoDualizableData.dshShadowStructure data` of `Cattrace.Paper.DualShadow`
  (DAG node `lem_dual_shadow`: `ShadowDatum.shadowStructureUpper` at the upper data,
  `Cattrace.Paper.ShadowEitherSideShadowUpper`, DAG node `lem_shadow_either_side_upper`), whose
  fields are `thetaUpper_naturality_left/right` (`lem_shadow_either_side_natural_upper`), `thetaUpper_hexagon`
  (`lem_shadow_either_side_assoc_upper`), `thetaUpper_leftUnitor` (`lem_shadow_either_side_unit_upper`) and
  `thetaUpper_rightUnitor` (`lem_shadow_either_side_unit_left_upper`), as that module records them;
* the big square `eq:big_square`: `big_square` below (DAG node `lem_umbra_square_B`), from the two theorems
  `TwoDualizableData.leftComposite_eq_threeFoldTwistingMap` (`Cattrace.Paper.LeftCompositeEqThreeFoldTwisting`,
  DAG node `lem_left_composite_eq_3_fold_twisting`) and `TwoDualizableData.rightComposite_eq_threeFoldTwistingMap`
  (`Cattrace.Paper.RightCompositeEqThreeFoldTwisting`, `lem_right_composite_eq_3_fold_twisting`), which identify
  the two columns with the 3-fold twisting map `TwoDualizableData.threeFoldTwistingMap`
  (`Cattrace.Paper.ThreeFoldTwistingMap`, `def_3_fold_twisting_map`); both are stated with `sorry` at the time of
  writing, so `#print axioms big_square` shows `sorryAx` through them only.

## Conventions

As in `Cattrace.Paper.PenumbraMapsB`: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `I` is
`unitObj B`; the product of `T = B(I, I)` is `≫`, its whiskerings, associator and unitors those of `B`
(`Cattrace.EndMonoidal.endMonoidalCategory`, by `rfl`), its symmetry `(β_ X Y).hom = unitEndSymmetry X Y`
(`unitEndSymmetricCategory`); the monoidal operations of `T` are written by name
(`MonoidalCategoryStruct.whiskerLeft`, ...) in the statements of this module, to keep clear of the `⊗` of 0-cells
and of the bicategory's `◁`, `▷`, exactly as the landed penumbra-axiom modules write the fields.
-/

universe w v u

open CategoryTheory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal

namespace Cattrace

open MonoidalBicategory

namespace UmbraOfSymmetricMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  (data : ∀ A : B, TwoDualizableData A)

/-- The shadow isomorphism `θ_{M,N} : ⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S` of the first shadow `⟨−⟩` of Theorem 6.18: the `θ` of
Proposition 6.11 (Figure 6.13; `ShadowDatum.thetaLower`, DAG node `def_shadow_isomorphism_either_side_lower`) at
the 1-dualizability data `(A*, C, E, △_A, △_{A*})` of `data R`, `data S` read as lower one-sided data
(`(data A).toOneDualizableData.toShadowDatum`): insert the triangle `△_S` after `M`, rearrange by `γ`, remove
the triangle `△_R` before `M`. `⟨−⟩_A = PenumbraFunctorsB.sh data A` is `shadowFunctor` of that datum by `rfl`
(`TwoDualizableData.sh_eq_shadowFunctor`). -/
abbrev theta {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (PenumbraFunctorsB.sh data R).obj (M ≫ N) ≅ (PenumbraFunctorsB.sh data S).obj (N ≫ M) :=
  ShadowDatum.thetaLower (data R).toOneDualizableData.toShadowDatum
    (data S).toOneDualizableData.toShadowDatum M N

/-- The shadow isomorphism `θ'_{M,N} : ⟨⟨M ⊙ N⟩⟩_R ≅ ⟨⟨N ⊙ M⟩⟩_S` of the second shadow `⟨⟨−⟩⟩` of Theorem 6.18
(the paper's "Proposition 6.11 implies", line 1244; `lem_dual_shadow`): `θ^{up}` of the upper side
(`ShadowDatum.thetaUpper`, DAG node `def_shadow_isomorphism_either_side_upper`) at the upper data
`(A*, E*, C*, △*_A, △*')` of `def_triangle_star` (`(data A).upperShadowDatum`): insert the triangle `△*_S` after
`M`, rearrange by `γ^{up}`, remove `△*_R` before `M`. `⟨⟨−⟩⟩_A = PenumbraFunctorsB.dsh data A` is `shadowFunctor`
of that datum by `rfl` (`TwoDualizableData.dsh_eq_upper_shadowFunctor`). -/
abbrev thetaDsh {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (PenumbraFunctorsB.dsh data R).obj (M ≫ N) ≅ (PenumbraFunctorsB.dsh data S).obj (N ≫ M) :=
  ShadowDatum.thetaUpper (data R).upperShadowDatum (data S).upperShadowDatum M N

/-- The shadow structure of the first shadow `⟨−⟩ = PenumbraFunctorsB.sh data` with `θ = theta data`
(umbra condition (1), Definition 5.3, for `⟨−⟩`; the paper's "Proposition 6.11", step 4 of the DAG node):
`ShadowDatum.shadowStructure` of `lem_shadow_either_side` at the lower data
`fun A => (data A).toOneDualizableData.toShadowDatum`, as `Cattrace.Paper.ShadowOfSymmetricMonoidalData` builds
Proposition 6.11's shadow; `⟨−⟩_A` is `shadowFunctor` of that datum by `rfl`. Its `θ` is `theta data`
(`shShadowStructure_θ`); its axiom fields are the named theorems of `Cattrace.Paper.ShadowEitherSideShadow`.
It is `TwoDualizableData.shShadowStructure data` of `Cattrace.Paper.DualShadow` (the lower twin of `lem_dual_shadow`),
whose type `ShadowStructure (fun A => (data A).sh)` is this one by `rfl`. -/
def shShadowStructure : ShadowStructure (PenumbraFunctorsB.sh data) :=
  TwoDualizableData.shShadowStructure data

@[simp] theorem shShadowStructure_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shShadowStructure data).θ M N = theta data M N :=
  rfl

/-- The shadow structure of the second shadow `⟨⟨−⟩⟩ = PenumbraFunctorsB.dsh data` with `θ' = thetaDsh data`
(umbra condition (1) for `⟨⟨−⟩⟩`; the paper's "Proposition 6.11 implies", line 1244; DAG node step 5,
`lem_dual_shadow`): `ShadowDatum.shadowStructureUpper` of `lem_shadow_either_side_upper` at the upper data
`fun A => (data A).upperShadowDatum = (A*, E*, C*, △*_A, △*')` of `def_triangle_star`; `⟨⟨−⟩⟩_A` is `shadowFunctor`
of that datum by `rfl` (`TwoDualizableData.dsh_eq_upper_shadowFunctor`). Its `θ` is `thetaDsh data`
(`dshShadowStructure_θ`); its axiom fields are the named theorems of `Cattrace.Paper.ShadowEitherSideShadowUpper`
and the modules it imports. It is `TwoDualizableData.dshShadowStructure data` of `Cattrace.Paper.DualShadow`, the
module of `lem_dual_shadow`, whose type `ShadowStructure (fun A => (data A).dsh)` is this one by `rfl`. -/
def dshShadowStructure : ShadowStructure (PenumbraFunctorsB.dsh data) :=
  TwoDualizableData.dshShadowStructure data

@[simp] theorem dshShadowStructure_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (dshShadowStructure data).θ M N = thetaDsh data M N :=
  rfl

/-- **The umbra axiom `eq:big_square`** for the penumbra of Theorem 6.18 (Definition 5.3, condition (2), lines
918-932; DAG node `lem_umbra_square_B`; the field `Umbra.big_square` of `Cattrace.Umbra` in the shape of that field,
with the monoidal operations of `T = B(I, I)` by name): for `M, N, P ∈ B(A, A)`, the left column
`κ_csh^{(M ⊙ N, P)} ; (θ_{M,N} ⊗ id_{⟨⟨P⟩⟩}) ; γ ; λ_esh^{(P, N ⊙ M)}` and the right column
`⟨⟨a_B⟩ ; κ_csh^{(M, N ⊙ P)} ; (id_{⟨M⟩} ⊗ θ'_{N,P}) ; γ ; λ_esh^{(P ⊙ N, M)} ; ⟨a_B⟩⟩` agree as maps
`⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨P ⊙ (N ⊙ M)⟩⟩`, where `θ = theta data` is the shadow isomorphism of `⟨−⟩`, `θ' = thetaDsh data`
that of `⟨⟨−⟩⟩` and `γ = β_` the symmetry of `T` (`Cattrace.EndMonoidal.unitEndSymmetry`).

**Proof** (the node's three steps; the target node's step 13; Campbell–Ponto, lines 1265-1292, Figures 7.1 and 7.2):
(1) the left column equals the 3-fold twisting map `τ_{M,N,P} : ⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨P ⊙ (N ⊙ M)⟩⟩`
(`def_3_fold_twisting_map`, Figure 7.1: insert `△_A` then `△*_A` between `M` and `N` and between `N` and `P`,
rearrange by the symmetric monoidal coherence, cancel the two adjacent pairs `C* ⊙ C` by `P_C`, rearrange again, and
remove the `△*_A` between `P` and `N` and the `△_A` between `N` and `M` by their inverses):
`lem_left_composite_eq_3_fold_twisting`, Figure 7.2, whose regions commute by naturality except one square, the
compatibility "`P_C` after `△*_A` = `△_A⁻¹` after `C_E`" of Figure 6.25 (`lem_dual_triangle_compare`,
`Cattrace.Bicategory.Monoidal.DualTriangleCompare`); (2) the right column equals `τ_{M,N,P}` "similarly"
(`lem_right_composite_eq_3_fold_twisting`, the mirror of Figure 7.2 with the mirrored compatibility square
`lem_dual_triangle_compare_mirror`, `Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror`); (3) hence the two
columns are equal. In Lean, (1) is `TwoDualizableData.leftComposite_eq_threeFoldTwistingMap` and (2) is
`TwoDualizableData.rightComposite_eq_threeFoldTwistingMap`, both stated on exactly the two columns (the
abbreviations `theta`, `thetaDsh` spelled out), so (3) is two rewrites. -/
theorem big_square {A : B} (M N P : A ⟶ A) :
    PenumbraMapsB.kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (theta data M N).hom ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) =
      (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M) (thetaDsh data N P).hom ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom := by
  rw [TwoDualizableData.leftComposite_eq_threeFoldTwistingMap,
    TwoDualizableData.rightComposite_eq_threeFoldTwistingMap]

/-- **The umbra of Theorem 6.18** as a bundled umbra on `B` valued in `T = B(I, I)` (`Cattrace.Umbra`; Campbell–Ponto,
`thm:monoidal_to_umbra`, line 1214, proof lines 1218-1292; DAG node `thm_monoidal_to_umbra`, steps 11-14): the
penumbra functors `⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩` of `PenumbraFunctorsB`, the structure maps of `PenumbraMapsB`, the shadow
structures `shShadowStructure data` (`θ`) and `dshShadowStructure data` (`θ'`), and the big square; every proof
field is the landed theorem named in the module docstring. -/
def umbra : Umbra B (unitObj B ⟶ unitObj B) where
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
  shShadow := shShadowStructure data
  dshShadow := dshShadowStructure data
  big_square M N P := big_square data M N P

@[simp] theorem umbra_sh : (umbra data).sh = PenumbraFunctorsB.sh data := rfl
@[simp] theorem umbra_dsh : (umbra data).dsh = PenumbraFunctorsB.dsh data := rfl
@[simp] theorem umbra_csh : (umbra data).csh = PenumbraFunctorsB.csh data := rfl
@[simp] theorem umbra_esh : (umbra data).esh = PenumbraFunctorsB.esh data := rfl
@[simp] theorem umbra_shShadow : (umbra data).shShadow = shShadowStructure data := rfl
@[simp] theorem umbra_dshShadow : (umbra data).dshShadow = dshShadowStructure data := rfl

/-- The two shadow isomorphisms of the umbra are `θ = theta data` and `θ' = thetaDsh data`, by definition. -/
theorem umbra_shShadow_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (umbra data).shShadow.θ M N = theta data M N := rfl

theorem umbra_dshShadow_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (umbra data).dshShadow.θ M N = thetaDsh data M N := rfl

end UmbraOfSymmetricMonoidal

end Cattrace
