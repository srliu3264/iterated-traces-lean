import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.AdjEquivTransport
import Cattrace.DoubleCategory.Functor
import Cattrace.DoubleCategory.Transformation
import Cattrace.DoubleCategory.Prod
import Cattrace.DoubleCategory.Horizontal
import Cattrace.DoubleCategory.HorizontalMap
import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.Fibrant
import Cattrace.DoubleCategory.SymmetricMonoidal
import Cattrace.DoubleCategory.MonoidalPseudomonoid
import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.CompanionAdjunction
import Cattrace.DoubleCategory.CompanionTensor
import Cattrace.DoubleCategory.CompanionTransportFunctorial
import Cattrace.DoubleCategory.ThetaHComp
import Cattrace.DoubleCategory.ThetaUnit
import Cattrace.DoubleCategory.ThetaTensor
import Cattrace.DoubleCategory.ThetaTensorator
import Cattrace.DoubleCategory.ThetaConjoint
import Cattrace.DoubleCategory.Hat
import Cattrace.DoubleCategory.HatWhisker
import Cattrace.DoubleCategory.HatIndependence
import Cattrace.DoubleCategory.HatNaturality
import Cattrace.DoubleCategory.HatCoherence
import Cattrace.DoubleCategory.ThetaCalculus
import Cattrace.DoubleCategory.HatCellKit

/-!
# Shulman's Theorem 5.1: the horizontal bicategory of a fibrant symmetric monoidal double category is a
symmetric monoidal bicategory in the fully weak sense

DAG node `shulman_symmetric_5_1`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Theorem 5.1 (`thm:mon11-monbi`,
statement lines 1654-1658: "If `D` is a fibrant monoidal double category, then `H(D)` is a monoidal bicategory. If `D` is
braided, so is `H(D)`, and if `D` is symmetric, so is `H(D)`"; proof lines 1672-1823), cited by the paper (Campbell–Ponto,
`iterated_traces.tex` lines 2251-2256 and 2404-2408) as the construction of its symmetric monoidal bicategories of
bimodules. Shulman states the conclusion for Gurski's monoidal bicategories and McCrudden's braided, sylleptic and
symmetric ones; here it is stated directly with the project's fully weak classes (Stay's definitions, the paper's
Definitions 6.3 and 6.10): `Cattrace.MonoidalBicategoryWeak`, `BraidedMonoidalBicategoryWeak`,
`SyllepticMonoidalBicategoryWeak`, `SymmetricMonoidalBicategoryWeak` (`Cattrace.Bicategory.Monoidal.Weak.*`,
`coord/changes/weak_classes.md`), whose data and axioms are Stay's.
Stated and compiled 2026-11-13 by G4 (`lean/.sandbox/G4/shulman_symmetric_5_1/DESIGN.md` records the design, the answers of
G1 and G3 it follows, and the compile): every definitional-equality claim of the design (`rfl` lemmas, the `HEq.rfl`
arguments of the transports) elaborates.

Let `D` be a symmetric monoidal double category on `D₀` (`Cattrace.SymmetricMonoidalDoubleCategory`, over Mathlib's
`SymmetricCategory D₀` and `Cattrace.MonoidalDoubleCategory D₀`) that is fibrant with chosen companions and conjoints
(`Cattrace.DoubleCategory.Fibrant D₀`). The main declaration,
`Cattrace.DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak : SymmetricMonoidalBicategoryWeak (Horizontal D₀)`,
makes the horizontal bicategory `H(D)` (`Cattrace.DoubleCategory.Horizontal`, node `def_horizontal_bicategory`) a
symmetric monoidal bicategory with the structure the node lists:

* (i) `⊗_H := H(⊗) ∘ ofProd : H(D) × H(D) → H(D)` (`tensorH`; `Horizontal.map` of the tensor double functor
  `MonoidalDoubleCategory.tensorFunctor`, node `lem_monoidal_double_category_pseudomonoid` (a), reindexed by the strict
  identification `ofProd : H(D) × H(D) → H(D × D)` of node `def_double_category_prod` (P1)); its unit constraint is
  `u⁻¹` and its tensorator is `x⁻¹` (up to the identity constraints of `ofProd`, see LEAN SHAPE); the unit 0-cell is
  `I = 𝟙_ D₀` (`unitH`). Shulman lines 1679-1683.
* (ii) the associator `a = â`, the hat (Theorem 4.6, `Cattrace.DoubleCategory.Hat`) of the associativity
  transformation `a : ⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)` of `D` (`MonoidalDoubleCategory.associatorIso`), with components the
  chosen companions `â_{X,Y,Z}` of `a_{X,Y,Z}`, adjoint inverse the chosen conjoints `ǎ_{X,Y,Z}` (Lemma 3.20's companion
  structures `c20` on them), unit and counit those of Lemma 3.21 (`Companion.adjEquiv`), naturality 2-cells the hat
  cells of Theorem 4.6 (i); likewise `L = L̂`, `R = R̂` from `leftUnitorTransIso`, `rightUnitorTransIso`
  (`assocAdjEquiv`, `lunitAdjEquiv`, `runitAdjEquiv`). Shulman lines 1684-1691.
* (iii) the pentagonator `π` and the 2-unitors `λ`, `μ`, `ρ` are the canonical isomorphisms `θ` of Lemma 3.8
  (`Companion.theta`) between the syntactic companion structures of the two sides (Lemmas 3.12, 3.13, 3.17:
  `Companion.unit`, `Companion.comp`, `Companion.tensorUnit`, `Companion.unitTensor`), which are companions of one
  vertical isomorphism of `D₀` because the pentagon and the three unit equations hold in `D₀` (`Companion.cast` along
  Mathlib's `pentagon`, `leftUnitor_tensor_hom`, `triangle`, `rightUnitor_tensor_hom`): `pentagonatorH`,
  `leftTwoUnitorH`, `middleTwoUnitorH`, `rightTwoUnitorH`. Shulman lines 1692-1719.
* (iv) the braiding `b = ŝ`, the hat of `s : ⊗ ⇒ ⊗ ∘ τ` (`SymmetricMonoidalDoubleCategory.braidingTransIso`), and
  the hexagon modifications `R`, `S` as `θ`'s for the two hexagons of `D₀` (`braidAdjEquiv`, `hexagonRH`, `hexagonSH`).
  Shulman lines 1739-1793.
* (v) the syllepsis `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ U_{X⊗Y}`, the `θ` between the composite structure of Lemma 3.13 on
  `ŝ ⊙ ŝ` (a companion of `s_{Y,X} ∘ s_{X,Y} = 1`, `SymmetricCategory.symmetry`) and Lemma 3.12's structure on
  `U_{X⊗Y}` (`syllepsisH`). Shulman lines 1795-1804, Remark 5.2.
* (vi) every axiom of the four classes — the modification axioms of `π, λ, μ, ρ, R, S, ν`, (A1), (U1)-(U4), the four
  braided axioms, the two syllepsis axioms and the symmetry axiom — is a named theorem with `sorry` whose docstring
  carries the node's proof: both sides are `θ`'s between the same two companion structures of one vertical
  isomorphism of `D₀`, hence equal by the uniqueness of Lemma 3.8 (`lem_hat_coherence`; the cells are `θ`'s by
  Lemmas 3.11, 3.14, 3.15, 3.19, 4.10 and the nodes `lem_theta_tensorator`, `lem_theta_assoc`,
  `lem_theta_conjoint_cells`). Shulman lines 1720-1737, 1770-1778, 1805-1822.

## Design: how the hats meet the endpoint pseudofunctors of the class

The class `Cattrace.MonoidalBicategoryStruct` fixes the endpoints of its adjoint equivalences as the pseudofunctors
`assocSource B tensor = prodAssocInv ∘ ((tensor × 1) ∘ tensor)`, `assocTarget`, `leftUnitSource B tensor I = sectR I ∘
tensor`, `rightUnitSource`, `Pseudofunctor.id B`, and `braidTarget B tensor = swap ∘ tensor`
(`Cattrace.Bicategory.Monoidal.Struct`, `Weak.Braided`), built with Mathlib's `Pseudofunctor.comp` and `prod`. The hats
of Theorem 4.6 are typed between `Horizontal.map F` and `Horizontal.map G` for double functors `F, G`
(`tensorLeftAssoc`, `tensorRightAssoc`, `tensorUnitLeft`, `tensorUnitRight`, `DoubleFunctor.id`, `tensorFunctor`,
`tensorSwap` of `MonoidalPseudomonoid`), on `Horizontal (D₀ × D₀ × D₀)` rather than on `Horizontal D₀ × (Horizontal D₀
× Horizontal D₀)`. The two agree on 0-cells and 1-cells **definitionally** and on 2-cells and constraint cells only
**propositionally** (`Horizontal.map_comp` and `map_prod` are theorems, not `rfl`: the boundary witnesses of `mapSq`
and the `map₂Iso (Iso.refl)` factors of `Pseudofunctor.comp`). So:

1. the six identifications are **named theorems** (`assocSource_eq`, `assocTarget_eq`, `leftUnitSource_eq`,
   `rightUnitSource_eq`, `braidTarget_eq`; `Horizontal.map_id` is landed), equalities of pseudofunctors proved as
   `map_prod` was, by `pseudofunctor_mk_eq_mk` (stage 3: named `sorry` here);
2. a pseudonatural adjoint equivalence is **transported** along such equalities by
   `Cattrace.Pseudofunctor.AdjEquiv.transport`, which takes the components and naturality cells of the transported
   transformations as explicit arguments equal (`HEq`) to the given ones, so that the components of the class fields
   are **definitionally** the hats' components (`assoc X Y Z = â_{X,Y,Z}` by `rfl`, `assoc_eq`), while the three
   `StrongTrans` axioms and the modification axioms of the unit and counit are inherited by `subst`
   (`StrongTrans.transport`, no `sorry`); the reindexing `H(D) × (H(D) × H(D)) → H(D × (D × D))` is the pre-whiskering
   `AdjEquiv.precomp` by the strict pseudofunctor `ofProd₃` (`Cattrace.Pseudofunctor.StrongTrans.precomp`, on the
   nose). These two constructions are generic and are the kit module `Cattrace.Bicategory.AdjEquivTransport` (node
   `def_pseudonatural_adjoint_equivalence_transport`, upstream of `Cattrace.Bicategory.Monoidal.Struct`; defined by
   `subst`, not through `AdjEquiv.castId`), which this module imports;
3. **one registered instance.** The seven lower layers — `monoidalBicategoryStruct`, `monoidalBicategoryWeak`,
   `braidedMonoidalBicategoryStructWeak`, `braidedMonoidalBicategoryHexStructWeak`, `braidedMonoidalBicategoryWeak`,
   `syllepticMonoidalBicategoryStructWeak`, `syllepticMonoidalBicategoryWeak` — are `@[reducible] noncomputable def`s,
   each the explicit parent (`toMonoidalBicategoryStruct := monoidalBicategoryStruct`, …) of the next, made
   `local instance`s inside `section Construction` only so that the axioms of the next layer can be stated against them.
   The single `instance` is `symmetricMonoidalBicategoryWeak`, after the section, whose `where` names
   `syllepticMonoidalBicategoryWeak` as its parent (G1's class owner, 2026-11-13: a second registered instance on
   `Horizontal D₀` would give two spellings of `⊗`). Every lower-class goal on `Horizontal D₀` resolves through the
   projections of that one constant, and the `rfl` lemmas of the last section are stated under it. Shulman's first
   clause (`D` monoidal, not braided) is the term `monoidalBicategoryWeak`, for `letI`, never an instance.

Every modification of the class is given by its components, which are `θ`'s between **named** syntactic companion
structures (`pentSrcStruct`, `pentTgtStruct`, …), so that the stage-3 proofs of the axioms can cite the structures
by name; the vertical equations of `D₀` they are cast along are the lemmas `pentagon_vert`, `leftUnitor_tensor_vert`,
`middleUnitor_vert`, `rightUnitor_tensor_vert`, `hexagon_forward_vert`, `hexagon_reverse_vert` (proved).

## LEAN SHAPE (verified by the compile of 2026-11-13; for the users `thm_morita_symmetric_monoidal`, `lem_theta_tensorator`, `lem_hat_coherence`)

* The tensorator of the class is `(tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g')` literally (the class has no tensorator field;
  `lem_theta_tensorator` speaks of `(tensorFun B).mapComp (f̂ ×ₘ ĝ) (f̂' ×ₘ ĝ')`). In this model it is
  `(map ⊗).map₂Iso (Iso.refl _) ≪≫ (interchange f g f' g').symm.toIso` by the formula of `Pseudofunctor.comp`, i.e. `x⁻¹`
  after `map₂_id`/`mapG_idSq` and `Category.id_comp` — a property of the model, `tensorH_mapComp_hom`; likewise
  `tensorH.mapId (X, Y)` is `u⁻¹` up to `map₂Iso (Iso.refl)`.
* The adjoint inverses `assocInv X Y Z`, `lunitInv`, `runitInv`, `braidInv` are the chosen conjoints as 1-cells
  (`(Fibrant.conjoint _).check`), carrying the companion structures `c20` of Lemma 3.20, which are companions of
  `inv (α_ X Y Z).hom` (`CategoryTheory.inv`, the form `Transformation.isoOfComponents` produces), not of
  `(α_ X Y Z).inv`: the vertical equations of the hexagon `S` are stated with `inv (…).hom` and
  `IsIso.Iso.inv_hom` (as `MonoidalPseudomonoid.hexagon_reverse` does).
* The unit and counit of the four adjoint equivalences are those of `Companion.adjEquiv` (Lemma 3.21), whose `hom`s
  are `θ_{U, f̂ ⊙ f̌}` and `θ_{f̌ ⊙ f̂, U}` (`Companion.adjUnit_eq_theta`, `adjCounit_eq_theta`): node
  `lem_theta_conjoint_cells` (2) is already in the library in this form.
* The naturality 2-cells of `a`, `L`, `R`, `b` (`assocNat`, `lunitNat`, `runitNat`, `braidNat` of the Struct helpers) are
  the hat cells `Transformation.hatCell` at the chosen companions (`assocNat_hom`, `rfl`); at companion 1-cells they are
  `θ`'s by Lemma 4.10 (`HatNaturality.hat_naturality_hom_eq_theta`, `check_naturality_hom_eq_theta`), with the
  syntactic structures on the nose through `CompanionTransportFunctorial.map_tensorLeftAssoc` and its five siblings.
* The eqToHom shapes of `Hat.hatComp_assoc`, `hatComp_id_left/right` and `HatWhisker.chi_assoc` do not enter the
  statement; they enter the proofs of the axioms only through `lem_hat_coherence`.

## The proofs of the axioms (G3's answers of 2026-11-13, `lean/.sandbox/G3/stage3_hat/G4_5_1_ANSWERS.md`)

Every hat-expressible transformation `P` is **literally** `hatOf p (syn P)` for the syntactic family `syn P` (chosen
companion for a hat; `Companion.comp`, right-nested as `≫` is, for `≫` — `HatComp.hatCell_vcomp'`; `Companion.map L` for
post-whiskering by `𝓗(L)` — `HatWhisker.hatCell_whiskerRight`, which at `L = ⊗` on a pair family `prod ĉ (unit B)` is
`Companion.tensorUnit ĉ B` by `rfl`; reindexing for pre-whiskering, on the nose; `Companion.unit` for `𝟙 (𝓗 F)`, whose cells
are `hatCell (𝟙 F) unit` — to be named `hatCell_id_unit`). So the syntactic structures below (`pentSrcStruct`, …) ARE
`syn` of the class's source and target transformations, definitionally, and `lem_hat_coherence`'s `Θ` has components
`thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)` — the cast on the source, the convention of `theta_cast_eq`, `thetaHom_assoc`,
`hat_naturality_eq_theta` — which is exactly how `π, λ, μ, ρ, R, S, ν` are defined here. Consequently each of the seven
modification axioms is **one instance of `HatChangeOfCompanions.hat_theta_modification_eq'`** at an arbitrary 1-cell
(no Lemma 4.10, no companion 1-cells), once the class's naturality cells (`pentSrcNat` etc., built with `compNat`,
`whiskerNatRight/Left`) are identified with `hatCell p (syn P) (f, g, h, k)` — bookkeeping by `hatCell_vcomp'`,
`hatCell_whiskerRight`, `hatCell_whiskerLeft`, `hatCell_id_unit`, a `StrongTrans.prod` lemma and `tensorH_mapComp_hom`, and
`hatCell_cast` (transport of `hatCell` along `p₁ = p₂`). The twelve coherence axioms are straight-line θ-chains: cells at
companion 1-cells are θ's by `HatNaturality.hat_naturality_hom_eq_theta` / `check_naturality_hom_eq_theta` with
`CompanionTransportFunctorial.map_tensorLeftAssoc/…` turning `k.map (endpoint)` into the syntactic tensor structures on the
nose; `ThetaFunctorConstraints.theta_mapComp/theta_mapUnit` at `⊗` for the tensorator; `ProdTheta.thetaHom_prod` for paired
cells; `thetaHom_assoc`, `theta_unit_left/right`, `theta_hcomp_idSq`, `idSq_hcomp_theta`, `thetaHom_trans`; casts pushed to
the source and composed (`Companion.cast_cast`, `thetaHom_cast_cast`), implicit `f` fixed by name (`thetaHom (f := …)`), glue
by `Eq.trans`/`congrArg` (not `rw`/`calc`). The two DAG nodes of this route (the lead, 2026-11-13): `lem_hat_coherence`,
restated componentwise — (i) `P_A = (syn P A).hat`, the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom
((syn P₁ A).cast h_A) (syn P₂ A)` with the cast on the source and the modification property at a general `M` — and the new
node `lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`,
`Companion.thetaHom_cast_cast`, `eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it). No inductive
`HatExpressible`; `c20` stays as it is. The syllepsis's target `1_{⊗_H}` is hat-expressible by (i) for the identity with the
unit structure, so the node's step (v) `ι` is not needed.

## What was `sorry` (all proved 2026-11-13)

No `sorry` remains in the module. The twenty-five named theorems that were stated with `sorry` and are now proved: the five
pseudofunctor equalities (`assocSource_eq`, `assocTarget_eq`, `leftUnitSource_eq`, `rightUnitSource_eq`, `braidTarget_eq`),
`tensorH_mapComp_hom`, the seven naturality axioms (`pentagonatorH_naturality`, `leftTwoUnitorH_naturality`,
`middleTwoUnitorH_naturality`, `rightTwoUnitorH_naturality`, `hexagonRH_naturality`, `hexagonSH_naturality`,
`syllepsisH_naturality`), the three sylleptic/symmetric axioms (`syllepsis_hexR_H`, `syllepsis_hexS_H`,
`syllepsis_symmetry_H`), the five monoidal axioms (`associahedronH`, `unit_IYZW_H`, `unit_XIZW_H`, `unit_XYIW_H`,
`unit_XYZI_H`) and the four braided axioms (`shuffle_1_3_H`, `shuffle_2_2_H`, `shuffle_3_1_H`, `breenH`). No definition is
hollow: every `sorry` was a proof.

## Conventions

Those of `Cattrace.DoubleCategory.Horizontal` and `Hat`: 1-cells of `H(D)` are horizontal 1-cells, `M ≫ N = M ⊙ N`
(diagrammatic), 2-cells are globular squares; the bicategory of pseudofunctors is Mathlib's scoped
`Pseudofunctor.StrongTrans.instBicategory`; the scoped notation `⊗`, `⊗ₘ` of `Cattrace.MonoidalBicategory` denotes the
tensor of 0-cells and 1-cells of `H(D)`, and the monoidal structure of `D₀` is written with explicit names
(`MonoidalCategoryStruct.tensorObj`, `tensorHom`, `associator`, `leftUnitor`, `rightUnitor`, `BraidedCategory.braiding`),
because Mathlib's `α_`, `λ_`, `ρ_`, `⊗ₘ` for `D₀` would clash with the bicategorical `α_`, `λ_`, `ρ_` of `H(D)` that the
axioms use. Inside `namespace Transformation` bare `vcomp` is `Transformation.vcomp`; the double category's is
`DoubleCategoryStruct.vcomp` (not used here).

## Imports

Per `stages/2-statements.md` §3.7: the modules of the node's statement dependencies (`Weak.Basic`, `Weak.Braided`,
`Weak.Sylleptic`, `Weak.Symmetric`, `PseudonaturalAdjointEquivalence`, `AdjEquivTransport`, `Functor`, `Transformation`,
`Prod`, `Horizontal`, `Companion`, `Fibrant`, `SymmetricMonoidal`) and of its proof dependencies that are stated
(`MonoidalPseudomonoid`, `Theta`, `CompanionUnit`, `CompanionComp`, `CompanionAdjunction`, `CompanionTransportFunctorial`,
`ThetaHComp`, `ThetaUnit`, `ThetaTensor`, `HorizontalMap`, `Hat`, `HatWhisker`, `HatIndependence`, `HatNaturality`,
`HatCoherence`), plus `CompanionTensor` (`Companion.tensorUnit`, `unitTensor`, Lemma 3.17). The proof dependencies not yet
stated — `lem_theta_assoc`, `lem_theta_conjoint_cells`, `lem_theta_tensorator` — are imported by their staters when they
are (§3.7, "that one line"). The code itself resolves its names through `Weak.Symmetric`, `AdjEquivTransport`, `Hat`,
`CompanionTensor` and `SymmetricMonoidal`.
-/

universe w v' v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
open scoped CategoryTheory.Prod

namespace Cattrace


namespace DoubleCategory.Horizontal

open DoubleCategory DoubleCategoryStruct Transformation
open Cattrace.MonoidalDoubleCategory (tensorFunctor tensorLeftAssoc tensorRightAssoc tensorUnitLeft tensorUnitRight
  tensorSwap associatorIso leftUnitorTransIso rightUnitorTransIso associatorTrans leftUnitorTrans rightUnitorTrans)
open Cattrace.SymmetricMonoidalDoubleCategory (braidingTransIso braidingTrans)

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### (i) The tensor pseudofunctor, the unit, and the identifications of the endpoint pseudofunctors

The construction section: the seven lower layers are `@[reducible] noncomputable def`s, made `local instance`s here only (so
that the axioms can be stated against them); the single registered instance is the top one, after `end Construction`
(module docstring, design point 3). -/

noncomputable section

section Construction

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀] [Fibrant.{w, v', v, u} D₀]

variable (D₀) in
/-- The unit 0-cell `I` of `H(D)`: the unit object `𝟙_ D₀` of `D₀` (node (i); Shulman line 1683, "and of course `I` is
still the unit"). -/
abbrev unitH : Horizontal D₀ := ⟨MonoidalCategoryStruct.tensorUnit D₀⟩

variable (D₀) in
/-- **(i) The tensor pseudofunctor `⊗_H : H(D) × H(D) → H(D)`** (node (i); Shulman lines 1679-1683, "the functor `H`
evidently preserves products, so `⊗ : D × D → D` induces a functor `⊗ : H(D) × H(D) → H(D)`"): `H(⊗)` of the tensor
double functor `MonoidalDoubleCategory.tensorFunctor D₀` (node `lem_monoidal_double_category_pseudomonoid` (a): `F₀ = ⊗`,
`F₁ = ⊗` on horizontal 1-cells and squares, `F_⊙ = x`, `F_U = u`), precomposed with the strict identification
`ofProd : H(D) × H(D) → H(D × D)` (node `def_double_category_prod` (P1)). On 0-cells `(X, Y) ↦ ⟨X.as ⊗ Y.as⟩`
(`tensorObj_as`), on 1-cells `(M, N) ↦ M ⊗ₕ N` (`tensorHom_eq`), on 2-cells `(α, β) ↦ α ⊗ β`; its unit constraint is
`u⁻¹` and its composition constraint (the tensorator `χ`) is `x⁻¹`, each up to the identity constraint of `ofProd`
(`tensorH_mapComp_hom`, LEAN SHAPE). -/
abbrev tensorH : (Horizontal D₀ × Horizontal D₀) ⥤ᵖ Horizontal D₀ :=
  (ofProd D₀ D₀).toPseudofunctor.comp (map (tensorFunctor D₀))

variable (D₀) in
/-- The identification `H(D) × (H(D) × H(D)) → H(D × (D × D))`, (P1) applied twice, in Lean's bracketing of the triple
product (`def_double_functor_constructions` (5) and `MonoidalPseudomonoid`'s `tensorLeftAssoc` live on `D × (D × D)`):
the common source of the two endpoints of the associator once they are read as `H` of the double functors
`⊗ ∘ (⊗ × 1)` and `⊗ ∘ (1 × ⊗)`. Strict, with identity constraints. -/
abbrev ofProd₃ : (Horizontal D₀ × Horizontal D₀ × Horizontal D₀) ⥤ᵖ Horizontal (D₀ × D₀ × D₀) :=
  ((CategoryTheory.Pseudofunctor.id (Horizontal D₀)).prod (ofProd D₀ D₀).toPseudofunctor).comp
    (ofProd D₀ (D₀ × D₀)).toPseudofunctor

/-! The identifications of the class's endpoint pseudofunctors with `H` of the composite double functors (module
docstring, design point 1). Each holds on 0-cells and 1-cells by `rfl` and is an equality of pseudofunctors by
`Cattrace.pseudofunctor_mk_eq_mk` (as `Horizontal.map_prod`): the 2-cell actions agree by `DoubleFunctor.mapSq_eq_cast`
(the composite double functor acts on a square through the boundary witnesses of `mapSq`, `mapSq_mapSq_rfl`), the
constraints after the unit laws of the hom-categories (`gcomp_id`, `id_gcomp`, `tensorG_idSq`, `mapG_idSq`,
`Iso.refl_trans`, the constraints of `ofProd`, `prodAssocInv`, `Prod.swap`, `fst`, `snd` being identities and those of
`Pseudofunctor.id`, `DoubleFunctor.id`, `proj₁`, … being `Iso.refl`/`GlobularIso.refl`). -/

variable (D₀) in
/-- `⊗ ∘ (⊗ × 1)` of the class (`Cattrace.assocSource`, through `prodAssocInv` and `Pseudofunctor.prod`) is `H` of the
double functor `tensorLeftAssoc D₀ = ⊗ ∘ (⊗ ∘ (π₁, π₂), π₃)`, reindexed by `ofProd₃`. **Proof.** `pseudofunctor_mk_eq_mk`
on the common prefunctor `(X, Y, Z) ↦ ⟨(X.as ⊗ Y.as) ⊗ Z.as⟩`, `(f, g, h) ↦ (f ⊗ₕ g) ⊗ₕ h`: on 2-cells both sides are
`(α ⊗ β) ⊗ γ` (`tensorG`; the right side through the boundary witnesses of the composite's `mapSq`,
`DoubleFunctor.mapSq_eq_cast`, `tensorSq_cast`); on the unit constraint `(tensorG (tensorG 1 1 ≫ u⁻¹) 1) ≫ u⁻¹` on both
sides after `mapG_idSq`, `gcomp_id`; on the composition constraint `(tensorG (tensorG 1 1 ≫ x⁻¹) 1) ≫ x⁻¹` likewise
(`tensorObj_mapHcomp_hom`, `tensorObj_mapUnit_hom`, `comp_fst_mapHcomp`, the projections' identity constraints). -/
theorem assocSource_eq :
    assocSource (Horizontal D₀) (tensorH D₀) = (ofProd₃ D₀).comp (map (tensorLeftAssoc D₀)) := by
  -- the boundary witnesses of a nested tensor of squares are absorbed (`subst`): the composite double
  -- functor forms the inner tensor over the literal boundary, the bicategory's `⊗` over `𝟙 ⊗ₘ 𝟙 = 𝟙`
  have hL : ∀ {A B C D A' B' C' D' E₁ F₁ E₁' F₁' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'}
      {g' : D ⟶ D'} {f'' : E₁ ⟶ E₁'} {g'' : F₁ ⟶ F₁'} {M : Hor A B} {M' : Hor A' B'} {N : Hor C D}
      {N' : Hor C' D'} {P : Hor E₁ F₁} {P' : Hor E₁' F₁'} (α : Sq f g M M') (β : Sq f' g' N N')
      (δ : Sq f'' g'' P P') {h : MonoidalCategoryStruct.tensorObj A C ⟶ MonoidalCategoryStruct.tensorObj A'
          C'} {k : MonoidalCategoryStruct.tensorObj B D ⟶ MonoidalCategoryStruct.tensorObj B' D'}
      (hf : MonoidalCategoryStruct.tensorHom f f' = h) (hg : MonoidalCategoryStruct.tensorHom g g' = k)
      {H : MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj A C) E₁ ⟶
          MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj A' C') E₁'}
      {K : MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj B D) F₁ ⟶
          MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj B' D') F₁'}
      (hF : MonoidalCategoryStruct.tensorHom h f'' = H) (hG : MonoidalCategoryStruct.tensorHom k g'' = K)
      (hF' : MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.tensorHom f f') f'' = H) (hG' :
          MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.tensorHom g g') g'' = K),
      MonoidalDoubleCategory.tensorSq (MonoidalDoubleCategory.tensorSq α β hf hg) δ hF hG =
          MonoidalDoubleCategory.tensorSq (MonoidalDoubleCategory.tensorSq α β rfl rfl) δ hF' hG' := by
    intro A B C D A' B' C' D' E₁ F₁ E₁' F₁' f g f' g' f'' g'' M M' N N' P P' α β δ h k hf hg H K hF hG hF'
        hG'
    subst hf hg
    rfl
  -- the tensor of identity squares over the composite's witnesses is the identity square
  have hidL : ∀ {A B C D E₁ F₁ : D₀} (M : Hor A B) (N : Hor C D) (P : Hor E₁ F₁)
      (h : MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.tensorHom (𝟙 A) (𝟙 C)) (𝟙 E₁) = 𝟙
          (MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj A C) E₁))
      (k : MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.tensorHom (𝟙 B) (𝟙 D)) (𝟙 F₁) = 𝟙
          (MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj B D) F₁)),
      MonoidalDoubleCategory.tensorSq (MonoidalDoubleCategory.tensorSq (idSq M) (idSq N) rfl rfl) (idSq P) h
          k = idSq (MonoidalDoubleCategory.tensorHor (MonoidalDoubleCategory.tensorHor M N) P) := by
    intro A B C D E₁ F₁ M N P h k
    refine (hL (idSq M) (idSq N) (idSq P) (MonoidalCategory.id_tensorHom_id A C)
        (MonoidalCategory.id_tensorHom_id B D) (MonoidalCategory.id_tensorHom_id _ _)
        (MonoidalCategory.id_tensorHom_id _ _) h k).symm.trans ?_
    show MonoidalDoubleCategory.tensorG (MonoidalDoubleCategory.tensorG (idSq M) (idSq N)) (idSq P) = _
    rw [MonoidalDoubleCategory.tensorG_idSq, MonoidalDoubleCategory.tensorG_idSq]
  refine pseudofunctor_mk_eq_mk _ (fun η => ?_) (fun p => ?_) (fun M N => ?_)
  -- 2-cells: `(α ⊗ β) ⊗ γ` on both sides, the composite double functor's inner tensor over the literal boundary
  · change MonoidalDoubleCategory.tensorG (MonoidalDoubleCategory.tensorG η.1 η.2.1) η.2.2 =
      MonoidalDoubleCategory.tensorSq (MonoidalDoubleCategory.tensorSq η.1 η.2.1 rfl rfl) η.2.2 _ _
    exact hL _ _ _ _ _ _ _ _ _
  -- unit constraints: `((1 ⊗ 1 ≫ u⁻¹) ⊗ 1) ≫ u⁻¹` on both sides, after the unit laws
  · apply Iso.ext
    change gcomp (MonoidalDoubleCategory.tensorG (MonoidalDoubleCategory.tensorG (idSq
        (DoubleCategoryStruct.unit p.1.as)) (idSq (DoubleCategoryStruct.unit p.2.1.as))) (idSq
        (DoubleCategoryStruct.unit p.2.2.as)))
        (gcomp (MonoidalDoubleCategory.tensorG (gcomp (MonoidalDoubleCategory.tensorG (idSq
            (DoubleCategoryStruct.unit p.1.as)) (idSq (DoubleCategoryStruct.unit p.2.1.as)))
            (MonoidalDoubleCategory.unitInterchange p.1.as p.2.1.as).inv) (idSq (DoubleCategoryStruct.unit
            p.2.2.as)))
          (gcomp (MonoidalDoubleCategory.tensorG (idSq (DoubleCategoryStruct.unit
              (MonoidalCategoryStruct.tensorObj p.1.as p.2.1.as))) (idSq (DoubleCategoryStruct.unit
              p.2.2.as))) (MonoidalDoubleCategory.unitInterchange (MonoidalCategoryStruct.tensorObj p.1.as
              p.2.1.as) p.2.2.as).inv)) =
      gcomp (MonoidalDoubleCategory.tensorSq (MonoidalDoubleCategory.tensorSq (gcomp (idSq
          (DoubleCategoryStruct.unit p.1.as)) (idSq (DoubleCategoryStruct.unit p.1.as))) (gcomp (idSq
          (DoubleCategoryStruct.unit p.2.1.as)) (idSq (DoubleCategoryStruct.unit p.2.1.as))) rfl rfl)
          (gcomp (idSq (DoubleCategoryStruct.unit p.2.2.as)) (idSq (DoubleCategoryStruct.unit p.2.2.as))) _
              _)
        (gcomp (MonoidalDoubleCategory.tensorG (gcomp (MonoidalDoubleCategory.tensorG (idSq
            (DoubleCategoryStruct.unit p.1.as)) (gcomp (idSq (DoubleCategoryStruct.unit p.2.1.as)) (idSq
            (DoubleCategoryStruct.unit p.2.1.as)))) (MonoidalDoubleCategory.unitInterchange p.1.as
            p.2.1.as).inv)
            (gcomp (idSq (DoubleCategoryStruct.unit p.2.2.as)) (idSq (DoubleCategoryStruct.unit p.2.2.as))))
                (MonoidalDoubleCategory.unitInterchange (MonoidalCategoryStruct.tensorObj p.1.as p.2.1.as)
                p.2.2.as).inv)
    simp only [gcomp_id]
    erw [hidL]
    simp only [id_gcomp, MonoidalDoubleCategory.tensorG_idSq]
  -- composition constraints: `((1 ⊗ 1 ≫ x⁻¹) ⊗ 1) ≫ x⁻¹` on both sides, after the unit laws
  · apply Iso.ext
    change gcomp (MonoidalDoubleCategory.tensorG (MonoidalDoubleCategory.tensorG (idSq (M.1 ⊙ N.1)) (idSq
        (M.2.1 ⊙ N.2.1))) (idSq (M.2.2 ⊙ N.2.2)))
        (gcomp (MonoidalDoubleCategory.tensorG (gcomp (MonoidalDoubleCategory.tensorG (idSq (M.1 ⊙ N.1))
            (idSq (M.2.1 ⊙ N.2.1))) (MonoidalDoubleCategory.interchange M.1 M.2.1 N.1 N.2.1).inv) (idSq
            (M.2.2 ⊙ N.2.2)))
          (gcomp (MonoidalDoubleCategory.tensorG (idSq (MonoidalDoubleCategory.tensorHor M.1 M.2.1 ⊙
              MonoidalDoubleCategory.tensorHor N.1 N.2.1)) (idSq (M.2.2 ⊙ N.2.2)))
            (MonoidalDoubleCategory.interchange (MonoidalDoubleCategory.tensorHor M.1 M.2.1) M.2.2
                (MonoidalDoubleCategory.tensorHor N.1 N.2.1) N.2.2).inv)) =
      gcomp (MonoidalDoubleCategory.tensorSq (MonoidalDoubleCategory.tensorSq (gcomp (idSq (M.1 ⊙ N.1))
          (idSq (M.1 ⊙ N.1))) (gcomp (idSq (M.2.1 ⊙ N.2.1)) (idSq (M.2.1 ⊙ N.2.1))) rfl rfl)
          (gcomp (idSq (M.2.2 ⊙ N.2.2)) (idSq (M.2.2 ⊙ N.2.2))) _ _)
        (gcomp (MonoidalDoubleCategory.tensorG (gcomp (MonoidalDoubleCategory.tensorG (idSq (M.1 ⊙ N.1))
            (gcomp (idSq (M.2.1 ⊙ N.2.1)) (idSq (M.2.1 ⊙ N.2.1)))) (MonoidalDoubleCategory.interchange M.1
            M.2.1 N.1 N.2.1).inv)
            (gcomp (idSq (M.2.2 ⊙ N.2.2)) (idSq (M.2.2 ⊙ N.2.2))))
          (MonoidalDoubleCategory.interchange (MonoidalDoubleCategory.tensorHor M.1 M.2.1) M.2.2
              (MonoidalDoubleCategory.tensorHor N.1 N.2.1) N.2.2).inv)
    simp only [gcomp_id]
    erw [hidL]
    simp only [id_gcomp, MonoidalDoubleCategory.tensorG_idSq]

variable (D₀) in
/-- `⊗ ∘ (1 × ⊗)` of the class (`Cattrace.assocTarget`) is `H (tensorRightAssoc D₀)` reindexed by `ofProd₃`; the proof of
`assocSource_eq` with the other bracketing. -/
theorem assocTarget_eq :
    assocTarget (Horizontal D₀) (tensorH D₀) = (ofProd₃ D₀).comp (map (tensorRightAssoc D₀)) := by
  -- the boundary witnesses of a nested tensor of squares are absorbed (`subst`): the composite double
  -- functor forms the inner tensor over the literal boundary, the bicategory's `⊗` over `𝟙 ⊗ₘ 𝟙 = 𝟙`
  have hR : ∀ {A B C D A' B' C' D' E₁ F₁ E₁' F₁' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {f' : C ⟶ C'}
      {g' : D ⟶ D'} {f'' : E₁ ⟶ E₁'} {g'' : F₁ ⟶ F₁'} {M : Hor A B} {M' : Hor A' B'} {N : Hor C D}
      {N' : Hor C' D'} {P : Hor E₁ F₁} {P' : Hor E₁' F₁'} (α : Sq f g M M') (β : Sq f' g' N N')
      (δ : Sq f'' g'' P P') {h : MonoidalCategoryStruct.tensorObj A C ⟶ MonoidalCategoryStruct.tensorObj A'
          C'} {k : MonoidalCategoryStruct.tensorObj B D ⟶ MonoidalCategoryStruct.tensorObj B' D'}
      (hf : MonoidalCategoryStruct.tensorHom f f' = h) (hg : MonoidalCategoryStruct.tensorHom g g' = k)
      {H : MonoidalCategoryStruct.tensorObj E₁ (MonoidalCategoryStruct.tensorObj A C) ⟶
          MonoidalCategoryStruct.tensorObj E₁' (MonoidalCategoryStruct.tensorObj A' C')}
      {K : MonoidalCategoryStruct.tensorObj F₁ (MonoidalCategoryStruct.tensorObj B D) ⟶
          MonoidalCategoryStruct.tensorObj F₁' (MonoidalCategoryStruct.tensorObj B' D')}
      (hF : MonoidalCategoryStruct.tensorHom f'' h = H) (hG : MonoidalCategoryStruct.tensorHom g'' k = K)
      (hF' : MonoidalCategoryStruct.tensorHom f'' (MonoidalCategoryStruct.tensorHom f f') = H) (hG' :
          MonoidalCategoryStruct.tensorHom g'' (MonoidalCategoryStruct.tensorHom g g') = K),
      MonoidalDoubleCategory.tensorSq δ (MonoidalDoubleCategory.tensorSq α β hf hg) hF hG =
          MonoidalDoubleCategory.tensorSq δ (MonoidalDoubleCategory.tensorSq α β rfl rfl) hF' hG' := by
    intro A B C D A' B' C' D' E₁ F₁ E₁' F₁' f g f' g' f'' g'' M M' N N' P P' α β δ h k hf hg H K hF hG hF'
        hG'
    subst hf hg
    rfl
  -- the tensor of identity squares over the composite's witnesses is the identity square
  have hidR : ∀ {A B C D E₁ F₁ : D₀} (M : Hor A B) (N : Hor C D) (P : Hor E₁ F₁)
      (h : MonoidalCategoryStruct.tensorHom (𝟙 E₁) (MonoidalCategoryStruct.tensorHom (𝟙 A) (𝟙 C)) = 𝟙
          (MonoidalCategoryStruct.tensorObj E₁ (MonoidalCategoryStruct.tensorObj A C)))
      (k : MonoidalCategoryStruct.tensorHom (𝟙 F₁) (MonoidalCategoryStruct.tensorHom (𝟙 B) (𝟙 D)) = 𝟙
          (MonoidalCategoryStruct.tensorObj F₁ (MonoidalCategoryStruct.tensorObj B D))),
      MonoidalDoubleCategory.tensorSq (idSq P) (MonoidalDoubleCategory.tensorSq (idSq M) (idSq N) rfl rfl) h
          k = idSq (MonoidalDoubleCategory.tensorHor P (MonoidalDoubleCategory.tensorHor M N)) := by
    intro A B C D E₁ F₁ M N P h k
    refine (hR (idSq M) (idSq N) (idSq P) (MonoidalCategory.id_tensorHom_id A C)
        (MonoidalCategory.id_tensorHom_id B D) (MonoidalCategory.id_tensorHom_id _ _)
        (MonoidalCategory.id_tensorHom_id _ _) h k).symm.trans ?_
    show MonoidalDoubleCategory.tensorG (idSq P) (MonoidalDoubleCategory.tensorG (idSq M) (idSq N)) = _
    rw [MonoidalDoubleCategory.tensorG_idSq, MonoidalDoubleCategory.tensorG_idSq]
  refine pseudofunctor_mk_eq_mk _ (fun η => ?_) (fun p => ?_) (fun M N => ?_)
  -- 2-cells: `α ⊗ (β ⊗ γ)` on both sides, the composite double functor's inner tensor over the literal boundary
  · change MonoidalDoubleCategory.tensorG η.1 (MonoidalDoubleCategory.tensorG η.2.1 η.2.2) =
      MonoidalDoubleCategory.tensorSq η.1 (MonoidalDoubleCategory.tensorSq η.2.1 η.2.2 rfl rfl) _ _
    exact hR _ _ _ _ _ _ _ _ _
  -- unit constraints: `(1 ⊗ (1 ⊗ 1 ≫ u⁻¹)) ≫ u⁻¹` on both sides, after the unit laws
  · apply Iso.ext
    change gcomp (MonoidalDoubleCategory.tensorG (idSq (DoubleCategoryStruct.unit p.1.as)) (gcomp
        (MonoidalDoubleCategory.tensorG (idSq (DoubleCategoryStruct.unit p.2.1.as)) (idSq
        (DoubleCategoryStruct.unit p.2.2.as))) (MonoidalDoubleCategory.unitInterchange p.2.1.as
        p.2.2.as).inv))
        (gcomp (MonoidalDoubleCategory.tensorG (idSq (DoubleCategoryStruct.unit p.1.as)) (idSq
            (DoubleCategoryStruct.unit (MonoidalCategoryStruct.tensorObj p.2.1.as p.2.2.as))))
            (MonoidalDoubleCategory.unitInterchange p.1.as (MonoidalCategoryStruct.tensorObj p.2.1.as
            p.2.2.as)).inv) =
      gcomp (MonoidalDoubleCategory.tensorSq (gcomp (idSq (DoubleCategoryStruct.unit p.1.as)) (idSq
          (DoubleCategoryStruct.unit p.1.as)))
          (MonoidalDoubleCategory.tensorSq (gcomp (idSq (DoubleCategoryStruct.unit p.2.1.as)) (idSq
              (DoubleCategoryStruct.unit p.2.1.as))) (gcomp (idSq (DoubleCategoryStruct.unit p.2.2.as))
              (idSq (DoubleCategoryStruct.unit p.2.2.as))) rfl rfl) _ _)
        (gcomp (MonoidalDoubleCategory.tensorG (idSq (DoubleCategoryStruct.unit p.1.as))
            (gcomp (MonoidalDoubleCategory.tensorG (gcomp (idSq (DoubleCategoryStruct.unit p.2.1.as)) (idSq
                (DoubleCategoryStruct.unit p.2.1.as))) (gcomp (idSq (DoubleCategoryStruct.unit p.2.2.as))
                (idSq (DoubleCategoryStruct.unit p.2.2.as)))) (MonoidalDoubleCategory.unitInterchange
                p.2.1.as p.2.2.as).inv))
          (MonoidalDoubleCategory.unitInterchange p.1.as (MonoidalCategoryStruct.tensorObj p.2.1.as
              p.2.2.as)).inv)
    simp only [gcomp_id]
    erw [hidR]
    simp only [id_gcomp, MonoidalDoubleCategory.tensorG_idSq]
  -- composition constraints: `(1 ⊗ (1 ⊗ 1 ≫ x⁻¹)) ≫ x⁻¹` on both sides, after the unit laws
  · apply Iso.ext
    change gcomp (MonoidalDoubleCategory.tensorG (idSq (M.1 ⊙ N.1)) (gcomp (MonoidalDoubleCategory.tensorG
        (idSq (M.2.1 ⊙ N.2.1)) (idSq (M.2.2 ⊙ N.2.2))) (MonoidalDoubleCategory.interchange M.2.1 M.2.2 N.2.1
        N.2.2).inv))
        (gcomp (MonoidalDoubleCategory.tensorG (idSq (M.1 ⊙ N.1)) (idSq (MonoidalDoubleCategory.tensorHor
            M.2.1 M.2.2 ⊙ MonoidalDoubleCategory.tensorHor N.2.1 N.2.2)))
          (MonoidalDoubleCategory.interchange M.1 (MonoidalDoubleCategory.tensorHor M.2.1 M.2.2) N.1
              (MonoidalDoubleCategory.tensorHor N.2.1 N.2.2)).inv) =
      gcomp (MonoidalDoubleCategory.tensorSq (gcomp (idSq (M.1 ⊙ N.1)) (idSq (M.1 ⊙ N.1)))
          (MonoidalDoubleCategory.tensorSq (gcomp (idSq (M.2.1 ⊙ N.2.1)) (idSq (M.2.1 ⊙ N.2.1))) (gcomp
              (idSq (M.2.2 ⊙ N.2.2)) (idSq (M.2.2 ⊙ N.2.2))) rfl rfl) _ _)
        (gcomp (MonoidalDoubleCategory.tensorG (idSq (M.1 ⊙ N.1))
            (gcomp (MonoidalDoubleCategory.tensorG (gcomp (idSq (M.2.1 ⊙ N.2.1)) (idSq (M.2.1 ⊙ N.2.1)))
                (gcomp (idSq (M.2.2 ⊙ N.2.2)) (idSq (M.2.2 ⊙ N.2.2)))) (MonoidalDoubleCategory.interchange
                M.2.1 M.2.2 N.2.1 N.2.2).inv))
          (MonoidalDoubleCategory.interchange M.1 (MonoidalDoubleCategory.tensorHor M.2.1 M.2.2) N.1
              (MonoidalDoubleCategory.tensorHor N.2.1 N.2.2)).inv)
    simp only [gcomp_id]
    erw [hidR]
    simp only [id_gcomp, MonoidalDoubleCategory.tensorG_idSq]

variable (D₀) in
/-- `⊗ ∘ (I, 1)` of the class (`Cattrace.leftUnitSource`, through Mathlib's `Prod.sectR I B`) is `H (tensorUnitLeft D₀)`,
`tensorUnitLeft = ⊗ ∘ (c_I, 1)`. Both are `X ↦ ⟨I ⊗ X.as⟩`, `f ↦ U_I ⊗ₕ f` by `rfl`. **Proof.** As `assocSource_eq`; one
point of its own: `sectR`'s composition constraint is `(ρ_ (𝟙 I))⁻¹ × 1` while the constant double functor's `F_⊙` is
`l_{U_I}` (`DoubleFunctor.const`), so the two constraints agree through `l_{U_I} = r_{U_I}`
(`Cattrace.DoubleCategory.leftUnitor_unit_eq_rightUnitor_unit`, Mathlib's `unitors_equal` in `H(D)`). -/
theorem leftUnitSource_eq :
    leftUnitSource (Horizontal D₀) (tensorH D₀) (unitH D₀) = map (tensorUnitLeft D₀) := by
  refine pseudofunctor_mk_eq_mk _ (fun η => ?_) (fun X => ?_) (fun M N => ?_)
  · -- 2-cells: both sides are `U_I ⊗ η`
    have h : (tensorUnitLeft D₀).mapG η =
        (tensorFunctor D₀).mapG
          ((DoubleFunctor.pair (DoubleFunctor.const D₀ (MonoidalCategoryStruct.tensorUnit D₀))
            (DoubleFunctor.id D₀)).mapG η) :=
      (DoubleFunctor.pair _ _).mapSq_mapSq_rfl (tensorFunctor D₀) η _ _
    rw [h]
    exact congrArg (tensorFunctor D₀).mapG
      (Prod.ext (DoubleCategory.vcomp_id _).symm (DoubleCategory.vcomp_id _).symm)
  · -- unit constraint
    apply Iso.ext
    change gcomp ((tensorFunctor D₀).mapG (idSq _))
        (gcomp ((tensorFunctor D₀).mapG (idSq _))
          ((tensorFunctor D₀).mapUnit (MonoidalCategoryStruct.tensorUnit D₀, X.as)).inv) =
      gcomp ((tensorFunctor D₀).mapG (idSq _))
        ((tensorFunctor D₀).mapUnit (MonoidalCategoryStruct.tensorUnit D₀, X.as)).inv
    rw [(tensorFunctor D₀).mapG_idSq, id_gcomp, id_gcomp]
  · -- composition constraint: `(ρ_ U_I)⁻¹ × 1` against `l_{U_I}⁻¹ × 1`
    apply Iso.ext
    have e1 : ((tensorH D₀).mapComp ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map M) ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map N)).hom =
        ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map M))
          ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map N))).inv := by
      change gcomp ((tensorFunctor D₀).mapG (idSq ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map M) ⊙
            (ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map N))))
          ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map M))
            ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map N))).inv = _
      rw [(tensorFunctor D₀).mapG_idSq, id_gcomp]
    have h : ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).mapComp M N).hom =
        ((DoubleFunctor.pair (DoubleFunctor.const D₀ (MonoidalCategoryStruct.tensorUnit D₀)) (DoubleFunctor.id D₀)).mapHcomp M N).inv :=
      Prod.ext (leftUnitor_unit_inv_eq_rightUnitor_unit_inv (MonoidalCategoryStruct.tensorUnit D₀)).symm rfl
    change gcomp ((tensorFunctor D₀).mapG ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).mapComp M N).hom)
        ((tensorH D₀).mapComp ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map M) ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map N)).hom =
      gcomp ((tensorFunctor D₀).mapG
          ((DoubleFunctor.pair (DoubleFunctor.const D₀ (MonoidalCategoryStruct.tensorUnit D₀)) (DoubleFunctor.id D₀)).mapHcomp M N).inv)
        ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map M))
          ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectR (unitH D₀) (Horizontal D₀)).map N))).inv
    rw [e1, h]
    rfl

variable (D₀) in
/-- `⊗ ∘ (1, I)` of the class (`Cattrace.rightUnitSource`, through `Prod.sectL B I`) is `H (tensorUnitRight D₀)`; here
`sectL`'s constraint `1 × (λ_ (𝟙 I))⁻¹` matches `const`'s `l_{U_I}` directly. -/
theorem rightUnitSource_eq :
    rightUnitSource (Horizontal D₀) (tensorH D₀) (unitH D₀) = map (tensorUnitRight D₀) := by
  refine pseudofunctor_mk_eq_mk _ (fun η => ?_) (fun X => ?_) (fun M N => ?_)
  · have h : (tensorUnitRight D₀).mapG η =
        (tensorFunctor D₀).mapG
          ((DoubleFunctor.pair (DoubleFunctor.id D₀)
            (DoubleFunctor.const D₀ (MonoidalCategoryStruct.tensorUnit D₀))).mapG η) :=
      (DoubleFunctor.pair _ _).mapSq_mapSq_rfl (tensorFunctor D₀) η _ _
    rw [h]
    exact congrArg (tensorFunctor D₀).mapG
      (Prod.ext (DoubleCategory.vcomp_id _).symm (DoubleCategory.vcomp_id _).symm)
  · apply Iso.ext
    change gcomp ((tensorFunctor D₀).mapG (idSq _))
        (gcomp ((tensorFunctor D₀).mapG (idSq _))
          ((tensorFunctor D₀).mapUnit (X.as, MonoidalCategoryStruct.tensorUnit D₀)).inv) =
      gcomp ((tensorFunctor D₀).mapG (idSq _))
        ((tensorFunctor D₀).mapUnit (X.as, MonoidalCategoryStruct.tensorUnit D₀)).inv
    rw [(tensorFunctor D₀).mapG_idSq, id_gcomp, id_gcomp]
  · apply Iso.ext
    have e1 : ((tensorH D₀).mapComp ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map M) ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map N)).hom =
        ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map M))
          ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map N))).inv := by
      change gcomp ((tensorFunctor D₀).mapG (idSq ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map M) ⊙
            (ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map N))))
          ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map M))
            ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map N))).inv = _
      rw [(tensorFunctor D₀).mapG_idSq, id_gcomp]
    have h : ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).mapComp M N).hom =
        ((DoubleFunctor.pair (DoubleFunctor.id D₀) (DoubleFunctor.const D₀ (MonoidalCategoryStruct.tensorUnit D₀))).mapHcomp M N).inv :=
      Prod.ext rfl rfl
    change gcomp ((tensorFunctor D₀).mapG ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).mapComp M N).hom)
        ((tensorH D₀).mapComp ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map M) ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map N)).hom =
      gcomp ((tensorFunctor D₀).mapG
          ((DoubleFunctor.pair (DoubleFunctor.id D₀) (DoubleFunctor.const D₀ (MonoidalCategoryStruct.tensorUnit D₀))).mapHcomp M N).inv)
        ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map M))
          ((ofProd D₀ D₀).toPseudofunctor.map ((Bicategory.Prod.sectL (Horizontal D₀) (unitH D₀)).map N))).inv
    rw [e1, h]
    rfl

variable (D₀) in
/-- `⊗ ∘ swap` of the class (`Cattrace.braidTarget`, through Mathlib's strict `Prod.swap`) is `H (tensorSwap D₀)`
reindexed by `ofProd`, `tensorSwap = ⊗ ∘ (π₂, π₁)`: both are `(X, Y) ↦ ⟨Y.as ⊗ X.as⟩`, `(f, g) ↦ g ⊗ₕ f` by `rfl`; the
constraints agree after `mapG_idSq`, `gcomp_id` (`twist_mapUnit`, `twist_mapHcomp`, `fst_mapHcomp`, `snd_mapHcomp`). -/
theorem braidTarget_eq :
    braidTarget (Horizontal D₀) (tensorH D₀) = (ofProd D₀ D₀).toPseudofunctor.comp (map (tensorSwap D₀)) := by
  -- everything is definitional: `swap` is strict with `eqToIso` constraints of definitional equalities, the
  -- projections act on the nose, and `⊗ ∘ (π₂, π₁)` forms `(β ⊗ α)` over the same boundary up to proof irrelevance
  refine pseudofunctor_mk_eq_mk _ (fun η => ?_) (fun p => ?_) (fun M N => ?_)
  · rfl
  · apply Iso.ext
    rfl
  · apply Iso.ext
    rfl

/-! ### (ii) The chosen companions and conjoints of the constraints of `D₀` -/

/-- `â_{X,Y,Z}`, the chosen companion structure of the associator `a_{X,Y,Z}` of `D₀` (node (ii); the component of
`hat (MonoidalDoubleCategory.associatorIso D₀)` at `⟨(X.as, Y.as, Z.as)⟩`, `Transformation.hat_app`). -/
abbrev assocComp (X Y Z : Horizontal D₀) :
    Companion (MonoidalCategoryStruct.associator X.as Y.as Z.as).hom :=
  Fibrant.companion _

/-- `ǎ_{X,Y,Z}` as a companion of `a_{X,Y,Z}⁻¹`: the chosen conjoint of `a_{X,Y,Z}` with the companion structure of
Lemma 3.20 (`Transformation.c20`, the component of `check (MonoidalDoubleCategory.associatorIso D₀)`); node `lem_theta_conjoint_cells` (1).
Its vertical 1-morphism is `inv (a_{X,Y,Z}).hom` in the form `Transformation.isoOfComponents` produces (LEAN SHAPE). -/
abbrev assocConjComp (X Y Z : Horizontal D₀) :
    Companion (CategoryTheory.inv (MonoidalCategoryStruct.associator X.as Y.as Z.as).hom) :=
  c20 (MonoidalDoubleCategory.associatorIso D₀) (X.as, Y.as, Z.as)

/-- `L̂_X`, the chosen companion structure of the left unitor `l_X` of `D₀`. -/
abbrev lunitComp (X : Horizontal D₀) : Companion (MonoidalCategoryStruct.leftUnitor X.as).hom :=
  Fibrant.companion _

/-- `Ľ_X` as a companion of `l_X⁻¹` (Lemma 3.20's structure on the chosen conjoint). -/
abbrev lunitConjComp (X : Horizontal D₀) :
    Companion (CategoryTheory.inv (MonoidalCategoryStruct.leftUnitor X.as).hom) :=
  c20 (leftUnitorTransIso D₀) X.as

/-- `R̂_X`, the chosen companion structure of the right unitor `r_X` of `D₀`. -/
abbrev runitComp (X : Horizontal D₀) : Companion (MonoidalCategoryStruct.rightUnitor X.as).hom :=
  Fibrant.companion _

/-- `Ř_X` as a companion of `r_X⁻¹`. -/
abbrev runitConjComp (X : Horizontal D₀) :
    Companion (CategoryTheory.inv (MonoidalCategoryStruct.rightUnitor X.as).hom) :=
  c20 (rightUnitorTransIso D₀) X.as

/-! ### (ii) The associator and the unitors as pseudonatural adjoint equivalences -/

variable (D₀) in
/-- **(ii) The associator `a = â` of `H(D)`** (node (ii); Shulman lines 1684-1691, "by Theorem 4.6 it gives rise to a
pseudo natural adjoint equivalence `â`"): the pseudonatural adjoint equivalence `hatAdjEquiv (MonoidalDoubleCategory.associatorIso D₀)` of
Theorem 4.6 (iii) — hom `â`, inv `ǎ`, unit and counit those of Lemma 3.21 — pre-whiskered by `ofProd₃` and transported
along `assocSource_eq`, `assocTarget_eq` to the endpoints the class asks for, with components the chosen companions
`â_{X,Y,Z}` (`assoc_eq`, `rfl`), adjoint inverses the chosen conjoints `ǎ_{X,Y,Z}` (`assocInv_eq`), naturality cells
the hat cells of Theorem 4.6 (i) (`assocNat_hom`) and unit/counit those of `Companion.adjEquiv` (`assocUnit_eq`). The
`HEq` arguments are closed by `HEq.rfl`: the transported components are those of the hat definitionally. -/
noncomputable def assocAdjEquiv :
    Pseudofunctor.AdjEquiv (assocSource (Horizontal D₀) (tensorH D₀)) (assocTarget (Horizontal D₀) (tensorH D₀)) :=
  Pseudofunctor.AdjEquiv.transport (assocSource_eq D₀).symm (assocTarget_eq D₀).symm
    (Pseudofunctor.AdjEquiv.precomp (ofProd₃ D₀) (hatAdjEquiv (MonoidalDoubleCategory.associatorIso D₀)))
    (fun p => (assocComp p.1 p.2.1 p.2.2).hat)
    (fun _ _ f => (hat (MonoidalDoubleCategory.associatorIso D₀)).naturality ((ofProd₃ D₀).map f)) HEq.rfl HEq.rfl
    (fun p => (assocConjComp p.1 p.2.1 p.2.2).hat)
    (fun _ _ f => (check (MonoidalDoubleCategory.associatorIso D₀)).naturality ((ofProd₃ D₀).map f)) HEq.rfl HEq.rfl
    (Pseudofunctor.AdjEquiv.unitApp (Pseudofunctor.AdjEquiv.precomp (ofProd₃ D₀) (hatAdjEquiv (MonoidalDoubleCategory.associatorIso D₀))))
    HEq.rfl
    (Pseudofunctor.AdjEquiv.counitApp (Pseudofunctor.AdjEquiv.precomp (ofProd₃ D₀) (hatAdjEquiv (MonoidalDoubleCategory.associatorIso D₀))))
    HEq.rfl

variable (D₀) in
/-- **(ii) The left unitor `L = L̂` of `H(D)`** (Shulman line 1691, "likewise, the unit constraints of `D` induce pseudo
natural adjoint equivalences"): `hatAdjEquiv (leftUnitorTransIso D₀)` transported along `leftUnitSource_eq` and
`Horizontal.map_id` (`H(1_D) = 1_{H(D)}`); components the chosen companions `L̂_X` of `l_X`, inverses the chosen
conjoints, unit and counit those of Lemma 3.21. No reindexing: both sides live on `H(D)`. -/
noncomputable def lunitAdjEquiv :
    Pseudofunctor.AdjEquiv (leftUnitSource (Horizontal D₀) (tensorH D₀) (unitH D₀))
      (CategoryTheory.Pseudofunctor.id (Horizontal D₀)) :=
  Pseudofunctor.AdjEquiv.transport (leftUnitSource_eq D₀).symm (map_id D₀) (hatAdjEquiv (leftUnitorTransIso D₀))
    (fun X => (lunitComp X).hat) (fun _ _ f => (hat (leftUnitorTransIso D₀)).naturality f) HEq.rfl HEq.rfl
    (fun X => (lunitConjComp X).hat) (fun _ _ f => (check (leftUnitorTransIso D₀)).naturality f) HEq.rfl HEq.rfl
    (Pseudofunctor.AdjEquiv.unitApp (hatAdjEquiv (leftUnitorTransIso D₀))) HEq.rfl
    (Pseudofunctor.AdjEquiv.counitApp (hatAdjEquiv (leftUnitorTransIso D₀))) HEq.rfl

variable (D₀) in
/-- **(ii) The right unitor `R = R̂` of `H(D)`**: `hatAdjEquiv (rightUnitorTransIso D₀)` transported along
`rightUnitSource_eq` and `Horizontal.map_id`. -/
noncomputable def runitAdjEquiv :
    Pseudofunctor.AdjEquiv (rightUnitSource (Horizontal D₀) (tensorH D₀) (unitH D₀))
      (CategoryTheory.Pseudofunctor.id (Horizontal D₀)) :=
  Pseudofunctor.AdjEquiv.transport (rightUnitSource_eq D₀).symm (map_id D₀) (hatAdjEquiv (rightUnitorTransIso D₀))
    (fun X => (runitComp X).hat) (fun _ _ f => (hat (rightUnitorTransIso D₀)).naturality f) HEq.rfl HEq.rfl
    (fun X => (runitConjComp X).hat) (fun _ _ f => (check (rightUnitorTransIso D₀)).naturality f) HEq.rfl HEq.rfl
    (Pseudofunctor.AdjEquiv.unitApp (hatAdjEquiv (rightUnitorTransIso D₀))) HEq.rfl
    (Pseudofunctor.AdjEquiv.counitApp (hatAdjEquiv (rightUnitorTransIso D₀))) HEq.rfl

/-- **Shulman, Theorem 5.1, the 1-cell data (node D1-D6 of `def_monoidal_bicategory_weak`):** `H(D)` with the tensor
`⊗_H`, the unit `I`, the associator `â` and the unitors `L̂`, `R̂`. A `def`, not an instance (design point 3): it is the
`toMonoidalBicategoryStruct` of the layers above it and is reached, outside this section, only through the projections of
the registered top instance `symmetricMonoidalBicategoryWeak`. -/
@[reducible] noncomputable def monoidalBicategoryStruct : MonoidalBicategoryStruct (Horizontal D₀) where
  tensor := tensorH D₀
  unit := unitH D₀
  associator := assocAdjEquiv D₀
  leftUnitor := lunitAdjEquiv D₀
  rightUnitor := runitAdjEquiv D₀

attribute [local instance] monoidalBicategoryStruct


/-! ### (iii) The pentagonator and the 2-unitors as `θ`'s -/

/-! The four equations of `D₀` the companion structures are cast along: the pentagon and the three unit equations
(Stay's triangles for `λ`, `μ`, `ρ`), in the bracketing of the class's `pentSrc`, `leftTwoUnitorSrc`, … ; the proofs are
those of `MonoidalPseudomonoid.pentagon`, `leftUnitor_tensor`, `triangle`, `rightUnitor_tensor` (their `hA`). -/

omit [DoubleCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- The pentagon of `D₀` in the bracketing of `pentSrc`/`pentTgt`: `(a ⊗ 1) ≫ (a ≫ (1 ⊗ a)) = a ≫ a`. -/
theorem pentagon_vert (X Y Z W : D₀) :
    MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.associator X Y Z).hom (𝟙 W) ≫
        ((MonoidalCategoryStruct.associator X (MonoidalCategoryStruct.tensorObj Y Z) W).hom ≫
          MonoidalCategoryStruct.tensorHom (𝟙 X) (MonoidalCategoryStruct.associator Y Z W).hom) =
      (MonoidalCategoryStruct.associator (MonoidalCategoryStruct.tensorObj X Y) Z W).hom ≫
        (MonoidalCategoryStruct.associator X Y (MonoidalCategoryStruct.tensorObj Z W)).hom := by
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.pentagon]

omit [DoubleCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- Stay's `λ`-triangle in `D₀`: `l_X ⊗ 1_Y = a_{I,X,Y} ≫ l_{X⊗Y}` (Mathlib's `leftUnitor_tensor_hom`). -/
theorem leftUnitor_tensor_vert (X Y : D₀) :
    MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.leftUnitor X).hom (𝟙 Y) =
      (MonoidalCategoryStruct.associator (MonoidalCategoryStruct.tensorUnit D₀) X Y).hom ≫
        (MonoidalCategoryStruct.leftUnitor (MonoidalCategoryStruct.tensorObj X Y)).hom := by
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

omit [DoubleCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- Stay's `μ`-triangle in `D₀`: `r_X ⊗ 1_Y = a_{X,I,Y} ≫ (1_X ⊗ l_Y)` (Mathlib's `triangle`). -/
theorem middleUnitor_vert (X Y : D₀) :
    MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.rightUnitor X).hom (𝟙 Y) =
      (MonoidalCategoryStruct.associator X (MonoidalCategoryStruct.tensorUnit D₀) Y).hom ≫
        MonoidalCategoryStruct.tensorHom (𝟙 X) (MonoidalCategoryStruct.leftUnitor Y).hom := by
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.triangle]

omit [DoubleCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- Stay's `ρ`-triangle in `D₀`: `r_{X⊗Y} = a_{X,Y,I} ≫ (1_X ⊗ r_Y)` (Mathlib's `rightUnitor_tensor_hom`). -/
theorem rightUnitor_tensor_vert (X Y : D₀) :
    (MonoidalCategoryStruct.rightUnitor (MonoidalCategoryStruct.tensorObj X Y)).hom =
      (MonoidalCategoryStruct.associator X Y (MonoidalCategoryStruct.tensorUnit D₀)).hom ≫
        MonoidalCategoryStruct.tensorHom (𝟙 X) (MonoidalCategoryStruct.rightUnitor Y).hom := by
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.rightUnitor_tensor_hom]

/-! The syntactic companion structures (Lemmas 3.12, 3.13, 3.17: `Companion.unit`, `comp`, `tensorUnit`, `unitTensor`) on
the source and target 1-cells of the four modifications; their 1-cells are the class's `pentSrc`, `pentTgt`,
`leftTwoUnitorSrc`, … by `rfl` (`assoc_eq`, `lunit_eq`, `tensorHom_eq`). -/

/-- The companion structure of `(â_{X,Y,Z} ⊗ U_W) ⊙ (â_{X,Y⊗Z,W} ⊙ (U_X ⊗ â_{Y,Z,W}))` (`pentSrc X Y Z W`): 3.13 of
3.17(â, 3.12), 3.13 of â and 3.17(3.12, â). -/
noncomputable def pentSrcStruct (X Y Z W : Horizontal D₀) :=
  ((assocComp X Y Z).tensorUnit W.as).comp
    ((assocComp X (Y ⊗ Z) W).comp (Companion.unitTensor X.as (assocComp Y Z W)))

/-- The companion structure of `â_{X⊗Y,Z,W} ⊙ â_{X,Y,Z⊗W}` (`pentTgt X Y Z W`): 3.13 of two chosen companions. -/
noncomputable def pentTgtStruct (X Y Z W : Horizontal D₀) :=
  (assocComp (X ⊗ Y) Z W).comp (assocComp X Y (Z ⊗ W))

/-- **(iii) The pentagonator `π_{X,Y,Z,W} : pentSrc ≅ pentTgt`** (node (iii); Shulman lines 1692-1715: "by Lemmas 3.13
and 3.17, both sides of this pentagon in `H(D)` are companions of the corresponding sides of the pentagon in `D₀`. Since
the pentagon in `D₀` commutes, we have an isomorphism `θ` between the two sides of the pentagon in `H(D)`, which we take
to be `π`"): `θ` of Lemma 3.8 (`Companion.theta`) from the syntactic structure of the source, read as a companion of
`a ≫ a` through the pentagon of `D₀` (`Companion.cast (pentagon_vert …)`), to the syntactic structure of the target. Stay's
orientation (from the lower path to the upper path, `def_monoidal_bicategory_weak` D7). -/
noncomputable def pentagonatorH (X Y Z W : Horizontal D₀) : pentSrc X Y Z W ≅ pentTgt X Y Z W :=
  (Companion.theta ((pentSrcStruct X Y Z W).cast (pentagon_vert X.as Y.as Z.as W.as))
    (pentTgtStruct X Y Z W)).toIso

/-- The companion structure of `L̂_X ⊗ U_Y` (`leftTwoUnitorSrc X Y`). -/
noncomputable def leftTwoUnitorSrcStruct (X Y : Horizontal D₀) := (lunitComp X).tensorUnit Y.as

/-- The companion structure of `â_{I,X,Y} ⊙ L̂_{X⊗Y}` (`leftTwoUnitorTgt X Y`). -/
noncomputable def leftTwoUnitorTgtStruct (X Y : Horizontal D₀) :=
  (assocComp (unitH D₀) X Y).comp (lunitComp (X ⊗ Y))

/-- **(iii) The left 2-unitor `λ_{X,Y} : L_X ⊗ Y ≅ a_{I,X,Y} ⊙ L_{X⊗Y}`** (Shulman line 1718, "we construct the other
invertible modifications `μ, λ, ρ` in the same way"): `θ` between the syntactic structures, cast along Stay's
`λ`-triangle of `D₀` (`leftUnitor_tensor_vert`). -/
noncomputable def leftTwoUnitorH (X Y : Horizontal D₀) : leftTwoUnitorSrc X Y ≅ leftTwoUnitorTgt X Y :=
  (Companion.theta ((leftTwoUnitorSrcStruct X Y).cast (leftUnitor_tensor_vert X.as Y.as))
    (leftTwoUnitorTgtStruct X Y)).toIso

/-- The companion structure of `R̂_X ⊗ U_Y` (`middleTwoUnitorSrc X Y`). -/
noncomputable def middleTwoUnitorSrcStruct (X Y : Horizontal D₀) := (runitComp X).tensorUnit Y.as

/-- The companion structure of `â_{X,I,Y} ⊙ (U_X ⊗ L̂_Y)` (`middleTwoUnitorTgt X Y`). -/
noncomputable def middleTwoUnitorTgtStruct (X Y : Horizontal D₀) :=
  (assocComp X (unitH D₀) Y).comp (Companion.unitTensor X.as (lunitComp Y))

/-- **(iii) The middle 2-unitor `μ_{X,Y} : R_X ⊗ Y ≅ a_{X,I,Y} ⊙ (X ⊗ L_Y)`**: `θ` between the syntactic structures, cast
along the triangle of `D₀` (`middleUnitor_vert`). -/
noncomputable def middleTwoUnitorH (X Y : Horizontal D₀) : middleTwoUnitorSrc X Y ≅ middleTwoUnitorTgt X Y :=
  (Companion.theta ((middleTwoUnitorSrcStruct X Y).cast (middleUnitor_vert X.as Y.as))
    (middleTwoUnitorTgtStruct X Y)).toIso

/-- The companion structure of `R̂_{X⊗Y}` (`rightTwoUnitorSrc X Y`): the chosen one. -/
noncomputable def rightTwoUnitorSrcStruct (X Y : Horizontal D₀) := runitComp (X ⊗ Y)

/-- The companion structure of `â_{X,Y,I} ⊙ (U_X ⊗ R̂_Y)` (`rightTwoUnitorTgt X Y`). -/
noncomputable def rightTwoUnitorTgtStruct (X Y : Horizontal D₀) :=
  (assocComp X Y (unitH D₀)).comp (Companion.unitTensor X.as (runitComp Y))

/-- **(iii) The right 2-unitor `ρ_{X,Y} : R_{X⊗Y} ≅ a_{X,Y,I} ⊙ (X ⊗ R_Y)`**: `θ` between the syntactic structures, cast
along Stay's `ρ`-triangle of `D₀` (`rightUnitor_tensor_vert`). -/
noncomputable def rightTwoUnitorH (X Y : Horizontal D₀) : rightTwoUnitorSrc X Y ≅ rightTwoUnitorTgt X Y :=
  (Companion.theta ((rightTwoUnitorSrcStruct X Y).cast (rightUnitor_tensor_vert X.as Y.as))
    (rightTwoUnitorTgtStruct X Y)).toIso

/-! The modification axioms of `π`, `λ`, `μ`, `ρ` (node step (b), Lemma 4.8) and Stay's five axioms (A1), (U1)-(U4)
(node steps 8-9): named `sorry`s. The four modification axioms are each one instance of
`HatChangeOfCompanions.hat_theta_modification_eq'` at a *general* 1-cell, after node `lem_hat_coherence` (i) identifies the
class's naturality cells with `hatCell p (syn P) M` and node `lem_hat_cell_kit` moves them along `p₁ = p₂`
(`hatCell_cast`) — no Lemma 4.10 there. The five coherence axioms are θ-chains (Shulman lines 1720-1737): every 2-cell of
both sides is a `θ` between the syntactic companion structures of its source and target 1-cells — the components of
`π, λ, μ, ρ` by definition; the naturality cells `assocNat`, `lunitNat`, `runitNat` at companion 1-cells by
Lemma 4.10 (`HatNaturality.hat_naturality_hom_eq_theta` through `assocNat_hom`, with the syntactic structures on the nose
by `CompanionTransportFunctorial.map_tensorLeftAssoc`, `map_tensorRightAssoc`, `map_tensorUnitLeft`,
`map_tensorUnitRight`, `map_id`); the tensorator and unit-constraint cells inside `whiskerNatRight`, `whiskerNatLeft`,
`tensorIdLeft`, `tensorIdRight`, `tensorLeftIso₃₂`, … by `lem_theta_tensorator` with Lemma 3.19
(`ThetaTensor.theta_unitTensor`, `theta_tensorUnit`); the associators and unitors of `H(D)` inserted by `⊗≫` and
`compNat` by `lem_theta_assoc` (A) (`ThetaAssoc.thetaHom_assoc`) and Lemma 3.15 (`ThetaUnit.theta_unit_left/right`);
whiskerings by companion 1-cells by Lemma 3.14 (`ThetaHComp.theta_hcomp_idSq`, `idSq_hcomp_theta`); vertical composites
and inverses by Lemma 3.11 (`Theta.thetaHom_trans`, `thetaHom_hom_inv_id`). Both sides are then `θ`'s between the same
two structures of one vertical isomorphism of `D₀`, and `Companion.thetaHom_unique` (Lemma 3.8) makes them equal. -/

/-- The composition constraint of `tensorH` is the inverse of `⊗`'s `mapHcomp` (`ofProd` has identity
constraints, `map₂_id`). -/
private theorem tensorH_mapComp_hom' {X Y Z : Horizontal D₀ × Horizontal D₀} (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((tensorFun (Horizontal D₀)).mapComp M N).hom =
      ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).map M) ((ofProd D₀ D₀).map N)).inv :=
  (congrArg (fun z => z ≫ ((map (tensorFunctor D₀)).mapComp ((ofProd D₀ D₀).map M) ((ofProd D₀ D₀).map N)).hom)
    ((map (tensorFunctor D₀)).map₂_id ((ofProd D₀ D₀).map (M ≫ N)))).trans (Category.id_comp _)

private theorem tensorH_mapComp_inv' {X Y Z : Horizontal D₀ × Horizontal D₀} (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((tensorFun (Horizontal D₀)).mapComp M N).inv =
      ((tensorFunctor D₀).mapHcomp ((ofProd D₀ D₀).map M) ((ofProd D₀ D₀).map N)).hom :=
  (congrArg (fun z => ((map (tensorFunctor D₀)).mapComp ((ofProd D₀ D₀).map M) ((ofProd D₀ D₀).map N)).inv ≫ z)
    ((map (tensorFunctor D₀)).map₂_id ((ofProd D₀ D₀).map (M ≫ N)))).trans (Category.comp_id _)

variable (D₀) in
private abbrev q₁ : DoubleFunctor (D₀ × D₀ × D₀ × D₀) D₀ := DoubleFunctor.fst D₀ (D₀ × D₀ × D₀)
variable (D₀) in
private abbrev q₂ : DoubleFunctor (D₀ × D₀ × D₀ × D₀) D₀ := (DoubleFunctor.snd D₀ (D₀ × D₀ × D₀)).comp (MonoidalDoubleCategory.proj₁ D₀)
variable (D₀) in
private abbrev q₃ : DoubleFunctor (D₀ × D₀ × D₀ × D₀) D₀ := (DoubleFunctor.snd D₀ (D₀ × D₀ × D₀)).comp (MonoidalDoubleCategory.proj₂ D₀)
variable (D₀) in
private abbrev q₄ : DoubleFunctor (D₀ × D₀ × D₀ × D₀) D₀ := (DoubleFunctor.snd D₀ (D₀ × D₀ × D₀)).comp (MonoidalDoubleCategory.proj₃ D₀)

private theorem pentSrcNat_hom_eq {X X' Y Y' Z Z' W W' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (k : W ⟶ W') :
    (pentSrcNat f g h k).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)) (𝟙 (q₄ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀))
          (MonoidalDoubleCategory.tensorHom (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀))))).hatCell
        (fun A => ((Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)).app A)).tensorUnit ((q₄ D₀).obj A)).comp
          ((Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀)).app A)).comp
            (Companion.unitTensor ((q₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)).app A)))))
        (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k) := by
  -- the factor `a ⊗ 1`: `whiskerNatRight` is the hat cell of `MonoidalDoubleCategory.tensorHom a 𝟙` in `â ⊗ U` (Lemma 3.17)
  have hR : (whiskerNatRight (assocNat f g h) k).hom =
      (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)) (𝟙 (q₄ D₀))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)).app A)).tensorUnit ((q₄ D₀).obj A))
        (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k) := by
    have hidp : (Iso.prod (assocNat f g h) (ρ_ k ≪≫ (λ_ k).symm)).hom =
        ((assocNat f g h).hom,
          (𝟙 (q₄ D₀) : q₄ D₀ ⟶ q₄ D₀).hatCell (fun A => Companion.unit ((q₄ D₀).obj A))
            (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k)) :=
      Prod.ext rfl
        (hatCell_id_unit (q₄ D₀) (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k))
    show ((tensorFun (Horizontal D₀)).mapComp (((f ⊗ₘ g) ⊗ₘ h) ×ₘ k) (assoc X' Y' Z' ×ₘ 𝟙 W')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := (((f ⊗ₘ g) ⊗ₘ h) ×ₘ k) ≫ (assoc X' Y' Z' ×ₘ 𝟙 W'))
          (g := (assoc X Y Z ×ₘ 𝟙 W) ≫ ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k))
          (Iso.prod (assocNat f g h) (ρ_ k ≪≫ (λ_ k).symm)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (assoc X Y Z ×ₘ 𝟙 W) ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k)).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)) (𝟙 (q₄ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)) (𝟙 (q₄ D₀))).app A)
        (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)).app A)) (Companion.unit ((q₄ D₀).obj A)))
      (tensorFunctor D₀) (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k)
  -- the factor `1 ⊗ a`
  have hL : (whiskerNatLeft f (assocNat g h k)).hom =
      (MonoidalDoubleCategory.tensorHom (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀))).hatCell
        (fun A => Companion.unitTensor ((q₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)).app A)))
        (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k) := by
    have hidp : (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (assocNat g h k)).hom =
        ((𝟙 (q₁ D₀) : q₁ D₀ ⟶ q₁ D₀).hatCell (fun A => Companion.unit ((q₁ D₀).obj A))
            (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k),
          (assocNat g h k).hom) :=
      Prod.ext
        (hatCell_id_unit (q₁ D₀) (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k))
        rfl
    show ((tensorFun (Horizontal D₀)).mapComp (f ×ₘ ((g ⊗ₘ h) ⊗ₘ k)) (𝟙 X' ×ₘ assoc Y' Z' W')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := (f ×ₘ ((g ⊗ₘ h) ⊗ₘ k)) ≫ (𝟙 X' ×ₘ assoc Y' Z' W'))
          (g := (𝟙 X ×ₘ assoc Y Z W) ≫ (f ×ₘ (g ⊗ₘ (h ⊗ₘ k))))
          (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (assocNat g h k)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (𝟙 X ×ₘ assoc Y Z W) (f ×ₘ (g ⊗ₘ (h ⊗ₘ k)))).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀))).app A)
        (Companion.unit ((q₁ D₀).obj A)) (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)).app A)))
      (tensorFunctor D₀) (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k)
  -- the inner `compNat`: `a ∘ (1 × ⊗ × 1)` then `1 ⊗ a`
  have h₂₃ : (compNat (assocNat f (g ⊗ₘ h) k) (whiskerNatLeft f (assocNat g h k))).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀))
        (MonoidalDoubleCategory.tensorHom (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀)).app A)).comp
          (Companion.unitTensor ((q₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)).app A))))
        (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k) := by
    show (α_ _ _ _).inv ≫ (assocNat f (g ⊗ₘ h) k).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (whiskerNatLeft f (assocNat g h k)).hom ≫ (α_ _ _ _).inv = _
    rw [hL]
    exact hatCell_vcomp' (MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀))
      (MonoidalDoubleCategory.tensorHom (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)))
      (fun A => Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀)).app A))
      (fun A => Companion.unitTensor ((q₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)).app A)))
      (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k)
  show (α_ _ _ _).inv ≫ (whiskerNatRight (assocNat f g h) k).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (compNat (assocNat f (g ⊗ₘ h) k) (whiskerNatLeft f (assocNat g h k))).hom ≫ (α_ _ _ _).inv = _
  rw [hR, h₂₃]
  exact hatCell_vcomp' (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)) (𝟙 (q₄ D₀)))
    (Transformation.vcomp (MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀))
      (MonoidalDoubleCategory.tensorHom (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀))))
    (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)).app A)).tensorUnit ((q₄ D₀).obj A))
    (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀)).app A)).comp
      (Companion.unitTensor ((q₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)).app A))))
    (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k)

private theorem pentTgtNat_hom_eq {X X' Y Y' Z Z' W W' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (k : W ⟶ W') :
    (pentTgtNat f g h k).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.tensorObj (q₁ D₀) (q₂ D₀)) (q₃ D₀) (q₄ D₀))
        (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (MonoidalDoubleCategory.tensorObj (q₃ D₀) (q₄ D₀)))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.tensorObj (q₁ D₀) (q₂ D₀)) (q₃ D₀) (q₄ D₀)).app A)).comp
          (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (MonoidalDoubleCategory.tensorObj (q₃ D₀) (q₄ D₀))).app A)))
        (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k) :=
  hatCell_vcomp' (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.tensorObj (q₁ D₀) (q₂ D₀)) (q₃ D₀) (q₄ D₀)) (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (MonoidalDoubleCategory.tensorObj (q₃ D₀) (q₄ D₀)))
    (fun A => Fibrant.companion _) (fun A => Fibrant.companion _)
    (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k)

/-- **(iii), the modification axiom of `π`** (node step (b); Shulman lines 1715-1719, "that `π` is in fact a modification
follows from Lemma 4.8"): one instance of `HatChangeOfCompanions.hat_theta_modification_eq'` (Lemma 4.8 (A)) for the
pentagon transformation `p` of `D` with the two syntactic families `fun A => (pentSrcStruct A).cast (pentagon_vert …)`
and `pentTgtStruct`, at the arbitrary 1-cell `(f, g, h, k)` — no Lemma 4.10, no companion 1-cells — after the
identification of `pentSrcNat f g h k` with `hatCell p (syn P_src) (f, g, h, k)` (and `pentTgtNat` likewise):
`compNat` is `HatComp.hatCell_vcomp'`'s shape, `whiskerNatRight`/`whiskerNatLeft` are
`HatWhisker.hatCell_whiskerRight` at `⊗` with `hatCell_id_unit` for the `StrongTrans.id` factor and
`tensorH_mapComp_hom` for the `map₂Iso (Iso.refl)` factor, `assocNat_hom` is `rfl`, and `hatCell_cast` moves `hatCell`
along `p₁ = p₂` (G3's answer of 2026-11-13; the module docstring's section on the proofs of the axioms). Stage-3
route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p
(syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the source, with the modification
property at a general `M` — and node `lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`,
`hatCell_cast`, `Companion.thetaHom_cast_cast`, `eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no
inductive `HatExpressible`. Neither module is imported here; the prover adds the import. The text that follows is the
field of `MonoidalBicategoryWeak` (node `def_monoidal_bicategory_weak`), with the fields of this module in place of
the class fields.
The modification axiom of `π` (Mathlib's `Modification.naturality`): for every 1-cell
  `(f, g, h, k)`, `(((f ⊗ g) ⊗ h) ⊗ k) ◁ π' ≫ (target naturality) = (source naturality) ≫ π ▷ (f ⊗ (g ⊗ (h ⊗ k)))`,
  with the naturality isomorphisms `pentSrcNat`, `pentTgtNat` of the two composite transformations. -/
theorem pentagonatorH_naturality {X X' Y Y' Z Z' W W' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (k : W ⟶ W') :
    (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ k) ◁ (pentagonatorH X' Y' Z' W').hom ≫ (pentTgtNat f g h k).hom =
      (pentSrcNat f g h k).hom ≫ (pentagonatorH X Y Z W).hom ▷ (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))) := by
  rw [pentSrcNat_hom_eq, pentTgtNat_hom_eq]
  have hp : Transformation.vcomp (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)) (𝟙 (q₄ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀))
          (MonoidalDoubleCategory.tensorHom (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)))) =
      Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.tensorObj (q₁ D₀) (q₂ D₀)) (q₃ D₀) (q₄ D₀))
        (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (MonoidalDoubleCategory.tensorObj (q₃ D₀) (q₄ D₀))) :=
    MonoidalDoubleCategory.pentagon (q₁ D₀) (q₂ D₀) (q₃ D₀) (q₄ D₀)
  rw [← hatCell_cast (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)) (𝟙 (q₄ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀))
          (MonoidalDoubleCategory.tensorHom (𝟙 (q₁ D₀)) (MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)))))
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.tensorObj (q₁ D₀) (q₂ D₀)) (q₃ D₀) (q₄ D₀))
        (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (MonoidalDoubleCategory.tensorObj (q₃ D₀) (q₄ D₀)))) hp
    (fun A => ((Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (q₃ D₀)).app A)).tensorUnit ((q₄ D₀).obj A)).comp
      ((Fibrant.companion ((MonoidalDoubleCategory.assoc (q₁ D₀) (MonoidalDoubleCategory.tensorObj (q₂ D₀) (q₃ D₀)) (q₄ D₀)).app A)).comp
        (Companion.unitTensor ((q₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.assoc (q₂ D₀) (q₃ D₀) (q₄ D₀)).app A)))))]
  exact hat_theta_modification_eq'
    (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.tensorObj (q₁ D₀) (q₂ D₀)) (q₃ D₀) (q₄ D₀))
      (MonoidalDoubleCategory.assoc (q₁ D₀) (q₂ D₀) (MonoidalDoubleCategory.tensorObj (q₃ D₀) (q₄ D₀))))
    (fun A => (pentSrcStruct ⟨A.1⟩ ⟨A.2.1⟩ ⟨A.2.2.1⟩ ⟨A.2.2.2⟩).cast
      (congrArg (fun t : Transformation _ _ => t.app A) hp))
    (fun A => pentTgtStruct ⟨A.1⟩ ⟨A.2.1⟩ ⟨A.2.2.1⟩ ⟨A.2.2.2⟩)
    (A := (X.as, Y.as, Z.as, W.as)) (B := (X'.as, Y'.as, Z'.as, W'.as)) (f, g, h, k)

variable (D₀) in
private abbrev pr₁ : DoubleFunctor (D₀ × D₀) D₀ := DoubleFunctor.fst D₀ D₀
variable (D₀) in
private abbrev pr₂ : DoubleFunctor (D₀ × D₀) D₀ := DoubleFunctor.snd D₀ D₀

private theorem leftTwoUnitorSrcNat_hom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (leftTwoUnitorSrcNat f g).hom =
      (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.leftUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (pr₁ D₀)).app A)).tensorUnit ((pr₂ D₀).obj A))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := by
  have hidp : (Iso.prod (lunitNat f) (ρ_ g ≪≫ (λ_ g).symm)).hom =
      ((lunitNat f).hom,
        (𝟙 (pr₂ D₀) : pr₂ D₀ ⟶ pr₂ D₀).hatCell (fun A => Companion.unit ((pr₂ D₀).obj A))
          (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)) :=
    Prod.ext rfl (hatCell_id_unit (pr₂ D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g))
  show ((tensorFun (Horizontal D₀)).mapComp ((𝟙 (unitObj (Horizontal D₀)) ⊗ₘ f) ×ₘ g) (lunit X' ×ₘ 𝟙 Y')).inv ≫
      (tensorFun (Horizontal D₀)).map₂ (f := ((𝟙 (unitObj (Horizontal D₀)) ⊗ₘ f) ×ₘ g) ≫ (lunit X' ×ₘ 𝟙 Y'))
        (g := (lunit X ×ₘ 𝟙 Y) ≫ (f ×ₘ g)) (Iso.prod (lunitNat f) (ρ_ g ≪≫ (λ_ g).symm)).hom ≫
      ((tensorFun (Horizontal D₀)).mapComp (lunit X ×ₘ 𝟙 Y) (f ×ₘ g)).hom = _
  rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
  exact hatCell_whiskerRight (Transformation.pair (MonoidalDoubleCategory.leftUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀)))
    (fun A => Companion.prod (g := (Transformation.pair (MonoidalDoubleCategory.leftUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀))).app A)
      (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (pr₁ D₀)).app A)) (Companion.unit ((pr₂ D₀).obj A)))
    (tensorFunctor D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

private theorem leftTwoUnitorTgtNat_hom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (leftTwoUnitorTgtNat f g).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assoc MonoidalDoubleCategory.unitFunctor (pr₁ D₀) (pr₂ D₀)) (MonoidalDoubleCategory.leftUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc MonoidalDoubleCategory.unitFunctor (pr₁ D₀) (pr₂ D₀)).app A)).comp
          (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀))).app A)))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) :=
  hatCell_vcomp' (MonoidalDoubleCategory.assoc MonoidalDoubleCategory.unitFunctor (pr₁ D₀) (pr₂ D₀)) (MonoidalDoubleCategory.leftUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)))
    (fun A => Fibrant.companion _) (fun A => Fibrant.companion _) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

/-- **(iii), the modification axiom of `λ`** (node step (b)): as `pentagonatorH_naturality`, one instance of
`hat_theta_modification_eq'` for the `λ`-triangle transformation of `D` with the families `fun X =>
(leftTwoUnitorSrcStruct X).cast …` and `leftTwoUnitorTgtStruct`. Stage-3 route: node `lem_hat_coherence`,
componentwise — (i) `P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom
((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the source, with the modification property at a general `M` — and node
`lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`,
`Companion.thetaHom_cast_cast`, `eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive
`HatExpressible`. Neither module is imported here; the prover adds the import. The text that follows is the field of
`MonoidalBicategoryWeak` (node `def_monoidal_bicategory_weak`), with the fields of this module in place of the class
fields.
The modification axiom of `λ`, with the naturality isomorphisms `leftTwoUnitorSrcNat`,
  `leftTwoUnitorTgtNat` of its source and target transformations. -/
theorem leftTwoUnitorH_naturality {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((𝟙 (unitObj (Horizontal D₀)) ⊗ₘ f) ⊗ₘ g) ◁ (leftTwoUnitorH X' Y').hom ≫ (leftTwoUnitorTgtNat f g).hom =
      (leftTwoUnitorSrcNat f g).hom ≫ (leftTwoUnitorH X Y).hom ▷ (f ⊗ₘ g) := by
  rw [leftTwoUnitorSrcNat_hom_eq, leftTwoUnitorTgtNat_hom_eq]
  have hp : MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.leftUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀)) =
      Transformation.vcomp (MonoidalDoubleCategory.assoc MonoidalDoubleCategory.unitFunctor (pr₁ D₀) (pr₂ D₀)) (MonoidalDoubleCategory.leftUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀))) :=
    MonoidalDoubleCategory.leftUnitor_tensor (pr₁ D₀) (pr₂ D₀)
  rw [← hatCell_cast (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.leftUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀)))
      (Transformation.vcomp (MonoidalDoubleCategory.assoc MonoidalDoubleCategory.unitFunctor (pr₁ D₀) (pr₂ D₀)) (MonoidalDoubleCategory.leftUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)))) hp
      (fun A => (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (pr₁ D₀)).app A)).tensorUnit ((pr₂ D₀).obj A))]
  exact hat_theta_modification_eq'
    (Transformation.vcomp (MonoidalDoubleCategory.assoc MonoidalDoubleCategory.unitFunctor (pr₁ D₀) (pr₂ D₀)) (MonoidalDoubleCategory.leftUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀))))
    (fun A => (leftTwoUnitorSrcStruct ⟨A.1⟩ ⟨A.2⟩).cast (congrArg (fun t : Transformation _ _ => t.app A) hp))
    (fun A => leftTwoUnitorTgtStruct ⟨A.1⟩ ⟨A.2⟩) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

private theorem middleTwoUnitorSrcNat_hom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (middleTwoUnitorSrcNat f g).hom =
      (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.rightUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (pr₁ D₀)).app A)).tensorUnit ((pr₂ D₀).obj A))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := by
  have hidp : (Iso.prod (runitNat f) (ρ_ g ≪≫ (λ_ g).symm)).hom =
      ((runitNat f).hom,
        (𝟙 (pr₂ D₀) : pr₂ D₀ ⟶ pr₂ D₀).hatCell (fun A => Companion.unit ((pr₂ D₀).obj A))
          (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)) :=
    Prod.ext rfl (hatCell_id_unit (pr₂ D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g))
  show ((tensorFun (Horizontal D₀)).mapComp ((f ⊗ₘ 𝟙 (unitObj (Horizontal D₀))) ×ₘ g) (runit X' ×ₘ 𝟙 Y')).inv ≫
      (tensorFun (Horizontal D₀)).map₂ (f := ((f ⊗ₘ 𝟙 (unitObj (Horizontal D₀))) ×ₘ g) ≫ (runit X' ×ₘ 𝟙 Y'))
        (g := (runit X ×ₘ 𝟙 Y) ≫ (f ×ₘ g)) (Iso.prod (runitNat f) (ρ_ g ≪≫ (λ_ g).symm)).hom ≫
      ((tensorFun (Horizontal D₀)).mapComp (runit X ×ₘ 𝟙 Y) (f ×ₘ g)).hom = _
  rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
  exact hatCell_whiskerRight (Transformation.pair (MonoidalDoubleCategory.rightUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀)))
    (fun A => Companion.prod (g := (Transformation.pair (MonoidalDoubleCategory.rightUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀))).app A)
      (Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (pr₁ D₀)).app A)) (Companion.unit ((pr₂ D₀).obj A)))
    (tensorFunctor D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

private theorem middleTwoUnitorTgtNat_hom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (middleTwoUnitorTgtNat f g).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) MonoidalDoubleCategory.unitFunctor (pr₂ D₀)) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀)))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (pr₁ D₀) MonoidalDoubleCategory.unitFunctor (pr₂ D₀)).app A)).comp
          (Companion.unitTensor ((pr₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (pr₂ D₀)).app A))))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := by
  have hL : (whiskerNatLeft f (lunitNat g)).hom =
      (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀))).hatCell
        (fun A => Companion.unitTensor ((pr₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (pr₂ D₀)).app A)))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := by
    have hidp : (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (lunitNat g)).hom =
        ((𝟙 (pr₁ D₀) : pr₁ D₀ ⟶ pr₁ D₀).hatCell (fun A => Companion.unit ((pr₁ D₀).obj A))
            (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g), (lunitNat g).hom) :=
      Prod.ext (hatCell_id_unit (pr₁ D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)) rfl
    show ((tensorFun (Horizontal D₀)).mapComp (f ×ₘ (𝟙 (unitObj (Horizontal D₀)) ⊗ₘ g)) (𝟙 X' ×ₘ lunit Y')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := (f ×ₘ (𝟙 (unitObj (Horizontal D₀)) ⊗ₘ g)) ≫ (𝟙 X' ×ₘ lunit Y'))
          (g := (𝟙 X ×ₘ lunit Y) ≫ (f ×ₘ g)) (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (lunitNat g)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (𝟙 X ×ₘ lunit Y) (f ×ₘ g)).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀))).app A)
        (Companion.unit ((pr₁ D₀).obj A)) (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (pr₂ D₀)).app A)))
      (tensorFunctor D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)
  show (α_ _ _ _).inv ≫ (assocNat f (𝟙 (unitObj (Horizontal D₀))) g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (whiskerNatLeft f (lunitNat g)).hom ≫ (α_ _ _ _).inv = _
  rw [hL]
  exact hatCell_vcomp' (MonoidalDoubleCategory.assoc (pr₁ D₀) MonoidalDoubleCategory.unitFunctor (pr₂ D₀)) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀)))
    (fun A => Fibrant.companion ((MonoidalDoubleCategory.assoc (pr₁ D₀) MonoidalDoubleCategory.unitFunctor (pr₂ D₀)).app A))
    (fun A => Companion.unitTensor ((pr₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.leftUnitor (pr₂ D₀)).app A)))
    (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

/-- **(iii), the modification axiom of `μ`** (node step (b)): as `pentagonatorH_naturality`: one instance of
`hat_theta_modification_eq'` at an arbitrary 1-cell, with the families of `middleTwoUnitorSrcStruct` (cast) and
`middleTwoUnitorTgtStruct`. Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the
cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the
source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `MonoidalBicategoryWeak` (node
`def_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
The modification axiom of `μ`, with `middleTwoUnitorSrcNat`, `middleTwoUnitorTgtNat`. -/
theorem middleTwoUnitorH_naturality {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ 𝟙 (unitObj (Horizontal D₀))) ⊗ₘ g) ◁ (middleTwoUnitorH X' Y').hom ≫ (middleTwoUnitorTgtNat f g).hom =
      (middleTwoUnitorSrcNat f g).hom ≫ (middleTwoUnitorH X Y).hom ▷ (f ⊗ₘ g) := by
  rw [middleTwoUnitorSrcNat_hom_eq, middleTwoUnitorTgtNat_hom_eq]
  have hp : MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.rightUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀)) =
      Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) MonoidalDoubleCategory.unitFunctor (pr₂ D₀)) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀))) :=
    (MonoidalDoubleCategory.triangle (pr₁ D₀) (pr₂ D₀)).symm
  rw [← hatCell_cast (MonoidalDoubleCategory.tensorHom (MonoidalDoubleCategory.rightUnitor (pr₁ D₀)) (𝟙 (pr₂ D₀)))
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) MonoidalDoubleCategory.unitFunctor (pr₂ D₀)) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀)))) hp
      (fun A => (Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (pr₁ D₀)).app A)).tensorUnit ((pr₂ D₀).obj A))]
  exact hat_theta_modification_eq'
    (Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) MonoidalDoubleCategory.unitFunctor (pr₂ D₀)) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.leftUnitor (pr₂ D₀))))
    (fun A => (middleTwoUnitorSrcStruct ⟨A.1⟩ ⟨A.2⟩).cast (congrArg (fun t : Transformation _ _ => t.app A) hp))
    (fun A => middleTwoUnitorTgtStruct ⟨A.1⟩ ⟨A.2⟩) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

private theorem rightTwoUnitorSrcNat_hom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (rightTwoUnitorSrcNat f g).hom =
      (MonoidalDoubleCategory.rightUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀))).hatCell
        (fun A => Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀))).app A))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := rfl

private theorem rightTwoUnitorTgtNat_hom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (rightTwoUnitorTgtNat f g).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) (pr₂ D₀) MonoidalDoubleCategory.unitFunctor) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀)))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (pr₁ D₀) (pr₂ D₀) MonoidalDoubleCategory.unitFunctor).app A)).comp
          (Companion.unitTensor ((pr₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (pr₂ D₀)).app A))))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := by
  have hL : (whiskerNatLeft f (runitNat g)).hom =
      (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀))).hatCell
        (fun A => Companion.unitTensor ((pr₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (pr₂ D₀)).app A)))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := by
    have hidp : (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (runitNat g)).hom =
        ((𝟙 (pr₁ D₀) : pr₁ D₀ ⟶ pr₁ D₀).hatCell (fun A => Companion.unit ((pr₁ D₀).obj A))
            (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g), (runitNat g).hom) :=
      Prod.ext (hatCell_id_unit (pr₁ D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)) rfl
    show ((tensorFun (Horizontal D₀)).mapComp (f ×ₘ (g ⊗ₘ 𝟙 (unitObj (Horizontal D₀)))) (𝟙 X' ×ₘ runit Y')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := (f ×ₘ (g ⊗ₘ 𝟙 (unitObj (Horizontal D₀)))) ≫ (𝟙 X' ×ₘ runit Y'))
          (g := (𝟙 X ×ₘ runit Y) ≫ (f ×ₘ g)) (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (runitNat g)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (𝟙 X ×ₘ runit Y) (f ×ₘ g)).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀))).app A)
        (Companion.unit ((pr₁ D₀).obj A)) (Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (pr₂ D₀)).app A)))
      (tensorFunctor D₀) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)
  show (α_ _ _ _).inv ≫ (assocNat f g (𝟙 (unitObj (Horizontal D₀)))).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (whiskerNatLeft f (runitNat g)).hom ≫ (α_ _ _ _).inv = _
  rw [hL]
  exact hatCell_vcomp' (MonoidalDoubleCategory.assoc (pr₁ D₀) (pr₂ D₀) MonoidalDoubleCategory.unitFunctor) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀)))
    (fun A => Fibrant.companion ((MonoidalDoubleCategory.assoc (pr₁ D₀) (pr₂ D₀) MonoidalDoubleCategory.unitFunctor).app A))
    (fun A => Companion.unitTensor ((pr₁ D₀).obj A) (Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (pr₂ D₀)).app A)))
    (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

/-- **(iii), the modification axiom of `ρ`** (node step (b)): as `pentagonatorH_naturality`: one instance of
`hat_theta_modification_eq'` at an arbitrary 1-cell, with the families of `rightTwoUnitorSrcStruct` (cast) and
`rightTwoUnitorTgtStruct`. Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the
cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the
source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `MonoidalBicategoryWeak` (node
`def_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
The modification axiom of `ρ`, with `rightTwoUnitorSrcNat`, `rightTwoUnitorTgtNat`. -/
theorem rightTwoUnitorH_naturality {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ g) ⊗ₘ 𝟙 (unitObj (Horizontal D₀))) ◁ (rightTwoUnitorH X' Y').hom ≫ (rightTwoUnitorTgtNat f g).hom =
      (rightTwoUnitorSrcNat f g).hom ≫ (rightTwoUnitorH X Y).hom ▷ (f ⊗ₘ g) := by
  rw [rightTwoUnitorSrcNat_hom_eq, rightTwoUnitorTgtNat_hom_eq]
  have hp : MonoidalDoubleCategory.rightUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)) =
      Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) (pr₂ D₀) MonoidalDoubleCategory.unitFunctor) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀))) :=
    MonoidalDoubleCategory.rightUnitor_tensor (pr₁ D₀) (pr₂ D₀)
  rw [← hatCell_cast (MonoidalDoubleCategory.rightUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)))
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) (pr₂ D₀) MonoidalDoubleCategory.unitFunctor) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀)))) hp
      (fun A => Fibrant.companion ((MonoidalDoubleCategory.rightUnitor (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀))).app A))]
  exact hat_theta_modification_eq'
    (Transformation.vcomp (MonoidalDoubleCategory.assoc (pr₁ D₀) (pr₂ D₀) MonoidalDoubleCategory.unitFunctor) (MonoidalDoubleCategory.tensorHom (𝟙 (pr₁ D₀)) (MonoidalDoubleCategory.rightUnitor (pr₂ D₀))))
    (fun A => (rightTwoUnitorSrcStruct ⟨A.1⟩ ⟨A.2⟩).cast (congrArg (fun t : Transformation _ _ => t.app A) hp))
    (fun A => rightTwoUnitorTgtStruct ⟨A.1⟩ ⟨A.2⟩) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

/-! ### Hand K1: the five monoidal coherence axioms as θ-chains

Every 2-cell of both sides of (A1), (U1)-(U4) is a `θ` between the syntactic companion structures of its source and
target 1-cells (`Cattrace.DoubleCategory.Companion.IsTheta`, the closure lemmas of `ThetaCalculus`), so each side is one
`θ` and the two are equal by `Companion.IsTheta.eq` (Lemma 3.8). The lemmas `k1_*` below are the plumbing: casts kept on
the source structure through `≫`, `◁`, `▷`, `⊗` and inverses, and the readings of the module's own cells (`π`, `λ`, `μ`,
`ρ` by definition; `assocNat`, `lunitNat`, `runitNat` at companion 1-cells by Lemma 4.10 with the syntactic structures on
the nose). Each axiom's proof names the structures of the 1-cells in play, reads the cells of each side in the order
`⊗≫` composes them (the coherence cells `⊗𝟙` are whiskered identities and associators), and closes with `IsTheta.eq`. -/

section K1Theta

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- Two θ's with the casts on their sources compose, the casts composing (`Companion.IsTheta.cast`, `Companion.IsTheta.comp`,
`Companion.cast_cast`). -/
theorem k1_comp_cast {A B : D₀} {f g h : A ⟶ B} {c : Companion f} {c' : Companion g} {c'' : Companion h}
    {p : f = g} {q : g = h} {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat}
    {δ : (c'.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c''.hat}
    (hγ : Companion.IsTheta (c.cast p) c' γ) (hδ : Companion.IsTheta (c'.cast q) c'' δ) :
    Companion.IsTheta (c.cast (p.trans q)) c'' (γ ≫ δ) :=
  Companion.IsTheta.congr (Companion.cast_cast p q c) rfl HEq.rfl ((hγ.cast q).comp hδ)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- A θ without a cast, read with the cast along `rfl` (`Companion.cast_rfl`). -/
theorem k1_rfl {A B : D₀} {f : A ⟶ B} {c c' : Companion f} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat}
    (h : Companion.IsTheta c c' γ) : Companion.IsTheta (c.cast rfl) c' γ :=
  Companion.IsTheta.congr (Companion.cast_rfl c).symm rfl HEq.rfl h

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- A cast on the target moved to the source (`Companion.IsTheta.cast_left_iff`). -/
theorem k1_ofTgt {A B : D₀} {f f' : A ⟶ B} {c : Companion f'} {c' : Companion f} {q : f = f'}
    {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat} (h : Companion.IsTheta c (c'.cast q) γ) : Companion.IsTheta (c.cast q.symm) c' γ :=
  (Companion.IsTheta.cast_left_iff q.symm c c' γ).mpr h

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- The inverse of an isomorphism whose `hom` is a θ with the cast on the source. -/
theorem k1_inv {A B : D₀} {f f' : A ⟶ B} {c : Companion f} {c' : Companion f'} {p : f = f'}
    {i : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ≅ c'.hat} (h : Companion.IsTheta (c.cast p) c' i.hom) :
    Companion.IsTheta (c'.cast p.symm) c i.inv :=
  k1_ofTgt h.inv_iso

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- Whiskering on the left by a companion 1-cell, the cast staying on the source (`Companion.comp_cast`). -/
theorem k1_whiskerLeft {A B C : D₀} {g : A ⟶ B} (d : Companion g) {f f' : B ⟶ C} {c : Companion f}
    {c' : Companion f'} {p : f = f'} {γ : (c.hat : (⟨B⟩ : Horizontal D₀) ⟶ ⟨C⟩) ⟶ c'.hat}
    (hγ : Companion.IsTheta (c.cast p) c' γ) :
    Companion.IsTheta ((d.comp c).cast (congrArg (fun t => g ≫ t) p)) (d.comp c') (hcompSq (idSq d.hat) γ) :=
  Companion.IsTheta.congr (Companion.comp_cast p d c) rfl HEq.rfl (Companion.IsTheta.whiskerLeft d hγ)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- Whiskering on the right by a companion 1-cell, the cast staying on the source (`Companion.cast_comp`). -/
theorem k1_whiskerRight {A B C : D₀} {f f' : A ⟶ B} {c : Companion f} {c' : Companion f'} {p : f = f'}
    {g : B ⟶ C} (d : Companion g) {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat}
    (hγ : Companion.IsTheta (c.cast p) c' γ) :
    Companion.IsTheta ((c.comp d).cast (congrArg (fun t => t ≫ g) p)) (c'.comp d) (hcompSq γ (idSq d.hat)) :=
  Companion.IsTheta.congr (Companion.cast_comp p c d) rfl HEq.rfl (hγ.whiskerRight d)

omit [Fibrant D₀] in
/-- Transport commutes with the tensor of Lemma 3.17 (as `Companion.cast_comp`, `Companion.comp_cast` for `⊙`). -/
theorem k1_cast_tensor {A B C E : D₀} {f f' : A ⟶ B} {g g' : C ⟶ E} (p : f = f') (q : g = g')
    (c : Companion f) (d : Companion g) :
    (c.cast p).tensor (d.cast q) =
      (c.tensor d).cast (congrArg₂ (fun u v => MonoidalCategoryStruct.tensorHom u v) p q) := by
  subst p q
  rw [Companion.cast_rfl, Companion.cast_rfl, Companion.cast_rfl]

omit [Fibrant D₀] in
/-- The tensor of two θ's with casts on their sources (`Companion.IsTheta.tensor`). -/
theorem k1_tensor {A B C E : D₀} {f f' : A ⟶ B} {g g' : C ⟶ E} {c : Companion f} {c' : Companion f'}
    {d : Companion g} {d' : Companion g'} {p : f = f'} {q : g = g'}
    {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat} {δ : Sq (𝟙 C) (𝟙 E) d.hat d'.hat}
    (hγ : Companion.IsTheta (c.cast p) c' γ) (hδ : Companion.IsTheta (d.cast q) d' δ) :
    Companion.IsTheta ((c.tensor d).cast (congrArg₂ (fun u v => MonoidalCategoryStruct.tensorHom u v) p q))
      (c'.tensor d') (MonoidalDoubleCategory.tensorG γ δ) :=
  Companion.IsTheta.congr (k1_cast_tensor p q c d) rfl HEq.rfl (hγ.tensor hδ)

/-- `π` is a θ (by definition, the cast on the source). -/
theorem k1_pentagonatorH_hom (X Y Z W : Horizontal D₀) :
    Companion.IsTheta ((pentSrcStruct X Y Z W).cast (pentagon_vert X.as Y.as Z.as W.as)) (pentTgtStruct X Y Z W)
      (pentagonatorH X Y Z W).hom :=
  Companion.isTheta_theta_hom _ _

/-- `π⁻¹` is a θ, the cast moved to its source. -/
theorem k1_pentagonatorH_inv (X Y Z W : Horizontal D₀) :
    Companion.IsTheta ((pentTgtStruct X Y Z W).cast (pentagon_vert X.as Y.as Z.as W.as).symm) (pentSrcStruct X Y Z W)
      (pentagonatorH X Y Z W).inv :=
  k1_ofTgt (Companion.isTheta_theta_inv _ _)

theorem k1_leftTwoUnitorH_hom (X Y : Horizontal D₀) :
    Companion.IsTheta ((leftTwoUnitorSrcStruct X Y).cast (leftUnitor_tensor_vert X.as Y.as)) (leftTwoUnitorTgtStruct X Y)
      (leftTwoUnitorH X Y).hom :=
  Companion.isTheta_theta_hom _ _

theorem k1_leftTwoUnitorH_inv (X Y : Horizontal D₀) :
    Companion.IsTheta ((leftTwoUnitorTgtStruct X Y).cast (leftUnitor_tensor_vert X.as Y.as).symm) (leftTwoUnitorSrcStruct X Y)
      (leftTwoUnitorH X Y).inv :=
  k1_ofTgt (Companion.isTheta_theta_inv _ _)

theorem k1_middleTwoUnitorH_hom (X Y : Horizontal D₀) :
    Companion.IsTheta ((middleTwoUnitorSrcStruct X Y).cast (middleUnitor_vert X.as Y.as)) (middleTwoUnitorTgtStruct X Y)
      (middleTwoUnitorH X Y).hom :=
  Companion.isTheta_theta_hom _ _

theorem k1_middleTwoUnitorH_inv (X Y : Horizontal D₀) :
    Companion.IsTheta ((middleTwoUnitorTgtStruct X Y).cast (middleUnitor_vert X.as Y.as).symm) (middleTwoUnitorSrcStruct X Y)
      (middleTwoUnitorH X Y).inv :=
  k1_ofTgt (Companion.isTheta_theta_inv _ _)

theorem k1_rightTwoUnitorH_hom (X Y : Horizontal D₀) :
    Companion.IsTheta ((rightTwoUnitorSrcStruct X Y).cast (rightUnitor_tensor_vert X.as Y.as)) (rightTwoUnitorTgtStruct X Y)
      (rightTwoUnitorH X Y).hom :=
  Companion.isTheta_theta_hom _ _

theorem k1_rightTwoUnitorH_inv (X Y : Horizontal D₀) :
    Companion.IsTheta ((rightTwoUnitorTgtStruct X Y).cast (rightUnitor_tensor_vert X.as Y.as).symm) (rightTwoUnitorSrcStruct X Y)
      (rightTwoUnitorH X Y).inv :=
  k1_ofTgt (Companion.isTheta_theta_inv _ _)

/-- The naturality cell of `a` at companion 1-cells is a θ (Lemma 4.10, `Companion.isTheta_hatCell`), with the
syntactic tensor structures on the nose (`CompanionTransportFunctorial.map_tensorLeftAssoc`, `Companion.map_tensorRightAssoc`). -/
theorem k1_assocNat_hom {A₁ B₁ A₂ B₂ A₃ B₃ : D₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (c₁ : Companion f₁) (c₂ : Companion f₂) (c₃ : Companion f₃) :
    Companion.IsTheta ((((c₁.tensor c₂).tensor c₃).comp (assocComp ⟨B₁⟩ ⟨B₂⟩ ⟨B₃⟩)).cast
        ((associatorTrans D₀).naturality ((f₁, f₂, f₃) : (A₁, A₂, A₃) ⟶ (B₁, B₂, B₃))))
      ((assocComp ⟨A₁⟩ ⟨A₂⟩ ⟨A₃⟩).comp (c₁.tensor (c₂.tensor c₃)))
      (assocNat (B := Horizontal D₀) (X := ⟨A₁⟩) (X' := ⟨B₁⟩) (Y := ⟨A₂⟩) (Y' := ⟨B₂⟩) (Z := ⟨A₃⟩)
        (Z' := ⟨B₃⟩) c₁.hat c₂.hat c₃.hat).hom :=
  Companion.IsTheta.congr (by rw [Companion.map_tensorLeftAssoc]; rfl) (by rw [Companion.map_tensorRightAssoc]; rfl) HEq.rfl
    (Companion.isTheta_hatCell (associatorTrans D₀) (fun A => Fibrant.companion ((associatorTrans D₀).app A))
      (Companion.prod (g := ((f₁, f₂, f₃) : (A₁, A₂, A₃) ⟶ (B₁, B₂, B₃))) c₁
        (Companion.prod (g := ((f₂, f₃) : (A₂, A₃) ⟶ (B₂, B₃))) c₂ c₃)))

/-- The naturality cell of `L` at a companion 1-cell is a θ (`Companion.map_tensorUnitLeft`, `map_id`). -/
theorem k1_lunitNat_hom {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    Companion.IsTheta (((Companion.unitTensor (MonoidalCategoryStruct.tensorUnit D₀) c).comp (lunitComp ⟨B⟩)).cast
        ((leftUnitorTransIso D₀).hom.naturality f))
      ((lunitComp ⟨A⟩).comp c) (lunitNat (B := Horizontal D₀) (X := ⟨A⟩) (X' := ⟨B⟩) c.hat).hom :=
  Companion.IsTheta.congr (by rw [Companion.map_tensorUnitLeft]; rfl) (by rw [Companion.map_id]; rfl) HEq.rfl
    (Companion.isTheta_hatCell (leftUnitorTransIso D₀).hom (fun A => Fibrant.companion ((leftUnitorTransIso D₀).hom.app A)) c)

/-- The naturality cell of `R` at a companion 1-cell is a θ (`Companion.map_tensorUnitRight`, `map_id`). -/
theorem k1_runitNat_hom {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    Companion.IsTheta (((Companion.tensorUnit c (MonoidalCategoryStruct.tensorUnit D₀)).comp (runitComp ⟨B⟩)).cast
        ((rightUnitorTransIso D₀).hom.naturality f))
      ((runitComp ⟨A⟩).comp c) (runitNat (B := Horizontal D₀) (X := ⟨A⟩) (X' := ⟨B⟩) c.hat).hom :=
  Companion.IsTheta.congr (by rw [Companion.map_tensorUnitRight]; rfl) (by rw [Companion.map_id]; rfl) HEq.rfl
    (Companion.isTheta_hatCell (rightUnitorTransIso D₀).hom (fun A => Fibrant.companion ((rightUnitorTransIso D₀).hom.app A)) c)

end K1Theta

/-- **(A1) The associahedron** (node step 8; Shulman lines 1724-1737: both sides are `θ`'s between companions of "the
unique constraint `(((A ⊗ B) ⊗ C) ⊗ D) ⊗ E ≅ A ⊗ (B ⊗ (C ⊗ (D ⊗ E)))`" of `D₀`, a composite of associators, Mac Lane):
every cell is a `θ` (the components of `π`; `assocNat` at `(U, â, U)`, `(â, U, U)`, `(U, U, â)` by Lemma 4.10;
`tensorLeftIso₃₂`, `tensorRightIso₃₂`, `tensorIdLeft`, `tensorIdRight` by `lem_theta_tensorator`/Lemma 3.19; the `⊗≫`
associators by `lem_theta_assoc`), so each side is one `θ` between the syntactic structures of `S` and `T`, and they
are equal by the uniqueness of `θ` (Lemma 3.8, `Companion.thetaHom_unique`; `lem_hat_coherence` (3)). Stage-3 route:
node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P)
M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the source, with the modification property at
a general `M` — and node `lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`,
`hatCell_cast`, `Companion.thetaHom_cast_cast`, `eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no
inductive `HatExpressible`. Neither module is imported here; the prover adds the import. The text that follows is the
field of `MonoidalBicategoryWeak` (node `def_monoidal_bicategory_weak`), with the fields of this module in place of
the class fields.
(A1) The associahedron (node A1; paper line 973, "an equation of modifications relating the
  various ways of getting from the parentheses clustered at the left of five objects to clustered at
  the right"; Stay lines 721-836, his upper and lower diagrams). Both sides are 2-cells from
  `S = ((a_{X,Y,Z} ⊗ W) ⊗ V) ⊙ (a_{X,Y⊗Z,W} ⊗ V) ⊙ ((X ⊗ a_{Y,Z,W}) ⊗ V) ⊙ a_{X,Y⊗(Z⊗W),V} ⊙ (X ⊗ a_{Y,Z⊗W,V}) ⊙ (X ⊗ (Y ⊗ a_{Z,W,V}))`
  to `T = a_{(X⊗Y)⊗Z,W,V} ⊙ a_{X⊗Y,Z,W⊗V} ⊙ a_{X,Y,Z⊗(W⊗V)}`.
  Left side (Stay's upper diagram), in order: 1. the naturality of `a` at `(U_X, a_{Y,Z,W}, U_V)`
  (`assocNat`), whiskered; 2. `X ⊗ π_{Y,Z,W,V}` (`tensorLeftIso₃₂`: `U_X ⊗ π` conjugated by the
  tensorators `tensorLeftComp₃`, `tensorLeftComp`, with `λ_ (𝟙 X)`); 3. `π_{X,Y⊗Z,W,V}`; 4. the
  naturality of `a` at `(a_{X,Y,Z}, U_W, U_V)` followed by the unit constraint `tensorIdRight`
  (`a_{X,Y,Z} ⊗ (U_W ⊗ U_V) ≅ a_{X,Y,Z} ⊗ U_{W⊗V}`, i.e. `tensor.mapId (W, V)`); 5. `π_{X,Y,Z,W⊗V}`.
  Right side (Stay's lower diagram): 1. `π_{X,Y,Z,W} ⊗ V` (`tensorRightIso₃₂`, with
  `tensorRightComp₃`, `tensorRightComp` and `λ_ (𝟙 V)`); 2. `π_{X,Y,Z⊗W,V}`; 3. the inverse of the
  naturality of `a` at `(U_X, U_Y, a_{Z,W,V})` followed by the unit constraint `tensorIdLeft`
  (`(U_X ⊗ U_Y) ⊗ a_{Z,W,V} ≅ U_{X⊗Y} ⊗ a_{Z,W,V}`, i.e. `tensor.mapId (X, Y)`); 4. `π_{X⊗Y,Z,W,V}`.
  Between the steps `⊗≫` inserts the associators of `B` (and `𝟙 S ⊗≫`, `⊗≫ 𝟙 T` rebracket the ends). -/
theorem associahedronH (X Y Z W V : Horizontal D₀) :
    𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫
          (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
        ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷
          ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
      ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁
        (tensorLeftIso₃₂ X (pentagonatorH Y Z W V)).hom ⊗≫
      ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
        ((pentagonatorH X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
      ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫
          assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷
        (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
      assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonatorH X Y Z (W ⊗ V)).hom =
    𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫
          (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      (tensorRightIso₃₂ (pentagonatorH X Y Z W) V).hom ▷
        (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
        ((pentagonatorH X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁
        ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫
          (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
      (pentagonatorH (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
      𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) := by
  let uX := Companion.unit X.as
  let uY := Companion.unit Y.as
  let uV := Companion.unit V.as
  let aXYZ := assocComp X Y Z
  let aYZW := assocComp Y Z W
  let aZWV := assocComp Z W V
  let aTT := (aXYZ.tensorUnit W.as).tensorUnit V.as                   -- (a_{X,Y,Z} ⊗ 𝟙 W) ⊗ 𝟙 V
  let aT' := (assocComp X (Y ⊗ Z) W).tensorUnit V.as                  -- a_{X,Y⊗Z,W} ⊗ 𝟙 V
  let cP := (Companion.unitTensor X.as aYZW).tensorUnit V.as          -- (𝟙 X ⊗ a_{Y,Z,W}) ⊗ 𝟙 V
  let cA := assocComp X (Y ⊗ (Z ⊗ W)) V                               -- a_{X,Y⊗(Z⊗W),V}
  let cB := Companion.unitTensor X.as (assocComp Y (Z ⊗ W) V)         -- 𝟙 X ⊗ a_{Y,Z⊗W,V}
  let cC := Companion.unitTensor X.as (Companion.unitTensor Y.as aZWV) -- 𝟙 X ⊗ (𝟙 Y ⊗ a_{Z,W,V})
  let cS := aTT.comp (aT'.comp (cP.comp (cA.comp (cB.comp cC))))
  let cA' := assocComp X ((Y ⊗ Z) ⊗ W) V                              -- a_{X,(Y⊗Z)⊗W,V}
  let cQ := Companion.unitTensor X.as (aYZW.tensorUnit V.as)          -- 𝟙 X ⊗ (a_{Y,Z,W} ⊗ 𝟙 V)
  let cR := Companion.unitTensor X.as (assocComp (Y ⊗ Z) W V)         -- 𝟙 X ⊗ a_{Y⊗Z,W,V}
  let cT := Companion.unitTensor X.as (assocComp Y Z (W ⊗ V))         -- 𝟙 X ⊗ a_{Y,Z,W⊗V}
  let a₁' := assocComp (X ⊗ (Y ⊗ Z)) W V
  let a₂' := assocComp X (Y ⊗ Z) (W ⊗ V)
  let a₁ := assocComp ((X ⊗ Y) ⊗ Z) W V
  let cM := aXYZ.tensorUnit (W ⊗ V).as                                -- a_{X,Y,Z} ⊗ 𝟙 (W ⊗ V)
  let aT₂ := (assocComp (X ⊗ Y) Z W).tensorUnit V.as                  -- a_{X⊗Y,Z,W} ⊗ 𝟙 V
  let aT₃ := (assocComp X Y (Z ⊗ W)).tensorUnit V.as                  -- a_{X,Y,Z⊗W} ⊗ 𝟙 V
  let a₃ := assocComp (X ⊗ Y) (Z ⊗ W) V
  let a₄ := assocComp X Y ((Z ⊗ W) ⊗ V)
  let a₅ := assocComp X Y (Z ⊗ (W ⊗ V))
  let a₆ := assocComp (X ⊗ Y) Z (W ⊗ V)
  let cN := Companion.unitTensor (X ⊗ Y).as aZWV                      -- 𝟙 (X ⊗ Y) ⊗ a_{Z,W,V}
  -- left side
  have h0 := k1_rfl (Companion.isTheta_id cS)
  have h1 := k1_whiskerLeft aTT (k1_whiskerLeft aT' (k1_comp_cast
    (k1_whiskerRight (cA.comp (cB.comp cC)) (k1_rfl (Companion.isTheta_id cP)))
    (k1_ofTgt (Companion.isTheta_associator_inv cP cA (cB.comp cC)))))
  have h2 := k1_whiskerLeft aTT (k1_whiskerLeft aT' (k1_whiskerRight (cB.comp cC) (k1_assocNat_hom uX aYZW uV)))
  have h3 := k1_whiskerLeft aTT (k1_whiskerLeft aT' (k1_comp_cast (Companion.isTheta_associator_hom cA' cQ (cB.comp cC))
    (k1_whiskerRight (cQ.comp (cB.comp cC)) (k1_rfl (Companion.isTheta_id cA')))))
  -- `tensorLeftIso₃₂ X π_{Y,Z,W,V}`
  let cs₁ := aYZW.tensorUnit V.as
  let cs₂ := assocComp Y (Z ⊗ W) V
  let cs₃ := Companion.unitTensor Y.as aZWV
  let ct₁ := assocComp (Y ⊗ Z) W V
  let ct₂ := assocComp Y Z (W ⊗ V)
  have hc := k1_comp_cast (k1_inv (Companion.isTheta_tensorator uX uX cs₂ cs₃))
    (k1_tensor (Companion.isTheta_leftUnitor_hom uX) (k1_rfl (Companion.isTheta_id (cs₂.comp cs₃))))
  have hd := k1_comp_cast (k1_inv (Companion.isTheta_tensorator uX uX cs₁ (cs₂.comp cs₃)))
    (k1_tensor (Companion.isTheta_leftUnitor_hom uX) (k1_rfl (Companion.isTheta_id (cs₁.comp (cs₂.comp cs₃)))))
  have he := k1_comp_cast (k1_whiskerLeft (uX.tensor cs₁) hc) hd
  have hf := k1_tensor (k1_rfl (Companion.isTheta_id uX)) (k1_pentagonatorH_hom Y Z W V)
  have hg := k1_comp_cast (k1_tensor (k1_ofTgt (Companion.isTheta_leftUnitor_inv uX)) (k1_rfl (Companion.isTheta_id (ct₁.comp ct₂))))
    (Companion.isTheta_tensorator uX uX ct₁ ct₂)
  have h4 := k1_whiskerLeft aTT (k1_whiskerLeft aT' (k1_whiskerLeft cA' (k1_comp_cast he (k1_comp_cast hf hg))))
  have h5 := k1_whiskerLeft aTT (k1_comp_cast
    (k1_whiskerLeft aT' (k1_comp_cast (k1_whiskerRight (cR.comp cT) (k1_rfl (Companion.isTheta_id cA')))
      (k1_ofTgt (Companion.isTheta_associator_inv cA' cR cT))))
    (k1_ofTgt (Companion.isTheta_associator_inv aT' (cA'.comp cR) cT)))
  have h6 := k1_whiskerLeft aTT (k1_whiskerRight cT (k1_pentagonatorH_hom X (Y ⊗ Z) W V))
  have h7 := k1_comp_cast
    (k1_whiskerLeft aTT (k1_comp_cast (Companion.isTheta_associator_hom a₁' a₂' cT)
      (k1_whiskerRight (a₂'.comp cT) (k1_rfl (Companion.isTheta_id a₁')))))
    (k1_ofTgt (Companion.isTheta_associator_inv aTT a₁' (a₂'.comp cT)))
  have h8 := k1_whiskerRight (a₂'.comp cT) (k1_comp_cast (k1_assocNat_hom aXYZ (Companion.unit W.as) uV)
    (k1_whiskerLeft a₁ (k1_tensor (k1_rfl (Companion.isTheta_id aXYZ)) (Companion.isTheta_unitConstraint W.as V.as))))
  have h9 := k1_comp_cast (Companion.isTheta_associator_hom a₁ cM (a₂'.comp cT))
    (k1_whiskerRight (cM.comp (a₂'.comp cT)) (k1_rfl (Companion.isTheta_id a₁)))
  have h10 := k1_whiskerLeft a₁ (k1_pentagonatorH_hom X Y Z (W ⊗ V))
  have hL := k1_comp_cast h0 (k1_comp_cast h1 (k1_comp_cast h2 (k1_comp_cast h3 (k1_comp_cast h4
    (k1_comp_cast h5 (k1_comp_cast h6 (k1_comp_cast h7 (k1_comp_cast h8 (k1_comp_cast h9 h10)))))))))
  -- right side
  have g0 := k1_rfl (Companion.isTheta_id cS)
  have g1 := k1_comp_cast
    (k1_whiskerLeft aTT (k1_comp_cast (k1_whiskerRight (cP.comp (cA.comp (cB.comp cC))) (k1_rfl (Companion.isTheta_id aT')))
      (k1_ofTgt (Companion.isTheta_associator_inv aT' cP (cA.comp (cB.comp cC))))))
    (k1_ofTgt (Companion.isTheta_associator_inv aTT (aT'.comp cP) (cA.comp (cB.comp cC))))
  -- `tensorRightIso₃₂ π_{X,Y,Z,W} V`
  let rs₁ := aXYZ.tensorUnit W.as
  let rs₂ := assocComp X (Y ⊗ Z) W
  let rs₃ := Companion.unitTensor X.as aYZW
  let rt₁ := assocComp (X ⊗ Y) Z W
  let rt₂ := assocComp X Y (Z ⊗ W)
  have rc := k1_comp_cast (k1_inv (Companion.isTheta_tensorator rs₂ rs₃ uV uV))
    (k1_tensor (k1_rfl (Companion.isTheta_id (rs₂.comp rs₃))) (Companion.isTheta_leftUnitor_hom uV))
  have rd := k1_comp_cast (k1_inv (Companion.isTheta_tensorator rs₁ (rs₂.comp rs₃) uV uV))
    (k1_tensor (k1_rfl (Companion.isTheta_id (rs₁.comp (rs₂.comp rs₃)))) (Companion.isTheta_leftUnitor_hom uV))
  have re := k1_comp_cast (k1_whiskerLeft (rs₁.tensor uV) rc) rd
  have rf := k1_tensor (k1_pentagonatorH_hom X Y Z W) (k1_rfl (Companion.isTheta_id uV))
  have rg := k1_comp_cast (k1_tensor (k1_rfl (Companion.isTheta_id (rt₁.comp rt₂))) (k1_ofTgt (Companion.isTheta_leftUnitor_inv uV)))
    (Companion.isTheta_tensorator rt₁ rt₂ uV uV)
  have g2 := k1_whiskerRight (cA.comp (cB.comp cC)) (k1_comp_cast re (k1_comp_cast rf rg))
  have g3 := k1_comp_cast (Companion.isTheta_associator_hom aT₂ aT₃ (cA.comp (cB.comp cC)))
    (k1_whiskerLeft aT₂ (k1_comp_cast
      (k1_whiskerLeft aT₃ (k1_comp_cast (k1_whiskerRight (cB.comp cC) (k1_rfl (Companion.isTheta_id cA)))
        (k1_ofTgt (Companion.isTheta_associator_inv cA cB cC))))
      (k1_ofTgt (Companion.isTheta_associator_inv aT₃ (cA.comp cB) cC))))
  have g4 := k1_whiskerLeft aT₂ (k1_whiskerRight cC (k1_pentagonatorH_hom X Y (Z ⊗ W) V))
  have g5 := k1_whiskerLeft aT₂ (k1_comp_cast (Companion.isTheta_associator_hom a₃ a₄ cC)
    (k1_whiskerRight (a₄.comp cC) (k1_rfl (Companion.isTheta_id a₃))))
  have g6 := k1_whiskerLeft aT₂ (k1_whiskerLeft a₃ (k1_comp_cast (k1_inv (k1_assocNat_hom uX uY aZWV))
    (k1_whiskerRight a₅ (k1_tensor (Companion.isTheta_unitConstraint X.as Y.as) (k1_rfl (Companion.isTheta_id aZWV))))))
  have g7 := k1_comp_cast
    (k1_whiskerLeft aT₂ (k1_comp_cast (k1_whiskerRight (cN.comp a₅) (k1_rfl (Companion.isTheta_id a₃)))
      (k1_ofTgt (Companion.isTheta_associator_inv a₃ cN a₅))))
    (k1_ofTgt (Companion.isTheta_associator_inv aT₂ (a₃.comp cN) a₅))
  have g8 := k1_whiskerRight a₅ (k1_pentagonatorH_hom (X ⊗ Y) Z W V)
  have g9 := k1_comp_cast (Companion.isTheta_associator_hom a₁ a₆ a₅) (k1_whiskerRight (a₆.comp a₅) (k1_rfl (Companion.isTheta_id a₁)))
  have g10 := k1_rfl (Companion.isTheta_id (a₁.comp (a₆.comp a₅)))
  have hR := k1_comp_cast g0 (k1_comp_cast g1 (k1_comp_cast g2 (k1_comp_cast g3 (k1_comp_cast g4
    (k1_comp_cast g5 (k1_comp_cast g6 (k1_comp_cast g7 (k1_comp_cast g8 (k1_comp_cast g9 g10)))))))))
  exact Companion.IsTheta.eq hL hR

/-- **(U1)** (node step 9; Shulman lines 1729-1737, "for the other two it is simply the associator", Stay's four unit
equations in place of Shulman's source's two): both sides are `θ`'s between the syntactic structures of the common
source and target, companions of `a_{I⊗Y,Z,W} ∘ (l_Y ⊗ (Z ⊗ W))`-side composite of `D₀`; the cells are `π`, `λ⁻¹`,
`lunitNat` (Lemma 4.10), `tensorRightIso₁₂`, `assocNat`, `tensorIdRight`; equal by the uniqueness of `θ` (Lemma 3.8,
`Companion.thetaHom_unique`; `lem_hat_coherence` (3)). Stage-3 route: node `lem_hat_coherence`, componentwise — (i)
`P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A)
(syn P₂ A)`, the cast on the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `MonoidalBicategoryWeak` (node
`def_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(U1) The unit equation for the objects `I, Y, Z, W` (node U1; paper line 982; Stay lines
  879-947, his first prism). Both sides are 2-cells from
  `(a_{I,Y,Z} ⊗ W) ⊙ a_{I,Y⊗Z,W} ⊙ (I ⊗ a_{Y,Z,W}) ⊙ L_{Y⊗(Z⊗W)}` to `a_{I⊗Y,Z,W} ⊙ (L_Y ⊗ (Z ⊗ W))`.
  Left side: `π_{I,Y,Z,W}` whiskered by `L`, then `λ_{Y,Z⊗W}⁻¹` whiskered by `a_{I⊗Y,Z,W}`.
  Right side: 1. the naturality `L_{a_{Y,Z,W}}` of `L` at `a_{Y,Z,W}` (`lunitNat`); 2. `λ_{Y⊗Z,W}⁻¹`
  whiskered by `a_{Y,Z,W}`; 3. `λ_{Y,Z}⁻¹ ⊗ W` (`tensorRightIso₁₂`, with the tensorator
  `tensorRightComp` and `λ_ (𝟙 W)`); 4. the naturality of `a` at `(L_Y, U_Z, U_W)` followed by the
  unit constraint `tensorIdRight` (`L_Y ⊗ (U_Z ⊗ U_W) ≅ L_Y ⊗ U_{Z⊗W}`, `tensor.mapId (Z, W)`). `⊗≫`
  inserts the associators of `B`. (Stay's label `(lC)D` on the edge `(IB)(CD) → B(CD)` of his
  right-hand diagram is `l(CD) = L_Y ⊗ (Z ⊗ W)`, as on his left-hand diagram.) -/
theorem unit_IYZW_H (Y Z W : Horizontal D₀) :
    (pentagonatorH (unitObj (Horizontal D₀)) Y Z W).hom ▷ lunit (Y ⊗ (Z ⊗ W)) ⊗≫
      assoc (unitObj (Horizontal D₀) ⊗ Y) Z W ◁ (leftTwoUnitorH Y (Z ⊗ W)).inv =
    𝟙 (pentSrc (unitObj (Horizontal D₀)) Y Z W ≫ lunit (Y ⊗ (Z ⊗ W))) ⊗≫
      (assoc (unitObj (Horizontal D₀)) Y Z ⊗ₘ 𝟙 W) ◁ assoc (unitObj (Horizontal D₀)) (Y ⊗ Z) W ◁
        (lunitNat (assoc Y Z W)).hom ⊗≫
      (assoc (unitObj (Horizontal D₀)) Y Z ⊗ₘ 𝟙 W) ◁ ((leftTwoUnitorH (Y ⊗ Z) W).inv ▷ assoc Y Z W) ⊗≫
      (tensorRightIso₁₂ (leftTwoUnitorH Y Z) W).inv ▷ assoc Y Z W ⊗≫
      ((assocNat (lunit Y) (𝟙 Z) (𝟙 W)).hom ≫
        assoc (unitObj (Horizontal D₀) ⊗ Y) Z W ◁ (tensorIdRight (lunit Y) Z W).hom) := by
  let I := unitObj (Horizontal D₀)
  let uW := Companion.unit W.as
  let aT := (assocComp I Y Z).tensorUnit W.as                        -- a_{I,Y,Z} ⊗ 𝟙 W
  let cA := assocComp I (Y ⊗ Z) W                                    -- a_{I,Y⊗Z,W}
  let aYZW := assocComp Y Z W
  let cB := Companion.unitTensor I.as aYZW                           -- 𝟙 I ⊗ a_{Y,Z,W}
  let lL := lunitComp (Y ⊗ (Z ⊗ W))
  let lL' := lunitComp ((Y ⊗ Z) ⊗ W)
  let a₁ := assocComp (I ⊗ Y) Z W
  let a₂ := assocComp I Y (Z ⊗ W)
  let lY := lunitComp Y
  let cF := (lunitComp (Y ⊗ Z)).tensorUnit W.as                      -- L_{Y⊗Z} ⊗ 𝟙 W
  -- left side
  have h1 := k1_whiskerRight lL (k1_pentagonatorH_hom I Y Z W)
  have h2 := k1_comp_cast (Companion.isTheta_associator_hom a₁ a₂ lL) (k1_whiskerRight (a₂.comp lL) (k1_rfl (Companion.isTheta_id a₁)))
  have h3 := k1_whiskerLeft a₁ (k1_leftTwoUnitorH_inv Y (Z ⊗ W))
  have hL := k1_comp_cast h1 (k1_comp_cast h2 h3)
  -- right side
  have g1 := k1_rfl (Companion.isTheta_id ((pentSrcStruct I Y Z W).comp lL))
  have g2 := k1_comp_cast (Companion.isTheta_associator_hom aT (cA.comp cB) lL)
    (k1_whiskerLeft aT (k1_comp_cast (Companion.isTheta_associator_hom cA cB lL)
      (k1_whiskerRight (cB.comp lL) (k1_rfl (Companion.isTheta_id cA)))))
  have g3 := k1_whiskerLeft aT (k1_whiskerLeft cA (k1_lunitNat_hom aYZW))
  have g4 := k1_whiskerLeft aT (k1_comp_cast (k1_whiskerRight (lL'.comp aYZW) (k1_rfl (Companion.isTheta_id cA)))
    (k1_ofTgt (Companion.isTheta_associator_inv cA lL' aYZW)))
  have g5 := k1_whiskerLeft aT (k1_whiskerRight aYZW (k1_leftTwoUnitorH_inv (Y ⊗ Z) W))
  have g6 := k1_comp_cast (k1_whiskerRight (cF.comp aYZW) (k1_rfl (Companion.isTheta_id aT)))
    (k1_ofTgt (Companion.isTheta_associator_inv aT cF aYZW))
  have gd₁ := k1_inv (Companion.isTheta_tensorator (assocComp I Y Z) (lunitComp (Y ⊗ Z)) uW uW)
  have gd₂ := k1_tensor (k1_rfl (Companion.isTheta_id ((assocComp I Y Z).comp (lunitComp (Y ⊗ Z)))))
    (Companion.isTheta_leftUnitor_hom uW)
  have gd₃ := k1_tensor (k1_leftTwoUnitorH_inv Y Z) (k1_rfl (Companion.isTheta_id uW))
  have g7 := k1_whiskerRight aYZW (k1_comp_cast (k1_comp_cast gd₁ gd₂) gd₃)
  have g8 := k1_whiskerRight aYZW (k1_rfl (Companion.isTheta_id ((lY.tensorUnit Z.as).tensorUnit W.as)))
  have g9 := k1_assocNat_hom lY (Companion.unit Z.as) uW
  have g10 := k1_whiskerLeft a₁ (k1_tensor (k1_rfl (Companion.isTheta_id lY)) (Companion.isTheta_unitConstraint Z.as W.as))
  have hR := k1_comp_cast g1 (k1_comp_cast g2 (k1_comp_cast g3 (k1_comp_cast g4 (k1_comp_cast g5
    (k1_comp_cast g6 (k1_comp_cast g7 (k1_comp_cast g8 (k1_comp_cast g9 g10))))))))
  exact Companion.IsTheta.eq hL hR

/-- **(U2)** (node step 9): as `unit_IYZW_H`. Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P
A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`,
the cast on the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `MonoidalBicategoryWeak` (node
`def_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(U2) The unit equation for the objects `X, I, Z, W` (node U2; Stay lines 949-1001, his second
  prism). Both sides are 2-cells from `(a_{X,I,Z} ⊗ W) ⊙ a_{X,I⊗Z,W} ⊙ (X ⊗ (L_Z ⊗ W))` to
  `a_{X⊗I,Z,W} ⊙ (R_X ⊗ (Z ⊗ W))`.
  Left side: 1. `X ⊗ λ_{Z,W}` (`tensorLeftIso₁₂`, with the tensorator `tensorLeftComp` and
  `λ_ (𝟙 X)`); 2. `π_{X,I,Z,W}` whiskered by `X ⊗ L_{Z⊗W}`; 3. `μ_{X,Z⊗W}⁻¹` whiskered by `a_{X⊗I,Z,W}`.
  Right side: 1. the inverse naturality of `a` at `(U_X, L_Z, U_W)`; 2. `μ_{X,Z}⁻¹ ⊗ W`
  (`tensorRightIso₁₂`); 3. the naturality of `a` at `(R_X, U_Z, U_W)` followed by the unit
  constraint `tensorIdRight` (`tensor.mapId (Z, W)`). `⊗≫` inserts the associators of `B`. -/
theorem unit_XIZW_H (X Z W : Horizontal D₀) :
    (assoc X (unitObj (Horizontal D₀)) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj (Horizontal D₀) ⊗ Z) W ◁
        (tensorLeftIso₁₂ X (leftTwoUnitorH Z W)).hom ⊗≫
      (pentagonatorH X (unitObj (Horizontal D₀)) Z W).hom ▷ (𝟙 X ⊗ₘ lunit (Z ⊗ W)) ⊗≫
      assoc (X ⊗ unitObj (Horizontal D₀)) Z W ◁ (middleTwoUnitorH X (Z ⊗ W)).inv =
    (assoc X (unitObj (Horizontal D₀)) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).inv ⊗≫
      (tensorRightIso₁₂ (middleTwoUnitorH X Z) W).inv ▷ assoc X Z W ⊗≫
      ((assocNat (runit X) (𝟙 Z) (𝟙 W)).hom ≫
        assoc (X ⊗ unitObj (Horizontal D₀)) Z W ◁ (tensorIdRight (runit X) Z W).hom) := by
  let I := unitObj (Horizontal D₀)
  let uX := Companion.unit X.as
  let uW := Companion.unit W.as
  let aT := (assocComp X I Z).tensorUnit W.as                        -- a_{X,I,Z} ⊗ 𝟙 W
  let cA := assocComp X (I ⊗ Z) W                                    -- a_{X,I⊗Z,W}
  let cB := Companion.unitTensor X.as (assocComp I Z W)              -- 𝟙 X ⊗ a_{I,Z,W}
  let cC := Companion.unitTensor X.as (lunitComp (Z ⊗ W))            -- 𝟙 X ⊗ L_{Z⊗W}
  let a₁ := assocComp (X ⊗ I) Z W
  let a₂ := assocComp X I (Z ⊗ W)
  let aXZW := assocComp X Z W
  let lZ := lunitComp Z
  let rX := runitComp X
  let cD := (uX.tensor lZ).tensorUnit W.as                           -- (𝟙 X ⊗ L_Z) ⊗ 𝟙 W
  -- left side
  have hb₁ := k1_tensor (k1_rfl (Companion.isTheta_id uX)) (k1_leftTwoUnitorH_hom Z W)
  have hb₂ := k1_tensor (k1_ofTgt (Companion.isTheta_leftUnitor_inv uX)) (k1_rfl (Companion.isTheta_id (leftTwoUnitorTgtStruct Z W)))
  have hb₃ := Companion.isTheta_tensorator uX uX (assocComp I Z W) (lunitComp (Z ⊗ W))
  have h1 := k1_whiskerLeft aT (k1_whiskerLeft cA (k1_comp_cast hb₁ (k1_comp_cast hb₂ hb₃)))
  have h2 := k1_whiskerLeft aT (k1_comp_cast (k1_whiskerRight (cB.comp cC) (k1_rfl (Companion.isTheta_id cA)))
    (k1_ofTgt (Companion.isTheta_associator_inv cA cB cC)))
  have h3 := k1_ofTgt (Companion.isTheta_associator_inv aT (cA.comp cB) cC)
  have h4 := k1_whiskerRight cC (k1_pentagonatorH_hom X I Z W)
  have h5 := k1_comp_cast (Companion.isTheta_associator_hom a₁ a₂ cC) (k1_whiskerRight (a₂.comp cC) (k1_rfl (Companion.isTheta_id a₁)))
  have h6 := k1_whiskerLeft a₁ (k1_middleTwoUnitorH_inv X (Z ⊗ W))
  have hL := k1_comp_cast h1 (k1_comp_cast (k1_comp_cast h2 h3) (k1_comp_cast h4 (k1_comp_cast h5 h6)))
  -- right side
  have g1 := k1_whiskerLeft aT (k1_inv (k1_assocNat_hom uX lZ uW))
  have g2 := k1_comp_cast (k1_whiskerRight (cD.comp aXZW) (k1_rfl (Companion.isTheta_id aT)))
    (k1_ofTgt (Companion.isTheta_associator_inv aT cD aXZW))
  have gb₁ := k1_inv (Companion.isTheta_tensorator (assocComp X I Z) (Companion.unitTensor X.as lZ) uW uW)
  have gb₂ := k1_tensor (k1_rfl (Companion.isTheta_id ((assocComp X I Z).comp (Companion.unitTensor X.as lZ))))
    (Companion.isTheta_leftUnitor_hom uW)
  have gb₃ := k1_tensor (k1_middleTwoUnitorH_inv X Z) (k1_rfl (Companion.isTheta_id uW))
  have g3 := k1_whiskerRight aXZW (k1_comp_cast (k1_comp_cast gb₁ gb₂) gb₃)
  have g4 := k1_whiskerRight aXZW (k1_rfl (Companion.isTheta_id ((rX.tensorUnit Z.as).tensorUnit W.as)))
  have g5 := k1_assocNat_hom rX (Companion.unit Z.as) uW
  have g6 := k1_whiskerLeft a₁ (k1_tensor (k1_rfl (Companion.isTheta_id rX)) (Companion.isTheta_unitConstraint Z.as W.as))
  have hR := k1_comp_cast g1 (k1_comp_cast g2 (k1_comp_cast g3 (k1_comp_cast g4 (k1_comp_cast g5 g6))))
  exact Companion.IsTheta.eq hL hR

/-- **(U3)** (node step 9): as `unit_IYZW_H`. Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P
A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`,
the cast on the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `MonoidalBicategoryWeak` (node
`def_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(U3) The unit equation for the objects `X, Y, I, W` (node U3; Stay lines 1003-1055, his third
  prism). Both sides are 2-cells from `(a_{X,Y,I} ⊗ W) ⊙ a_{X,Y⊗I,W} ⊙ (X ⊗ (R_Y ⊗ W))` to
  `a_{X⊗Y,I,W} ⊙ a_{X,Y,I⊗W} ⊙ (X ⊗ (Y ⊗ L_W))`.
  Left side: 1. `X ⊗ μ_{Y,W}` (`tensorLeftIso₁₂`); 2. `π_{X,Y,I,W}` whiskered by `X ⊗ (Y ⊗ L_W)`.
  Right side: 1. the inverse naturality of `a` at `(U_X, R_Y, U_W)`; 2. `ρ_{X,Y}⁻¹ ⊗ W`
  (`tensorRightIso₁₂`); 3. `μ_{X⊗Y,W}` whiskered by `a_{X,Y,W}`; 4. the unit constraint
  `tensorIdLeft` (`U_{X⊗Y} ⊗ L_W ≅ (U_X ⊗ U_Y) ⊗ L_W`, `tensor.mapId (X, Y)`) followed by the
  naturality of `a` at `(U_X, U_Y, L_W)`, both whiskered by `a_{X⊗Y,I,W}`. `⊗≫` inserts the
  associators of `B`. -/
theorem unit_XYIW_H (X Y W : Horizontal D₀) :
    (assoc X Y (unitObj (Horizontal D₀)) ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ unitObj (Horizontal D₀)) W ◁
        (tensorLeftIso₁₂ X (middleTwoUnitorH Y W)).hom ⊗≫
      (pentagonatorH X Y (unitObj (Horizontal D₀)) W).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ⊗≫
      𝟙 (assoc (X ⊗ Y) (unitObj (Horizontal D₀)) W ≫ assoc X Y (unitObj (Horizontal D₀) ⊗ W) ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W))) =
    (assoc X Y (unitObj (Horizontal D₀)) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).inv ⊗≫
      (tensorRightIso₁₂ (rightTwoUnitorH X Y) W).inv ▷ assoc X Y W ⊗≫
      (middleTwoUnitorH (X ⊗ Y) W).hom ▷ assoc X Y W ⊗≫
      assoc (X ⊗ Y) (unitObj (Horizontal D₀)) W ◁ ((tensorIdLeft X Y (lunit W)).inv ▷ assoc X Y W ≫
        (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom) := by
  let I := unitObj (Horizontal D₀)
  let uX := Companion.unit X.as
  let aT := (assocComp X Y I).tensorUnit W.as                       -- a_{X,Y,I} ⊗ 𝟙 W
  let cA := assocComp X (Y ⊗ I) W                                    -- a_{X,Y⊗I,W}
  let cB := Companion.unitTensor X.as (assocComp Y I W)              -- 𝟙 X ⊗ a_{Y,I,W}
  let lW := lunitComp W
  let cC := Companion.unitTensor X.as (Companion.unitTensor Y.as lW) -- 𝟙 X ⊗ (𝟙 Y ⊗ L_W)
  let a₁ := assocComp (X ⊗ Y) I W
  let a₂ := assocComp X Y (I ⊗ W)
  let aXYW := assocComp X Y W
  let rY := runitComp Y
  let cD := ((Companion.unit X.as).tensor rY).tensorUnit W.as        -- (𝟙 X ⊗ R_Y) ⊗ 𝟙 W
  let cE := Companion.unitTensor (X ⊗ Y).as lW                       -- 𝟙 (X ⊗ Y) ⊗ L_W
  -- left side
  have hb₁ := k1_tensor (k1_rfl (Companion.isTheta_id uX)) (k1_middleTwoUnitorH_hom Y W)
  have hb₂ := k1_tensor (k1_ofTgt (Companion.isTheta_leftUnitor_inv uX)) (k1_rfl (Companion.isTheta_id (middleTwoUnitorTgtStruct Y W)))
  have hb₃ := Companion.isTheta_tensorator uX uX (assocComp Y I W) (Companion.unitTensor Y.as lW)
  have h1 := k1_whiskerLeft aT (k1_whiskerLeft cA (k1_comp_cast hb₁ (k1_comp_cast hb₂ hb₃)))
  have h2 := k1_whiskerLeft aT (k1_comp_cast (k1_whiskerRight (cB.comp cC) (k1_rfl (Companion.isTheta_id cA)))
    (k1_ofTgt (Companion.isTheta_associator_inv cA cB cC)))
  have h3 := k1_ofTgt (Companion.isTheta_associator_inv aT (cA.comp cB) cC)
  have h4 := k1_whiskerRight cC (k1_pentagonatorH_hom X Y I W)
  have h5 := k1_comp_cast (Companion.isTheta_associator_hom a₁ a₂ cC) (k1_whiskerRight (a₂.comp cC) (k1_rfl (Companion.isTheta_id a₁)))
  have h6 := k1_rfl (Companion.isTheta_id (a₁.comp (a₂.comp cC)))
  have hL := k1_comp_cast h1 (k1_comp_cast (k1_comp_cast h2 h3) (k1_comp_cast h4 (k1_comp_cast h5 h6)))
  -- right side
  have g1 := k1_whiskerLeft aT (k1_inv (k1_assocNat_hom uX rY (Companion.unit W.as)))
  have g2 := k1_comp_cast (k1_whiskerRight (cD.comp aXYW) (k1_rfl (Companion.isTheta_id aT)))
    (k1_ofTgt (Companion.isTheta_associator_inv aT cD aXYW))
  have gb₁ := k1_inv (Companion.isTheta_tensorator (assocComp X Y I) (Companion.unitTensor X.as rY)
    (Companion.unit W.as) (Companion.unit W.as))
  have gb₂ := k1_tensor (k1_rfl (Companion.isTheta_id ((assocComp X Y I).comp (Companion.unitTensor X.as rY))))
    (Companion.isTheta_leftUnitor_hom (Companion.unit W.as))
  have gb₃ := k1_tensor (k1_rightTwoUnitorH_inv X Y) (k1_rfl (Companion.isTheta_id (Companion.unit W.as)))
  have g3 := k1_whiskerRight aXYW (k1_comp_cast (k1_comp_cast gb₁ gb₂) gb₃)
  have g4 := k1_whiskerRight aXYW (k1_rfl (Companion.isTheta_id ((runitComp (X ⊗ Y)).tensorUnit W.as)))
  have g5 := k1_whiskerRight aXYW (k1_middleTwoUnitorH_hom (X ⊗ Y) W)
  have g6 := k1_comp_cast (Companion.isTheta_associator_hom a₁ cE aXYW)
    (k1_whiskerRight (cE.comp aXYW) (k1_rfl (Companion.isTheta_id a₁)))
  have gc₁ := k1_whiskerRight aXYW (k1_tensor (k1_inv (Companion.isTheta_unitConstraint X.as Y.as)) (k1_rfl (Companion.isTheta_id lW)))
  have gc₂ := k1_assocNat_hom uX (Companion.unit Y.as) lW
  have g7 := k1_whiskerLeft a₁ (k1_comp_cast gc₁ gc₂)
  have hR := k1_comp_cast g1 (k1_comp_cast g2 (k1_comp_cast g3 (k1_comp_cast g4 (k1_comp_cast g5
    (k1_comp_cast g6 g7)))))
  exact Companion.IsTheta.eq hL hR

/-- **(U4)** (node step 9): as `unit_IYZW_H`. Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P
A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`,
the cast on the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `MonoidalBicategoryWeak` (node
`def_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(U4) The unit equation for the objects `X, Y, Z, I` (node U4; Stay lines 1057-1103, his fourth
  prism). Both sides are 2-cells from `(a_{X,Y,Z} ⊗ I) ⊙ R_{X⊗(Y⊗Z)}` to
  `a_{X⊗Y,Z,I} ⊙ a_{X,Y,Z⊗I} ⊙ (X ⊗ (Y ⊗ R_Z))`.
  Left side: 1. `ρ_{X,Y⊗Z}` whiskered by `a_{X,Y,Z} ⊗ I`; 2. `X ⊗ ρ_{Y,Z}` (`tensorLeftIso₁₂`);
  3. `π_{X,Y,Z,I}` whiskered by `X ⊗ (Y ⊗ R_Z)`.
  Right side: 1. the naturality `R_{a_{X,Y,Z}}` of `R` at `a_{X,Y,Z}` (`runitNat`); 2. `ρ_{X⊗Y,Z}`
  whiskered by `a_{X,Y,Z}`; 3. the unit constraint `tensorIdLeft` (`tensor.mapId (X, Y)`) followed by
  the naturality of `a` at `(U_X, U_Y, R_Z)`, both whiskered by `a_{X⊗Y,Z,I}`. `⊗≫` inserts the
  associators of `B`. -/
theorem unit_XYZI_H (X Y Z : Horizontal D₀) :
    (assoc X Y Z ⊗ₘ 𝟙 (unitObj (Horizontal D₀))) ◁ (rightTwoUnitorH X (Y ⊗ Z)).hom ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 (unitObj (Horizontal D₀))) ◁ assoc X (Y ⊗ Z) (unitObj (Horizontal D₀)) ◁
        (tensorLeftIso₁₂ X (rightTwoUnitorH Y Z)).hom ⊗≫
      (pentagonatorH X Y Z (unitObj (Horizontal D₀))).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
      𝟙 (assoc (X ⊗ Y) Z (unitObj (Horizontal D₀)) ≫ assoc X Y (Z ⊗ unitObj (Horizontal D₀)) ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) =
    (runitNat (assoc X Y Z)).hom ⊗≫
      (rightTwoUnitorH (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
      assoc (X ⊗ Y) Z (unitObj (Horizontal D₀)) ◁ ((tensorIdLeft X Y (runit Z)).inv ▷ assoc X Y Z ≫
        (assocNat (𝟙 X) (𝟙 Y) (runit Z)).hom) := by
  -- the syntactic companion structures of the 1-cells in play
  let I₀ := MonoidalCategoryStruct.tensorUnit D₀
  let aT := (assocComp X Y Z).tensorUnit I₀                      -- a_{X,Y,Z} ⊗ 𝟙 I
  let cA := assocComp X (Y ⊗ Z) (unitObj (Horizontal D₀))        -- a_{X,Y⊗Z,I}
  let cB := Companion.unitTensor X.as (assocComp Y Z (unitObj (Horizontal D₀)))   -- 𝟙 X ⊗ a_{Y,Z,I}
  let rZ := runitComp Z
  let cC := Companion.unitTensor X.as (Companion.unitTensor Y.as rZ)             -- 𝟙 X ⊗ (𝟙 Y ⊗ R_Z)
  let a₁ := assocComp (X ⊗ Y) Z (unitObj (Horizontal D₀))
  let a₂ := assocComp X Y (Z ⊗ unitObj (Horizontal D₀))
  let aXYZ := assocComp X Y Z
  let cD := Companion.unitTensor (X ⊗ Y).as rZ                  -- 𝟙 (X ⊗ Y) ⊗ R_Z
  -- left side
  have h1 := k1_whiskerLeft aT (k1_rightTwoUnitorH_hom X (Y ⊗ Z))
  have h2 := k1_whiskerRight (rightTwoUnitorTgtStruct X (Y ⊗ Z)) (k1_rfl (Companion.isTheta_id aT))
  have hb₁ := k1_tensor (k1_rfl (Companion.isTheta_id (Companion.unit X.as))) (k1_rightTwoUnitorH_hom Y Z)
  have hb₂ := k1_tensor (k1_ofTgt (Companion.isTheta_leftUnitor_inv (Companion.unit X.as)))
    (k1_rfl (Companion.isTheta_id (rightTwoUnitorTgtStruct Y Z)))
  have hb₃ := Companion.isTheta_tensorator (Companion.unit X.as) (Companion.unit X.as)
    (assocComp Y Z (unitObj (Horizontal D₀))) (Companion.unitTensor Y.as rZ)
  have h3 := k1_whiskerLeft aT (k1_whiskerLeft cA (k1_comp_cast hb₁ (k1_comp_cast hb₂ hb₃)))
  have h4a := k1_whiskerRight (cB.comp cC) (k1_rfl (Companion.isTheta_id cA))
  have h4b := k1_ofTgt (Companion.isTheta_associator_inv cA cB cC)
  have h4 := k1_whiskerLeft aT (k1_comp_cast h4a h4b)
  have h5 := k1_ofTgt (Companion.isTheta_associator_inv aT (cA.comp cB) cC)
  have h6 := k1_whiskerRight cC (k1_pentagonatorH_hom X Y Z (unitObj (Horizontal D₀)))
  have h7 := k1_comp_cast (Companion.isTheta_associator_hom a₁ a₂ cC)
    (k1_whiskerRight (a₂.comp cC) (k1_rfl (Companion.isTheta_id a₁)))
  have h8 := k1_rfl (Companion.isTheta_id (a₁.comp (a₂.comp cC)))
  have hL := k1_comp_cast h1 (k1_comp_cast h2 (k1_comp_cast h3 (k1_comp_cast (k1_comp_cast h4 h5)
    (k1_comp_cast h6 (k1_comp_cast h7 h8)))))
  -- right side
  have g1 := k1_runitNat_hom aXYZ
  have g2 := k1_whiskerRight aXYZ (k1_rfl (Companion.isTheta_id (runitComp ((X ⊗ Y) ⊗ Z))))
  have g3 := k1_whiskerRight aXYZ (k1_rightTwoUnitorH_hom (X ⊗ Y) Z)
  have g4 := k1_comp_cast (Companion.isTheta_associator_hom a₁ cD aXYZ)
    (k1_whiskerRight (cD.comp aXYZ) (k1_rfl (Companion.isTheta_id a₁)))
  have gc₁ := k1_whiskerRight aXYZ
    (k1_tensor (k1_inv (Companion.isTheta_unitConstraint X.as Y.as)) (k1_rfl (Companion.isTheta_id rZ)))
  have gc₂ := k1_assocNat_hom (Companion.unit X.as) (Companion.unit Y.as) rZ
  have g5 := k1_whiskerLeft a₁ (k1_comp_cast gc₁ gc₂)
  have hR := k1_comp_cast g1 (k1_comp_cast g2 (k1_comp_cast g3 (k1_comp_cast g4 g5)))
  exact Companion.IsTheta.eq hL hR

/-- **Shulman, Theorem 5.1, first clause** (`smbicat.tex` lines 1654-1655, proof lines 1672-1737): `H(D)` is a monoidal
bicategory in the fully weak sense (`Cattrace.MonoidalBicategoryWeak`, the paper's Definition 6.3), with the data (i)-(iii)
and the axioms of `pentagonatorH_naturality`, …, `unit_XYZI_H`. A `def` (design point 3), the parent of the braided layer;
Shulman's first clause for a fibrant *monoidal* double category is this term, never a second registered instance. -/
@[reducible] noncomputable def monoidalBicategoryWeak : MonoidalBicategoryWeak (Horizontal D₀) where
  toMonoidalBicategoryStruct := monoidalBicategoryStruct
  pentagonator := pentagonatorH
  pentagonator_naturality := pentagonatorH_naturality
  leftTwoUnitor := leftTwoUnitorH
  leftTwoUnitor_naturality := leftTwoUnitorH_naturality
  middleTwoUnitor := middleTwoUnitorH
  middleTwoUnitor_naturality := middleTwoUnitorH_naturality
  rightTwoUnitor := rightTwoUnitorH
  rightTwoUnitor_naturality := rightTwoUnitorH_naturality
  associahedron := associahedronH
  unit_IYZW := unit_IYZW_H
  unit_XIZW := unit_XIZW_H
  unit_XYIW := unit_XYIW_H
  unit_XYZI := unit_XYZI_H

attribute [local instance] monoidalBicategoryWeak

/-! ### (iv) The braiding, the hexagon modifications; (v) the syllepsis -/

section Braided

variable [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory.{w, v'} D₀]

/-- `ŝ_{X,Y}`, the chosen companion structure of the braiding `s_{X,Y}` of `D₀` (node (iv); the component of
`hat (braidingTransIso D₀)` at `⟨(X.as, Y.as)⟩`). -/
abbrev braidComp (X Y : Horizontal D₀) : Companion (BraidedCategory.braiding X.as Y.as).hom :=
  Fibrant.companion _

/-- `š_{X,Y}` as a companion of `s_{X,Y}⁻¹` (Lemma 3.20's structure on the chosen conjoint, `c20`). -/
abbrev braidConjComp (X Y : Horizontal D₀) :
    Companion (CategoryTheory.inv (BraidedCategory.braiding X.as Y.as).hom) :=
  c20 (braidingTransIso D₀) (X.as, Y.as)

variable (D₀) in
/-- **(iv) The braiding `b = ŝ` of `H(D)`** (node (iv); Shulman lines 1750-1760, "a pseudo natural adjoint equivalence
`⊗ → ⊗ ∘ τ` … arises by Theorem 4.6 from the braiding of `D`"): `hatAdjEquiv (braidingTransIso D₀)` — on `H(D × D)`, from
`H(⊗)` to `H(⊗ ∘ τ)` — pre-whiskered by `ofProd` and transported along `rfl` (its source is `tensorH` by definition) and
`braidTarget_eq`; components the chosen companions `ŝ_{X,Y}`, inverses the chosen conjoints, naturality cells the hat
cells, unit and counit those of Lemma 3.21. -/
noncomputable def braidAdjEquiv :
    Pseudofunctor.AdjEquiv (tensorH D₀) (braidTarget (Horizontal D₀) (tensorH D₀)) :=
  Pseudofunctor.AdjEquiv.transport rfl (braidTarget_eq D₀).symm
    (Pseudofunctor.AdjEquiv.precomp (ofProd D₀ D₀).toPseudofunctor (hatAdjEquiv (braidingTransIso D₀)))
    (fun p => (braidComp p.1 p.2).hat)
    (fun _ _ f => (hat (braidingTransIso D₀)).naturality ((ofProd D₀ D₀).toPseudofunctor.map f)) HEq.rfl HEq.rfl
    (fun p => (braidConjComp p.1 p.2).hat)
    (fun _ _ f => (check (braidingTransIso D₀)).naturality ((ofProd D₀ D₀).toPseudofunctor.map f)) HEq.rfl HEq.rfl
    (Pseudofunctor.AdjEquiv.unitApp
      (Pseudofunctor.AdjEquiv.precomp (ofProd D₀ D₀).toPseudofunctor (hatAdjEquiv (braidingTransIso D₀)))) HEq.rfl
    (Pseudofunctor.AdjEquiv.counitApp
      (Pseudofunctor.AdjEquiv.precomp (ofProd D₀ D₀).toPseudofunctor (hatAdjEquiv (braidingTransIso D₀)))) HEq.rfl

/-- **Shulman, Theorem 5.1, the braiding (node (1) of `def_braided_monoidal_bicategory_weak`):** `H(D)` with `b = ŝ`
(a `def`, design point 3). -/
@[reducible] noncomputable def braidedMonoidalBicategoryStructWeak : BraidedMonoidalBicategoryStructWeak (Horizontal D₀) where
  toMonoidalBicategoryWeak := monoidalBicategoryWeak
  braiding := braidAdjEquiv D₀

attribute [local instance] braidedMonoidalBicategoryStructWeak

/-! The two hexagons of `D₀` in the bracketing of `hexRSrc`, `hexRTgt`, `hexSSrc`, `hexSTgt`; the proofs are those of
`MonoidalPseudomonoid.hexagon_forward`, `hexagon_reverse` (their `hA`), the inverse associators in the form
`inv (a).hom` that `c20` carries (LEAN SHAPE). -/

omit [DoubleCategory D₀] [MonoidalDoubleCategory D₀] [SymmetricMonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- The first hexagon of `D₀`: `a ≫ (s ≫ a) = (s ⊗ 1) ≫ (a ≫ (1 ⊗ s))` (Mathlib's `hexagon_forward`). -/
theorem hexagon_forward_vert (X Y Z : D₀) :
    (MonoidalCategoryStruct.associator X Y Z).hom ≫
        ((BraidedCategory.braiding X (MonoidalCategoryStruct.tensorObj Y Z)).hom ≫
          (MonoidalCategoryStruct.associator Y Z X).hom) =
      MonoidalCategoryStruct.tensorHom (BraidedCategory.braiding X Y).hom (𝟙 Z) ≫
        ((MonoidalCategoryStruct.associator Y X Z).hom ≫
          MonoidalCategoryStruct.tensorHom (𝟙 Y) (BraidedCategory.braiding X Z).hom) := by
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  exact BraidedCategory.hexagon_forward _ _ _

omit [DoubleCategory D₀] [MonoidalDoubleCategory D₀] [SymmetricMonoidalDoubleCategory D₀] [Fibrant D₀] in
/-- The second hexagon of `D₀`: `a⁻¹ ≫ (s ≫ a⁻¹) = (1 ⊗ s) ≫ (a⁻¹ ≫ (s ⊗ 1))` (Mathlib's `hexagon_reverse`), with
`a⁻¹ = inv (a).hom`. -/
theorem hexagon_reverse_vert (X Y Z : D₀) :
    CategoryTheory.inv (MonoidalCategoryStruct.associator X Y Z).hom ≫
        ((BraidedCategory.braiding (MonoidalCategoryStruct.tensorObj X Y) Z).hom ≫
          CategoryTheory.inv (MonoidalCategoryStruct.associator Z X Y).hom) =
      MonoidalCategoryStruct.tensorHom (𝟙 X) (BraidedCategory.braiding Y Z).hom ≫
        (CategoryTheory.inv (MonoidalCategoryStruct.associator X Z Y).hom ≫
          MonoidalCategoryStruct.tensorHom (BraidedCategory.braiding X Z).hom (𝟙 Y)) := by
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, IsIso.Iso.inv_hom]
  exact BraidedCategory.hexagon_reverse _ _ _

/-- The companion structure of `â_{X,Y,Z} ⊙ (ŝ_{X,Y⊗Z} ⊙ â_{Y,Z,X})` (`hexRSrc X Y Z`). -/
noncomputable def hexRSrcStruct (X Y Z : Horizontal D₀) :=
  (assocComp X Y Z).comp ((braidComp X (Y ⊗ Z)).comp (assocComp Y Z X))

/-- The companion structure of `(ŝ_{X,Y} ⊗ U_Z) ⊙ (â_{Y,X,Z} ⊙ (U_Y ⊗ ŝ_{X,Z}))` (`hexRTgt X Y Z`). -/
noncomputable def hexRTgtStruct (X Y Z : Horizontal D₀) :=
  ((braidComp X Y).tensorUnit Z.as).comp ((assocComp Y X Z).comp (Companion.unitTensor Y.as (braidComp X Z)))

/-- **(iv) The hexagon modification `R_{X,Y,Z}`** (node (iv); Shulman lines 1761-1778, "since the corresponding hexagons
commute in `D₀`, and by Lemmas 3.13 and 3.17 each side of each hexagon in `H(D)` is a companion to the corresponding side
in `D₀`, we have `θ` isomorphisms that we can take as `R` and `S`"): `θ` between the syntactic structures of `hexRSrc` and
`hexRTgt`, cast along the first hexagon of `D₀`. -/
noncomputable def hexagonRH (X Y Z : Horizontal D₀) : hexRSrc X Y Z ≅ hexRTgt X Y Z :=
  (Companion.theta ((hexRSrcStruct X Y Z).cast (hexagon_forward_vert X.as Y.as Z.as)) (hexRTgtStruct X Y Z)).toIso

/-- The companion structure of `ǎ_{X,Y,Z} ⊙ (ŝ_{X⊗Y,Z} ⊙ ǎ_{Z,X,Y})` (`hexSSrc X Y Z`), with Lemma 3.20's structures on the
conjoints (`lem_theta_conjoint_cells` (1)). -/
noncomputable def hexSSrcStruct (X Y Z : Horizontal D₀) :=
  (assocConjComp X Y Z).comp ((braidComp (X ⊗ Y) Z).comp (assocConjComp Z X Y))

/-- The companion structure of `(U_X ⊗ ŝ_{Y,Z}) ⊙ (ǎ_{X,Z,Y} ⊙ (ŝ_{X,Z} ⊗ U_Y))` (`hexSTgt X Y Z`). -/
noncomputable def hexSTgtStruct (X Y Z : Horizontal D₀) :=
  (Companion.unitTensor X.as (braidComp Y Z)).comp ((assocConjComp X Z Y).comp ((braidComp X Z).tensorUnit Y.as))

/-- **(iv) The hexagon modification `S_{X,Y,Z}`**: `θ` between the syntactic structures of `hexSSrc` and `hexSTgt`, cast
along the second hexagon of `D₀` (`hexagon_reverse_vert`). -/
noncomputable def hexagonSH (X Y Z : Horizontal D₀) : hexSSrc X Y Z ≅ hexSTgt X Y Z :=
  (Companion.theta ((hexSSrcStruct X Y Z).cast (hexagon_reverse_vert X.as Y.as Z.as)) (hexSTgtStruct X Y Z)).toIso

/-! The modification axioms of `R`, `S` (node step (b)): as for `π`, one instance each of `hat_theta_modification_eq'` at a
general 1-cell `(f, g, h)`, after node `lem_hat_coherence` (i) identifies `hexRSrcNat`, `hexRTgtNat`, `hexSSrcNat`, `hexSTgtNat`
with `hatCell` of the composite transformations (the cells of `assocInv = check e_a` are `hatCell e_a.inv (c20 e_a)`, so
`HatComp.hatCell_vcomp'` applies to them as to the hats; `braidNat_hom` is `rfl`) and node `lem_hat_cell_kit` casts along
the hexagons of `D₀`. Lemma 4.10 (`braidNat` at companion 1-cells, `CompanionTransportFunctorial.map_tensorSwap`) and
`HatNaturality.check_naturality_hom_eq_theta` (`lem_theta_conjoint_cells` (3)) enter the four coherence axioms below, not
these two. -/

private theorem hexRSrcNat_hom_eq {X X' Y Y' Z Z' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (hexRSrcNat f g h).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))
        (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
          (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀)))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
          ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))).app A)).comp
            (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀)).app A))))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
  have h₂₃ : (compNat (braidNat f (g ⊗ₘ h)) (assocNat g h f)).hom =
      (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
        (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀))).hatCell
        (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))).app A)).comp
          (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀)).app A)))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) :=
    hatCell_vcomp' (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))) (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀))
      (fun A => Fibrant.companion _) (fun A => Fibrant.companion _)
      (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  show (α_ _ _ _).inv ≫ (assocNat f g h).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (compNat (braidNat f (g ⊗ₘ h)) (assocNat g h f)).hom ≫ (α_ _ _ _).inv = _
  rw [h₂₃]
  exact hatCell_vcomp' (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))
    (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))) (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀)))
    (fun A => Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A))
    (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))).app A)).comp
      (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀)).app A)))
    (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)

private theorem hexRTgtNat_hom_eq {X X' Y Y' Z Z' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (hexRTgtNat f g h).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))
          (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))))).hatCell
        (fun A => ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₃ D₀).obj A)).comp
          ((Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
            (Companion.unitTensor ((MonoidalDoubleCategory.proj₂ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)))))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
  have hR : (whiskerNatRight (braidNat f g) h).hom =
      (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀))).hatCell
        (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₃ D₀).obj A))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
    have hidp : (Iso.prod (braidNat f g) (ρ_ h ≪≫ (λ_ h).symm)).hom =
        ((braidNat f g).hom,
          (𝟙 (MonoidalDoubleCategory.proj₃ D₀) : MonoidalDoubleCategory.proj₃ D₀ ⟶ MonoidalDoubleCategory.proj₃ D₀).hatCell (fun A => Companion.unit ((MonoidalDoubleCategory.proj₃ D₀).obj A))
            (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)) :=
      Prod.ext rfl (hatCell_id_unit (MonoidalDoubleCategory.proj₃ D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h))
    show ((tensorFun (Horizontal D₀)).mapComp ((f ⊗ₘ g) ×ₘ h) (braid X' Y' ×ₘ 𝟙 Z')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := ((f ⊗ₘ g) ×ₘ h) ≫ (braid X' Y' ×ₘ 𝟙 Z'))
          (g := (braid X Y ×ₘ 𝟙 Z) ≫ ((g ⊗ₘ f) ×ₘ h)) (Iso.prod (braidNat f g) (ρ_ h ≪≫ (λ_ h).symm)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (braid X Y ×ₘ 𝟙 Z) ((g ⊗ₘ f) ×ₘ h)).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀))).app A)
        (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).app A)) (Companion.unit ((MonoidalDoubleCategory.proj₃ D₀).obj A)))
      (tensorFunctor D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  have hL : (whiskerNatLeft g (braidNat f h)).hom =
      (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))).hatCell
        (fun A => Companion.unitTensor ((MonoidalDoubleCategory.proj₂ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
    have hidp : (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (braidNat f h)).hom =
        ((𝟙 (MonoidalDoubleCategory.proj₂ D₀) : MonoidalDoubleCategory.proj₂ D₀ ⟶ MonoidalDoubleCategory.proj₂ D₀).hatCell (fun A => Companion.unit ((MonoidalDoubleCategory.proj₂ D₀).obj A))
            (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h), (braidNat f h).hom) :=
      Prod.ext (hatCell_id_unit (MonoidalDoubleCategory.proj₂ D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)) rfl
    show ((tensorFun (Horizontal D₀)).mapComp (g ×ₘ (f ⊗ₘ h)) (𝟙 Y' ×ₘ braid X' Z')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := (g ×ₘ (f ⊗ₘ h)) ≫ (𝟙 Y' ×ₘ braid X' Z'))
          (g := (𝟙 Y ×ₘ braid X Z) ≫ (g ×ₘ (h ⊗ₘ f))) (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (braidNat f h)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (𝟙 Y ×ₘ braid X Z) (g ×ₘ (h ⊗ₘ f))).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))).app A)
        (Companion.unit ((MonoidalDoubleCategory.proj₂ D₀).obj A)) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)))
      (tensorFunctor D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  have h₂₃ : (compNat (assocNat g f h) (whiskerNatLeft g (braidNat f h))).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))
        (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)))).hatCell
        (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
          (Companion.unitTensor ((MonoidalDoubleCategory.proj₂ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A))))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
    show (α_ _ _ _).inv ≫ (assocNat g f h).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (whiskerNatLeft g (braidNat f h)).hom ≫ (α_ _ _ _).inv = _
    rw [hL]
    exact hatCell_vcomp' (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))
      (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
      (fun A => Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A))
      (fun A => Companion.unitTensor ((MonoidalDoubleCategory.proj₂ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)))
      (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  show (α_ _ _ _).inv ≫ (whiskerNatRight (braidNat f g) h).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (compNat (assocNat g f h) (whiskerNatLeft g (braidNat f h))).hom ≫ (α_ _ _ _).inv = _
  rw [hR, h₂₃]
  exact hatCell_vcomp' (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀)))
    (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))
      (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))))
    (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₃ D₀).obj A))
    (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
      (Companion.unitTensor ((MonoidalDoubleCategory.proj₂ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A))))
    (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)

/-- **(iv), the modification axiom of `R`** (node step (b)): as `pentagonatorH_naturality`, one instance of
`hat_theta_modification_eq'` for the first-hexagon transformation of `D` with the families of `hexRSrcStruct` (cast
along `hexagon_forward_vert`) and `hexRTgtStruct`, after identifying `hexRSrcNat`, `hexRTgtNat` with the hat cells
(`braidNat_hom` is `rfl`). Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the
cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the
source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of
`BraidedMonoidalBicategoryHexStructWeak` (node `def_braided_monoidal_bicategory_weak`), with the fields of this module
in place of the class fields.
The modification axiom of `R` (Mathlib's `Modification.naturality`), with the naturality
  isomorphisms `hexRSrcNat`, `hexRTgtNat` of the two composite transformations. -/
theorem hexagonRH_naturality {X X' Y Y' Z Z' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ◁ (hexagonRH X' Y' Z').hom ≫ (hexRTgtNat f g h).hom =
      (hexRSrcNat f g h).hom ≫ (hexagonRH X Y Z).hom ▷ (g ⊗ₘ (h ⊗ₘ f)) := by
  rw [hexRSrcNat_hom_eq, hexRTgtNat_hom_eq]
  have hp : Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))
        (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
          (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀))) =
      Transformation.vcomp (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))
          (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)))) :=
    SymmetricMonoidalDoubleCategory.hexagon_forward (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)
  rw [← hatCell_cast (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))
        (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
          (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀))))
      (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))
          (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))))) hp
      (fun A => (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
        ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))).app A)).comp
          (Fibrant.companion ((MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀)).app A))))]
  exact hat_theta_modification_eq'
    (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (𝟙 (MonoidalDoubleCategory.proj₃ D₀)))
      (Transformation.vcomp (MonoidalDoubleCategory.assoc (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀))
        (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)))))
    (fun A => (hexRSrcStruct ⟨A.1⟩ ⟨A.2.1⟩ ⟨A.2.2⟩).cast (congrArg (fun t : Transformation _ _ => t.app A) hp))
    (fun A => hexRTgtStruct ⟨A.1⟩ ⟨A.2.1⟩ ⟨A.2.2⟩) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)

private theorem hexSSrcNat_hom_eq {X X' Y Y' Z Z' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (hexSSrcNat f g h).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).inv
        (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀))
          (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv)).hatCell
        (fun A => (c20 (MonoidalDoubleCategory.associatorIso D₀) A).comp
          ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
            (c20 (MonoidalDoubleCategory.associatorIso D₀) (A.2.2, A.1, A.2.1))))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
  have h₂₃ : (compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g)).hom =
      (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀))
        (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv).hatCell
        (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
          (c20 (MonoidalDoubleCategory.associatorIso D₀) (A.2.2, A.1, A.2.1)))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) :=
    hatCell_vcomp' (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀)) (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
      (fun A => Fibrant.companion _) (fun A => c20 (MonoidalDoubleCategory.associatorIso D₀) (A.2.2, A.1, A.2.1))
      (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  show (α_ _ _ _).inv ≫ (assocInvNat f g h).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g)).hom ≫ (α_ _ _ _).inv = _
  rw [h₂₃]
  exact hatCell_vcomp' (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).inv
    (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀))
      (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv)
    (fun A => c20 (MonoidalDoubleCategory.associatorIso D₀) A)
    (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
      (c20 (MonoidalDoubleCategory.associatorIso D₀) (A.2.2, A.1, A.2.1)))
    (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)

private theorem hexSTgtNat_hom_eq {X X' Y Y' Z Z' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (hexSTgtNat f g h).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
          (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀))))).hatCell
        (fun A => (Companion.unitTensor ((MonoidalDoubleCategory.proj₁ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A))).comp
          ((c20 (MonoidalDoubleCategory.associatorIso D₀) (A.1, A.2.2, A.2.1)).comp
            ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₂ D₀).obj A))))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
  have hL : (whiskerNatLeft f (braidNat g h)).hom =
      (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))).hatCell
        (fun A => Companion.unitTensor ((MonoidalDoubleCategory.proj₁ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
    have hidp : (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (braidNat g h)).hom =
        ((𝟙 (MonoidalDoubleCategory.proj₁ D₀) : MonoidalDoubleCategory.proj₁ D₀ ⟶ MonoidalDoubleCategory.proj₁ D₀).hatCell (fun A => Companion.unit ((MonoidalDoubleCategory.proj₁ D₀).obj A))
            (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h), (braidNat g h).hom) :=
      Prod.ext (hatCell_id_unit (MonoidalDoubleCategory.proj₁ D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)) rfl
    show ((tensorFun (Horizontal D₀)).mapComp (f ×ₘ (g ⊗ₘ h)) (𝟙 X' ×ₘ braid Y' Z')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := (f ×ₘ (g ⊗ₘ h)) ≫ (𝟙 X' ×ₘ braid Y' Z'))
          (g := (𝟙 X ×ₘ braid Y Z) ≫ (f ×ₘ (h ⊗ₘ g))) (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (braidNat g h)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (𝟙 X ×ₘ braid Y Z) (f ×ₘ (h ⊗ₘ g))).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀))).app A)
        (Companion.unit ((MonoidalDoubleCategory.proj₁ D₀).obj A)) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)))
      (tensorFunctor D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  have hR : (whiskerNatRight (braidNat f h) g).hom =
      (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀))).hatCell
        (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₂ D₀).obj A))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
    have hidp : (Iso.prod (braidNat f h) (ρ_ g ≪≫ (λ_ g).symm)).hom =
        ((braidNat f h).hom,
          (𝟙 (MonoidalDoubleCategory.proj₂ D₀) : MonoidalDoubleCategory.proj₂ D₀ ⟶ MonoidalDoubleCategory.proj₂ D₀).hatCell (fun A => Companion.unit ((MonoidalDoubleCategory.proj₂ D₀).obj A))
            (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)) :=
      Prod.ext rfl (hatCell_id_unit (MonoidalDoubleCategory.proj₂ D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h))
    show ((tensorFun (Horizontal D₀)).mapComp ((f ⊗ₘ h) ×ₘ g) (braid X' Z' ×ₘ 𝟙 Y')).inv ≫
        (tensorFun (Horizontal D₀)).map₂ (f := ((f ⊗ₘ h) ×ₘ g) ≫ (braid X' Z' ×ₘ 𝟙 Y'))
          (g := (braid X Z ×ₘ 𝟙 Y) ≫ ((h ⊗ₘ f) ×ₘ g)) (Iso.prod (braidNat f h) (ρ_ g ≪≫ (λ_ g).symm)).hom ≫
        ((tensorFun (Horizontal D₀)).mapComp (braid X Z ×ₘ 𝟙 Y) ((h ⊗ₘ f) ×ₘ g)).hom = _
    rw [hidp, tensorH_mapComp_inv', tensorH_mapComp_hom']
    exact hatCell_whiskerRight (Transformation.pair (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀)))
      (fun A => Companion.prod (g := (Transformation.pair (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀))).app A)
        (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)) (Companion.unit ((MonoidalDoubleCategory.proj₂ D₀).obj A)))
      (tensorFunctor D₀) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  have h₂₃ : (compNat (assocInvNat f h g) (whiskerNatRight (braidNat f h) g)).hom =
      (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
        (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀)))).hatCell
        (fun A => (c20 (MonoidalDoubleCategory.associatorIso D₀) (A.1, A.2.2, A.2.1)).comp
          ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₂ D₀).obj A)))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := by
    show (α_ _ _ _).inv ≫ (assocInvNat f h g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (whiskerNatRight (braidNat f h) g).hom ≫ (α_ _ _ _).inv = _
    rw [hR]
    exact hatCell_vcomp' (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
      (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀)))
      (fun A => c20 (MonoidalDoubleCategory.associatorIso D₀) (A.1, A.2.2, A.2.1))
      (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₂ D₀).obj A))
      (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)
  show (α_ _ _ _).inv ≫ (whiskerNatLeft f (braidNat g h)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (compNat (assocInvNat f h g) (whiskerNatRight (braidNat f h) g)).hom ≫ (α_ _ _ _).inv = _
  rw [hL, h₂₃]
  exact hatCell_vcomp' (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
    (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
      (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀))))
    (fun A => Companion.unitTensor ((MonoidalDoubleCategory.proj₁ D₀).obj A) (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)))
    (fun A => (c20 (MonoidalDoubleCategory.associatorIso D₀) (A.1, A.2.2, A.2.1)).comp
      ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)).app A)).tensorUnit ((MonoidalDoubleCategory.proj₂ D₀).obj A)))
    (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)

/-- **(iv), the modification axiom of `S`** (node step (b)): as `hexagonRH_naturality`: one instance of
`hat_theta_modification_eq'` at an arbitrary 1-cell, with the families of `hexSSrcStruct` (cast along
`hexagon_reverse_vert`) and `hexSTgtStruct`; the cells of `a^• = check e_a` are `hatCell e_a.inv (c20 e_a)`
(`Hat.check`), so `hatCell_vcomp'` applies to them as to the hats. Stage-3 route: node `lem_hat_coherence`,
componentwise — (i) `P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom
((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the source, with the modification property at a general `M` — and node
`lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`,
`Companion.thetaHom_cast_cast`, `eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive
`HatExpressible`. Neither module is imported here; the prover adds the import. The text that follows is the field of
`BraidedMonoidalBicategoryHexStructWeak` (node `def_braided_monoidal_bicategory_weak`), with the fields of this module
in place of the class fields.
The modification axiom of `S`, with `hexSSrcNat`, `hexSTgtNat`. -/
theorem hexagonSH_naturality {X X' Y Y' Z Z' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ◁ (hexagonSH X' Y' Z').hom ≫ (hexSTgtNat f g h).hom =
      (hexSSrcNat f g h).hom ≫ (hexagonSH X Y Z).hom ▷ ((h ⊗ₘ f) ⊗ₘ g) := by
  rw [hexSSrcNat_hom_eq, hexSTgtNat_hom_eq]
  have hp : Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).inv
        (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀))
          (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv) =
      Transformation.vcomp (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
          (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀)))) :=
    SymmetricMonoidalDoubleCategory.hexagon_reverse (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)
  rw [← hatCell_cast (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)).inv
        (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀))
          (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv))
      (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
        (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
          (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀))))) hp
      (fun A => (c20 (MonoidalDoubleCategory.associatorIso D₀) A).comp
        ((Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.tensorObj (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₂ D₀)) (MonoidalDoubleCategory.proj₃ D₀)).app A)).comp
          (c20 (MonoidalDoubleCategory.associatorIso D₀) (A.2.2, A.1, A.2.1))))]
  exact hat_theta_modification_eq'
    (Transformation.vcomp (MonoidalDoubleCategory.tensorHom (𝟙 (MonoidalDoubleCategory.proj₁ D₀)) (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₂ D₀) (MonoidalDoubleCategory.proj₃ D₀)))
      (Transformation.vcomp (MonoidalDoubleCategory.assocIso (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀) (MonoidalDoubleCategory.proj₂ D₀)).inv
        (MonoidalDoubleCategory.tensorHom (SymmetricMonoidalDoubleCategory.braiding (MonoidalDoubleCategory.proj₁ D₀) (MonoidalDoubleCategory.proj₃ D₀)) (𝟙 (MonoidalDoubleCategory.proj₂ D₀)))))
    (fun A => (hexSSrcStruct ⟨A.1⟩ ⟨A.2.1⟩ ⟨A.2.2⟩).cast (congrArg (fun t : Transformation _ _ => t.app A) hp))
    (fun A => hexSTgtStruct ⟨A.1⟩ ⟨A.2.1⟩ ⟨A.2.2⟩) (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h)

/-- **Shulman, Theorem 5.1, the hexagon modifications (node (2) of `def_braided_monoidal_bicategory_weak`).** -/
@[reducible] noncomputable def braidedMonoidalBicategoryHexStructWeak :
    BraidedMonoidalBicategoryHexStructWeak (Horizontal D₀) where
  toBraidedMonoidalBicategoryStructWeak := braidedMonoidalBicategoryStructWeak
  hexagonR := hexagonRH
  hexagonR_naturality := hexagonRH_naturality
  hexagonS := hexagonSH
  hexagonS_naturality := hexagonSH_naturality

attribute [local instance] braidedMonoidalBicategoryHexStructWeak

/-! Stay's four braided axioms (node steps 10-12; Shulman lines 1770-1778: "the four 2-cell diagrams in [McCrudden,
p136-139] involving `R` and `S` commute … both sides of these equalities are made up of `θ`s relating companions of a
single morphism in `D₀`, and thus by uniqueness they must be equal"; McCrudden's four axioms are Stay's (1,3), (3,1),
(2,2) and Breen): named `sorry`s, each by `lem_hat_coherence` (3). Besides the cells listed for the monoidal axioms,
these contain the variations `pentRev`, `pentVar₁`-`pentVar₄`, `hexRVar₁`, `hexSVarFirst`, `hexSVarLast` and the units and
counits of the adjoint equivalences (`θ`'s by `lem_theta_conjoint_cells` (2), (4): `Companion.adjUnit_eq_theta`,
`adjCounit_eq_theta`, `HatNaturality.check_naturality_hom_eq_theta`), the interchange square `braidInterchange` (Lemma
4.10 at a pair of braidings, `shulman_symmetric_4_10`), and the tensor cells `tensorLeftIso₃₃`, `tensorRightIso₃₃`
(`lem_theta_tensorator`). -/

/-! ### Hand K2's θ-reading for the four braided axioms (2026-11-13)

Every 2-cell of the four axioms below is a pasting of structure cells of `H(D)`, each a `θ` between the syntactic companion
structures of its source and target (`Cattrace.DoubleCategory.ThetaCalculus`, node `lem_theta_assoc` (B)). `k2_IsTheta c c' γ`
carries the two structures beside the 2-cell `γ : M ⟶ N` (with `c.hat = M`, `c'.hat = N` as witnesses), so that a chain is read
left to right by unification on the 1-cells and the structures at the junctions are found by the generator lemmas; the vertical
equation of `D₀` along which the source is transported is an existential witness, irrelevant for the uniqueness `k2_eq`
(`Companion.IsTheta.eq`). The `k2_` lemmas are the closure of this predicate under `≫`, `◁`, `▷`, `⊗` on 2-cells and `Iso.inv`,
and the readings of this module's generators (`pentagonator`, `hexR`, `hexS`, `braidNat`, `assocNat`, `assocInvNat`,
`assocUnit`, `assocCounit`, the tensorator and unit constraint, the associator and unitors of `H(D)`); the tactic `k2_step`
dispatches on the head symbol of the 2-cell and unfolds `⊗≫`, `Iso.trans/symm/refl`, the whiskered isomorphisms, the coherence
instances `⊗𝟙` and the class-level pastings (`hexRVar₁`, `hexSVarFirst`, `hexSVarLast`, `pentRev`, `pentVar₁`-`pentVar₄`,
`tensorIdLeft/Right`, `tensorLeftIso₃₃/RightIso₃₃`, `braidInterchange`, the whiskered units and counits) one definition at a time
down to those generators. -/

section K2Theta

open Companion

section K2Generic

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- The θ-predicate of hand K2, for a 2-cell `γ : M ⟶ N` of `H(D)` and two companion structures `c`, `c'`
whose 1-cells are `M`, `N`: `γ` is `θ_{c,c'}` with `c` read as a companion of `g` through some `p : f = g`.
The 1-cells `M`, `N` are parameters of their own (not `c.hat`, `c'.hat`), so that a chain is read
left to right by unification on the 1-cells, the structures at the junctions being found by the
generator lemmas. -/
private def k2_IsTheta {A B : D₀} {f g : A ⟶ B} (c : Companion f) (c' : Companion g)
    {M N : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩} (γ : M ⟶ N) : Prop :=
  ∃ (hM : c.hat = M) (hN : c'.hat = N) (p : f = g),
    IsTheta (c.cast p) c' (eqToHom hM ≫ γ ≫ eqToHom hN.symm)

variable {A B : D₀} {f g h : A ⟶ B}

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_IsTheta_iff {c : Companion f} {c' : Companion g}
    {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat} :
    k2_IsTheta c c' γ ↔ ∃ p : f = g, IsTheta (c.cast p) c' γ := by
  constructor
  · rintro ⟨hM, hN, p, h⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact ⟨p, h⟩
  · rintro ⟨p, h⟩
    exact ⟨rfl, rfl, p, by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h⟩

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_of_cast {c : Companion f} {c' : Companion g} {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat}
    (p : f = g) (h : IsTheta (c.cast p) c' γ) : k2_IsTheta c c' γ :=
  k2_IsTheta_iff.2 ⟨p, h⟩

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_of_isTheta {c c' : Companion f} {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat}
    (h : IsTheta c c' γ) : k2_IsTheta c c' γ :=
  k2_of_cast rfl (IsTheta.congr (cast_rfl c).symm rfl HEq.rfl h)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_of_cast_right {c : Companion f} {c' : Companion g}
    {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat} (p : g = f) (h : IsTheta c (c'.cast p) γ) :
    k2_IsTheta c c' γ :=
  k2_of_cast p.symm ((IsTheta.cast_left_iff p.symm c c' γ).2 h)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_of_cast₂ {f₁ : A ⟶ B} {c : Companion f} {c' : Companion g}
    {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat} (p : f = f₁) (q : f₁ = g)
    (h : IsTheta ((c.cast p).cast q) c' γ) : k2_IsTheta c c' γ :=
  k2_of_cast (p.trans q) (IsTheta.congr (cast_cast p q c) rfl HEq.rfl h)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_of_cast_cast {f₁ : A ⟶ B} {c : Companion f} {c' : Companion g}
    {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat} (p : f = f₁) (q : g = f₁)
    (h : IsTheta (c.cast p) (c'.cast q) γ) : k2_IsTheta c c' γ :=
  k2_of_cast₂ p q.symm ((IsTheta.cast_left_iff q.symm (c.cast p) c' γ).2 h)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_eq {c : Companion f} {c' : Companion g} {M N : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩} {γ δ : M ⟶ N}
    (hγ : k2_IsTheta c c' γ) (hδ : k2_IsTheta c c' δ) : γ = δ := by
  obtain ⟨hM, hN, p, hγ⟩ := hγ
  subst hM hN
  obtain ⟨q, hδ⟩ := k2_IsTheta_iff.1 hδ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hγ
  exact hγ.eq hδ

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_congr {c₁ c₂ : Companion f} {c₁' c₂' : Companion g} (h : c₁ = c₂) (h' : c₁' = c₂')
    {M N : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩} {γ : M ⟶ N} (hθ : k2_IsTheta c₁ c₁' γ) : k2_IsTheta c₂ c₂' γ := by
  subst h h'
  exact hθ

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_comp {c : Companion f} {c' : Companion g} {c'' : Companion h}
    {M N P : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩} {γ : M ⟶ N} {δ : N ⟶ P} (hγ : k2_IsTheta c c' γ)
    (hδ : k2_IsTheta c' c'' δ) : k2_IsTheta c c'' (γ ≫ δ) := by
  obtain ⟨hM, hN, p, hγ⟩ := hγ
  subst hM hN
  obtain ⟨hN', hP, q, hδ⟩ := hδ
  subst hP
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hγ hδ
  exact k2_of_cast (p.trans q) (IsTheta.congr (cast_cast p q c) rfl HEq.rfl ((hγ.cast q).comp hδ))

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_id (c : Companion f) : k2_IsTheta c c (𝟙 (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩)) :=
  k2_of_isTheta (isTheta_id c)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_inv_iso {c : Companion f} {c' : Companion g} {M N : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩} {i : M ≅ N}
    (hi : k2_IsTheta c c' i.hom) : k2_IsTheta c' c i.inv := by
  obtain ⟨hM, hN, p, hi⟩ := hi
  subst hM hN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hi
  exact k2_of_cast_right p (IsTheta.inv_iso hi)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_whiskerLeft {C : D₀} {k : C ⟶ A} (d : Companion k) {c : Companion f} {c' : Companion g}
    {M N : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩} {γ : M ⟶ N} (hγ : k2_IsTheta c c' γ) :
    k2_IsTheta (d.comp c) (d.comp c') ((d.hat : (⟨C⟩ : Horizontal D₀) ⟶ ⟨A⟩) ◁ γ) := by
  obtain ⟨hM, hN, p, hγ⟩ := hγ
  subst hM hN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hγ
  exact k2_of_cast _ (IsTheta.congr (comp_cast p d c) rfl HEq.rfl (IsTheta.whiskerLeft d hγ))

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_whiskerRight {C : D₀} {k : B ⟶ C} {c : Companion f} {c' : Companion g}
    {M N : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩} {γ : M ⟶ N} (hγ : k2_IsTheta c c' γ) (d : Companion k) :
    k2_IsTheta (c.comp d) (c'.comp d) (γ ▷ (d.hat : (⟨B⟩ : Horizontal D₀) ⟶ ⟨C⟩)) := by
  obtain ⟨hM, hN, p, hγ⟩ := hγ
  subst hM hN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hγ
  exact k2_of_cast _ (IsTheta.congr (cast_comp p c d) rfl HEq.rfl (IsTheta.whiskerRight d hγ))

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_assoc_hom {C E : D₀} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ E} (c : Companion f) (d : Companion g)
    (k : Companion h) :
    k2_IsTheta ((c.comp d).comp k) (c.comp (d.comp k))
      (@Bicategory.associator (Horizontal D₀) _ ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨E⟩ c.hat d.hat k.hat).hom :=
  k2_of_cast (Category.assoc f g h) (isTheta_associator_hom c d k)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_assoc_inv {C E : D₀} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ E} (c : Companion f) (d : Companion g)
    (k : Companion h) :
    k2_IsTheta (c.comp (d.comp k)) ((c.comp d).comp k)
      (@Bicategory.associator (Horizontal D₀) _ ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨E⟩ c.hat d.hat k.hat).inv :=
  k2_of_cast_right (Category.assoc f g h) (isTheta_associator_inv c d k)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_lunit_hom (c : Companion f) :
    k2_IsTheta ((Companion.unit A).comp c) c
      (@Bicategory.leftUnitor (Horizontal D₀) _ ⟨A⟩ ⟨B⟩ c.hat).hom :=
  k2_of_cast (Category.id_comp f) (isTheta_leftUnitor_hom c)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_lunit_inv (c : Companion f) :
    k2_IsTheta c ((Companion.unit A).comp c)
      (@Bicategory.leftUnitor (Horizontal D₀) _ ⟨A⟩ ⟨B⟩ c.hat).inv :=
  k2_of_cast_right (Category.id_comp f) (isTheta_leftUnitor_inv c)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_runit_hom (c : Companion f) :
    k2_IsTheta (c.comp (Companion.unit B)) c
      (@Bicategory.rightUnitor (Horizontal D₀) _ ⟨A⟩ ⟨B⟩ c.hat).hom :=
  k2_of_cast (Category.comp_id f) (isTheta_rightUnitor_hom c)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_runit_inv (c : Companion f) :
    k2_IsTheta c (c.comp (Companion.unit B))
      (@Bicategory.rightUnitor (Horizontal D₀) _ ⟨A⟩ ⟨B⟩ c.hat).inv :=
  k2_of_cast_right (Category.comp_id f) (isTheta_rightUnitor_inv c)

section Hats

variable {E₀ : Type u} [Category.{v} E₀] [DoubleCategory.{w, v'} E₀] {F G : DoubleFunctor D₀ E₀}
  [Fibrant.{w, v', v, u} E₀]

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_hat_naturality_hom (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    k2_IsTheta ((k.map F).comp (Fibrant.companion (e.hom.app B)))
      ((Fibrant.companion (e.hom.app A)).comp (k.map G))
      ((Transformation.hat e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).hom :=
  k2_of_cast (e.hom.naturality f) (isTheta_hat_naturality_hom e k)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_check_naturality_hom (e : F ≅ G) {A B : D₀} {f : A ⟶ B} (k : Companion f) :
    k2_IsTheta ((k.map G).comp (Transformation.c20 e B)) ((Transformation.c20 e A).comp (k.map F))
      ((Transformation.check e).naturality (a := ⟨A⟩) (b := ⟨B⟩) k.hat).hom :=
  k2_of_cast (e.inv.naturality f) (isTheta_check_naturality_hom e k)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_hatUnitApp_hom (e : F ≅ G) (A : D₀) :
    k2_IsTheta (Companion.unit (F.obj A))
      ((Fibrant.companion (e.hom.app A)).comp (Transformation.c20 e A))
      (Transformation.hatUnitApp e A).hom :=
  k2_of_cast_right (Transformation.app_hom_inv_id e A) (isTheta_hatUnitApp_hom e A)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_hatCounitApp_hom (e : F ≅ G) (A : D₀) :
    k2_IsTheta ((Transformation.c20 e A).comp (Fibrant.companion (e.hom.app A)))
      (Companion.unit (G.obj A)) (Transformation.hatCounitApp e A).hom :=
  k2_of_cast (Transformation.app_inv_hom_id e A) (isTheta_hatCounitApp_hom e A)

end Hats

section Monoidal

omit [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_tensor {A B C E : D₀} {f f' : A ⟶ B} {g g' : C ⟶ E} {c : Companion f} {c' : Companion f'}
    {d : Companion g} {d' : Companion g'} {γ : (c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨B⟩) ⟶ c'.hat}
    {δ : (d.hat : (⟨C⟩ : Horizontal D₀) ⟶ ⟨E⟩) ⟶ d'.hat} (hγ : k2_IsTheta c c' γ) (hδ : k2_IsTheta d d' δ) :
    k2_IsTheta (c.tensor d) (c'.tensor d') (MonoidalDoubleCategory.tensorG γ δ) := by
  obtain ⟨p, hγ⟩ := k2_IsTheta_iff.1 hγ
  obtain ⟨q, hδ⟩ := k2_IsTheta_iff.1 hδ
  exact k2_of_cast _ (IsTheta.congr (k1_cast_tensor p q c d) rfl HEq.rfl (IsTheta.tensor hγ hδ))

omit [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_tensorator_hom {A A' A'' B B' B'' : D₀} {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'}
    {g' : B' ⟶ B''} (c : Companion f) (c' : Companion f') (d : Companion g) (d' : Companion g') :
    k2_IsTheta ((c.comp c').tensor (d.comp d')) ((c.tensor d).comp (c'.tensor d'))
      ((((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapComp
        ((c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨A'⟩) ×ₘ (d.hat : (⟨B⟩ : Horizontal D₀) ⟶ ⟨B'⟩))
        ((c'.hat : (⟨A'⟩ : Horizontal D₀) ⟶ ⟨A''⟩) ×ₘ (d'.hat : (⟨B'⟩ : Horizontal D₀) ⟶ ⟨B''⟩))).hom) :=
  k2_of_cast (MonoidalCategory.tensorHom_comp_tensorHom f g f' g').symm (isTheta_tensorator c c' d d')

omit [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_tensorator_inv {A A' A'' B B' B'' : D₀} {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'}
    {g' : B' ⟶ B''} (c : Companion f) (c' : Companion f') (d : Companion g) (d' : Companion g') :
    k2_IsTheta ((c.tensor d).comp (c'.tensor d')) ((c.comp c').tensor (d.comp d'))
      ((((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapComp
        ((c.hat : (⟨A⟩ : Horizontal D₀) ⟶ ⟨A'⟩) ×ₘ (d.hat : (⟨B⟩ : Horizontal D₀) ⟶ ⟨B'⟩))
        ((c'.hat : (⟨A'⟩ : Horizontal D₀) ⟶ ⟨A''⟩) ×ₘ (d'.hat : (⟨B'⟩ : Horizontal D₀) ⟶ ⟨B''⟩))).inv) :=
  k2_inv_iso (k2_tensorator_hom c c' d d')

omit [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_unitConstraint_hom (A B : D₀) :
    k2_IsTheta ((Companion.unit A).tensor (Companion.unit B))
      (Companion.unit (MonoidalCategoryStruct.tensorObj A B))
      ((((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapId
        ((⟨A⟩, ⟨B⟩) : Horizontal D₀ × Horizontal D₀)).hom) :=
  k2_of_cast (MonoidalCategory.id_tensorHom_id A B) (isTheta_unitConstraint A B)

omit [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_unitConstraint_inv (A B : D₀) :
    k2_IsTheta (Companion.unit (MonoidalCategoryStruct.tensorObj A B))
      ((Companion.unit A).tensor (Companion.unit B))
      ((((Horizontal.ofProd D₀ D₀).toPseudofunctor.comp (Horizontal.map (tensorFunctor D₀))).mapId
        ((⟨A⟩, ⟨B⟩) : Horizontal D₀ × Horizontal D₀)).inv) :=
  k2_inv_iso (k2_unitConstraint_hom A B)

end Monoidal

end K2Generic

/-! ### The readings of this module's generators -/

section K2Module

omit [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- `⊗` on 2-cells of `H(D)`, written as the class writes it: `(tensorFun _).map₂ (γ, δ)`. -/
private theorem k2_tensorH_map₂ {A B C E : Horizontal D₀} {f f' : A.as ⟶ B.as} {g g' : C.as ⟶ E.as}
    {c : Companion f} {c' : Companion f'} {d : Companion g} {d' : Companion g'}
    {M N : A ⟶ B} {M' N' : C ⟶ E} {γ : M ⟶ N} {δ : M' ⟶ N'} (hγ : k2_IsTheta c c' γ)
    (hδ : k2_IsTheta d d' δ) :
    k2_IsTheta (c.tensor d) (c'.tensor d')
      ((tensorFun (Horizontal D₀)).map₂ (a := (A, C)) (b := (B, E)) (f := (M, M')) (g := (N, N')) (γ, δ)) := by
  obtain ⟨hM, hN, p, hγ⟩ := hγ
  obtain ⟨hM', hN', q, hδ⟩ := hδ
  subst hM hN hM' hN'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hγ hδ
  exact k2_tensor (k2_of_cast p hγ) (k2_of_cast q hδ)

omit [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_pentagonator_hom (X Y Z W : Horizontal D₀) :
    k2_IsTheta (pentSrcStruct X Y Z W) (pentTgtStruct X Y Z W) (pentagonator X Y Z W).hom :=
  k2_of_cast (pentagon_vert X.as Y.as Z.as W.as) (isTheta_theta_hom _ _)

private theorem k2_hexR_hom (X Y Z : Horizontal D₀) :
    k2_IsTheta (hexRSrcStruct X Y Z) (hexRTgtStruct X Y Z) (hexR X Y Z).hom :=
  k2_of_cast (hexagon_forward_vert X.as Y.as Z.as) (isTheta_theta_hom _ _)

private theorem k2_hexS_hom (X Y Z : Horizontal D₀) :
    k2_IsTheta (hexSSrcStruct X Y Z) (hexSTgtStruct X Y Z) (hexS X Y Z).hom :=
  k2_of_cast (hexagon_reverse_vert X.as Y.as Z.as) (isTheta_theta_hom _ _)

private theorem k2_braidNat_hom {A B C E : Horizontal D₀} {f : A.as ⟶ B.as} {g : C.as ⟶ E.as} (c : Companion f)
    (d : Companion g) :
    k2_IsTheta ((c.tensor d).comp (braidComp B E)) ((braidComp A C).comp (d.tensor c))
      (@braidNat (Horizontal D₀) _ _ A B C E c.hat d.hat).hom :=
  k2_congr rfl (congrArg (fun t => (braidComp A C).comp t) (map_tensorSwap c d))
    (k2_hat_naturality_hom (braidingTransIso D₀)
      (Companion.prod (g := ((f, g) : (A.as, C.as) ⟶ (B.as, E.as))) c d))

omit [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_assocNat_hom {A B C E H K : Horizontal D₀} {f : A.as ⟶ B.as} {g : C.as ⟶ E.as} {h : H.as ⟶ K.as}
    (c : Companion f) (d : Companion g) (k : Companion h) :
    k2_IsTheta (((c.tensor d).tensor k).comp (assocComp B E K)) ((assocComp A C H).comp (c.tensor (d.tensor k)))
      (@assocNat (Horizontal D₀) _ _ A B C E H K c.hat d.hat k.hat).hom :=
  k2_congr (congrArg (fun t => t.comp (assocComp B E K)) (map_tensorLeftAssoc c d k))
    (congrArg (fun t => (assocComp A C H).comp t) (map_tensorRightAssoc c d k))
    (k2_hat_naturality_hom (MonoidalDoubleCategory.associatorIso D₀)
      (Companion.prod (g := ((f, g, h) : (A.as, C.as, H.as) ⟶ (B.as, E.as, K.as))) c
        (Companion.prod (g := ((g, h) : (C.as, H.as) ⟶ (E.as, K.as))) d k)))

omit [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_assocInvNat_hom {A B C E H K : Horizontal D₀} {f : A.as ⟶ B.as} {g : C.as ⟶ E.as} {h : H.as ⟶ K.as}
    (c : Companion f) (d : Companion g) (k : Companion h) :
    k2_IsTheta ((c.tensor (d.tensor k)).comp (assocConjComp B E K))
      ((assocConjComp A C H).comp ((c.tensor d).tensor k))
      (@assocInvNat (Horizontal D₀) _ _ A B C E H K c.hat d.hat k.hat).hom :=
  k2_congr (congrArg (fun t => t.comp (assocConjComp B E K)) (map_tensorRightAssoc c d k))
    (congrArg (fun t => (assocConjComp A C H).comp t) (map_tensorLeftAssoc c d k))
    (k2_check_naturality_hom (MonoidalDoubleCategory.associatorIso D₀)
      (Companion.prod (g := ((f, g, h) : (A.as, C.as, H.as) ⟶ (B.as, E.as, K.as))) c
        (Companion.prod (g := ((g, h) : (C.as, H.as) ⟶ (E.as, K.as))) d k)))

omit [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_assocUnit_hom (X Y Z : Horizontal D₀) :
    k2_IsTheta (Companion.unit ((X ⊗ Y) ⊗ Z).as) ((assocComp X Y Z).comp (assocConjComp X Y Z))
      (assocUnit X Y Z).hom :=
  k2_hatUnitApp_hom (MonoidalDoubleCategory.associatorIso D₀) (X.as, Y.as, Z.as)

omit [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
private theorem k2_assocCounit_hom (X Y Z : Horizontal D₀) :
    k2_IsTheta ((assocConjComp X Y Z).comp (assocComp X Y Z)) (Companion.unit (X ⊗ (Y ⊗ Z)).as)
      (assocCounit X Y Z).hom :=
  k2_hatCounitApp_hom (MonoidalDoubleCategory.associatorIso D₀) (X.as, Y.as, Z.as)

open Lean Meta Elab Tactic in
/-- One reduction step of a 2-cell for the reading: `Iso.hom`/`Iso.inv` of a compound isomorphism (`Iso.trans`,
`Iso.symm`, `Iso.refl`, `whiskerLeftIso`, `map₂Iso`, a coherence instance `⊗𝟙`, a class-level definition such as
`hexRVar₁`) is unfolded by one definition, and `⊗≫` is unfolded. -/
private def k2Reduce (e : Expr) : MetaM (Option Expr) := do
  let some n := e.getAppFn.constName? | return none
  if n == ``CategoryTheory.Iso.hom || n == ``CategoryTheory.Iso.inv then
    let idx := if n == ``CategoryTheory.Iso.hom then 4 else 5
    let proj (Y : Expr) : Option Expr :=
      if Y.isAppOfArity ``CategoryTheory.Iso.mk 8 then some (Y.getAppArgs[idx]!) else none
    let X := e.appArg!
    if let some r := proj X then return some r
    let X₁ ← withTransparency .instances (whnf X)
    let X₂ ← if X₁ == X then (do pure ((← unfoldDefinition? X).getD X)) else pure X₁
    if X₂ == X then return none
    if let some r := proj X₂ then return some r
    return some (mkApp e.appFn! X₂)
  else
    let some e' ← unfoldDefinition? e | return none
    return some (← whnfCore e')

open Lean Meta Elab Tactic in
/-- The reading step: dispatch on the head symbol of the 2-cell of a `k2_IsTheta` goal, apply the one lemma
that reads it (generators of this module, `≫`, `◁`, `▷`, `⊗` on 2-cells, `Iso.inv`), or unfold one step. -/
private partial def k2Dispatch (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "k2_step: out of fuel"
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  let last (e : Expr) : String :=
    match e.getAppFn.constName? with
    | some m => (m.toString.splitOn ".").getLast!
    | none => ""
  unless last t == "k2_IsTheta" ∧ args.size == 12 do
    throwError "k2_step: not a k2_IsTheta goal: {t}"
  let γ := args[11]!
  let run (stx : TSyntax `tactic) : TacticM Unit := evalTactic stx
  let reduceAndLoop : TacticM Unit := do
    match ← k2Reduce γ with
    | some γ' =>
      let t' := mkAppN t.getAppFn (args.set! 11 γ')
      let g' ← g.change t' (checkDefEq := false)
      replaceMainGoal [g']
      k2Dispatch (fuel - 1)
    | none => throwError "k2_step: no reading for {γ}"
  let hd := last γ
  if hd == "comp" then run (← `(tactic| apply k2_comp))
  else if hd == "id" then run (← `(tactic| exact k2_id _))
  else if hd == "whiskerLeft" then run (← `(tactic| apply k2_whiskerLeft))
  else if hd == "whiskerRight" then run (← `(tactic| apply k2_whiskerRight))
  else if hd == "map₂" then run (← `(tactic| apply k2_tensorH_map₂))
  else if hd == "hom" || hd == "inv" then
    let isHom := hd == "hom"
    let xh := last γ.appArg!
    let generator := ["pentagonator", "hexR", "hexagonR", "hexagonRH", "hexS", "hexagonS", "hexagonSH", "braidNat",
      "assocNat", "assocInvNat", "assocUnit", "assocCounit"]
    match isHom, xh with
    | true, "pentagonator" => run (← `(tactic| exact k2_pentagonator_hom _ _ _ _))
    | true, "hexR" | true, "hexagonR" | true, "hexagonRH" => run (← `(tactic| exact k2_hexR_hom _ _ _))
    | true, "hexS" | true, "hexagonS" | true, "hexagonSH" => run (← `(tactic| exact k2_hexS_hom _ _ _))
    | true, "braidNat" => run (← `(tactic| exact k2_braidNat_hom _ _))
    | true, "assocNat" => run (← `(tactic| exact k2_assocNat_hom _ _ _))
    | true, "assocInvNat" => run (← `(tactic| exact k2_assocInvNat_hom _ _ _))
    | true, "assocUnit" => run (← `(tactic| exact k2_assocUnit_hom _ _ _))
    | true, "assocCounit" => run (← `(tactic| exact k2_assocCounit_hom _ _ _))
    | true, "mapComp" => run (← `(tactic| exact k2_tensorator_hom _ _ _ _))
    | false, "mapComp" => run (← `(tactic| exact k2_tensorator_inv _ _ _ _))
    | true, "mapId" => run (← `(tactic| exact k2_unitConstraint_hom _ _))
    | false, "mapId" => run (← `(tactic| exact k2_unitConstraint_inv _ _))
    | true, "associator" => run (← `(tactic| exact k2_assoc_hom _ _ _))
    | false, "associator" => run (← `(tactic| exact k2_assoc_inv _ _ _))
    | true, "leftUnitor" => run (← `(tactic| exact k2_lunit_hom _))
    | false, "leftUnitor" => run (← `(tactic| exact k2_lunit_inv _))
    | true, "rightUnitor" => run (← `(tactic| exact k2_runit_hom _))
    | false, "rightUnitor" => run (← `(tactic| exact k2_runit_inv _))
    | false, _ => if generator.contains xh then run (← `(tactic| apply k2_inv_iso)) else reduceAndLoop
    | true, _ => reduceAndLoop
  else reduceAndLoop

elab "k2_step" : tactic => k2Dispatch 64

end K2Module

end K2Theta

set_option maxHeartbeats 1000000 in
/-- **Axiom (1,3)** (node step 10; Shulman lines 1770-1778, McCrudden's first axiom): both sides are `θ`'s between the
syntactic structures of `P` and `Q`, companions of the `(1,3)`-shuffle of `D₀` (a composite of braidings and
associators); equal by the uniqueness of `θ` (Lemma 3.8, `Companion.thetaHom_unique`; `lem_hat_coherence` (3)).
Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the cell of `P` at `M` is
`hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the source, with the
modification property at a general `M` — and node `lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`:
`hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`, `eqToHom_hat_app`,
`Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is imported here; the
prover adds the import. The text that follows is the field of `BraidedMonoidalBicategoryWeak` (node
`def_braided_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(3) Axiom (1,3), shuffling one object `X` past `Y, Z, W` (node (3); Stay lines 1182-1337, "This
  equation governs shuffling one object A into three objects B, C, D"; the paper's first "equation
  shuffling one object into three objects"). Both sides are 2-cells from
  `P = (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ b_{X,(Y⊗Z)⊗W} ⊙ a_{Y⊗Z,W,X} ⊙ a_{Y,Z,W⊗X}` to
  `Q = ((b_{X,Y} ⊗ Z) ⊗ W) ⊙ (a_{Y,X,Z} ⊗ W) ⊙ a_{Y,X⊗Z,W} ⊙ (Y ⊗ a_{X,Z,W}) ⊙ (Y ⊗ b_{X,Z⊗W}) ⊙ (Y ⊗ a_{Z,W,X})`.
  Left side (Stay's upper diagram): L1 `π⁻¹_{Y,Z,W,X}`; L2 the naturality of `b` at `(U_X, a_{Y,Z,W})`
  (`braidNat`, inverse direction); L3 `π_{X,Y,Z,W}`; L4 `R_{X,Y,Z⊗W}`; L5 the unit constraint
  `tensorIdRight` (`b_{X,Y} ⊗ U_{Z⊗W} ≅ b_{X,Y} ⊗ (U_Z ⊗ U_W)`, `tensor.mapId (Z, W)`) followed by the
  inverse naturality of `a` at `(b_{X,Y}, U_Z, U_W)`; L6 `π⁻¹_{Y,X,Z,W}`.
  Right side (Stay's lower diagram): R1 `R_{X,Y⊗Z,W}`; R2 the unit constraint `tensorIdLeft`
  (`U_{Y⊗Z} ⊗ b_{X,W} ≅ (U_Y ⊗ U_Z) ⊗ b_{X,W}`, `tensor.mapId (Y, Z)`) followed by the naturality of `a`
  at `(U_Y, U_Z, b_{X,W})`; R3 `π⁻¹_{Y,Z,X,W}`; R4 `R_{X,Y,Z} ⊗ W` (`tensorRightIso₃₃`, with the
  tensorators `tensorRightComp₃`); R5 the naturality of `a` at `(U_Y, b_{X,Z}, U_W)`; R6
  `Y ⊗ R⁻¹_{X,Z,W}` (`tensorLeftIso₃₃`, with `tensorLeftComp₃`). -/
theorem shuffle_1_3_H (X Y Z W : Horizontal D₀) :
    𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫
          assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁
        (pentagonator Y Z W X).inv ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁
        ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
      (pentagonator X Y Z W).hom ▷
        (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      (assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).inv ≫
          (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv) ▷
        (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁
        ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
      𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫
          (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) =
    𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫
          assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR X (Y ⊗ Z) W).hom ▷ assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ assoc (Y ⊗ Z) X W ◁
        ((tensorIdLeft Y Z (braid X W)).inv ▷ assoc Y Z (W ⊗ X) ≫
          (assocNat (𝟙 Y) (𝟙 Z) (braid X W)).hom) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁
        ((pentagonator Y Z X W).inv ▷ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
      (tensorRightIso₃₃ (hexR X Y Z) W).hom ▷
        (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁
        ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).hom ▷
          ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁
        (tensorLeftIso₃₃ Y (hexR X Z W)).inv ⊗≫
      𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫
          (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
  refine k2_eq
    (c := ((assocComp X Y Z).tensor (Companion.unit W.as)).comp ((assocComp X (Y ⊗ Z) W).comp
      ((braidComp X ((Y ⊗ Z) ⊗ W)).comp ((assocComp (Y ⊗ Z) W X).comp (assocComp Y Z (W ⊗ X))))))
    (c' := (((braidComp X Y).tensor (Companion.unit Z.as)).tensor (Companion.unit W.as)).comp
      (((assocComp Y X Z).tensor (Companion.unit W.as)).comp ((assocComp Y (X ⊗ Z) W).comp
        (((Companion.unit Y.as).tensor (assocComp X Z W)).comp
          (((Companion.unit Y.as).tensor (braidComp X (Z ⊗ W))).comp
            ((Companion.unit Y.as).tensor (assocComp Z W X)))))))
    ?_ ?_
  · repeat k2_step
  · repeat k2_step

set_option maxHeartbeats 1000000 in
/-- **Axiom (3,1)** (node step 10): as `shuffle_1_3_H`, with `pentRev` and the reversed cells `θ`'s by
`lem_theta_conjoint_cells` (4). Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and
the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on
the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `BraidedMonoidalBicategoryWeak` (node
`def_braided_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(4) Axiom (3,1), shuffling one object `W` past `X, Y, Z` (node (4); Stay lines 1338-1507, "This
  equation governs shuffling one object D into three objects A, B, C"; the paper's second "equation
  shuffling one object into three objects"). Both sides are 2-cells from
  `P' = (X ⊗ a^•_{Y,Z,W}) ⊙ a^•_{X,Y⊗Z,W} ⊙ b_{X⊗(Y⊗Z),W} ⊙ a^•_{W,X,Y⊗Z} ⊙ a^•_{W⊗X,Y,Z}` to
  `Q' = (X ⊗ (Y ⊗ b_{Z,W})) ⊙ (X ⊗ a^•_{Y,W,Z}) ⊙ a^•_{X,Y⊗W,Z} ⊙ (a^•_{X,Y,W} ⊗ Z) ⊙ (b_{X⊗Y,W} ⊗ Z) ⊙ (a^•_{W,X,Y} ⊗ Z)`.
  Left side: L1 `π^{•-1}_{W,X,Y,Z}` (`pentRev`); L2 the naturality of `b` at `(a^•_{X,Y,Z}, U_W)`
  (inverse direction); L3 `π^•_{X,Y,Z,W}`; L4 `S_{X⊗Y,Z,W}`; L5 the unit constraint `tensorIdLeft`
  (`U_{X⊗Y} ⊗ b_{Z,W} ≅ (U_X ⊗ U_Y) ⊗ b_{Z,W}`, `tensor.mapId (X, Y)`) followed by the inverse
  naturality of `a^•` at `(U_X, U_Y, b_{Z,W})` (`assocInvNat`); L6 `π^{•-1}_{X,Y,W,Z}`.
  Right side: R1 `S_{X,Y⊗Z,W}`; R2 the unit constraint `tensorIdRight` (`b_{X,W} ⊗ U_{Y⊗Z} ≅
  b_{X,W} ⊗ (U_Y ⊗ U_Z)`, `tensor.mapId (Y, Z)`) followed by the naturality of `a^•` at
  `(b_{X,W}, U_Y, U_Z)`; R3 `π^{•-1}_{X,W,Y,Z}`; R4 `X ⊗ S_{Y,Z,W}` (`tensorLeftIso₃₃`); R5 the
  naturality of `a^•` at `(U_X, b_{Y,W}, U_Z)`; R6 `S⁻¹_{X,Y,W} ⊗ Z` (`tensorRightIso₃₃`). -/
theorem shuffle_3_1_H (X Y Z W : Horizontal D₀) :
    𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W ≫
          assocInv W X (Y ⊗ Z) ≫ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ assocInv X (Y ⊗ Z) W ◁ braid (X ⊗ (Y ⊗ Z)) W ◁
        (pentRev W X Y Z).inv ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ assocInv X (Y ⊗ Z) W ◁
        ((braidNat (assocInv X Y Z) (𝟙 W)).inv ▷
          (assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ⊗≫
      (pentRev X Y Z W).hom ▷
        (braid ((X ⊗ Y) ⊗ Z) W ≫ assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      assocInv X Y (Z ⊗ W) ◁ ((hexS (X ⊗ Y) Z W).hom ▷ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      (assocInv X Y (Z ⊗ W) ◁ (tensorIdLeft X Y (braid Z W)).inv ≫
          (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)).inv) ▷
        (assocInv (X ⊗ Y) W Z ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁
        ((pentRev X Y W Z).inv ▷ ((braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
          (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) =
    𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W ≫
          assocInv W X (Y ⊗ Z) ≫ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((hexS X (Y ⊗ Z) W).hom ▷ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ◁ assocInv X W (Y ⊗ Z) ◁
        ((tensorIdRight (braid X W) Y Z).inv ▷ assocInv (W ⊗ X) Y Z ≫
          (assocInvNat (braid X W) (𝟙 Y) (𝟙 Z)).hom) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ◁
        ((pentRev X W Y Z).inv ▷ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ⊗≫
      (tensorLeftIso₃₃ X (hexS Y Z W)).hom ▷
        (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁
        ((assocInvNat (𝟙 X) (braid Y W) (𝟙 Z)).hom ▷
          ((assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z))) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁ assocInv X (Y ⊗ W) Z ◁
        (tensorRightIso₃₃ (hexS X Y W) Z).inv ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
          (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) := by
  refine k2_eq
    (c := ((Companion.unit X.as).tensor (assocConjComp Y Z W)).comp ((assocConjComp X (Y ⊗ Z) W).comp
      ((braidComp (X ⊗ (Y ⊗ Z)) W).comp ((assocConjComp W X (Y ⊗ Z)).comp (assocConjComp (W ⊗ X) Y Z)))))
    (c' := ((Companion.unit X.as).tensor ((Companion.unit Y.as).tensor (braidComp Z W))).comp
      (((Companion.unit X.as).tensor (assocConjComp Y W Z)).comp ((assocConjComp X (Y ⊗ W) Z).comp
        (((assocConjComp X Y W).tensor (Companion.unit Z.as)).comp
          (((braidComp (X ⊗ Y) W).tensor (Companion.unit Z.as)).comp
            ((assocConjComp W X Y).tensor (Companion.unit Z.as)))))))
    ?_ ?_
  · repeat k2_step
  · repeat k2_step

set_option maxHeartbeats 1000000 in
/-- **Axiom (2,2)** (node step 11): as `shuffle_1_3_H`; the square face `braidInterchange` is `b_{(b̂, b̂)}`, a `θ` by
Lemma 4.10 (`shulman_symmetric_4_10`). Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P
A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`,
the cast on the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `BraidedMonoidalBicategoryWeak` (node
`def_braided_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(5) Axiom (2,2), shuffling `X, Y` past `Z, W` (node (5); Stay lines 1508-1792, "This equation
  governs shuffling two objects A, B into two objects C, D"; the paper's "equation shuffling two
  objects into two objects"). Both sides are 2-cells from
  `P'' = (a^•_{X,Y,Z} ⊗ W) ⊙ (b_{X⊗Y,Z} ⊗ W) ⊙ a_{Z,X⊗Y,W} ⊙ (Z ⊗ b_{X⊗Y,W}) ⊙ (Z ⊗ a^•_{W,X,Y})` to
  `Q'' = a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ (X ⊗ b_{Y,Z⊗W}) ⊙ a^•_{X,Z⊗W,Y} ⊙ (b_{X,Z⊗W} ⊗ Y) ⊙ (a_{Z,W,X} ⊗ Y) ⊙ a_{Z,W⊗X,Y}`.
  Left side (four faces): L1 `R⁻¹_{X⊗Y,Z,W}`; L2 `π_1(X,Y,Z,W)` (`pentVar₁`); L3 `π_2(Z,W,X,Y)`
  (`pentVar₂`); L4 `S_{X,Y,Z⊗W}`.
  Right side (fifteen faces): R1 `π_3(Z,X,Y,W)` (`pentVar₃`); R2 `S_{X,Y,Z} ⊗ W` (`tensorRightIso₃₃`);
  R3 `Z ⊗ S_{X,Y,W}` (`tensorLeftIso₃₃`); R4 the naturality of `a` at `(b_{X,Z}, U_Y, U_W)` followed by
  the unit constraint `tensorIdRight` (`b_{X,Z} ⊗ (U_Y ⊗ U_W) ≅ b_{X,Z} ⊗ U_{Y⊗W}`); R5 the inverse
  naturality of `a` at `(U_Z, U_X, b_{Y,W})` followed by the unit constraint `tensorIdLeft`
  (`(U_Z ⊗ U_X) ⊗ b_{Y,W} ≅ U_{Z⊗X} ⊗ b_{Y,W}`); R6 the interchange square `braidInterchange X Y Z W`
  (inverse tensorator, unitors inside `⊗`, tensorator); R7 `π_1(X,Z,Y,W)`; R8 `π_2(Z,X,W,Y)`; R9 the
  naturality of `a` at `(U_X, b_{Y,Z}, U_W)`; R10 the inverse naturality of `a` at `(U_Z, b_{X,W}, U_Y)`;
  R11 the unit constraint `tensorIdLeft` (`U_{X⊗Z} ⊗ b_{Y,W} ≅ (U_X ⊗ U_Z) ⊗ b_{Y,W}`) followed by the
  inverse naturality of `a^•` at `(U_X, U_Z, b_{Y,W})`; R12 the unit constraint `tensorIdRight`
  (`b_{X,Z} ⊗ U_{W⊗Y} ≅ b_{X,Z} ⊗ (U_W ⊗ U_Y)`) followed by the naturality of `a^•` at
  `(b_{X,Z}, U_W, U_Y)`; R13 `X ⊗ R⁻¹_{Y,Z,W}`; R14 `R⁻¹_{X,Z,W} ⊗ Y`; R15 `π_4(X,Z,W,Y)` (`pentVar₄`). -/
theorem shuffle_2_2_H (X Y Z W : Horizontal D₀) :
    𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W ≫
          (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR (X ⊗ Y) Z W).inv ▷ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      (pentVar₁ X Y Z W).hom ▷
        (braid (X ⊗ Y) (Z ⊗ W) ≫ assoc Z W (X ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ assocInv X Y (Z ⊗ W) ◁ braid (X ⊗ Y) (Z ⊗ W) ◁
        (pentVar₂ Z W X Y).hom ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁
        ((hexS X Y (Z ⊗ W)).hom ▷ ((assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫
          assocInv X (Z ⊗ W) Y ≫ (braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫
          assoc Z (W ⊗ X) Y) =
    𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W ≫
          (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁
        ((pentVar₃ Z X Y W).hom ▷ ((𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y))) ⊗≫
      (tensorRightIso₃₃ (hexS X Y Z) W).hom ▷
        (assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ assocInv X Y W) ≫
          (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁
        assoc (Z ⊗ X) Y W ◁ assoc Z X (Y ⊗ W) ◁ (tensorLeftIso₃₃ Z (hexS X Y W)).hom ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁
        (((assocNat (braid X Z) (𝟙 Y) (𝟙 W)).hom ≫
            assoc (X ⊗ Z) Y W ◁ (tensorIdRight (braid X Z) Y W).hom) ▷
          (assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫
            (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁
        (braid X Z ⊗ₘ 𝟙 (Y ⊗ W)) ◁
        (((assocNat (𝟙 Z) (𝟙 X) (braid Y W)).inv ≫
            (tensorIdLeft Z X (braid Y W)).hom ▷ assoc Z X (W ⊗ Y)) ▷
          ((𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁
        ((braidInterchange X Y Z W).hom ▷
          (assoc Z X (W ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁
        ((pentVar₁ X Z Y W).hom ▷
          ((𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assoc Z X (W ⊗ Y) ≫
            (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
      ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ assoc X (Z ⊗ Y) W ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁
        ((pentVar₂ Z X W Y).hom ▷ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ⊗≫
      (assocNat (𝟙 X) (braid Y Z) (𝟙 W)).hom ▷
        ((𝟙 X ⊗ₘ assoc Z Y W) ≫ assocInv X Z (Y ⊗ W) ≫ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫
          (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
          assoc Z (X ⊗ W) Y ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁
        assocInv (Z ⊗ X) W Y ◁ (assoc Z X W ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 Z) (braid X W) (𝟙 Y)).inv ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        ((assocInv X Z (Y ⊗ W) ◁ (tensorIdLeft X Z (braid Y W)).inv ≫
            (assocInvNat (𝟙 X) (𝟙 Z) (braid Y W)).inv) ▷
          ((braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
            ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
        (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ◁ assocInv X Z (W ⊗ Y) ◁
        (((tensorIdRight (braid X Z) W Y).inv ▷ assocInv (Z ⊗ X) W Y ≫
            (assocInvNat (braid X Z) (𝟙 W) (𝟙 Y)).hom) ▷
          ((assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁
        ((tensorLeftIso₃₃ X (hexR Y Z W)).inv ▷
          (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫
            (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁
        (𝟙 X ⊗ₘ assoc Z W Y) ◁ assocInv X Z (W ⊗ Y) ◁ assocInv (X ⊗ Z) W Y ◁
        ((tensorRightIso₃₃ (hexR X Z W) Y).inv ▷ assoc Z (W ⊗ X) Y) ⊗≫
      assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁
        ((pentVar₄ X Z W Y).hom ▷
          ((braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
      𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫
          assocInv X (Z ⊗ W) Y ≫ (braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫
          assoc Z (W ⊗ X) Y) := by
  refine k2_eq
    (c := ((assocConjComp X Y Z).tensor (Companion.unit W.as)).comp
      (((braidComp (X ⊗ Y) Z).tensor (Companion.unit W.as)).comp ((assocComp Z (X ⊗ Y) W).comp
        (((Companion.unit Z.as).tensor (braidComp (X ⊗ Y) W)).comp
          ((Companion.unit Z.as).tensor (assocConjComp W X Y))))))
    (c' := (assocComp X (Y ⊗ Z) W).comp (((Companion.unit X.as).tensor (assocComp Y Z W)).comp
      (((Companion.unit X.as).tensor (braidComp Y (Z ⊗ W))).comp ((assocConjComp X (Z ⊗ W) Y).comp
        (((braidComp X (Z ⊗ W)).tensor (Companion.unit Y.as)).comp
          (((assocComp Z W X).tensor (Companion.unit Y.as)).comp (assocComp Z (W ⊗ X) Y)))))))
    ?_ ?_
  · repeat k2_step
  · repeat k2_step

set_option maxHeartbeats 1000000 in
/-- **The Breen axiom** (node step 12): both sides are `θ`'s between the syntactic structures of `Y` and `Z`, companions
of the Yang–Baxter composite of `D₀`; no constraint cell of `⊗` occurs; equal by the uniqueness of `θ` (Lemma 3.8,
`Companion.thetaHom_unique`; `lem_hat_coherence` (3)). Stage-3 route: node `lem_hat_coherence`, componentwise — (i)
`P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A)
(syn P₂ A)`, the cast on the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `BraidedMonoidalBicategoryWeak` (node
`def_braided_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
(6) The Breen axiom (node (6); Stay lines 1793-1940, "the Breen polytope"; the paper's "equation
  relating multiple applications of b"). Both sides are 2-cells from
  `Y = a^•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ a^•_{Y,Z,X} ⊙ (b_{Y,Z} ⊗ X)` to
  `Z = (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y} ⊙ (Z ⊗ b_{X,Y}) ⊙ a^•_{Z,Y,X}` (the two sides
  of the Yang–Baxter hexagon with associators).
  Left side: L1 `R_1(X,Y,Z)⁻¹` (`hexRVar₁`); L2 the naturality of `b` at `(U_X, b_{Y,Z})` (inverse
  direction); L3 `R_1(X,Z,Y)`. Right side: R1 `S'_1(Y,X,Z)⁻¹` (`hexSVarFirst`); R2 the naturality of
  `b` at `(b_{X,Y}, U_Z)`; R3 `S''_1(X,Y,Z)` (`hexSVarLast`). No constraint cell of `⊗` occurs. -/
theorem breenH (X Y Z : Horizontal D₀) :
    𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
          (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
      (hexRVar₁ X Y Z).inv ▷ (braid Y Z ⊗ₘ 𝟙 X) ⊗≫
      (braidNat (𝟙 X) (braid Y Z)).inv ⊗≫
      (𝟙 X ⊗ₘ braid Y Z) ◁ (hexRVar₁ X Z Y).hom ⊗≫
      𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
          (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) =
    𝟙 (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫
          (braid Y Z ⊗ₘ 𝟙 X)) ⊗≫
      assocInv X Y Z ◁ (braid X Y ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst Y X Z).inv ⊗≫
      assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ assocInv Z Y X) ⊗≫
      (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫
          (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X) := by
  refine k2_eq
    (c := (assocConjComp X Y Z).comp (((braidComp X Y).tensor (Companion.unit Z.as)).comp
      ((assocComp Y X Z).comp (((Companion.unit Y.as).tensor (braidComp X Z)).comp
        ((assocConjComp Y Z X).comp ((braidComp Y Z).tensor (Companion.unit X.as)))))))
    (c' := ((Companion.unit X.as).tensor (braidComp Y Z)).comp ((assocConjComp X Z Y).comp
      (((braidComp X Z).tensor (Companion.unit Y.as)).comp ((assocComp Z X Y).comp
        (((Companion.unit Z.as).tensor (braidComp X Y)).comp (assocConjComp Z Y X))))))
    ?_ ?_
  · repeat k2_step
  · repeat k2_step

/-- **Shulman, Theorem 5.1, second clause** (lines 1655-1656, proof lines 1739-1793): `H(D)` is a braided monoidal
bicategory in the fully weak sense (`Cattrace.BraidedMonoidalBicategoryWeak`, the paper's Definition 6.10, braided part). -/
@[reducible] noncomputable def braidedMonoidalBicategoryWeak : BraidedMonoidalBicategoryWeak (Horizontal D₀) where
  toBraidedMonoidalBicategoryHexStructWeak := braidedMonoidalBicategoryHexStructWeak
  shuffle_1_3 := shuffle_1_3_H
  shuffle_3_1 := shuffle_3_1_H
  shuffle_2_2 := shuffle_2_2_H
  breen := breenH

attribute [local instance] braidedMonoidalBicategoryWeak

/-- The companion structure of `ŝ_{X,Y} ⊙ ŝ_{Y,X}` (`syllepsisSrc X Y`): Lemma 3.13 of two chosen companions, a companion
of `s_{X,Y} ≫ s_{Y,X}`. -/
noncomputable def syllepsisSrcStruct (X Y : Horizontal D₀) := (braidComp X Y).comp (braidComp Y X)

/-- **(v) The syllepsis `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ U_{X⊗Y}`** (node (v); Shulman lines 1795-1804, "since the braiding in
`D₀` is self-inverse, the top and bottom of this triangle are both companions of `1_{A⊗B}`; thus we have a `θ`
isomorphism between them which we take as `ν`"; Remark 5.2: it is therefore maximally coherent): `θ` from the composite
structure on `ŝ ⊙ ŝ`, read as a companion of `1_{X⊗Y}` through the symmetry of `D₀` (`SymmetricCategory.symmetry`), to
Lemma 3.12's structure `Companion.unit` on `U_{X⊗Y}`. Exactly the form of `def_sylleptic_monoidal_bicategory_weak` (1). -/
noncomputable def syllepsisH (X Y : Horizontal D₀) : braid X Y ≫ braid Y X ≅ 𝟙 (X ⊗ Y) :=
  (Companion.theta ((syllepsisSrcStruct X Y).cast (SymmetricCategory.symmetry X.as Y.as))
    (Companion.unit (MonoidalCategoryStruct.tensorObj X.as Y.as))).toIso

/-! The modification axiom of `ν` (node step (b)): as for `π`, one instance of `hat_theta_modification_eq'` at a general
1-cell `(f, g)`, with the families `fun A => (syllepsisSrcStruct A).cast (symmetry …)` and `Companion.unit`: the target
`1_{⊗_H}` is hat-expressible by node `lem_hat_coherence` (i) for the identity transformation with the unit structure (its
cells `ρ_ ≪≫ λ_.symm` are `hatCell (𝟙 ⊗) unit`, `hatCell_id_unit` of node `lem_hat_cell_kit`), so the node's step (v)
`ι : (1_⊗)^ ≅ 1_{⊗_H}` is not needed; no Lemma 4.10. -/

private theorem syllepsisSrcNat_hom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (syllepsisSrcNat f g).hom =
      (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (pr₁ D₀) (pr₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (pr₂ D₀) (pr₁ D₀))).hatCell
        (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (pr₁ D₀) (pr₂ D₀)).app A)).comp
          (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (pr₂ D₀) (pr₁ D₀)).app A)))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) :=
  hatCell_vcomp' (SymmetricMonoidalDoubleCategory.braiding (pr₁ D₀) (pr₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (pr₂ D₀) (pr₁ D₀))
    (fun A => Fibrant.companion _) (fun A => Fibrant.companion _) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

/-- **(v), the modification axiom of `ν`** (node step (b)): as `pentagonatorH_naturality`, one instance of
`hat_theta_modification_eq'` for `s ≫ s^{sw} = 𝟙 ⊗` with the families of `syllepsisSrcStruct` (cast along the
symmetry) and `Companion.unit`; the target `1_{⊗_H}` is hat-expressible by `lem_hat_coherence` (i) for the identity
with the unit structure (its cells are `hatCell (𝟙 ⊗) unit`, i.e. `ρ_ ≪≫ λ_.symm`, `hatCell_id_unit`), so the node's
step (v) `ι` is not needed. Stage-3 route: node `lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the
cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the
source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of
`SyllepticMonoidalBicategoryStructWeak` (node `def_sylleptic_monoidal_bicategory_weak`), with the fields of this
module in place of the class fields.
The modification axiom of `ν` at the 1-cell `(f, g)` (node (1):
  `((f ⊗ g) ⊙ ν_{X',Y'}) · ρ°_{f ⊗ g} = (b_{(f,g)} ⊙ b_{Y',X'}) · (b_{X,Y} ⊙ b_{(g,f)}) · (ν_{X,Y} ⊙ (f ⊗ g)) · λ°_{f ⊗ g}`,
  here with `λ°` moved to the left side as `(λ_ _).inv`, Mathlib's shape
  `F f ◁ Γ ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ Γ ▷ G f` with `θ = 1_⊗`). -/
theorem syllepsisH_naturality {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ◁ (syllepsisH X' Y').hom ≫ (ρ_ (f ⊗ₘ g)).hom ≫ (λ_ (f ⊗ₘ g)).inv =
      (syllepsisSrcNat f g).hom ≫ (syllepsisH X Y).hom ▷ (f ⊗ₘ g) := by
  have hid : (ρ_ (f ⊗ₘ g)).hom ≫ (λ_ (f ⊗ₘ g)).inv =
      (𝟙 (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)) : MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀) ⟶ MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)).hatCell
        (fun A => Companion.unit ((MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)).obj A))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) :=
    hatCell_id_unit (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)
  rw [syllepsisSrcNat_hom_eq, hid]
  have hp : Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (pr₁ D₀) (pr₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (pr₂ D₀) (pr₁ D₀)) =
      𝟙 (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)) :=
    SymmetricMonoidalDoubleCategory.symmetry (pr₁ D₀) (pr₂ D₀)
  rw [← hatCell_cast (Transformation.vcomp (SymmetricMonoidalDoubleCategory.braiding (pr₁ D₀) (pr₂ D₀)) (SymmetricMonoidalDoubleCategory.braiding (pr₂ D₀) (pr₁ D₀)))
      (𝟙 (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀))) hp
      (fun A => (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (pr₁ D₀) (pr₂ D₀)).app A)).comp
        (Fibrant.companion ((SymmetricMonoidalDoubleCategory.braiding (pr₂ D₀) (pr₁ D₀)).app A)))]
  exact hat_theta_modification_eq' (𝟙 (MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)))
    (fun A => (syllepsisSrcStruct ⟨A.1⟩ ⟨A.2⟩).cast (congrArg (fun t : Transformation _ _ => t.app A) hp))
    (fun A => Companion.unit ((MonoidalDoubleCategory.tensorObj (pr₁ D₀) (pr₂ D₀)).obj A)) (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g)

/-- **Shulman, Theorem 5.1, the syllepsis (node (1) of `def_sylleptic_monoidal_bicategory_weak`).** -/
@[reducible] noncomputable def syllepticMonoidalBicategoryStructWeak :
    SyllepticMonoidalBicategoryStructWeak (Horizontal D₀) where
  toBraidedMonoidalBicategoryWeak := braidedMonoidalBicategoryWeak
  syllepsisIso := syllepsisH
  syllepsis_naturality := syllepsisH_naturality

attribute [local instance] syllepticMonoidalBicategoryStructWeak

/-! Stay's two syllepsis axioms (node step 13; Shulman lines 1805-1816: "the syllepsis must satisfy the two axioms on
[McCrudden, p144-145] … these diagrams of 2-cells are made up entirely of `θ`s relating companions of a single morphism in
`D₀`, so they commute by uniqueness of `θ`"): named `sorry`s, by `lem_hat_coherence` (3); the cells are `R`, `S`, Stay's
mate `v = syllepsisMate` of `ν` (a `θ` by `lem_theta_conjoint_cells` (4)), the full reversals `hexRRev`, `hexSRev`, and
`v⁻¹` whiskered by a 0-cell (`tensorLeftIso₁₁`, `tensorRightIso₁₁`: Lemma 3.19). -/

/-! The `θ`-calculus closure for the three sylleptic/symmetric axioms (hand K3, 2026-11-13). Every 2-cell of the
axioms is read as a `θ` in the **source-cast normal form** `IsTheta (S.cast e) T γ` with `S`, `T` free of casts; the
`k3_` lemmas are the closure of that form under `≫`, `⊙ₘ` and `⊗` (`Companion.cast_rfl`, `cast_cast`, `cast_left_iff`
match the structures at the junctions), and the model's cells are read through `Cattrace.DoubleCategory.ThetaCalculus`
(node `lem_theta_assoc` (B)). The casts along which the sources are transported are irrelevant for the uniqueness
`IsTheta.eq`, so the vertical equations are carried as existential witnesses. -/

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- A cast-free `θ`-fact in the source-cast normal form. -/
private theorem k3_nf {A B : D₀} {f : A ⟶ B} {c c' : Companion f} {γ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat}
    (h : Companion.IsTheta c c' γ) : Companion.IsTheta (c.cast rfl) c' γ :=
  Companion.IsTheta.congr (Companion.cast_rfl c).symm rfl HEq.rfl h

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- The identity 2-cell, in normal form. -/
private theorem k3_id {A B : D₀} {f : A ⟶ B} (c : Companion f) :
    Companion.IsTheta (c.cast rfl) c (idSq c.hat) :=
  k3_nf (Companion.isTheta_id c)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- Vertical composition of two normal forms. -/
private theorem k3_comp {A B : D₀} {f g h : A ⟶ B} {S : Companion f} {T : Companion g} {U : Companion h}
    (p : f = g) (q : g = h) {γ : Sq (𝟙 A) (𝟙 B) S.hat T.hat} {δ : Sq (𝟙 A) (𝟙 B) T.hat U.hat}
    (hγ : Companion.IsTheta (S.cast p) T γ) (hδ : Companion.IsTheta (T.cast q) U δ) :
    Companion.IsTheta (S.cast (p.trans q)) U (gcomp γ δ) :=
  Companion.IsTheta.congr (Companion.cast_cast p q S) rfl HEq.rfl ((hγ.cast q).vcomp hδ)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- A cast on the target moved to the source. -/
private theorem k3_tgt {A B : D₀} {f g h : A ⟶ B} {S : Companion f} {T : Companion g} (p : f = h) (q : g = h)
    {γ : Sq (𝟙 A) (𝟙 B) S.hat T.hat} (hγ : Companion.IsTheta (S.cast p) (T.cast q) γ) :
    Companion.IsTheta (S.cast (p.trans q.symm)) T γ :=
  Companion.IsTheta.congr (Companion.cast_cast p q.symm S) rfl HEq.rfl
    ((Companion.IsTheta.cast_left_iff q.symm (S.cast p) T γ).mpr hγ)

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- The source cast moved to the target (the form the units of `compUnit₂`, `fullMate` take). -/
private theorem k3_src {A B : D₀} {f g : A ⟶ B} {S : Companion f} {T : Companion g} (p : f = g)
    {γ : Sq (𝟙 A) (𝟙 B) S.hat T.hat} (hγ : Companion.IsTheta (S.cast p) T γ) :
    Companion.IsTheta S (T.cast p.symm) γ :=
  (Companion.IsTheta.cast_left_iff p S T γ).mp hγ

omit [MonoidalCategory D₀] [MonoidalDoubleCategory D₀] [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- Horizontal composition of two normal forms. -/
private theorem k3_hcomp {A B C : D₀} {f f' : A ⟶ B} {g g' : B ⟶ C} {S : Companion f} {T : Companion f'}
    {S' : Companion g} {T' : Companion g'} (p : f = f') (q : g = g')
    {γ : Sq (𝟙 A) (𝟙 B) S.hat T.hat} {δ : Sq (𝟙 B) (𝟙 C) S'.hat T'.hat}
    (hγ : Companion.IsTheta (S.cast p) T γ) (hδ : Companion.IsTheta (S'.cast q) T' δ) :
    Companion.IsTheta ((S.comp S').cast (congrArg₂ (fun a b => a ≫ b) p q)) (T.comp T') (hcompSq γ δ) := by
  subst p q
  exact k3_nf ((Companion.IsTheta.congr (Companion.cast_rfl S) rfl HEq.rfl hγ).hcomp
    (Companion.IsTheta.congr (Companion.cast_rfl S') rfl HEq.rfl hδ))

omit [Fibrant D₀] [SymmetricCategory D₀] [SymmetricMonoidalDoubleCategory D₀] in
/-- Tensor of two normal forms (Lemma 3.19). -/
private theorem k3_tensor {A B C E : D₀} {f f' : A ⟶ B} {g g' : C ⟶ E} {S : Companion f} {T : Companion f'}
    {S' : Companion g} {T' : Companion g'} (p : f = f') (q : g = g')
    {γ : Sq (𝟙 A) (𝟙 B) S.hat T.hat} {δ : Sq (𝟙 C) (𝟙 E) S'.hat T'.hat}
    (hγ : Companion.IsTheta (S.cast p) T γ) (hδ : Companion.IsTheta (S'.cast q) T' δ) :
    Companion.IsTheta ((S.tensor S').cast (congrArg₂ MonoidalCategoryStruct.tensorHom p q)) (T.tensor T')
      (MonoidalDoubleCategory.tensorG γ δ) := by
  subst p q
  exact k3_nf ((Companion.IsTheta.congr (Companion.cast_rfl S) rfl HEq.rfl hγ).tensor
    (Companion.IsTheta.congr (Companion.cast_rfl S') rfl HEq.rfl hδ))

/-- Stay's mate `v_{P,Q} : b_{P,Q} ≅ b^•_{Q,P}` of the syllepsis is the `θ` from `ŝ_{P,Q}` (cast) to `š_{Q,P}`
(`lem_theta_conjoint_cells` (4), through `IsTheta.varSrcLast`). -/
private theorem k3_mate (P Q : Horizontal D₀) :
    ∃ e : (BraidedCategory.braiding P.as Q.as).hom = CategoryTheory.inv (BraidedCategory.braiding Q.as P.as).hom,
      Companion.IsTheta ((braidComp P Q).cast e) (braidConjComp Q P) (syllepsisMate P Q).hom := by
  have hν : Companion.IsTheta ((syllepsisSrcStruct P Q).cast (SymmetricCategory.symmetry P.as Q.as))
      (Companion.unit (MonoidalCategoryStruct.tensorObj P.as Q.as)) (syllepsis P Q).hom :=
    Companion.isTheta_theta_hom _ _
  have h1 := Companion.IsTheta.varSrcLast (app_hom_inv_id (braidingTransIso D₀) (Q.as, P.as))
    (Companion.isTheta_hatUnitApp_hom (braidingTransIso D₀) (Q.as, P.as)) (k3_src _ hν)
  have h2 : Companion.IsTheta ((braidComp P Q).cast _)
      (((Companion.unit (MonoidalCategoryStruct.tensorObj P.as Q.as)).comp (braidConjComp Q P)).cast _)
      (varSrcLast (braidUnit Q P) (syllepsis P Q)).hom :=
    Companion.IsTheta.congr rfl (Companion.cast_comp _ _ _) HEq.rfl h1
  exact ⟨_, k3_comp _ _ (k3_tgt _ _ h2) (Companion.isTheta_leftUnitor_hom (braidConjComp Q P))⟩

/-- `v⁻¹_{P,Q}` is the `θ` from `š_{Q,P}` (cast) to `ŝ_{P,Q}`. -/
private theorem k3_mate_inv (P Q : Horizontal D₀) :
    ∃ e : CategoryTheory.inv (BraidedCategory.braiding Q.as P.as).hom = (BraidedCategory.braiding P.as Q.as).hom,
      Companion.IsTheta ((braidConjComp Q P).cast e) (braidComp P Q) (syllepsisMate P Q).symm.hom := by
  obtain ⟨e, h⟩ := k3_mate P Q
  exact ⟨_, k3_tgt _ _ (k3_nf h.inv_iso)⟩

/-- The unit of the whiskered adjoint equivalence `P ⊗ b_{Q,R}` is the `θ` from `U` to the composite structure
`(U_P ⊗ ŝ_{Q,R}) ⊙ (U_P ⊗ š_{Q,R})` (cast): the unit constraint, `1 ⊗ η^b`, `λ⁻¹ ⊗ 1` and the tensorator are `θ`'s. -/
private theorem k3_wl (P Q R : Horizontal D₀) :
    ∃ e : MonoidalCategoryStruct.tensorHom (𝟙 P.as) (BraidedCategory.braiding Q.as R.as).hom ≫
          MonoidalCategoryStruct.tensorHom (𝟙 P.as) (CategoryTheory.inv (BraidedCategory.braiding Q.as R.as).hom) =
        𝟙 (MonoidalCategoryStruct.tensorObj P.as (MonoidalCategoryStruct.tensorObj Q.as R.as)),
      Companion.IsTheta (Companion.unit _)
        ((((Companion.unit P.as).tensor (braidComp Q R)).comp ((Companion.unit P.as).tensor (braidConjComp Q R))).cast e)
        (whiskerLeftEquivUnit P (braidUnit Q R)).hom := by
  have w1 : Companion.IsTheta ((Companion.unit _).cast _)
      ((Companion.unit P.as).tensor (Companion.unit (MonoidalCategoryStruct.tensorObj Q.as R.as)))
      ((tensorFun (Horizontal D₀)).mapId (P, Q ⊗ R)).symm.hom :=
    k3_tgt _ _ (k3_nf (Companion.isTheta_unitConstraint P.as (MonoidalCategoryStruct.tensorObj Q.as R.as)).inv_iso)
  have w2 : Companion.IsTheta (((Companion.unit P.as).tensor (Companion.unit _)).cast _)
      ((Companion.unit P.as).tensor ((braidComp Q R).comp (braidConjComp Q R)))
      (MonoidalDoubleCategory.tensorG (idSq (DoubleCategoryStruct.unit P.as)) (braidUnit Q R).hom) :=
    k3_tensor _ _ (k3_id (Companion.unit P.as))
      (k3_tgt _ _ (k3_nf (Companion.isTheta_hatUnitApp_hom (braidingTransIso D₀) (Q.as, R.as))))
  have w3 : Companion.IsTheta (((Companion.unit P.as).tensor ((braidComp Q R).comp (braidConjComp Q R))).cast _)
      (((Companion.unit P.as).comp (Companion.unit P.as)).tensor ((braidComp Q R).comp (braidConjComp Q R)))
      (MonoidalDoubleCategory.tensorG (λ_ (𝟙 P)).inv (idSq (braid Q R ≫ braidInv Q R))) :=
    k3_tensor _ _ (k3_tgt _ _ (k3_nf (Companion.isTheta_leftUnitor_inv (Companion.unit P.as)))) (k3_id _)
  have w4 : Companion.IsTheta
      ((((Companion.unit P.as).comp (Companion.unit P.as)).tensor ((braidComp Q R).comp (braidConjComp Q R))).cast _)
      (((Companion.unit P.as).tensor (braidComp Q R)).comp ((Companion.unit P.as).tensor (braidConjComp Q R)))
      ((tensorFun (Horizontal D₀)).mapComp (𝟙 P ×ₘ braid Q R) (𝟙 P ×ₘ braidInv Q R)).hom :=
    Companion.isTheta_tensorator _ _ _ _
  exact ⟨_, k3_src _ (k3_comp _ _ w1 (k3_comp _ _ w2 (k3_comp _ _ w3 w4)))⟩

/-- The unit of the whiskered adjoint equivalence `b_{P,Q} ⊗ R`, as `k3_wl`. -/
private theorem k3_wr (P Q R : Horizontal D₀) :
    ∃ e : MonoidalCategoryStruct.tensorHom (BraidedCategory.braiding P.as Q.as).hom (𝟙 R.as) ≫
          MonoidalCategoryStruct.tensorHom (CategoryTheory.inv (BraidedCategory.braiding P.as Q.as).hom) (𝟙 R.as) =
        𝟙 (MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj P.as Q.as) R.as),
      Companion.IsTheta (Companion.unit _)
        ((((braidComp P Q).tensor (Companion.unit R.as)).comp ((braidConjComp P Q).tensor (Companion.unit R.as))).cast e)
        (whiskerRightEquivUnit (braidUnit P Q) R).hom := by
  have w1 : Companion.IsTheta ((Companion.unit _).cast _)
      ((Companion.unit (MonoidalCategoryStruct.tensorObj P.as Q.as)).tensor (Companion.unit R.as))
      ((tensorFun (Horizontal D₀)).mapId (P ⊗ Q, R)).symm.hom :=
    k3_tgt _ _ (k3_nf (Companion.isTheta_unitConstraint (MonoidalCategoryStruct.tensorObj P.as Q.as) R.as).inv_iso)
  have w2 : Companion.IsTheta (((Companion.unit _).tensor (Companion.unit R.as)).cast _)
      (((braidComp P Q).comp (braidConjComp P Q)).tensor (Companion.unit R.as))
      (MonoidalDoubleCategory.tensorG (braidUnit P Q).hom (idSq (DoubleCategoryStruct.unit R.as))) :=
    k3_tensor _ _ (k3_tgt _ _ (k3_nf (Companion.isTheta_hatUnitApp_hom (braidingTransIso D₀) (P.as, Q.as))))
      (k3_id (Companion.unit R.as))
  have w3 : Companion.IsTheta ((((braidComp P Q).comp (braidConjComp P Q)).tensor (Companion.unit R.as)).cast _)
      (((braidComp P Q).comp (braidConjComp P Q)).tensor ((Companion.unit R.as).comp (Companion.unit R.as)))
      (MonoidalDoubleCategory.tensorG (idSq (braid P Q ≫ braidInv P Q)) (λ_ (𝟙 R)).inv) :=
    k3_tensor _ _ (k3_id _) (k3_tgt _ _ (k3_nf (Companion.isTheta_leftUnitor_inv (Companion.unit R.as))))
  have w4 : Companion.IsTheta
      ((((braidComp P Q).comp (braidConjComp P Q)).tensor ((Companion.unit R.as).comp (Companion.unit R.as))).cast _)
      (((braidComp P Q).tensor (Companion.unit R.as)).comp ((braidConjComp P Q).tensor (Companion.unit R.as)))
      ((tensorFun (Horizontal D₀)).mapComp (braid P Q ×ₘ 𝟙 R) (braidInv P Q ×ₘ 𝟙 R)).hom :=
    Companion.isTheta_tensorator _ _ _ _
  exact ⟨_, k3_src _ (k3_comp _ _ w1 (k3_comp _ _ w2 (k3_comp _ _ w3 w4)))⟩

/-- Stay's `S^•_{P,Q,R}` (`hexSRev`) is the `θ` from the composite structure of its source to that of its target:
the full reversal of the `θ` `S` along units and counits that are `θ`'s (`IsTheta.fullMate`, `compUnit₂`,
`compCounit₂`), between the associators of `H(D)`. -/
private theorem k3_hexSRev (P Q R : Horizontal D₀) :
    ∃ e : (MonoidalCategoryStruct.associator R.as P.as Q.as).hom ≫
          (CategoryTheory.inv (BraidedCategory.braiding (MonoidalCategoryStruct.tensorObj P.as Q.as) R.as).hom ≫
            (MonoidalCategoryStruct.associator P.as Q.as R.as).hom) =
        MonoidalCategoryStruct.tensorHom (CategoryTheory.inv (BraidedCategory.braiding P.as R.as).hom) (𝟙 Q.as) ≫
          ((MonoidalCategoryStruct.associator P.as R.as Q.as).hom ≫
            MonoidalCategoryStruct.tensorHom (𝟙 P.as) (CategoryTheory.inv (BraidedCategory.braiding Q.as R.as).hom)),
      Companion.IsTheta (((assocComp R P Q).comp ((braidConjComp (P ⊗ Q) R).comp (assocComp P Q R))).cast e)
        (((braidConjComp P R).tensor (Companion.unit Q.as)).comp
          ((assocComp P R Q).comp ((Companion.unit P.as).tensor (braidConjComp Q R))))
        (hexSRev P Q R).hom := by
  have hε₁ : Companion.IsTheta (((assocComp P Q R).comp (assocConjComp P Q R)).cast _) (Companion.unit _)
      (assocUnit P Q R).symm.hom :=
    Companion.isTheta_hatUnitApp_inv (MonoidalDoubleCategory.associatorIso D₀) (P.as, Q.as, R.as)
  have hε₂ : Companion.IsTheta (((braidConjComp (P ⊗ Q) R).comp (braidComp (P ⊗ Q) R)).cast _) (Companion.unit _)
      (braidCounit (P ⊗ Q) R).hom :=
    Companion.isTheta_hatCounitApp_hom (braidingTransIso D₀) ((P ⊗ Q).as, R.as)
  have hε₃ : Companion.IsTheta (((assocComp R P Q).comp (assocConjComp R P Q)).cast _) (Companion.unit _)
      (assocUnit R P Q).symm.hom :=
    Companion.isTheta_hatUnitApp_inv (MonoidalDoubleCategory.associatorIso D₀) (R.as, P.as, Q.as)
  have hε := Companion.IsTheta.compCounit₂ _ _ hε₁ (Companion.IsTheta.compCounit₂ _ _ hε₂ hε₃)
  obtain ⟨e₁, hu₁⟩ := k3_wl P Q R
  have hu₂ : Companion.IsTheta (Companion.unit _) (((assocConjComp P R Q).comp (assocComp P R Q)).cast _)
      (assocCounit P R Q).symm.hom :=
    Companion.isTheta_hatCounitApp_inv (MonoidalDoubleCategory.associatorIso D₀) (P.as, R.as, Q.as)
  obtain ⟨e₃, hu₃⟩ := k3_wr P R Q
  have hη := Companion.IsTheta.compUnit₂ _ _ hu₁ (Companion.IsTheta.compUnit₂ _ _ hu₂ hu₃)
  have hΓ : Companion.IsTheta ((hexSSrcStruct P Q R).cast (hexagon_reverse_vert P.as Q.as R.as)) (hexSTgtStruct P Q R)
      (hexS P Q R).hom :=
    Companion.isTheta_theta_hom _ _
  have hFM := Companion.IsTheta.fullMate _ _ _ hε hη hΓ
  exact ⟨_, k3_comp _ _
    (k3_tgt _ _ (k3_nf (Companion.isTheta_associator_inv (assocComp R P Q) (braidConjComp (P ⊗ Q) R) (assocComp P Q R))))
    (k3_comp _ _ hFM (Companion.isTheta_associator_hom _ _ _))⟩

/-- Stay's `R^•_{P,Q,R}` (`hexRRev`), as `k3_hexSRev`. -/
private theorem k3_hexRRev (P Q R : Horizontal D₀) :
    ∃ e : CategoryTheory.inv (MonoidalCategoryStruct.associator Q.as R.as P.as).hom ≫
          (CategoryTheory.inv (BraidedCategory.braiding P.as (MonoidalCategoryStruct.tensorObj Q.as R.as)).hom ≫
            CategoryTheory.inv (MonoidalCategoryStruct.associator P.as Q.as R.as).hom) =
        MonoidalCategoryStruct.tensorHom (𝟙 Q.as) (CategoryTheory.inv (BraidedCategory.braiding P.as R.as).hom) ≫
          (CategoryTheory.inv (MonoidalCategoryStruct.associator Q.as P.as R.as).hom ≫
            MonoidalCategoryStruct.tensorHom (CategoryTheory.inv (BraidedCategory.braiding P.as Q.as).hom) (𝟙 R.as)),
      Companion.IsTheta (((assocConjComp Q R P).comp ((braidConjComp P (Q ⊗ R)).comp (assocConjComp P Q R))).cast e)
        (((Companion.unit Q.as).tensor (braidConjComp P R)).comp
          ((assocConjComp Q P R).comp ((braidConjComp P Q).tensor (Companion.unit R.as))))
        (hexRRev P Q R).hom := by
  have hε₁ : Companion.IsTheta (((assocConjComp P Q R).comp (assocComp P Q R)).cast _) (Companion.unit _)
      (assocCounit P Q R).hom :=
    Companion.isTheta_hatCounitApp_hom (MonoidalDoubleCategory.associatorIso D₀) (P.as, Q.as, R.as)
  have hε₂ : Companion.IsTheta (((braidConjComp P (Q ⊗ R)).comp (braidComp P (Q ⊗ R))).cast _) (Companion.unit _)
      (braidCounit P (Q ⊗ R)).hom :=
    Companion.isTheta_hatCounitApp_hom (braidingTransIso D₀) (P.as, (Q ⊗ R).as)
  have hε₃ : Companion.IsTheta (((assocConjComp Q R P).comp (assocComp Q R P)).cast _) (Companion.unit _)
      (assocCounit Q R P).hom :=
    Companion.isTheta_hatCounitApp_hom (MonoidalDoubleCategory.associatorIso D₀) (Q.as, R.as, P.as)
  have hε := Companion.IsTheta.compCounit₂ _ _ hε₁ (Companion.IsTheta.compCounit₂ _ _ hε₂ hε₃)
  obtain ⟨e₁, hu₁⟩ := k3_wr P Q R
  have hu₂ : Companion.IsTheta (Companion.unit _) (((assocComp Q P R).comp (assocConjComp Q P R)).cast _)
      (assocUnit Q P R).hom :=
    Companion.isTheta_hatUnitApp_hom (MonoidalDoubleCategory.associatorIso D₀) (Q.as, P.as, R.as)
  obtain ⟨e₃, hu₃⟩ := k3_wl Q P R
  have hη := Companion.IsTheta.compUnit₂ _ _ hu₁ (Companion.IsTheta.compUnit₂ _ _ hu₂ hu₃)
  have hΓ : Companion.IsTheta ((hexRSrcStruct P Q R).cast (hexagon_forward_vert P.as Q.as R.as)) (hexRTgtStruct P Q R)
      (hexR P Q R).hom :=
    Companion.isTheta_theta_hom _ _
  have hFM := Companion.IsTheta.fullMate _ _ _ hε hη hΓ
  exact ⟨_, k3_comp _ _
    (k3_tgt _ _ (k3_nf (Companion.isTheta_associator_inv (assocConjComp Q R P) (braidConjComp P (Q ⊗ R))
      (assocConjComp P Q R))))
    (k3_comp _ _ hFM (Companion.isTheta_associator_hom _ _ _))⟩

/-- **The syllepsis against `R`** (node step 13; Shulman lines 1805-1816): both sides are `θ`'s between the syntactic
structures of `hexRSrc` and `hexRTgt`; `syllepsisMate` and `hexSRev` are `θ`'s by `lem_theta_conjoint_cells` (4);
equal by the uniqueness of `θ` (Lemma 3.8, `Companion.thetaHom_unique`; `lem_hat_coherence` (3)). Stage-3 route: node
`lem_hat_coherence`, componentwise — (i) `P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`;
(ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the source, with the modification property at a
general `M` — and node `lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`,
`hatCell_cast`, `Companion.thetaHom_cast_cast`, `eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no
inductive `HatExpressible`. Neither module is imported here; the prover adds the import. The text that follows is the
field of `SyllepticMonoidalBicategoryWeak` (node `def_sylleptic_monoidal_bicategory_weak`), with the fields of this
module in place of the class fields.
(2) The syllepsis against `R` (node (2); Stay lines 1956-2020): for all `X, Y, Z`,
  `R_{X,Y,Z} = (a_{X,Y,Z} ⊙ v_{X,Y⊗Z} ⊙ a_{Y,Z,X}) · S^•_{Y,Z,X} · ((v⁻¹_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ v⁻¹_{X,Z}))`
  as 2-cells `a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ⊙ a_{Y,Z,X} ⇒ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})`: Stay's hexagon
  `S^•` with `v` on its edge `b`, `v⁻¹ C` on its edge `bC` and `B v⁻¹` on its edge `Bb`, pasted to the
  boundary of `R`. -/
theorem syllepsis_hexR_H (X Y Z : Horizontal D₀) :
    (hexR X Y Z).hom =
      assoc X Y Z ◁ ((syllepsisMate X (Y ⊗ Z)).hom ▷ assoc Y Z X) ≫
        (hexSRev Y Z X).hom ≫
        (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫
        (braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom := by
  obtain ⟨e₁, hm₁⟩ := k3_mate X (Y ⊗ Z)
  obtain ⟨e₂, hrev⟩ := k3_hexSRev Y Z X
  obtain ⟨e₃, hm₂⟩ := k3_mate_inv X Y
  obtain ⟨e₄, hm₃⟩ := k3_mate_inv X Z
  have hL : Companion.IsTheta ((hexRSrcStruct X Y Z).cast (hexagon_forward_vert X.as Y.as Z.as)) (hexRTgtStruct X Y Z)
      (hexR X Y Z).hom :=
    Companion.isTheta_theta_hom _ _
  exact hL.eq (k3_comp _ _ (k3_hcomp _ _ (k3_id (assocComp X Y Z)) (k3_hcomp _ _ hm₁ (k3_id (assocComp Y Z X))))
    (k3_comp _ _ hrev
      (k3_comp _ _
        (k3_hcomp _ _ (k3_tensor _ _ hm₂ (k3_id (Companion.unit Z.as)))
          (k3_id ((assocComp Y X Z).comp ((Companion.unit Y.as).tensor (braidConjComp Z X)))))
        (k3_hcomp _ _ (k3_id ((braidComp X Y).tensor (Companion.unit Z.as)))
          (k3_hcomp _ _ (k3_id (assocComp Y X Z)) (k3_tensor _ _ (k3_id (Companion.unit Y.as)) hm₃))))))

/-- **The syllepsis against `S`** (node step 13): as `syllepsis_hexR_H`. Stage-3 route: node `lem_hat_coherence`,
componentwise — (i) `P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom
((syn P₁ A).cast h_A) (syn P₂ A)`, the cast on the source, with the modification property at a general `M` — and node
`lem_hat_cell_kit` (`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`,
`Companion.thetaHom_cast_cast`, `eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive
`HatExpressible`. Neither module is imported here; the prover adds the import. The text that follows is the field of
`SyllepticMonoidalBicategoryWeak` (node `def_sylleptic_monoidal_bicategory_weak`), with the fields of this module in
place of the class fields.
(3) The syllepsis against `S` (node (3); Stay lines 2021-2085): for all `X, Y, Z`,
  `S_{X,Y,Z} = (a^•_{X,Y,Z} ⊙ v_{X⊗Y,Z} ⊙ a^•_{Z,X,Y}) · R^•_{Z,X,Y} · ((X ⊗ v⁻¹_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (v⁻¹_{X,Z} ⊗ Y))`
  as 2-cells `a^•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a^•_{Z,X,Y} ⇒ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)`: Stay's
  hexagon `R^•` with `v` on its edge `b`, `A v⁻¹` on its edge `Ab` and `v⁻¹ B` on its edge `bB` (Stay's
  figure labels that edge `Bb`, a slip), pasted to the boundary of `S`. -/
theorem syllepsis_hexS_H (X Y Z : Horizontal D₀) :
    (hexS X Y Z).hom =
      assocInv X Y Z ◁ ((syllepsisMate (X ⊗ Y) Z).hom ▷ assocInv Z X Y) ≫
        (hexRRev Z X Y).hom ≫
        (tensorLeftIso₁₁ X (syllepsisMate Y Z).symm).hom ▷
          (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ≫
        (𝟙 X ⊗ₘ braid Y Z) ◁ assocInv X Z Y ◁ (tensorRightIso₁₁ (syllepsisMate X Z).symm Y).hom := by
  obtain ⟨e₁, hm₁⟩ := k3_mate (X ⊗ Y) Z
  obtain ⟨e₂, hrev⟩ := k3_hexRRev Z X Y
  obtain ⟨e₃, hm₂⟩ := k3_mate_inv Y Z
  obtain ⟨e₄, hm₃⟩ := k3_mate_inv X Z
  have hL : Companion.IsTheta ((hexSSrcStruct X Y Z).cast (hexagon_reverse_vert X.as Y.as Z.as)) (hexSTgtStruct X Y Z)
      (hexS X Y Z).hom :=
    Companion.isTheta_theta_hom _ _
  exact hL.eq (k3_comp _ _ (k3_hcomp _ _ (k3_id (assocConjComp X Y Z)) (k3_hcomp _ _ hm₁ (k3_id (assocConjComp Z X Y))))
    (k3_comp _ _ hrev
      (k3_comp _ _
        (k3_hcomp _ _ (k3_tensor _ _ (k3_id (Companion.unit X.as)) hm₂)
          (k3_id ((assocConjComp X Z Y).comp ((braidConjComp Z X).tensor (Companion.unit Y.as)))))
        (k3_hcomp _ _ (k3_id ((Companion.unit X.as).tensor (braidComp Y Z)))
          (k3_hcomp _ _ (k3_id (assocConjComp X Z Y)) (k3_tensor _ _ hm₃ (k3_id (Companion.unit Y.as))))))))

/-- **Shulman, Theorem 5.1, third clause, the sylleptic part** (proof lines 1795-1816): `H(D)` is a sylleptic monoidal
bicategory in the fully weak sense (`Cattrace.SyllepticMonoidalBicategoryWeak`). -/
@[reducible] noncomputable def syllepticMonoidalBicategoryWeak : SyllepticMonoidalBicategoryWeak (Horizontal D₀) where
  toSyllepticMonoidalBicategoryStructWeak := syllepticMonoidalBicategoryStructWeak
  syllepsis_hexR := syllepsis_hexR_H
  syllepsis_hexS := syllepsis_hexS_H

attribute [local instance] syllepticMonoidalBicategoryWeak

/-! The symmetry axiom (node step 14; Shulman lines 1817-1822, "for `H(D)` to be symmetric, the syllepsis must satisfy
one additional axiom, given on [McCrudden, p91]. This follows automatically for the same reasons as before"): a named
`sorry`, by `lem_hat_coherence` (3): both sides are `θ`'s from the syntactic structure of `(ŝ_{X,Y} ⊙ ŝ_{Y,X}) ⊙ ŝ_{X,Y}` to
the chosen `ŝ_{X,Y}`, companions of `s_{X,Y} = (s_{X,Y} ∘ s_{Y,X}) ∘ s_{X,Y}`; the unitors of `H(D)` are `θ`'s by Lemma 3.15
and the associator by `lem_theta_assoc` (A). -/

/-- **The symmetry axiom** (node step 14; Shulman lines 1817-1822): both sides are `θ`'s from the syntactic structure of
`(ŝ_{X,Y} ⊙ ŝ_{Y,X}) ⊙ ŝ_{X,Y}` to the chosen `ŝ_{X,Y}`, companions of `s_{X,Y} = (s_{X,Y} ∘ s_{Y,X}) ∘ s_{X,Y}` (the
unitors by Lemma 3.15, the associator by `lem_theta_assoc` (A)); equal by the uniqueness of `θ` (Lemma 3.8,
`Companion.thetaHom_unique`; `lem_hat_coherence` (3)). Stage-3 route: node `lem_hat_coherence`, componentwise — (i)
`P_A = (syn P A).hat` and the cell of `P` at `M` is `hatCell p (syn P) M`; (ii) `Θ_A = thetaHom ((syn P₁ A).cast h_A)
(syn P₂ A)`, the cast on the source, with the modification property at a general `M` — and node `lem_hat_cell_kit`
(`Cattrace/DoubleCategory/HatCellKit.lean`: `hatCell_id_unit`, `hatCell_cast`, `Companion.thetaHom_cast_cast`,
`eqToHom_hat_app`, `Companion.cast_cast`/`cast_rfl`; G3 proves it); no inductive `HatExpressible`. Neither module is
imported here; the prover adds the import. The text that follows is the field of `SymmetricMonoidalBicategoryWeak`
(node `def_symmetric_monoidal_bicategory_weak`), with the fields of this module in place of the class fields.
Stay's symmetry axiom (lines 2088-2126; the paper's "equation relating ν applied to A ⊗ B and
  B ⊗ A", line 1078): for all `X, Y`,
  `(ν_{X,Y} ⊙ b_{X,Y}) · λ°_{b_{X,Y}} = α_{b_{X,Y}, b_{Y,X}, b_{X,Y}} · (b_{X,Y} ⊙ ν_{Y,X}) · ρ°_{b_{X,Y}}`
  as 2-cells `(b_{X,Y} ⊙ b_{Y,X}) ⊙ b_{X,Y} ⇒ b_{X,Y}`: the syllepsis `ν_{X,Y}` whiskered on the right by
  `b_{X,Y}` then the left unitor (Stay's left pasting, diagonal `1_{AB}`) equals, after the associator,
  `ν_{Y,X}` whiskered on the left by `b_{X,Y}` then the right unitor (Stay's right pasting, diagonal
  `1_{BA}`). -/
theorem syllepsis_symmetry_H (X Y : Horizontal D₀) :
    (syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom =
      (α_ (braid X Y) (braid Y X) (braid X Y)).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫
        (ρ_ (braid X Y)).hom := by
  have hν : Companion.IsTheta ((syllepsisSrcStruct X Y).cast (SymmetricCategory.symmetry X.as Y.as))
      (Companion.unit (MonoidalCategoryStruct.tensorObj X.as Y.as)) (syllepsis X Y).hom :=
    Companion.isTheta_theta_hom _ _
  have hν' : Companion.IsTheta ((syllepsisSrcStruct Y X).cast (SymmetricCategory.symmetry Y.as X.as))
      (Companion.unit (MonoidalCategoryStruct.tensorObj Y.as X.as)) (syllepsis Y X).hom :=
    Companion.isTheta_theta_hom _ _
  exact Companion.IsTheta.eq
    (k3_comp _ _ (k3_hcomp _ _ hν (k3_id (braidComp X Y))) (Companion.isTheta_leftUnitor_hom (braidComp X Y)))
    (k3_comp _ _ (Companion.isTheta_associator_hom (braidComp X Y) (braidComp Y X) (braidComp X Y))
      (k3_comp _ _ (k3_hcomp _ _ (k3_id (braidComp X Y)) hν') (Companion.isTheta_rightUnitor_hom (braidComp X Y))))
end Braided

end Construction

section Main

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [SymmetricCategory D₀] [DoubleCategory.{w, v'} D₀]
  [MonoidalDoubleCategory.{w, v'} D₀] [SymmetricMonoidalDoubleCategory.{w, v'} D₀] [Fibrant.{w, v', v, u} D₀]

/-- **Shulman, Theorem 5.1** (`smbicat.tex` lines 1654-1658): the horizontal bicategory of a fibrant symmetric monoidal
double category is a symmetric monoidal bicategory in the fully weak sense, with the data (i)-(v) of the module docstring
and the axioms `pentagonatorH_naturality`, …, `syllepsis_symmetry_H`. **The one registered instance** (design point 3;
G1's class owner, 2026-11-13): its `where` names the seven reducible layers of `section Construction` as its parents.
Every lower-class goal on `Horizontal D₀` — `MonoidalBicategoryStruct` (behind `⊗`), `MonoidalBicategoryWeak`, the
braided and sylleptic layers — resolves through the projections of this constant, one spelling. -/
noncomputable instance symmetricMonoidalBicategoryWeak : SymmetricMonoidalBicategoryWeak (Horizontal D₀) where
  toSyllepticMonoidalBicategoryWeak := syllepticMonoidalBicategoryWeak
  syllepsis_symmetry := syllepsis_symmetry_H

/-! ### The structure read back in `D` (`rfl` lemmas)

Stated under the registered instance (after `end Construction`), so that their left sides carry the spelling every user
sees: the instance arguments are the projections of `symmetricMonoidalBicategoryWeak`, and the `rfl`s unfold them through
the seven reducible layers. Each is also a check of the design's definitional claims, to be run first by the stater: a
failure means the corresponding `HEq.rfl` of the construction does not elaborate either. -/

/-- `(X ⊗ Y).as = X.as ⊗ Y.as`. -/
theorem tensorObj_as (X Y : Horizontal D₀) :
    (X ⊗ Y).as = MonoidalCategoryStruct.tensorObj X.as Y.as := rfl

/-- `f ⊗ₘ g` of `H(D)` is the tensor `f ⊗ₕ g` of horizontal 1-cells of `D`. -/
theorem tensorHom_eq {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = MonoidalDoubleCategory.tensorHor f g := rfl

/-- The tensorator `χ = tensorH.mapComp` is `x⁻¹` up to the identity constraint of `ofProd` (LEAN SHAPE): the
model property `Horizontal.map_tensorFunctor_ofProd_mapComp_hom` of `lem_theta_tensorator`, whose pseudofunctor
`tensorFun (Horizontal D₀)` is by unfolding. -/
theorem tensorH_mapComp_hom {X X' X'' Y Y' Y'' : Horizontal D₀} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') :
    ((tensorFun (Horizontal D₀)).mapComp (f ×ₘ g) (f' ×ₘ g')).hom =
      (MonoidalDoubleCategory.interchange f g f' g').inv :=
  map_tensorFunctor_ofProd_mapComp_hom f f' g g'

/-- `assoc X Y Z = â_{X,Y,Z}` (node (ii)). -/
theorem assoc_eq (X Y Z : Horizontal D₀) : assoc X Y Z = (assocComp X Y Z).hat := rfl

/-- `a^•_{X,Y,Z} = ǎ_{X,Y,Z}`, the chosen conjoint (node (ii), `lem_theta_conjoint_cells` (1)). -/
theorem assocInv_eq (X Y Z : Horizontal D₀) : assocInv X Y Z = (assocConjComp X Y Z).hat := rfl

/-- `L_X = L̂_X`, `R_X = R̂_X`. -/
theorem lunit_eq (X : Horizontal D₀) : lunit X = (lunitComp X).hat := rfl
theorem runit_eq (X : Horizontal D₀) : runit X = (runitComp X).hat := rfl
theorem lunitInv_eq (X : Horizontal D₀) : lunitInv X = (lunitConjComp X).hat := rfl
theorem runitInv_eq (X : Horizontal D₀) : runitInv X = (runitConjComp X).hat := rfl

/-- The naturality 2-cell of `a` at `(f, g, h)` is the hat cell of Theorem 4.6 (i) at the chosen companions
(`Transformation.hat_naturality_hom`); at companion 1-cells it is a `θ` by Lemma 4.10
(`HatNaturality.hat_naturality_hom_eq_theta`). -/
theorem assocNat_hom {X X' Y Y' Z Z' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat f g h).hom =
      (associatorTrans D₀).hatCell (fun A => Fibrant.companion ((associatorTrans D₀).app A))
        (A := (X.as, Y.as, Z.as)) (B := (X'.as, Y'.as, Z'.as)) (f, g, h) := rfl

/-- The unit of the adjoint equivalence `â ⊣ ǎ` at `(X, Y, Z)` is Lemma 3.21's (`Companion.adjEquiv`), whose `hom` is
`θ_{U, â ⊙ ǎ}` (`Companion.adjUnit_eq_theta`; node `lem_theta_conjoint_cells` (2)). -/
theorem assocUnit_eq (X Y Z : Horizontal D₀) :
    assocUnit X Y Z =
      (Companion.adjEquiv (appIso (MonoidalDoubleCategory.associatorIso D₀) (X.as, Y.as, Z.as)) (assocComp X Y Z)
        (Fibrant.conjoint _)).unit := rfl

theorem assocCounit_eq (X Y Z : Horizontal D₀) :
    assocCounit X Y Z =
      (Companion.adjEquiv (appIso (MonoidalDoubleCategory.associatorIso D₀) (X.as, Y.as, Z.as)) (assocComp X Y Z)
        (Fibrant.conjoint _)).counit := rfl

/-- `b_{X,Y} = ŝ_{X,Y}` (node (iv)). -/
theorem braid_eq (X Y : Horizontal D₀) : braid X Y = (braidComp X Y).hat := rfl

/-- `b^•_{X,Y} = š_{X,Y}`, the chosen conjoint. -/
theorem braidInv_eq (X Y : Horizontal D₀) : braidInv X Y = (braidConjComp X Y).hat := rfl

/-- The naturality 2-cell of `b` at `(f, g)` is the hat cell of Theorem 4.6 (i) at the chosen companions. -/
theorem braidNat_hom {X X' Y Y' : Horizontal D₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidNat f g).hom =
      (braidingTrans D₀).hatCell (fun A => Fibrant.companion ((braidingTrans D₀).app A))
        (A := (X.as, Y.as)) (B := (X'.as, Y'.as)) (f, g) := rfl

/-- `ν_{X,Y}` is the syllepsis of the structure (`SyllepticMonoidalBicategory.syllepsis`). -/
theorem syllepsis_eq (X Y : Horizontal D₀) : syllepsis X Y = syllepsisH X Y := rfl

end Main

end

end DoubleCategory.Horizontal

end Cattrace
