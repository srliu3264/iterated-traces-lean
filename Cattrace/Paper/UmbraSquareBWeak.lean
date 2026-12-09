import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Paper.UmbraSquareBWeak.Theta
import Cattrace.Paper.UmbraSquareBWeak.RightBridgeClosed
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeProof

/-!
# The umbra axiom `eq:big_square` of Theorem 6.18 over a WEAK symmetric monoidal bicategory

DAG node `lem_umbra_square_B_weak` (G4): the weak twin (`dag/README.md`, the `_weak` rule for the two targets of 2026-11-11;
the maintainer's ruling of 2026-11-12 19:0xZ: a node whose proof is a cast erasure gets a `_weak` twin) of `lem_umbra_square_B`
(`UmbraOfSymmetricMonoidal.big_square`, `Cattrace.Paper.UmbraOfSymmetricMonoidalData`), the same statement over a symmetric
monoidal bicategory in the FULLY WEAK sense of Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`, node
`def_symmetric_monoidal_bicategory_weak`; Stay's definitions as the paper recalls them, `literature/stay-compact-closed-bicategories/src/ccb.tex`;
the human's direction of 2026-11-11, `SETUP.md`), with every 0-cell 2-dualizable in the weak sense (`Cattrace.TwoDualizableDataWeak`,
node `def_2_dualizable_weak`, condition (3) of Definition 6.16 with the right duals `C*`, `E*` and their dual-pair 2-cells as data).

Source: J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems* (arXiv:1908.07497;
`literature/iterated_traces-src/iterated_traces.tex`): the umbra axiom `eq:big_square` of Definition 5.3 (`defn:umbra`, line 912;
the square at line 931, PDF equation (5.4)); the proof of Theorem 6.18 (`thm:monoidal_to_umbra`, line 1214), the big-square step,
lines 1270-1275: "In a monoidal bicategory the composite in Figure 7.1 [`fig:symmetric_shadow`, line 1282], called the 3-fold twisting
map, switches the order of the 1-cells as in `eq:big_square` but treats them all more symmetrically. We verify the large diagram in the
definition of an umbra commutes by showing the composites agree with the 3-fold twisting map. One of these comparison is in Figure 7.2
[`fig:compare_3_shadows`, line 1286; `II-comparing_sided_trace_to_symmetric.tex`: 24 nodes, 42 arrows, 19 regions]. The small regions
commute by naturality. All but one are immediate. The remaining square commutes by Figure 6.25 [`fig:dual_triangle_compare`, line 1240].
The comparison of the 3-fold twisting map and the other composite in `eq:big_square` is similar." Read with the fully weak Definitions
6.3 (line 963) and 6.10 (line 1052), as `GOAL.md`'s row "Theorem 1.1, weak form" requires.

## The statement

For `data A : TwoDualizableDataWeak A` chosen for every 0-cell `A` and `M, N, P ∈ B(A, A)`, the two columns of `eq:big_square` agree
as maps `⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨P ⊙ (N ⊙ M)⟩⟩` in `T = B(I, I)`:

* the left column `κ_csh^{(M ⊙ N, P)} ; (θ_{M,N} ⊗ id_{⟨⟨P⟩⟩}) ; γ ; λ_esh^{(P, N ⊙ M)}`,
* the right column `⟨⟨a_B⟩ ; κ_csh^{(M, N ⊙ P)} ; (id_{⟨M⟩} ⊗ θ'_{N,P}) ; γ ; λ_esh^{(P ⊙ N, M)} ; ⟨a_B⟩⟩`,

where `⟨−⟩ = PenumbraFunctorsB.sh data`, `⟨⟨−⟩⟩ = PenumbraFunctorsB.dsh data`, `⟨⟨−⟩ = csh`, `⟨−⟩⟩ = esh` are the four penumbra functors
(`def_penumbra_functors_B`, Figure 6.26 (A)-(D)), `κ_csh`, `λ_esh` the structure maps of `def_penumbra_maps_B` (Figure 6.26 (E)-(L)),
`θ = theta_weak data` the shadow isomorphism of `⟨−⟩` (Proposition 6.11 in weak form, `prop_shadow_weak`: `ShadowDatum.thetaLower` at the
lower data `(data A).toOneDualizableData.toShadowDatum = (A*, C, E, △_A, △_{A*})`, node `def_shadow_isomorphism_either_side_lower`),
`θ' = thetaDsh_weak data` the shadow isomorphism of `⟨⟨−⟩⟩` (`lem_dual_shadow_weak`: `ShadowDatum.thetaUpper` at the upper data
`(data A).upperShadowDatum = (A*, E*, C*, △*_A, △*_{A*})` of `def_triangle_star`, node `def_shadow_isomorphism_either_side_upper`), and
`γ = β_` the symmetry of `T` (`Cattrace.EndMonoidal.unitEndSymmetricCategoryWeak`, node `def_unit_endomorphism_category_weak`). It is the
field `Umbra.big_square` of `Cattrace.Umbra` (Definition 5.3, condition (2)) for the weak umbra of `thm_monoidal_to_umbra_weak`
(`Cattrace.Paper.MonoidalToUmbraWeak`), and conjunct (31) of `Cattrace.umbraOfSymmetricMonoidal` (`Cattrace.Targets.MonoidalToUmbra`,
lines 207-214) with the weak names: the text is the quasistrict `big_square` with `theta`, `thetaDsh` replaced by `theta_weak`,
`thetaDsh_weak` and the class read weakly.

Every structure cell that is a cast in the quasistrict module is a GENUINE cell here (`coord/changes/quasistrict.md`): the associators
and unitors of `⊗` (`a`, `L`, `R`) and of `⊙`, the modifications `π, λ, μ, ρ`, the unit constraint `ι`, the tensorator `χ` at a
component of the braiding, the hexagon modifications `R, S`, the syllepsis `ν` (so `b_{X,Y} ⊙ b_{Y,X}` is not `U_{X ⊗ Y}`), and
`b_{(f,g)}` when `f` or `g` is an identity. They sit inside the words of `κ_csh`, `λ_esh`, `θ`, `θ'` in the places the quasistrict
modules fixed (`PenumbraMapsB`, `ShadowIsomorphism`, `ShadowIsomorphismUpper`: written over the structure's data with no normalization
field, generalized in place by G2's Defs/re-bind set); the statement's text does not change, its meaning does.

## Why `theta_weak` and `thetaDsh_weak` live here

The quasistrict abbrevs `UmbraOfSymmetricMonoidal.theta` / `thetaDsh` are declared in the module of `lem_umbra_square_B`
(`Cattrace.Paper.UmbraOfSymmetricMonoidalData`), bound over the quasistrict class and importing the cast route
(`Left/RightCompositeEqThreeFoldTwisting`), so they do not exist over the weak class; no landed weak module declares a twin. The twins
are declared here, in the module of the weak big square, with the same ascribed types (the hom-objects written over
`PenumbraFunctorsB.sh/dsh data`, which are `shadowFunctor` of the respective data by `rfl`: `TwoDualizableData.sh_eq_shadowFunctor`,
`dsh_eq_upper_shadowFunctor`), so that `Cattrace.Paper.MonoidalToUmbraWeak` states the thirty-one conjuncts verbatim with the weak names.
They are the `θ` of `TwoDualizableData.shShadowStructure_weak data` and `dshShadowStructure_weak data` (`Cattrace.Paper.DualShadowWeak`,
`shShadowStructure_weak_θ`, `dshShadowStructure_weak_θ`, both `rfl`).

## Proof (DAG node `lem_umbra_square_B_weak`, four steps; a direct comparison of the two columns through their normal forms)

The quasistrict proof (`big_square`: two rewrites with `leftComposite_eq_threeFoldTwistingMap` and `rightComposite_eq_threeFoldTwistingMap`)
is a CAST ERASURE and does not transfer. The paper compares each column of `eq:big_square` with the 3-fold twisting map `τ`; the weak proof
does not pass through `τ`. It brings both columns to normal forms on one loop of events — the insertion of the two triangles, one
rearrangement of the events (the lower one for the left column, the upper one for the right column), the cancellations and the symmetry
`γ_T` of `T` — and proves that the two normal forms are the same 2-cell. Every step is a naturality, modification or axiom fact of the
weak symmetric monoidal structure (Stay's axioms); no coherence theorem is cited, and no triangle 2-cell occurs in the comparison of the
two normal forms.

1. *The left bridge.* `TwoDualizableData.leftBridge d M N P : LeftBridge d M N P` (`Cattrace.Paper.UmbraSquareBWeak.LeftBridgeClosed`): the left column
   `κ_csh ; (θ ⊗ id) ; γ_T ; λ_esh` is the insertion of the two triangles into the loop followed by the left normal form.
2. *The right bridge.* `TwoDualizableData.rightBridge d M N P : RightBridge d M N P` (`Cattrace.Paper.UmbraSquareBWeak.RightBridgeClosed`): the right column
   `⟨⟨a⟩ ; κ_csh ; (id ⊙ θ') ; γ_T ; λ_esh ; ⟨a⟩⟩`, with the associators of `B(A, A)` at its ends, is the same insertion, a re-bracketing
   and the right normal form.
3. *The normal forms agree.* `TwoDualizableData.normalFormsAgree d M N P : NormalFormsAgree d M N P` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeProof`;
   the proposition is stated in `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`): the re-bracketing followed by the right normal form and the associator is
   the left normal form. The module docstring of the proof lists the five propositions it is derived from and the theorems that prove them.
4. *Conclusion.* `bigSquare_weak_of_normalFormsAgree data M N P` (`Cattrace.Paper.UmbraSquareBWeak.RightBridgeClosed`) is the text of `big_square_weak` from
   step 3 at `d = data A`: it supplies the two bridges of steps 1 and 2 to `TwoDualizableData.bigSquare_of_bridges`
   (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`), which closes the square by the functoriality of `⟨⟨−⟩⟩` and the associativity of composition (the abbrevs
   `theta_weak`, `thetaDsh_weak` of `Cattrace.Paper.UmbraSquareBWeak.Theta` are the words in which the bridges are stated). In Lean
   `bigSquare_weak_of_normalFormsAgree data M N P (TwoDualizableData.normalFormsAgree (data A) M N P)`.

The two composite twins `leftComposite_eq_threeFoldTwistingMap_weak`, `rightComposite_eq_threeFoldTwistingMap_weak`
(`Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak`, `Cattrace.Paper.RightCompositeEqThreeFoldTwistingWeak`) are NO LONGER USED by this
proof: they stay stated, as nodes of their own, and `big_square_weak` depends on no axiom beyond `propext`, `Classical.choice`,
`Quot.sound`. [The composite of the two twins that stood here before: G4 hand C1, 2026-11-15T00:29Z.]

## Imports

The modules whose declarations the text names: `PenumbraFunctorsB` (the four functors of the statement), `PenumbraMapsB` (`kappa_csh`,
`lambda_esh`), `TwoDualizableWeak` (`TwoDualizableDataWeak`), `UnitEndomorphismCategoryWeak` (the symmetry of `T` behind `β_`),
`Cattrace.Paper.UmbraSquareBWeak.Theta` (the abbrevs `theta_weak`, `thetaDsh_weak`), and the modules of the proof,
`Cattrace.Paper.UmbraSquareBWeak.RightBridgeClosed` (`bigSquare_weak_of_normalFormsAgree`) and `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeProof`
(`normalFormsAgree`). NOT imported: the cast route (`UmbraOfSymmetricMonoidalData`, `Left/RightCompositeEqThreeFoldTwisting`,
`ThreeFoldTwistingMap`), and the two composite twins' modules (`LeftCompositeEqThreeFoldTwistingWeak`,
`RightCompositeEqThreeFoldTwistingWeak`): this proof does not use them.

Conventions: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `I = unitObj B`; the product of `T = B(I, I)` is `≫`, its
whiskerings, associator and unitors those of `B` (`Cattrace.EndMonoidal.endMonoidalCategory`, by `rfl`), its symmetry `(β_ X Y).hom`
(`unitEndSymmetricCategoryWeak`); the monoidal operations of `T` are written by name (`MonoidalCategoryStruct.whiskerLeft`, ...) in the
statement, to keep clear of the `⊗` of 0-cells and of the bicategory's `◁`, `▷`, exactly as the quasistrict module writes them.
`TwoDualizableDataWeak A` is `TwoDualizableData A` by definition (`Cattrace.Bicategory.Monoidal.TwoDualizableWeak`).
-/

universe w v u

open CategoryTheory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal

namespace Cattrace

open MonoidalBicategory

namespace UmbraOfSymmetricMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- **The umbra axiom `eq:big_square` for the penumbra of Theorem 6.18 over a WEAK symmetric monoidal bicategory** (Definition 5.3,
condition (2), lines 918-932; DAG node `lem_umbra_square_B_weak`, the weak twin of `lem_umbra_square_B`; the field `Umbra.big_square` of
`Cattrace.Umbra` in the shape of that field, with the monoidal operations of `T = B(I, I)` by name): for `M, N, P ∈ B(A, A)`, the left column
`κ_csh^{(M ⊙ N, P)} ; (θ_{M,N} ⊗ id_{⟨⟨P⟩⟩}) ; γ ; λ_esh^{(P, N ⊙ M)}` and the right column
`⟨⟨a_B⟩ ; κ_csh^{(M, N ⊙ P)} ; (id_{⟨M⟩} ⊗ θ'_{N,P}) ; γ ; λ_esh^{(P ⊙ N, M)} ; ⟨a_B⟩⟩` agree as maps `⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨P ⊙ (N ⊙ M)⟩⟩`,
where `θ = theta_weak data` is the shadow isomorphism of `⟨−⟩`, `θ' = thetaDsh_weak data` that of `⟨⟨−⟩⟩` and `γ = β_` the symmetry of `T`
(`Cattrace.EndMonoidal.unitEndSymmetricCategoryWeak`). Every structure cell of Definitions 6.3 and 6.10 inside these words is genuine.

**Source.** Campbell–Ponto, `iterated_traces.tex`: `eq:big_square` (line 931); the proof of Theorem 6.18, lines 1270-1275 (both columns
equal the 3-fold twisting map `τ` of Figure 7.1, `fig:symmetric_shadow`; "the small regions commute by naturality, all but one are immediate,
the remaining square commutes by Figure 6.25", `fig:dual_triangle_compare`; the other column "is similar"), Figure 7.2 (`fig:compare_3_shadows`,
line 1286, 19 regions) for the left column.

**Proof** (the node's four steps; the module docstring has them in full): (1) the left column is the insertion of the two triangles into the
loop followed by the left normal form, `TwoDualizableData.leftBridge`; (2) the right column, with the associators of `B(A, A)` at its ends,
is the same insertion, a re-bracketing and the right normal form, `TwoDualizableData.rightBridge`; (3) the two normal forms agree,
`TwoDualizableData.normalFormsAgree`; (4) `bigSquare_weak_of_normalFormsAgree` assembles the three by the functoriality of `⟨⟨−⟩⟩`. The
proof does not pass through the 3-fold twisting map and no longer uses the two composite twins; the quasistrict route (the slot engine,
the straightening cores) is a cast erasure and is not reused (`SETUP.md` direction 3). -/
theorem big_square_weak {A : B} (M N P : A ⟶ A) :
    PenumbraMapsB.kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (theta_weak data M N).hom ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) =
      (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M) (thetaDsh_weak data N P).hom ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom := by
  exact bigSquare_weak_of_normalFormsAgree data M N P (TwoDualizableData.normalFormsAgree (data A) M N P)

end UmbraOfSymmetricMonoidal

end Cattrace
