import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Paper.ShadowUpperTransport

/-!
# The shadow isomorphism `θ` of Proposition 6.11, upper side

DAG node `def_shadow_isomorphism_either_side_upper` (G1; the upper half of
`def_shadow_isomorphism_either_side`, split by side on the maintainer's ruling). Campbell–Ponto, *Iterated
traces in 2-categories and Lefschetz theorems*, proof of Proposition 6.11,
`literature/iterated_traces-src/iterated_traces.tex` line 1107 ("The shadow isomorphism is defined in Figure
`fig:shadow_isomorphism`") and Figure `fig:shadow_isomorphism` (`II-shadow_isomorphism.tex`; PDF Figure
6.13, p. 21), the left column `Z2 →△ Z3 ↔γ Y3 →△⁻¹ X5`, read for data of the upper side (the mirror image
of the figure in the direction of `⊗`: the dualizability data `(A', C'_A, E'_A, △_A)` with
`C'_A ∈ B(I, A' ⊗ A)`, `E'_A ∈ B(A ⊗ A', I)`, triangle 1-cell
`T_A = R_A⁻¹ ⊙ (U_A ⊗ C'_A) ⊙ a⁻¹ ⊙ (E'_A ⊗ U_A) ⊙ L_A`, upper shadow functor
`Sh_A(M) = C'_A ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'_A`, `Cattrace.Paper.ShadowEitherSide`). It is the shadow
isomorphism of the paper's "second shadow" `⟨⟨−⟩⟩` of Theorem 6.18 (`lem_dual_shadow`), the upper datum
being `(A*, E*, C*, △*_A)` of `def_triangle_star`.

## The definition

For upper data `dR : ShadowDatum .upper R`, `dS : ShadowDatum .upper S` and 1-cells `M : R → S`,
`N : S → R`, the upper shadow isomorphism `θ^{up}_{M,N} : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)` is the composite of
three invertible 2-cells of `B(I, I)`, the same three as on the lower side with the upper rearrangement in
the middle:

* (θ1) `Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) : Sh_R(M ⊙ N) ⇒ Sh_R(M ⊙ (T_S ⊙ N))`, the insertion of the triangle
  of `S` between `M` and `N` (`Z2 → Z3`): `thetaInsert dR dS M N`, side-generic
  (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`);
* (θ2) the upper rearrangement `γ^{up}_{M,N} : Sh_R(M ⊙ (T_S ⊙ N)) ⇒ Sh_S(N ⊙ (T_R ⊙ M))` of
  `def_shadow_rearrangement_either_side_upper` (`Z3 ↔ Y3`): `gammaUpper dR dS M N` of
  `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`, which is the mirror rearrangement `γ°` on the
  mirror functors `Sh°` conjugated by the transport `β : Sh° ≅ Sh` of `Cattrace.Paper.ShadowUpperTransport`
  (`gammaUpper_eq`): `β_{M ⊙ (T_S ⊙ N)}⁻¹ ; γ°_{M,N} ; β_{N ⊙ (T_R ⊙ M)}`;
* (θ3) `Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) : Sh_S(N ⊙ (T_R ⊙ M)) ⇒ Sh_S(N ⊙ M)`, the removal of the triangle of
  `R` (`Y3 → X5`): `thetaRemove dR dS M N`, side-generic.

`thetaUpper dR dS M N := thetaInsert ≪≫ gammaUpper ≪≫ thetaRemove`, the mirror of `thetaLower` with
`gammaUpper` for `gammaLower`; invertible because each factor is. The node's second form
`θ^{up} = β_{M ⊙ N}⁻¹ ; θ°_{M,N} ; β_{N ⊙ M}` (the mirror isomorphism `θ°` on `Sh°` conjugated by `β`)
follows from `gammaUpper_eq` and the naturality of `β` (`shadowTransportIso_naturality`) and is left to
the lemma that compares the two (not stated here: the node defines `θ^{up}` as the composite above).

The layout mirrors `Cattrace.Bicategory.Monoidal.ShadowIsomorphism` exactly: `thetaUpper`, `thetaUpper_eq`,
`thetaUpper_hom`, `thetaUpper_inv`, all `rfl` except the last (one reassociation). Composition is
diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `λ_` is the left unitor `l°` of `B` for `⊙`; only the
triangle 2-cell `△` on `U_A` of each datum is used. Bracketing: `Sh_R(M ⊙ N) = (shadowFunctor dR).obj (M ≫ N)`
and `Sh_R(M ⊙ (T_S ⊙ N)) = (shadowFunctor dR).obj (M ≫ (dS.T ≫ N))`, right-bracketed, as `gammaUpper`
states them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

section ThetaUpper

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The shadow isomorphism `θ^{up}_{M,N} : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)` of Proposition 6.11, upper side (DAG
node `def_shadow_isomorphism_either_side_upper`, DEFINITION; proof of Proposition 6.11, line 1107, and
Figure 6.13 read for the upper side, left column `Z2 →△ Z3 ↔γ Y3 →△⁻¹ X5`):
`θ^{up}_{M,N} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ^{up}_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`, the composite
of (θ1) `thetaInsert dR dS M N`, (θ2) the upper rearrangement `gammaUpper dR dS M N` (the mirror
rearrangement conjugated by the transport `β`) and (θ3) `thetaRemove dR dS M N`. It is the shadow
isomorphism of the second shadow `⟨⟨−⟩⟩` of Theorem 6.18 (`lem_dual_shadow`). -/
def thetaUpper : (shadowFunctor dR).obj (M ≫ N) ≅ (shadowFunctor dS).obj (N ≫ M) :=
  thetaInsert dR dS M N ≪≫ gammaUpper dR dS M N ≪≫ thetaRemove dR dS M N

/-- `θ^{up}` is the composite `(θ1) ; γ^{up} ; (θ3)`, by definition. -/
theorem thetaUpper_eq :
    thetaUpper dR dS M N = thetaInsert dR dS M N ≪≫ gammaUpper dR dS M N ≪≫ thetaRemove dR dS M N := rfl

/-- The 2-cell `θ^{up}_{M,N} : Sh_R(M ⊙ N) ⇒ Sh_S(N ⊙ M)` as the paper's composite
`Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ^{up}_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`. -/
@[simp] theorem thetaUpper_hom :
    (thetaUpper dR dS M N).hom =
      (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫ (gammaUpper dR dS M N).hom ≫
        (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) := rfl

/-- The inverse 2-cell `(θ^{up}_{M,N})⁻¹ : Sh_S(N ⊙ M) ⇒ Sh_R(M ⊙ N)`:
`Sh_S(N ◁ (l°_M⁻¹ ; (△_R ▷ M))) ; (γ^{up}_{M,N})⁻¹ ; Sh_R(M ◁ ((△_S⁻¹ ▷ N) ; l°_N))`. -/
@[simp] theorem thetaUpper_inv :
    (thetaUpper dR dS M N).inv =
      (shadowFunctor dS).map (N ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M)) ≫ (gammaUpper dR dS M N).inv ≫
        (shadowFunctor dR).map (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom)) := by
  simp only [thetaUpper, Iso.trans_inv, thetaRemove_inv, thetaInsert_inv, Category.assoc]

/-- `θ^{up}` written with the middle factor unfolded: the mirror rearrangement `γ°` conjugated by the
transport `β` (`gammaUpper_eq`), the form the node's second description `β⁻¹ ; θ° ; β` starts from. -/
theorem thetaUpper_eq_mirror :
    thetaUpper dR dS M N =
      thetaInsert dR dS M N ≪≫
        ((shadowTransportIso dR (M ≫ (dS.T ≫ N))).symm ≪≫ gammaMirror dR dS M N ≪≫
          shadowTransportIso dS (N ≫ (dR.T ≫ M))) ≪≫
        thetaRemove dR dS M N := rfl

end ThetaUpper

end ShadowDatum

end Cattrace
