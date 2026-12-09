import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper

/-!
# Naturality of the upper shadow isomorphism `θ^{up}` (axiom (N), upper side)

DAG node `lem_shadow_either_side_natural_upper` (G1; the upper side of `lem_shadow_either_side_natural`,
split by side on the maintainer's ruling of 2026-10-25): the shadow isomorphism
`θ^{up}_{M,N} : Sh_R(M ⊙ N) ⇒ Sh_S(N ⊙ M)` of the upper one-sided dualizability data, the shadow
isomorphism of the second shadow `⟨⟨−⟩⟩` of Theorem 6.18 (Campbell–Ponto, *Iterated traces in 2-categories
and Lefschetz theorems*, `literature/iterated_traces-src/iterated_traces.tex` lines 1244-1257 and Figure
6.26(B); its construction is Figure `fig:shadow_isomorphism`, PDF 6.13, read for the upper side), is
natural in `M` and `N`, as Definition 2.12 (line 315, "a natural isomorphism `θ`") demands and the paper
does not prove. The node's claim is the joint form `Sh_R(α ⊙ β) ; θ^{up}_{M',N'} = θ^{up}_{M,N} ; Sh_S(β ⊙ α)`
for `α : M ⇒ M'`, `β : N ⇒ N'`, `α ⊙ β := (α ▷ N) ; (M' ◁ β)`; it is stated here, exactly as G4's lower module
`Cattrace.Paper.ShadowEitherSideNatural` states the lower side, as the two one-variable naturalities in
the shapes of the fields `θ_naturality_left`, `θ_naturality_right` of `Cattrace.ShadowStructure`
(`Cattrace.Bicategory.Shadow`), so that the upper shadow structure (`lem_shadow_either_side`, upper
instance) can use them as fields:

* `thetaUpper_naturality_left`: `Sh_R(f ▷ N) ; θ^{up}_{M',N} = θ^{up}_{M,N} ; Sh_S(N ◁ f)` (`β = 1_N`);
* `thetaUpper_naturality_right`: `Sh_R(M ◁ g) ; θ^{up}_{M,N'} = θ^{up}_{M,N} ; Sh_S(g ▷ M)` (`α = 1_M`).

The joint form follows from the two by the functoriality of `Sh_R`, `Sh_S` (`Functor.map_comp`) and one
interchange `(N ◁ α) ; (β ▷ M') = (β ▷ M) ; (N' ◁ α)` (`whisker_exchange`), as in the lower module.

## Setting

`B` is a symmetric monoidal bicategory (`SymmetricMonoidalBicategory B`); `dR : ShadowDatum .upper R`,
`dS : ShadowDatum .upper S` are upper one-sided dualizability data `(A', C'_A, E'_A, △_A, △'_A)`
(`C'_A : I → A' ⊗ A`, `E'_A : A ⊗ A' → I`, `T_A = R^•_A ⊙ (U_A ⊗ C'_A) ⊙ a^• ⊙ (E'_A ⊗ U_A) ⊙ L_A`;
`Cattrace.Paper.ShadowEitherSide`, DAG node `def_shadow_functor_either_side`); `Sh_A = shadowFunctor d`
is the upper shadow functor `Sh_A(M) = C'_A ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'_A`; and
`θ^{up}_{M,N} = thetaUpper dR dS M N` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`, DAG node
`def_shadow_isomorphism_either_side_upper`):
`θ^{up}_{M,N} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ^{up}_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`
(`thetaUpper_hom`), the composite of (θ1) `thetaInsert`, (θ2) the upper rearrangement
`γ^{up} = gammaUpper = β⁻¹ ≪≫ γ° ≪≫ β` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`: the mirror
rearrangement `gammaMirror` on the mirror functor `mirrorShadowFunctor`, conjugated by the transport
`shadowTransportIso` of `Cattrace.Paper.ShadowUpperTransport`, DAG node `def_shadow_functor_upper_transport`)
and (θ3) `thetaRemove`.

## Proof (the node's four steps; `sorry` below until the naturality of `γ^{up}` is landed)

1. (θ1) is natural: in `B(R, R)`, `(f ▷ N) ; (M' ◁ (l°_N⁻¹ ; (△_S ▷ N))) = (M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ;
   (f ▷ (T_S ⊙ N))` by the interchange law (`whisker_exchange`; `f` acts on `M`, the insertion on `N`), and
   in the variable `N`, `(M ◁ g) ; (M ◁ (l°_{N'}⁻¹ ; (△_S ▷ N'))) = (M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; (M ◁ (T_S ◁ g))`
   by the naturality of `l°` (`leftUnitor_inv_naturality`) and the interchange law; apply the functor
   `Sh_R`. The upper triangle word `T_S` and the upper `△_S` enter only as atoms, so this is the same
   equation of `B(R, R)` as on the lower side.
2. (θ2) is natural: `Sh_R(f ▷ (T_S ⊙ N)) ; γ^{up}_{M',N} = γ^{up}_{M,N} ; Sh_S(N ◁ (T_R ◁ f))` and
   `Sh_R(M ◁ (T_S ◁ g)) ; γ^{up}_{M,N'} = γ^{up}_{M,N} ; Sh_S(g ▷ (T_R ⊙ M))`: DAG node
   `lem_shadow_rearrangement_natural_upper` (`gammaUpper_natural_left`, `gammaUpper_natural_right` of
   the module `Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper`, imported, where
   `gammaMirror_natural` is still `sorry`). It is where the mirror dictionary and
   the transport act: `γ^{up} = β⁻¹ ; γ° ; β`, `β` is natural (`shadowTransportIso_naturality`, from
   `lem_braiding_naturality_2cell_natural`), and `γ°` is natural on the mirror functor (the mirror of
   `lem_shadow_rearrangement_natural_lower`), so the conjugation argument of `lem_shadow_transport_nat_iso`
   (step 1) gives the naturality of `γ^{up}`.
3. (θ3) is natural: in `B(S, S)`, `(N ◁ (T_R ◁ f)) ; (N ◁ ((△_R⁻¹ ▷ M') ; l°_{M'})) = (N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ;
   (N ◁ f)` by the interchange law `(T_R ◁ f) ; (△_R⁻¹ ▷ M') = (△_R⁻¹ ▷ M) ; (U_R ◁ f)` and the naturality of
   `l°`, and `(g ▷ (T_R ⊙ M)) ; (N' ◁ ((△_R⁻¹ ▷ M) ; l°_M)) = (N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; (g ▷ M)` by the
   interchange law; apply `Sh_S`.
4. Compose the three equalities (`Category.assoc`, `Functor.map_comp`).

Lean: with `ShadowRearrangementNaturalUpper` imported, the tactic scripts of
`thetaLower_naturality_left` and `thetaLower_naturality_right` in `Cattrace.Paper.ShadowEitherSideNatural`
prove these two theorems verbatim, with `thetaUpper_hom` for `thetaLower_hom` and
`gammaUpper_natural_left`, `gammaUpper_natural_right` for `gammaLower_natural_left`, `_right` (the
`have h1`, `hc`, `h3` are identical: they concern `shadowFunctor` of 2-cells of `B(R, R)`, `B(S, S)` only).

Conventions: composition is diagrammatic (`f ≫ g` = "`f` then `g`", the paper's `f ⊙ g`; `f ▷ N`, `M ◁ g` the
whiskerings `f ⊙ N`, `M ⊙ g`); `l° = λ_` is the left unitor of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)

/-- **Naturality of `θ^{up}` in `M`** (DAG node `lem_shadow_either_side_natural_upper`, `β = 1_N`; the shape
of the field `θ_naturality_left` of `Cattrace.ShadowStructure`): for `f : M ⇒ M'` in `B(R, S)` and
`N ∈ B(S, R)`, `Sh_R(f ▷ N) ; θ^{up}_{M',N} = θ^{up}_{M,N} ; Sh_S(N ◁ f)` as 2-cells `Sh_R(M ⊙ N) ⇒ Sh_S(N ⊙ M')`.

Proof (the node's steps, in the variable `M`): (1) `Sh_R(f ▷ N) ; Sh_R(M' ◁ (l°_N⁻¹ ; (△_S ▷ N))) =
Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; Sh_R(f ▷ (T_S ⊙ N))` by the interchange law (`whisker_exchange`) and the
functoriality of `Sh_R`; (2) `Sh_R(f ▷ (T_S ⊙ N)) ; γ^{up}_{M',N} = γ^{up}_{M,N} ; Sh_S(N ◁ (T_R ◁ f))`
(`gammaUpper_natural_left`, DAG node `lem_shadow_rearrangement_natural_upper`); (3)
`Sh_S(N ◁ (T_R ◁ f)) ; Sh_S(N ◁ ((△_R⁻¹ ▷ M') ; l°_{M'})) = Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; Sh_S(N ◁ f)` by the
interchange law `(T_R ◁ f) ; (△_R⁻¹ ▷ M') = (△_R⁻¹ ▷ M) ; (U_R ◁ f)` and the naturality of `l°`,
`(U_R ◁ f) ; l°_{M'} = l°_M ; f`; (4) compose. Tactic script: that of `thetaLower_naturality_left`
(`Cattrace.Paper.ShadowEitherSideNatural`) with `thetaUpper_hom` and `gammaUpper_natural_left`. -/
theorem thetaUpper_naturality_left {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R) :
    (shadowFunctor dR).map (f ▷ N) ≫ (thetaUpper dR dS M' N).hom =
      (thetaUpper dR dS M N).hom ≫ (shadowFunctor dS).map (N ◁ f) := by
  rw [thetaUpper_hom, thetaUpper_hom]
  -- (θ1): the interchange law, inside `Sh_R`.
  have h1 : (shadowFunctor dR).map (f ▷ N) ≫
        (shadowFunctor dR).map (M' ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) =
      (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
        (shadowFunctor dR).map (f ▷ (dS.T ≫ N)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← whisker_exchange]
  -- (θ3): the interchange law and the naturality of `l°`, inside `Sh_S`.
  have hc : dR.T ◁ f ≫ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom) =
      (dR.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ f := by
    rw [← Category.assoc, whisker_exchange, Category.assoc, leftUnitor_naturality, Category.assoc]
  have h3 : (shadowFunctor dS).map (N ◁ (dR.T ◁ f)) ≫
        (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom)) =
      (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) ≫
        (shadowFunctor dS).map (N ◁ f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, hc]
  -- (θ2) is `gammaUpper_natural_left`; compose.
  calc (shadowFunctor dR).map (f ▷ N) ≫
        (shadowFunctor dR).map (M' ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          (gammaUpper dR dS M' N).hom ≫
            (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom))
      = ((shadowFunctor dR).map (f ▷ N) ≫
          (shadowFunctor dR).map (M' ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N))) ≫
            (gammaUpper dR dS M' N).hom ≫
              (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom)) := by
        simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          ((shadowFunctor dR).map (f ▷ (dS.T ≫ N)) ≫ (gammaUpper dR dS M' N).hom) ≫
            (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom)) := by
        rw [h1]; simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          (gammaUpper dR dS M N).hom ≫
            ((shadowFunctor dS).map (N ◁ (dR.T ◁ f)) ≫
              (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom))) := by
        rw [gammaUpper_natural_left]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

/-- **Naturality of `θ^{up}` in `N`** (DAG node `lem_shadow_either_side_natural_upper`, `α = 1_M`; the shape
of the field `θ_naturality_right` of `Cattrace.ShadowStructure`): for `M ∈ B(R, S)` and `g : N ⇒ N'` in
`B(S, R)`, `Sh_R(M ◁ g) ; θ^{up}_{M,N'} = θ^{up}_{M,N} ; Sh_S(g ▷ M)` as 2-cells `Sh_R(M ⊙ N) ⇒ Sh_S(N' ⊙ M)`.

Proof (the node's steps, in the variable `N`): (1) `Sh_R(M ◁ g) ; Sh_R(M ◁ (l°_{N'}⁻¹ ; (△_S ▷ N'))) =
Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; Sh_R(M ◁ (T_S ◁ g))` by the naturality of `l°`,
`g ; l°_{N'}⁻¹ = l°_N⁻¹ ; (U_S ◁ g)` (`leftUnitor_inv_naturality`), the interchange law
`(U_S ◁ g) ; (△_S ▷ N') = (△_S ▷ N) ; (T_S ◁ g)` and the functoriality of `Sh_R`; (2)
`Sh_R(M ◁ (T_S ◁ g)) ; γ^{up}_{M,N'} = γ^{up}_{M,N} ; Sh_S(g ▷ (T_R ⊙ M))` (`gammaUpper_natural_right`, DAG node
`lem_shadow_rearrangement_natural_upper`); (3) `Sh_S(g ▷ (T_R ⊙ M)) ; Sh_S(N' ◁ ((△_R⁻¹ ▷ M) ; l°_M)) =
Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; Sh_S(g ▷ M)` by the interchange law; (4) compose. Tactic script: that of
`thetaLower_naturality_right` with `thetaUpper_hom` and `gammaUpper_natural_right`. -/
theorem thetaUpper_naturality_right (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N') :
    (shadowFunctor dR).map (M ◁ g) ≫ (thetaUpper dR dS M N').hom =
      (thetaUpper dR dS M N).hom ≫ (shadowFunctor dS).map (g ▷ M) := by
  rw [thetaUpper_hom, thetaUpper_hom]
  -- (θ1): the naturality of `l°` and the interchange law, inside `Sh_R`.
  have hc : g ≫ ((λ_ N').inv ≫ dS.triangle.hom ▷ N') =
      ((λ_ N).inv ≫ dS.triangle.hom ▷ N) ≫ dS.T ◁ g := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange, Category.assoc]
  have h1 : (shadowFunctor dR).map (M ◁ g) ≫
        (shadowFunctor dR).map (M ◁ ((λ_ N').inv ≫ dS.triangle.hom ▷ N')) =
      (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
        (shadowFunctor dR).map (M ◁ (dS.T ◁ g)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, hc]
  -- (θ3): the interchange law, inside `Sh_S`.
  have h3 : (shadowFunctor dS).map (g ▷ (dR.T ≫ M)) ≫
        (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) =
      (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) ≫
        (shadowFunctor dS).map (g ▷ M) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← whisker_exchange]
  -- (θ2) is `gammaUpper_natural_right`; compose.
  calc (shadowFunctor dR).map (M ◁ g) ≫
        (shadowFunctor dR).map (M ◁ ((λ_ N').inv ≫ dS.triangle.hom ▷ N')) ≫
          (gammaUpper dR dS M N').hom ≫
            (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom))
      = ((shadowFunctor dR).map (M ◁ g) ≫
          (shadowFunctor dR).map (M ◁ ((λ_ N').inv ≫ dS.triangle.hom ▷ N'))) ≫
            (gammaUpper dR dS M N').hom ≫
              (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) := by
        simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          ((shadowFunctor dR).map (M ◁ (dS.T ◁ g)) ≫ (gammaUpper dR dS M N').hom) ≫
            (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) := by
        rw [h1]; simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          (gammaUpper dR dS M N).hom ≫
            ((shadowFunctor dS).map (g ▷ (dR.T ≫ M)) ≫
              (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom))) := by
        rw [gammaUpper_natural_right]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

end Cattrace.ShadowDatum
