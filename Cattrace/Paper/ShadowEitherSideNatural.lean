import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowRearrangementNatural

/-!
# Naturality of the shadow isomorphism `θ` (axiom (N) of the either-side shadow)

DAG node `lem_shadow_either_side_natural` (G1): the shadow isomorphism
`θ_{M,N} : Sh_R(M ⊙ N) ⇒ Sh_S(N ⊙ M)` of Proposition 6.11 (Campbell–Ponto, *Iterated traces in 2-categories
and Lefschetz theorems*; `literature/iterated_traces-src/iterated_traces.tex` line 1107 and Figure
`fig:shadow_isomorphism`, PDF 6.13, p. 21) is natural in `M` and `N`, as Definition 2.12 (line 315, "a natural
isomorphism `θ`") demands and the paper does not prove. The node's claim is the joint form
`Sh_R(α ⊙ β) ; θ_{M',N'} = θ_{M,N} ; Sh_S(β ⊙ α)` for `α : M ⇒ M'`, `β : N ⇒ N'`, with
`α ⊙ β := (α ▷ N) ; (M' ◁ β)`; it is stated here as the two one-variable naturalities in exactly the shapes
of the fields `θ_naturality_left`, `θ_naturality_right` of `Cattrace.ShadowStructure`
(`Cattrace.Bicategory.Shadow`), so that `lem_shadow_either_side` can use them as fields:

* `thetaLower_naturality_left`: `Sh_R(f ▷ N) ; θ_{M',N} = θ_{M,N} ; Sh_S(N ◁ f)` (`β = 1_N`);
* `thetaLower_naturality_right`: `Sh_R(M ◁ g) ; θ_{M,N'} = θ_{M,N} ; Sh_S(g ▷ M)` (`α = 1_M`).

The joint form follows from the two by the functoriality of `Sh_R`, `Sh_S` (`Functor.map_comp`):
`Sh_R((α ▷ N) ; (M' ◁ β)) ; θ_{M',N'} = Sh_R(α ▷ N) ; Sh_R(M' ◁ β) ; θ_{M',N'} = Sh_R(α ▷ N) ; θ_{M',N} ;
Sh_S(β ▷ M') = θ_{M,N} ; Sh_S(N ◁ α) ; Sh_S(β ▷ M') = θ_{M,N} ; Sh_S((β ▷ M) ; (N' ◁ α))` after one interchange
`(N ◁ α) ; (β ▷ M') = (β ▷ M) ; (N' ◁ α)` (`whisker_exchange`), which is `Sh_S(β ⊙ α)`.

## Setting

`B` is a symmetric monoidal bicategory (`SymmetricMonoidalBicategory B`), `dR : ShadowDatum .lower R` and
`dS : ShadowDatum .lower S` are one-sided (lower) dualizability data `(A', C'_A, E'_A, △_A : U_A ≅ T_A)`
for the 0-cells `R`, `S` (`Cattrace.Paper.ShadowEitherSide`, DAG node `def_shadow_functor_either_side`;
`Sh_A = shadowFunctor d`), and `θ_{M,N} = thetaLower dR dS M N` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`,
DAG node `def_shadow_isomorphism_either_side`):
`θ_{M,N} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`, the composite of
(θ1) `thetaInsert`, (θ2) the rearrangement `γ = gammaLower` and (θ3) `thetaRemove`. The library states `θ`
for the lower side only (the node's "proofs are written for the lower side and read for the upper side
through the mirror dictionary"); the upper side is to be stated with its own `θ`.

## Proof (the node's four steps; carried out below, so the two theorems are proved relative to
`gammaLower_natural` of `ShadowRearrangementNatural`, which is still `sorry` there)

1. (θ1) is natural: in `B(R, R)`, `(f ▷ N) ; (M' ◁ (l°_N⁻¹ ; (△_S ▷ N))) = (M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ;
   (f ▷ (T_S ⊙ N))` by the interchange law (`whisker_exchange`: `f` acts on `M`, the insertion on `N`), and
   in the variable `N`, `(M ◁ g) ; (M ◁ (l°_{N'}⁻¹ ; (△_S ▷ N'))) = (M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; (M ◁ (T_S ◁ g))`
   by the naturality of `l°` (`leftUnitor_naturality`) and the interchange law; apply the functor `Sh_R`.
2. (θ2) is natural: `Sh_R(f ▷ (T_S ⊙ N)) ; γ_{M',N} = γ_{M,N} ; Sh_S(N ◁ (T_R ◁ f))` and
   `Sh_R(M ◁ (T_S ◁ g)) ; γ_{M,N'} = γ_{M,N} ; Sh_S(g ▷ (T_R ⊙ M))` — `gammaLower_natural_left`,
   `gammaLower_natural_right` of `Cattrace.Bicategory.Monoidal.ShadowRearrangementNatural` (DAG node
   `lem_shadow_rearrangement_natural`, G3).
3. (θ3) is natural: in `B(S, S)`, `(N ◁ (T_R ◁ f)) ; (N ◁ ((△_R⁻¹ ▷ M') ; l°_{M'})) = (N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ;
   (N ◁ f)` by the interchange law and the naturality of `l°`, and `(g ▷ (T_R ⊙ M)) ; (N' ◁ ((△_R⁻¹ ▷ M) ; l°_M))
   = (N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; (g ▷ M)` by the interchange law; apply `Sh_S`.
4. Compose the three equalities (`Category.assoc`, `Functor.map_comp`).

Conventions: composition is diagrammatic (`f ≫ g` = "`f` then `g`", the paper's `f ⊙ g`; `f ▷ N`, `M ◁ g` the
whiskerings `f ⊙ N`, `M ⊙ g`); `l° = λ_` is the left unitor of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S)

/-- **Naturality of `θ` in `M`** (DAG node `lem_shadow_either_side_natural`, lower side, `β = 1_N`; the shape of
the field `θ_naturality_left` of `Cattrace.ShadowStructure`): for `f : M ⇒ M'` in `B(R, S)` and `N ∈ B(S, R)`,
`Sh_R(f ▷ N) ; θ_{M',N} = θ_{M,N} ; Sh_S(N ◁ f)` as 2-cells `Sh_R(M ⊙ N) ⇒ Sh_S(N ⊙ M')`.

Proof (the node's steps, in the variable `M`): (1) `Sh_R(f ▷ N) ; Sh_R(M' ◁ (l°_N⁻¹ ; (△_S ▷ N))) =
Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; Sh_R(f ▷ (T_S ⊙ N))` by the interchange law (`whisker_exchange`) and the
functoriality of `Sh_R`; (2) `Sh_R(f ▷ (T_S ⊙ N)) ; γ_{M',N} = γ_{M,N} ; Sh_S(N ◁ (T_R ◁ f))`
(`gammaLower_natural_left`); (3) `Sh_S(N ◁ (T_R ◁ f)) ; Sh_S(N ◁ ((△_R⁻¹ ▷ M') ; l°_{M'})) =
Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; Sh_S(N ◁ f)` by the interchange law `(T_R ◁ f) ; (△_R⁻¹ ▷ M') =
(△_R⁻¹ ▷ M) ; (U_R ◁ f)` and the naturality of `l°`, `(U_R ◁ f) ; l°_{M'} = l°_M ; f`; (4) compose. -/
theorem thetaLower_naturality_left {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R) :
    (shadowFunctor dR).map (f ▷ N) ≫ (thetaLower dR dS M' N).hom =
      (thetaLower dR dS M N).hom ≫ (shadowFunctor dS).map (N ◁ f) := by
  rw [thetaLower_hom, thetaLower_hom]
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
  -- (θ2) is `gammaLower_natural_left`; compose.
  calc (shadowFunctor dR).map (f ▷ N) ≫
        (shadowFunctor dR).map (M' ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          (gammaLower dR dS M' N).hom ≫
            (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom))
      = ((shadowFunctor dR).map (f ▷ N) ≫
          (shadowFunctor dR).map (M' ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N))) ≫
            (gammaLower dR dS M' N).hom ≫
              (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom)) := by
        simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          ((shadowFunctor dR).map (f ▷ (dS.T ≫ N)) ≫ (gammaLower dR dS M' N).hom) ≫
            (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom)) := by
        rw [h1]; simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          (gammaLower dR dS M N).hom ≫
            ((shadowFunctor dS).map (N ◁ (dR.T ◁ f)) ≫
              (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M' ≫ (λ_ M').hom))) := by
        rw [gammaLower_natural_left]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

/-- **Naturality of `θ` in `N`** (DAG node `lem_shadow_either_side_natural`, lower side, `α = 1_M`; the shape of
the field `θ_naturality_right` of `Cattrace.ShadowStructure`): for `M ∈ B(R, S)` and `g : N ⇒ N'` in `B(S, R)`,
`Sh_R(M ◁ g) ; θ_{M,N'} = θ_{M,N} ; Sh_S(g ▷ M)` as 2-cells `Sh_R(M ⊙ N) ⇒ Sh_S(N' ⊙ M)`.

Proof (the node's steps, in the variable `N`): (1) `Sh_R(M ◁ g) ; Sh_R(M ◁ (l°_{N'}⁻¹ ; (△_S ▷ N'))) =
Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; Sh_R(M ◁ (T_S ◁ g))` by the naturality of `l°`,
`g ; l°_{N'}⁻¹ = l°_N⁻¹ ; (U_S ◁ g)`, the interchange law `(U_S ◁ g) ; (△_S ▷ N') = (△_S ▷ N) ; (T_S ◁ g)` and
the functoriality of `Sh_R`; (2) `Sh_R(M ◁ (T_S ◁ g)) ; γ_{M,N'} = γ_{M,N} ; Sh_S(g ▷ (T_R ⊙ M))`
(`gammaLower_natural_right`); (3) `Sh_S(g ▷ (T_R ⊙ M)) ; Sh_S(N' ◁ ((△_R⁻¹ ▷ M) ; l°_M)) =
Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; Sh_S(g ▷ M)` by the interchange law; (4) compose. -/
theorem thetaLower_naturality_right (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N') :
    (shadowFunctor dR).map (M ◁ g) ≫ (thetaLower dR dS M N').hom =
      (thetaLower dR dS M N).hom ≫ (shadowFunctor dS).map (g ▷ M) := by
  rw [thetaLower_hom, thetaLower_hom]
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
  -- (θ2) is `gammaLower_natural_right`; compose.
  calc (shadowFunctor dR).map (M ◁ g) ≫
        (shadowFunctor dR).map (M ◁ ((λ_ N').inv ≫ dS.triangle.hom ▷ N')) ≫
          (gammaLower dR dS M N').hom ≫
            (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom))
      = ((shadowFunctor dR).map (M ◁ g) ≫
          (shadowFunctor dR).map (M ◁ ((λ_ N').inv ≫ dS.triangle.hom ▷ N'))) ≫
            (gammaLower dR dS M N').hom ≫
              (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) := by
        simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          ((shadowFunctor dR).map (M ◁ (dS.T ◁ g)) ≫ (gammaLower dR dS M N').hom) ≫
            (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) := by
        rw [h1]; simp only [Category.assoc]
    _ = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫
          (gammaLower dR dS M N).hom ≫
            ((shadowFunctor dS).map (g ▷ (dR.T ≫ M)) ≫
              (shadowFunctor dS).map (N' ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom))) := by
        rw [gammaLower_natural_right]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

end Cattrace.ShadowDatum
