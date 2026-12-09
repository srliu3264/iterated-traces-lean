import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementCocycleUpper
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The hexagon axiom for the shadow isomorphism `θ^{up}` (upper side)

DAG node `lem_shadow_either_side_assoc_upper` (the upper half of `lem_shadow_either_side_assoc`, the G1 split
of Proposition 6.11 through `lem_shadow_either_side_upper`): axiom (i) of a shadow (Definition 2.12,
`Cattrace.ShadowStructure.θ_hexagon`) for the upper shadow functors `Sh_A` (the braiding before `M`, as the
second shadow `⟨⟨−⟩⟩` of Theorem 6.18 is drawn, Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, `literature/iterated_traces-src/iterated_traces.tex` lines 1244-1257, PDF Figure 6.26(B)) and the upper
shadow isomorphism `θ^{up}` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`); the figure is the paper's
Figure `fig:shadow_isomorphism_assoc` (`II-shadow_isomorphism_assoc.tex`; PDF Figure 6.14, p. 21) read for the
upper side, lines 1109-1111 ("All regions in these diagram commute by the naturality of the monoidal symmetry
map and the unit maps").

## Statement

For upper data `dR`, `dS`, `dP` at three 0-cells `R`, `S`, `P` (`Cattrace.Paper.ShadowEitherSide`,
`ShadowDatum .upper`; duals, coevaluations `C' : I → A' ⊗ A`, evaluations `E' : A ⊗ A' → I`, triangle 1-cells
`T_R = dR.T`, …, triangle 2-cells `△_R = dR.triangle`, …, shadow functors `Sh_R = shadowFunctor dR`, …) and
1-cells `M : R → S`, `N : S → P`, `Q : P → R`, with `θ^{up}_{X,Y} = thetaUpper d_X d_Y X Y`
(`θ^{up} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ^{up}_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`, `thetaUpper_hom`, with
`γ^{up} = gammaUpper`, the mirror rearrangement `gammaMirror` conjugated by the transport
`β = shadowTransportIso : Sh° ≅ Sh`, `gammaUpper_eq`):

`θ^{up}_{M⊙N,Q} ; Sh_P(a°⁻¹_{Q,M,N}) = Sh_R(a°_{M,N,Q}) ; θ^{up}_{M,N⊙Q} ; Sh_S(a°_{N,Q,M}) ; θ^{up}_{N,Q⊙M}`

as 2-cells `Sh_R((M ⊙ N) ⊙ Q) ⇒ Sh_P((Q ⊙ M) ⊙ N)` (`thetaUpper_hexagon`): exactly the shape of the field
`Cattrace.ShadowStructure.θ_hexagon` (its `R, S, T'` and `M, N, P` being the node's `R, S, P` and `M, N, Q`), and
exactly the statement `thetaLower_hexagon` of `Cattrace.Paper.ShadowEitherSideAssoc` with `.upper` data and
`thetaUpper` (`shadowFunctor` and `T` are side-generic, so no bracketing or direction changes), so that the
upper assembly (`lem_shadow_either_side_upper`) can use it as that field for `sh X := shadowFunctor (d X)`,
`θ X Y := thetaUpper (d _) (d _) X Y`.

## The figure and the proof (the node's seven steps, by the G2 worker; the theorem is proved below)

Nodes of Figure 6.14 (upper side; 1-cells inside `Sh` written without `⊙`-brackets, right-bracketed, the
inserted triangle `T_X` grouped with the 1-cell that follows it): `Z2 = Sh_R(M N Q)`, `Z3 = Sh_R(M T_S N Q)`,
`Y3 = Sh_S(N Q T_R M)`, `X5 = Sh_S(N Q M)`, `A1 = Sh_S(N T_P Q M)`, `A2 = Sh_P(Q M T_S N)`, `A3 = Sh_P(Q M N)`,
`B1 = Sh_S(N T_P Q T_R M)`, `B2 = Sh_P(Q T_R M T_S N)`, `B3 = Sh_P(Q T_R M N)`, `C1 = Sh_R(M T_S N T_P Q)`,
`C2 = Sh_R(M N T_P Q)`; `△_X` inserts the upper `T_X` on the strand of `X` (`thetaInsert`-type cells,
`Sh(X ◁ (l°⁻¹ ; △_X ▷ −))`), `△_X⁻¹` removes it (`thetaRemove`-type cells), `γ` is `gammaUpper` of the pair named
by the node's outer loop. Left column `Z2 → Z3 → Y3 → X5` is `θ^{up}_{M,N⊙Q}`; bottom row `X5 → A1 → A2 → A3` is
`θ^{up}_{N,Q⊙M}`; top row and right column `Z2 → C2 → B3 → A3` is `θ^{up}_{M⊙N,Q}`. The figure is tiled by seven
regions:

1. **Three interchange squares** `Z2-Z3-C1-C2`, `Y3-X5-A1-B1`, `B2-B3-A3-A2`: two insertions or removals of
   upper triangles act on disjoint factors of `M ⊙ N ⊙ Q`, so they commute by the interchange law of `B`
   (`whisker_exchange`) before `Sh` is applied (`Functor.map_comp`); `β` does not enter.
2. **`Z3-Y3-B1-C1`**: `γ^{up}_{M,N⊙Q} ; Sh_S(insert T_P after N) = Sh_R(insert T_P after N) ; γ^{up}_{M,N⊙(T_P⊙Q)}`,
   the naturality of `γ^{up}` in its second variable at `N ◁ (l°⁻¹ ; (△_P ▷ Q))` (`gammaUpper_natural_right`,
   `Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper`, DAG node `lem_shadow_rearrangement_natural_upper`), after rebracketing by `Sh(a°)`. Through `β`: `γ^{up} = β⁻¹ ; γ° ; β` (`gammaUpper_eq`), the
   insertion moves across `β` by `shadowTransportIso_naturality` and across `γ°` by `gammaMirror_natural`.
3. **`C2-C1-B2-B3`**: naturality of `γ^{up}` in its first variable at `M ◁ (l°⁻¹ ; (△_S ▷ N))`
   (`gammaUpper_natural_left`); the figure's arrow `B2 → B3` is the inverse insertion.
4. **`B1-B2-A2-A1`**: naturality of `γ^{up}` in its second variable at `Q ◁ ((△_R⁻¹ ▷ M) ; l°_M)`
   (`gammaUpper_natural_right`).
5. **`C1-B1-B2`, the triangle of three `γ^{up}`'s**: `γ^{up}_{M⊙(T_S⊙N),Q} = Sh(a°) ; γ^{up}_{M,N⊙(T_P⊙Q)} ; Sh(a°) ;
   γ^{up}_{N,Q⊙(T_R⊙M)} ; Sh(a°)`, the upper cocycle (DAG node `lem_shadow_rearrangement_cocycle_upper`, G2):
   writing each `γ^{up}` as `β⁻¹ ; γ° ; β` and moving the `Sh(a°)` across `β` by `shadowTransportIso_naturality`,
   it is the `β`-conjugate of the cocycle for the mirror rearrangement `γ°`.
6. **Assembly.** The boundary `Z2 → Z3 → Y3 → X5 → A1 → A2 → A3` against `Z2 → C2 → B3 → A3` is the claim with
   `θ^{up} = Sh(insert) ; γ^{up} ; Sh(remove)` (`thetaUpper_hom`); the seven regions tile the figure and composition
   in `B(I, I)` is associative; the associators `Sh(a°)` the figure suppresses are fixed rebracketings, equal to
   those of the statement by the coherence of `B` for `⊙` (`bicategory`) and the naturality of `a°` in the inserted
   and removed triangles.
7. **Consistency check (not needed).** Since `θ^{up}_{M,N} = β_{M⊙N}⁻¹ ; θ°_{M,N} ; β_{N⊙M}` (`thetaUpper_eq_mirror`
   with `shadowTransportIso_naturality` at the insertion and removal cells), the claim is also the transport along
   `β` of the hexagon for the mirror structure `(Sh°, θ°)` (`lem_shadow_transport_nat_iso`, axiom (i)), the lower
   proof read through the mirror dictionary; steps 2-5 are exactly the `β`-conjugates of the mirror regions.

## Imports

`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper` (which brings `ShadowRearrangementUpper`,
`ShadowUpperTransport` and `Paper.ShadowEitherSide`) and `Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper`
(`gammaUpper_natural`, `gammaUpper_natural_left`, `gammaUpper_natural_right`, the stated proof dependency
`lem_shadow_rearrangement_natural_upper`, `stages/2-statements.md` §3.7); the proof dependency
`lem_shadow_rearrangement_cocycle_upper` is `Cattrace.Bicategory.Monoidal.ShadowRearrangementCocycleUpper`
(`gammaUpper_cocycle`, `closedAssocUpper`), imported for the proof, with `Mathlib.Tactic.CategoryTheory.Bicategory.Basic`
for the `bicategory` tactic that closes the coherence residues.

Conventions as in `ShadowIsomorphismUpper`: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β`
is `α ; β`); `α_` is the associator `a°` of `B` for `⊙`; all composites of 1-cells are right-bracketed.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)


section HexagonAux

/-! Private scaffolding: the triangle insertion `l°⁻¹ ; (△ ▷ N)` and removal `(△⁻¹ ▷ N) ; l°` cancel, and the
three naturality squares of `γ^{up}` (regions 2-4 of the figure) solved for the `γ^{up}` of the shorter 1-cells. -/

omit [SymmetricMonoidalBicategory B] in
/-- Inserting the triangle `t : U_X ≅ T` in front of `N` and removing it is the identity. -/
private theorem ins_rem {X Y : B} {T : X ⟶ X} (t : 𝟙 X ≅ T) (N : X ⟶ Y) :
    ((λ_ N).inv ≫ t.hom ▷ N) ≫ (t.inv ▷ N ≫ (λ_ N).hom) = 𝟙 N := by
  simp

omit [SymmetricMonoidalBicategory B] in
/-- Removing the triangle and inserting it again is the identity. -/
private theorem rem_ins {X Y : B} {T : X ⟶ X} (t : 𝟙 X ≅ T) (N : X ⟶ Y) :
    (t.inv ▷ N ≫ (λ_ N).hom) ≫ ((λ_ N).inv ≫ t.hom ▷ N) = 𝟙 (T ≫ N) := by
  simp

/-- Region C2-C1-B2-B3 (step 3), solved for `γ^{up}_{M⊙N,Q}`: the naturality of `γ^{up}` in its first
variable at the insertion of `T_S` after `M` (`gammaUpper_natural_left`), the insertion undone on the right. -/
private theorem gamma_MN_Q (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) :
    (gammaUpper dR dP (M ≫ N) Q).hom =
      (shadowFunctor dR).map ((M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ▷ (dP.T ≫ Q)) ≫
        (gammaUpper dR dP (M ≫ (dS.T ≫ N)) Q).hom ≫
        (shadowFunctor dP).map (Q ◁ (dR.T ◁ (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom)))) := by
  rw [reassoc_of% (gammaUpper_natural_left dR dP Q (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N))),
    ← Functor.map_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ins_rem,
    whiskerLeft_id, whiskerLeft_id, whiskerLeft_id, Functor.map_id, Category.comp_id]

/-- Region Z3-Y3-B1-C1 (step 2), solved for `γ^{up}_{M,N⊙(T_P⊙Q)}`: the naturality of `γ^{up}` in its second
variable at the insertion of `T_P` after `N` (`gammaUpper_natural_right`), the insertion undone on the left. -/
private theorem gamma_M_NTQ (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) :
    (gammaUpper dR dS M (N ≫ (dP.T ≫ Q))).hom =
      (shadowFunctor dR).map (M ◁ (dS.T ◁ (N ◁ (dP.triangle.inv ▷ Q ≫ (λ_ Q).hom)))) ≫
        (gammaUpper dR dS M (N ≫ Q)).hom ≫
        (shadowFunctor dS).map ((N ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q)) ▷ (dR.T ≫ M)) := by
  rw [← gammaUpper_natural_right dR dS M (N ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q)), ← Category.assoc,
    ← Functor.map_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, rem_ins,
    whiskerLeft_id, whiskerLeft_id, whiskerLeft_id, Functor.map_id, Category.id_comp]

/-- Region B1-B2-A2-A1 (step 4), solved for `γ^{up}_{N,Q⊙(T_R⊙M)}`: the naturality of `γ^{up}` in its second
variable at the removal of `T_R` before `M` (`gammaUpper_natural_right`), the removal undone on the right. -/
private theorem gamma_N_QTM (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) :
    (gammaUpper dS dP N (Q ≫ (dR.T ≫ M))).hom =
      (shadowFunctor dS).map (N ◁ (dP.T ◁ (Q ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)))) ≫
        (gammaUpper dS dP N (Q ≫ M)).hom ≫
        (shadowFunctor dP).map ((Q ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M)) ▷ (dS.T ≫ N)) := by
  rw [reassoc_of% (gammaUpper_natural_right dS dP N (Q ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom))),
    ← Functor.map_comp, ← comp_whiskerRight, ← whiskerLeft_comp, rem_ins, whiskerLeft_id,
    id_whiskerRight, Functor.map_id, Category.comp_id]

end HexagonAux

/-- **The hexagon axiom for `θ^{up}`** (DAG node `lem_shadow_either_side_assoc_upper`; Campbell–Ponto, proof of
Proposition 6.11, lines 1109-1111, Figure `fig:shadow_isomorphism_assoc`, PDF 6.14, read for the upper side):
for upper data `dR`, `dS`, `dP` and `M : R → S`, `N : S → P`, `Q : P → R`,
`θ^{up}_{M⊙N,Q} ; Sh_P(a°⁻¹_{Q,M,N}) = Sh_R(a°_{M,N,Q}) ; θ^{up}_{M,N⊙Q} ; Sh_S(a°_{N,Q,M}) ; θ^{up}_{N,Q⊙M}`
as 2-cells `Sh_R((M ⊙ N) ⊙ Q) ⇒ Sh_P((Q ⊙ M) ⊙ N)`: axiom (i) of Definition 2.12 in the shape of the field
`Cattrace.ShadowStructure.θ_hexagon`, the mirror statement of `thetaLower_hexagon`.

**Proof** (the node's seven steps, Figure 6.14; details in the module docstring). Both sides are the boundary of
the figure, whose twelve nodes `Z2, Z3, Y3, X5, A1, A2, A3, B1, B2, B3, C1, C2` are the upper shadows of `M N Q`
with the upper triangles `T_S`, `T_P`, `T_R` inserted at the places shown; the left column is `θ^{up}_{M,N⊙Q}`,
the bottom row `θ^{up}_{N,Q⊙M}`, and `Z2 → C2 → B3 → A3` is `θ^{up}_{M⊙N,Q}`. The figure is tiled by: three
interchange squares `Z2-Z3-C1-C2`, `Y3-X5-A1-B1`, `B2-B3-A3-A2` (`whisker_exchange` under `Sh`); three naturality
squares of `γ^{up}`, `Z3-Y3-B1-C1` and `B1-B2-A2-A1` (second variable, `gammaUpper_natural_right`) and
`C2-C1-B2-B3` (first variable, `gammaUpper_natural_left`), each the `β`-conjugate of the naturality of the mirror
rearrangement `gammaMirror` by `shadowTransportIso_naturality`; and the triangle of three `γ^{up}`'s `C1-B1-B2`,
the upper cocycle `γ^{up}_{M⊙(T_S⊙N),Q} = Sh(a°) ; γ^{up}_{M,N⊙(T_P⊙Q)} ; Sh(a°) ; γ^{up}_{N,Q⊙(T_R⊙M)} ; Sh(a°)`
(`lem_shadow_rearrangement_cocycle_upper`), the `β`-conjugate of the cocycle for `gammaMirror`. Composing the
seven regions gives the boundary; the associators `Sh(a°)` suppressed by the figure are fixed rebracketings,
equal to those of the statement by the coherence of `B` and the naturality of `a°` in the inserted and removed
triangles. Equivalently (consistency check), the claim is the transport along `β` of the hexagon for `(Sh°, θ°)`
(`thetaUpper_eq_mirror`, `lem_shadow_transport_nat_iso`). ∎ -/
theorem thetaUpper_hexagon (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) :
    (thetaUpper dR dP (M ≫ N) Q).hom ≫ (shadowFunctor dP).map (α_ Q M N).inv =
      (shadowFunctor dR).map (α_ M N Q).hom ≫ (thetaUpper dR dS M (N ≫ Q)).hom ≫
        (shadowFunctor dS).map (α_ N Q M).hom ≫ (thetaUpper dS dP N (Q ≫ M)).hom := by
  -- the three rebracketings of the cocycle, unfolded
  have hcA1 : (closedAssocUpper dR dS dP M N Q).hom = (shadowFunctor dR).map
      ((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ≫ M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) := rfl
  have hcA2 : (closedAssocUpper dS dP dR N Q M).hom = (shadowFunctor dS).map
      ((α_ N (dP.T ≫ Q) (dR.T ≫ M)).hom ≫ N ◁ (α_ dP.T Q (dR.T ≫ M)).hom) := rfl
  have hcA3 : (closedAssocUpper dP dR dS Q M N).hom = (shadowFunctor dP).map
      ((α_ Q (dR.T ≫ M) (dS.T ≫ N)).hom ≫ Q ◁ (α_ dR.T M (dS.T ≫ N)).hom) := rfl
  -- (E1) the `Sh_R` block: regions Z2-Z3-C1-C2 (interchange) with the rebracketing and the cancelled `T_P`
  have hE1 : (M ≫ N) ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q) ≫
        (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ▷ (dP.T ≫ Q) ≫
        (α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ≫ M ◁ (α_ dS.T N (dP.T ≫ Q)).hom ≫
        M ◁ (dS.T ◁ (N ◁ (dP.triangle.inv ▷ Q ≫ (λ_ Q).hom))) =
      (α_ M N Q).hom ≫ M ◁ ((λ_ (N ≫ Q)).inv ≫ dS.triangle.hom ▷ (N ≫ Q)) := by
    -- interchange the two insertions, move the `T_P`-insertion past the associators onto its removal,
    -- cancel them (`ins_rem`); the residue is a coherence identity with the one atom `△_S`
    rw [whisker_exchange_assoc (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N))
        ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q),
      associator_naturality_right_assoc M (dS.T ≫ N) ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q),
      ← whiskerLeft_comp_assoc M ((dS.T ≫ N) ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q))
        (α_ dS.T N (dP.T ≫ Q)).hom,
      associator_naturality_right dS.T N ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q),
      ← whiskerLeft_comp M ((α_ dS.T N Q).hom ≫ dS.T ◁ (N ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q)))
        (dS.T ◁ (N ◁ (dP.triangle.inv ▷ Q ≫ (λ_ Q).hom))),
      Category.assoc (α_ dS.T N Q).hom, ← whiskerLeft_comp dS.T, ← whiskerLeft_comp N,
      ins_rem dP.triangle Q, whiskerLeft_id, whiskerLeft_id, Category.comp_id]
    bicategory
  -- (E2) the `Sh_S` block: region Y3-X5-A1-B1 (interchange) with the rebracketing
  have hE2 : (N ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q)) ▷ (dR.T ≫ M) ≫
        (α_ N (dP.T ≫ Q) (dR.T ≫ M)).hom ≫ N ◁ (α_ dP.T Q (dR.T ≫ M)).hom ≫
        N ◁ (dP.T ◁ (Q ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom))) =
      (N ≫ Q) ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ (α_ N Q M).hom ≫
        N ◁ ((λ_ (Q ≫ M)).inv ≫ dP.triangle.hom ▷ (Q ≫ M)) := by
    -- move the `T_R`-removal back past the associators, interchange it with the `T_P`-insertion, cancel
    -- the common removal; the residue is a coherence identity with the one atom `△_P`
    rw [← whiskerLeft_comp N (α_ dP.T Q (dR.T ≫ M)).hom
        (dP.T ◁ (Q ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom))),
      ← associator_naturality_right dP.T Q (dR.triangle.inv ▷ M ≫ (λ_ M).hom),
      whiskerLeft_comp N ((dP.T ≫ Q) ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) (α_ dP.T Q M).hom,
      ← associator_naturality_right_assoc N (dP.T ≫ Q) (dR.triangle.inv ▷ M ≫ (λ_ M).hom),
      ← whisker_exchange_assoc]
    congr 1
    bicategory
  -- (E3) the `Sh_P` block: region B2-B3-A3-A2 (interchange) with the rebracketing and the cancelled `T_R`
  have hE3 : (Q ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M)) ▷ (dS.T ≫ N) ≫
        (α_ Q (dR.T ≫ M) (dS.T ≫ N)).hom ≫ Q ◁ (α_ dR.T M (dS.T ≫ N)).hom ≫
        Q ◁ (dR.T ◁ (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom))) ≫
        Q ◁ (dR.triangle.inv ▷ (M ≫ N) ≫ (λ_ (M ≫ N)).hom) ≫ (α_ Q M N).inv =
      (Q ≫ M) ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom) := by
    -- move the `T_S`-removal back past the associators and interchange it with the `T_R`-insertion; then
    -- bring the `T_R`-insertion and -removal together through the associators and cancel them
    -- (`hom_inv_whiskerRight`); the residue is a pure coherence identity
    rw [← whiskerLeft_comp_assoc Q (α_ dR.T M (dS.T ≫ N)).hom
        (dR.T ◁ (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom))),
      ← associator_naturality_right dR.T M (dS.triangle.inv ▷ N ≫ (λ_ N).hom),
      whiskerLeft_comp_assoc Q ((dR.T ≫ M) ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom)) (α_ dR.T M N).hom,
      ← associator_naturality_right_assoc Q (dR.T ≫ M) (dS.triangle.inv ▷ N ≫ (λ_ N).hom),
      ← whisker_exchange_assoc,
      ← whiskerLeft_comp_assoc Q (α_ dR.T M N).hom (dR.triangle.inv ▷ (M ≫ N) ≫ (λ_ (M ≫ N)).hom),
      ← Category.assoc (α_ dR.T M N).hom, ← associator_naturality_left dR.triangle.inv M N,
      whiskerLeft_comp_assoc Q ((dR.triangle.inv ▷ M) ▷ N ≫ (α_ (𝟙 R) M N).hom) (λ_ (M ≫ N)).hom,
      whiskerLeft_comp_assoc Q ((dR.triangle.inv ▷ M) ▷ N) (α_ (𝟙 R) M N).hom,
      ← associator_naturality_middle_assoc Q (dR.triangle.inv ▷ M) N,
      ← comp_whiskerRight_assoc (Q ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M)) (Q ◁ (dR.triangle.inv ▷ M)) N,
      ← whiskerLeft_comp Q ((λ_ M).inv ≫ dR.triangle.hom ▷ M) (dR.triangle.inv ▷ M),
      Category.assoc (λ_ M).inv, hom_inv_whiskerRight dR.triangle M, Category.comp_id]
    conv_rhs => rw [← Category.comp_id ((Q ≫ M) ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom))]
    congr 1
    bicategory
  -- assembly: unfold the three `θ`, substitute (A), the cocycle, (C), (D), merge the `Sh`-blocks, and
  -- compare block by block
  rw [thetaUpper_hom, thetaUpper_hom, thetaUpper_hom, gamma_MN_Q dR dS dP M N Q, gammaUpper_cocycle,
    gamma_M_NTQ dR dS dP M N Q, gamma_N_QTM dR dS dP M N Q, hcA1, hcA2, hcA3]
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
  rw [hE1, hE2, hE3]

end ShadowDatum

end Cattrace
