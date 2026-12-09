import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper
import Cattrace.Bicategory.Monoidal.Weak.ShadowRearrangementCocycleUpper

/-!
# The hexagon axiom for the upper shadow isomorphism `θ^{up}` over a WEAK symmetric monoidal bicategory

DAG node `lem_shadow_either_side_assoc_upper_weak`: the weak twin (`dag/README.md`, the `_weak` rule for the two targets of
2026-11-11; the human's decision in `SETUP.md`) of `lem_shadow_either_side_assoc_upper` (`Cattrace.Paper.ShadowEitherSideAssocUpper`,
`ShadowDatum.thetaUpper_hexagon`): the same statement over a symmetric monoidal bicategory in the FULLY WEAK sense of
Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`, `Cattrace.Bicategory.Monoidal.Weak.Symmetric`; Stay's
definitions as the paper recalls them, `literature/stay-compact-closed-bicategories/src/ccb.tex`, no strictness), where every
constraint of the structure — the tensorator `χ`, the unit constraint `ι`, the associator and unitor adjoint equivalences `a`, `L`,
`R` with their adjoint inverses `a^•`, `L^•`, `R^•` and pseudonaturality 2-cells, the modifications `π`, `λ`, `μ`, `ρ`, the braiding
`b` with `b_{(f,g)}`, the hexagon modifications `R`, `S` and the syllepsis `ν` — is a genuine cell, none a cast.

Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), proof of Proposition 6.11, lines 1109-1111, Figure
`fig:shadow_isomorphism_assoc` (`II-shadow_isomorphism_assoc.tex`; PDF Figure 6.14, p. 21), read for the upper side (the braiding
before `M`, the second shadow `⟨⟨−⟩⟩` of Theorem 6.18); Definition 2.12 (i), the hexagon of a shadow, lines 318-323.

## The statement

For upper one-sided dualizability data `dR : ShadowDatum .upper R`, `dS`, `dP` (`Cattrace.Paper.ShadowEitherSide`, a structure
over `MonoidalBicategoryStruct B`, hence the same notion for the weak class: `T_X = dX.T`, `△_X = dX.triangle : U_X ≅ T_X`), the
upper shadow functors `Sh_X = shadowFunctor dX : B(X, X) ⥤ B(I, I)` (`def_shadow_functor_either_side`, bound over
`BraidedMonoidalBicategoryStructWeak B` since the in-place generalization set `coord/changes/weak_generalization.md`, landing
20261114T014010-G1-421123) and the upper shadow isomorphism `θ^{up}_{M,N} = thetaUpper dR dS M N : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)`
(`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`, over `SymmetricMonoidalBicategoryWeak B` by the same set;
`def_shadow_isomorphism_either_side_upper`, with `def_shadow_rearrangement_either_side_upper` and
`def_shadow_functor_upper_transport` inside it), for `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R`:

`θ^{up}_{M⊙N,Q} ; Sh_P(a°⁻¹_{Q,M,N}) = Sh_R(a°_{M,N,Q}) ; θ^{up}_{M,N⊙Q} ; Sh_S(a°_{N,Q,M}) ; θ^{up}_{N,Q⊙M}`

as 2-cells `Sh_R((M ⊙ N) ⊙ Q) ⇒ Sh_P((Q ⊙ M) ⊙ N)` — axiom (i) of Definition 2.12 in the shape of the field
`Cattrace.ShadowStructure.θ_hexagon`, the mirror statement of `thetaLower_hexagon` and of its twin `thetaLower_hexagon_weak`.
The text of the statement is byte for byte the quasistrict `thetaUpper_hexagon`; only the class binder differs, so for a
quasistrict `B` (whose class extends the weak one, design (P) of `coord/changes/weak_classes.md`) this theorem specializes to it.

## Proof (the node's four steps; the seven regions of Figure 6.14 read over the weak structure)

1. **Unfolding.** Both sides are the boundary of the figure, whose twelve nodes `Z2, Z3, Y3, X5, A1, A2, A3, B1, B2, B3, C1, C2`
   are the upper shadows of `M N Q` with the upper triangles `T_S`, `T_P`, `T_R` inserted at the places shown (right-bracketed,
   `T_X` grouped with the 1-cell that follows it): `Z2 = Sh_R(M N Q)`, `Z3 = Sh_R(M T_S N Q)`, `Y3 = Sh_S(N Q T_R M)`,
   `X5 = Sh_S(N Q M)`, `A1 = Sh_S(N T_P Q M)`, `A2 = Sh_P(Q M T_S N)`, `A3 = Sh_P(Q M N)`, `B1 = Sh_S(N T_P Q T_R M)`,
   `B2 = Sh_P(Q T_R M T_S N)`, `B3 = Sh_P(Q T_R M N)`, `C1 = Sh_R(M T_S N T_P Q)`, `C2 = Sh_R(M N T_P Q)`. The left column
   `Z2 → Z3 → Y3 → X5` is `θ^{up}_{M,N⊙Q}`, the bottom row `X5 → A1 → A2 → A3` is `θ^{up}_{N,Q⊙M}`, the top row and right
   column `Z2 → C2 → B3 → A3` is `θ^{up}_{M⊙N,Q}`; the arrows `△_X`, `△_X⁻¹` insert and remove the upper triangle word `T_X`
   on the strand of `X`, and `γ` is `γ^{up}` of the pair named by the outer loop. The upper words `T_X` carry genuine `R^•`,
   `a^•`, `L` factors but enter every region as fixed 1-cells; `shadowFunctor` and `T` are side-generic, so the claim has the
   shape of the lower one.
2. **The three interchange squares** (`Z2-Z3-C1-C2`, `Y3-X5-A1-B1`, `B2-B3-A3-A2`): inserting `T_S` on the strand `S` between `M`
   and `N` and removing or inserting `T_P`, `T_R` on another strand are 2-cells acting on disjoint factors of a composite in a
   hom-category, so they commute by the interchange law (`whisker_exchange`) and the naturality of the associators `a°` of `B`,
   under the functor `Sh`; the bracketings are identified by the coherence of `B`. No monoidal-structure cell is moved: generic.
3. **The three naturality squares of `γ^{up}`** (`Z3-Y3-B1-C1`, `B1-B2-A2-A1` in the second variable, `C2-C1-B2-B3` in the first):
   `Sh_R(ins or rem on a factor) ; γ^{up} = γ^{up} ; Sh_S(the same 2-cell transported)`, the naturality of `γ^{up}` in its two
   arguments (`lem_shadow_rearrangement_natural_upper`, `gammaUpper_natural_left/right` of
   `Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper` — generalized in place by the same set, so available over the
   weak class as it stands; the step 2 of `lem_shadow_either_side_natural_upper_weak`).
4. **The cocycle triangle and the assembly** (`C1 → B1 → B2` against `C1 → B2`):
   `γ^{up}_{M⊙(T_S⊙N),Q} = Sh_R(a°) ; γ^{up}_{M,N⊙(T_P⊙Q)} ; Sh_S(a°) ; γ^{up}_{N,Q⊙(T_R⊙M)} ; Sh_P(a°)` is
   `lem_shadow_rearrangement_cocycle_upper_weak`, the one weak-specific input (over weak `B` its two residues are genuine
   coherence identities: (O°) of the monoidal structure, `lem_shadow_three_block_openings_agree_upper_weak`; (Σ°) of the braiding
   and the syllepsis, `lem_shadow_three_block_swaps_compose_upper_weak`). With it the seven regions paste to the hexagon exactly as
   in the quasistrict proof (`thetaUpper_hexagon`, `Paper/ShadowEitherSideAssocUpper.lean`, l. 177 ff.): associativity of
   composition in `B(I, I)`, functoriality of `Sh`, the interchange law and the coherence of `B` for the `Sh(a°)` suppressed by the
   figure. Equivalently (consistency check), the claim is the transport along `β` (`shadowTransportIso`) of the hexagon for the
   mirror pair `(Sh°, θ°)`, `thetaUpper_eq_mirror`.

Lean (stage 3, G1 hand S14): the quasistrict proof of `thetaUpper_hexagon` (`Paper/ShadowEitherSideAssocUpper.lean`
l. 177-254) transcribed with `gammaUpper_cocycle_weak` and `closedAssocUpper_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowRearrangementCocycleUpper`, G2) in place of `gammaUpper_cocycle` and `closedAssocUpper`;
the private scaffolding (`ins_rem`, `rem_ins`, the three naturality squares solved for the shorter `γ^{up}`) is restated below over
the weak class, from `gammaUpper_natural_left/right` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper`, re-typed in
place). Everything else is Mathlib's bicategory calculus (`whisker_exchange`, associator naturality, the `bicategory` tactic).
The only `sorry` in the axiom trail is `gammaMirror_cocycle_weak`, the cocycle twin's named sorry (its residues (O°), (Σ°)).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

section HexagonAux

/-! Private scaffolding (the quasistrict module's `HexagonAux`, over the weak class): the triangle insertion `l°⁻¹ ; (△ ▷ N)` and removal `(△⁻¹ ▷ N) ; l°` cancel, and the
three naturality squares of `γ^{up}` (regions 2-4 of the figure) solved for the `γ^{up}` of the shorter 1-cells. -/

omit [SymmetricMonoidalBicategoryWeak B] in
/-- Inserting the triangle `t : U_X ≅ T` in front of `N` and removing it is the identity. -/
private theorem ins_rem {X Y : B} {T : X ⟶ X} (t : 𝟙 X ≅ T) (N : X ⟶ Y) :
    ((λ_ N).inv ≫ t.hom ▷ N) ≫ (t.inv ▷ N ≫ (λ_ N).hom) = 𝟙 N := by
  simp

omit [SymmetricMonoidalBicategoryWeak B] in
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

/-- **The hexagon axiom for `θ^{up}` over a weak symmetric monoidal bicategory** (DAG node
`lem_shadow_either_side_assoc_upper_weak`; Campbell–Ponto, proof of Proposition 6.11, lines 1109-1111, Figure
`fig:shadow_isomorphism_assoc`, PDF 6.14, read for the upper side; Definition 2.12 (i), lines 318-323): for upper data `dR`,
`dS`, `dP` and `M : R → S`, `N : S → P`, `Q : P → R`,
`θ^{up}_{M⊙N,Q} ; Sh_P(a°⁻¹_{Q,M,N}) = Sh_R(a°_{M,N,Q}) ; θ^{up}_{M,N⊙Q} ; Sh_S(a°_{N,Q,M}) ; θ^{up}_{N,Q⊙M}`
as 2-cells `Sh_R((M ⊙ N) ⊙ Q) ⇒ Sh_P((Q ⊙ M) ⊙ N)`: axiom (i) of Definition 2.12 in the shape of the field
`Cattrace.ShadowStructure.θ_hexagon`. The weak twin of `thetaUpper_hexagon`: the same text over
`SymmetricMonoidalBicategoryWeak B`, every structure cell genuine.

**Proof** (the module docstring, steps 1-4; Figure 6.14). Both sides are the boundary of the figure, whose twelve nodes
`Z2, Z3, Y3, X5, A1, A2, A3, B1, B2, B3, C1, C2` are the upper shadows of `M N Q` with the upper triangles `T_S`, `T_P`, `T_R`
inserted at the places shown; the left column is `θ^{up}_{M,N⊙Q}`, the bottom row `θ^{up}_{N,Q⊙M}`, and `Z2 → C2 → B3 → A3`
is `θ^{up}_{M⊙N,Q}`. The figure is tiled by three interchange squares `Z2-Z3-C1-C2`, `Y3-X5-A1-B1`, `B2-B3-A3-A2`
(`whisker_exchange` and associator naturality under `Sh`: generic), three naturality squares of `γ^{up}`, `Z3-Y3-B1-C1` and
`B1-B2-A2-A1` (second variable, `gammaUpper_natural_right`) and `C2-C1-B2-B3` (first variable, `gammaUpper_natural_left`;
`lem_shadow_rearrangement_natural_upper`, bound over the weak class), and the triangle of three `γ^{up}`'s `C1-B1-B2`, the
weak upper cocycle `γ^{up}_{M⊙(T_S⊙N),Q} = Sh(a°) ; γ^{up}_{M,N⊙(T_P⊙Q)} ; Sh(a°) ; γ^{up}_{N,Q⊙(T_R⊙M)} ; Sh(a°)`
(`lem_shadow_rearrangement_cocycle_upper_weak`, whose residues (O°), (Σ°) are genuine coherence identities over weak `B`).
Composing the seven regions gives the boundary; the associators `Sh(a°)` suppressed by the figure are fixed rebracketings,
equal to those of the statement by the coherence of `B` and the naturality of `a°` in the inserted and removed triangles.
Lean: the proof of `thetaUpper_hexagon` (`Paper/ShadowEitherSideAssocUpper.lean`) with `gammaUpper_cocycle_weak` in place
of `gammaUpper_cocycle` (axiom trail: `sorryAx` through that named sorry only). ∎ -/
theorem thetaUpper_hexagon_weak (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) :
    (thetaUpper dR dP (M ≫ N) Q).hom ≫ (shadowFunctor dP).map (α_ Q M N).inv =
      (shadowFunctor dR).map (α_ M N Q).hom ≫ (thetaUpper dR dS M (N ≫ Q)).hom ≫
        (shadowFunctor dS).map (α_ N Q M).hom ≫ (thetaUpper dS dP N (Q ≫ M)).hom := by
  -- the three rebracketings of the cocycle, unfolded
  have hcA1 : (closedAssocUpper_weak dR dS dP M N Q).hom = (shadowFunctor dR).map
      ((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ≫ M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) := rfl
  have hcA2 : (closedAssocUpper_weak dS dP dR N Q M).hom = (shadowFunctor dS).map
      ((α_ N (dP.T ≫ Q) (dR.T ≫ M)).hom ≫ N ◁ (α_ dP.T Q (dR.T ≫ M)).hom) := rfl
  have hcA3 : (closedAssocUpper_weak dP dR dS Q M N).hom = (shadowFunctor dP).map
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
  rw [thetaUpper_hom, thetaUpper_hom, thetaUpper_hom, gamma_MN_Q dR dS dP M N Q, gammaUpper_cocycle_weak,
    gamma_M_NTQ dR dS dP M N Q, gamma_N_QTM dR dS dP M N Q, hcA1, hcA2, hcA3]
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
  rw [hE1, hE2, hE3]

end ShadowDatum

end Cattrace
