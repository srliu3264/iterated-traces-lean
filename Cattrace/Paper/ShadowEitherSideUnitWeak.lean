import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Bicategory.Shadow
import Cattrace.Bicategory.ShadowUnitIffInvolutive
import Cattrace.Paper.ShadowEitherSideNatural
import Cattrace.Paper.ShadowEitherSideUnitLeftWeak
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismInvolutiveWeak

/-!
# The first unit triangle of the lower shadow over a WEAK symmetric monoidal bicategory: `θ_{M,U} ; Sh(l°_M) = Sh(r°_M)`

DAG node `lem_shadow_either_side_unit_lower_weak`: the weak twin (`dag/README.md`, the `_weak` rule for the two targets of
2026-11-11; the human's decision in `SETUP.md`) of `lem_shadow_either_side_unit_lower` (`Cattrace.Paper.ShadowEitherSideUnit`,
`ShadowDatum.thetaLower_leftUnitor`): the same statement over a symmetric monoidal bicategory in the FULLY WEAK sense of
Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`, `Cattrace.Bicategory.Monoidal.Weak.Symmetric`; Stay's
definitions as the paper recalls them, `literature/stay-compact-closed-bicategories/src/ccb.tex`, no strictness), where every
constraint of the structure — the tensorator `χ`, the unit constraint `ι`, the associator and unitor adjoint equivalences `a`, `L`,
`R` with their pseudonaturality 2-cells, the modifications `π`, `λ`, `μ`, `ρ`, the braiding `b` with `b_{(f,g)}`, the hexagon
modifications `R`, `S` and the syllepsis `ν` — is a genuine cell, none a cast.

Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), proof of Proposition 6.11, lines 1090-1111, Figure
`fig:shadow_isomorphism_unit` (`II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21, "one of the unit conditions", line
1110; "all regions commute by the naturality of the monoidal symmetry map and the unit maps", line 1111); Definition 2.12 (ii),
the left triangle of the unit diagram, lines 324-329.

## The statement

For a lower one-sided dualizability datum `d : ShadowDatum .lower A` (`Cattrace.Paper.ShadowEitherSide`, a structure over
`MonoidalBicategoryStruct B`, hence the same notion for the weak class: `T = d.T`, `△ = d.triangle : U_A ≅ T`), the lower
shadow functor `Sh = shadowFunctor d : B(A, A) ⥤ B(I, I)` (`def_shadow_functor_either_side`, now bound over
`BraidedMonoidalBicategoryStructWeak B` by the in-place generalization set S14) and the shadow isomorphism
`θ_{M,U} = thetaLower d d M (𝟙 A)` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`, over `SymmetricMonoidalBicategoryWeak B`
by the same set; `def_shadow_isomorphism_either_side_lower`), for `M : A ⟶ A`:

`θ_{M,U_A} ; Sh(l°_M) = Sh(r°_M)` as 2-cells `Sh(M ⊙ U_A) ⇒ Sh(M)`,

the field `θ_leftUnitor` of `Cattrace.ShadowStructure` for the lower weak shadow (`ShadowDatum.shadowStructure_weak`,
`Cattrace.Paper.ShadowEitherSideShadowWeak`, which imports this module and takes `thetaLower_leftUnitor_weak` as that field).
The text of the statement is byte for byte the quasistrict one; only the class binder differs, so for a quasistrict `B` (whose
class extends the weak one, `coord/changes/weak_classes.md`, design (P)) it specializes to `thetaLower_leftUnitor`. The words
`thetaLower`, `shadowFunctor` carry the same cells as before — the coherence cells inside `gammaLower`'s factors (`κ`, `σ`) are
now genuine under the weak instance; nothing in the statement text names a cast.

## Proof (the node's five steps; the re-plan of 2026-11-12 through the involutivity of `θ`)

Write `Sh := shadowFunctor d`, `U := 𝟙 A`, `θ_{X,Y} := thetaLower d d X Y` for `X, Y : A ⟶ A` (the datum `d` of `A` in both
places), and `⟨α⟩ := Sh.map α`.

1. *Why the hexagon alone does not give this triangle.* The claim does not follow from the hexagon (H), the naturality (N) and
   the other unit triangle: in the one-object bicategory of the group `ℤ/2 = {e, s}` (strict, identity 2-cells only) with values
   in `Set`, `⟨e⟩ = {0}`, `⟨s⟩ = {0, 1}`, `θ_{s,e} = θ_{s,s} = ` the swap of `{0, 1}`, `θ_{e,e} = θ_{e,s} = id`, (H) holds at all
   eight triples, (N) is empty, `θ_{e,g} ; r = l` holds, and `θ_{s,e} ; l = r` fails. So one more input is needed: the
   involutivity of `θ` (step 3), which is where the symmetry of `B` (the syllepsis) enters, in the paper's region `A2 → A3` of
   Figure 6.15.
2. *Equivalence with the involutivity* (`lem_shadow_unit_right_iff_involutive`, `Cattrace.Bicategory.ShadowUnitIffInvolutive`,
   (b): `ShadowPreStructure.θ_leftUnitor_iff_involutive_unit`). For the shadow pre-structure at the datum `d` — `Sh` with `θ`,
   (N) `thetaLower_naturality_left/right d d` (`Cattrace.Paper.ShadowEitherSideNatural`, `lem_shadow_either_side_natural_lower`,
   generalized in place to the weak class: its text is cast-free) and (H) `thetaLower_hexagon_weak d d d`
   (`Cattrace.Bicategory.Monoidal.Weak.ShadowEitherSideAssoc`, G2's `lem_shadow_either_side_assoc_lower_weak`) — the other unit
   triangle `θ_{U,M} ; ⟨r°_M⟩ = ⟨l°_M⟩` holds by `lem_shadow_unit_left_of_hexagon` (`ShadowPreStructure.θ_rightUnitor_of_hexagon`:
   the hexagon at `(U, U, M)`-type triples with the unit in the middle slot, the naturality rewrites through `θ_{M,P}`, the
   triangle `a ; (M ◁ l°) = r° ▷ P`, cancellation of the isomorphism `⟨r°_M ▷ P⟩ ; θ_{M,P}` and the coherence of `B`). Hence
   the claim `θ_{M,U} ; ⟨l°_M⟩ = ⟨r°_M⟩` reads `θ_{M,U} ; θ_{U,M} ; ⟨r°_M⟩ = ⟨r°_M⟩`, which holds iff `θ_{M,U} ; θ_{U,M} = id`
   since `⟨r°_M⟩` is an isomorphism.
3. *Involutivity.* `θ_{M,N} ; θ_{N,M} = id` for all `M : R ⟶ S`, `N : S ⟶ R` is `lem_shadow_isomorphism_involutive_lower_weak`
   (unstated at this writing; expected declaration `ShadowDatum.thetaLower_involutive_weak dR dS M N`): unfolding `θ` twice
   (`thetaLower_hom`), the cusp factors `⟨N ◁ ((△_R⁻¹ ▷ M) ; l°_M)⟩ ; ⟨N ◁ (l°_M⁻¹ ; (△_R ▷ M))⟩` cancel, so the claim is
   `γ_{M,N} ; γ_{N,M} = id` conjugated by the isomorphism `⟨M ◁ (l°_N⁻¹ ; (△_S ▷ N))⟩`; with `γ = κ ; σ ; κ⁻¹` this is the
   involutivity of the necklace swap, `σ_{R,S}(M,N) ; σ_{S,R}(N,M) = id` (`lem_necklace_swap_involutive_lower_weak`), proved
   region by region from the modification axiom of the syllepsis `ν` at the boxes, coevaluations and evaluations, the
   structure-only identity at the cyclic shift (`lem_cyclic_shift_braiding_syllepsis_compat`) and the unit cells
   (`lem_syllepsis_unit_unit_weak`, `lem_braiding_unit_weak`). Here it is used at `(R, S) = (A, A)`, `(M, N) = (M, U)`.
4. *Conclusion.* By step 3 `θ_{M,U} ; θ_{U,M} = id`, so by step 2 `θ_{M,U} ; ⟨l°_M⟩ = ⟨r°_M⟩`.
5. *Where Figure 6.15 went.* Its unitor regions `Z2-Z3-A2-A1` and `Y3-X5-A4-A3` are absorbed in step 2, and its contraction
   region `A2 → A3` (the double loop rearranged and contracted) is replaced by the involutivity of step 3, a statement about the
   necklace alone; no cusp on `U_{A'}` and no strictification theorem is needed (the former route through
   `lem_shadow_rearrangement_unit_contraction_lower_weak`, the triangle rotation, the zigzag transport and the pair-swap core
   is bypassed).

## The Lean proof, once its two inputs exist (stage 3)

The abstract lemma is stated for a pre-structure over a whole bicategory, `ShadowPreStructure (sh : ∀ R : B, (R ⟶ R) ⥤ T)`,
while this theorem has a single datum `d` at the single 0-cell `A`. Two routes, both one object only:
(i) the pre-structure of `d` on the one-object full sub-bicategory `InducedBicategory B (fun _ : PUnit => A)`
(`Mathlib.CategoryTheory.Bicategory.InducedBicategory`: its hom-categories, associators and unitors are those of `B`
definitionally), `sh _ := Sh`, `θ := θ`, `θ_naturality_left/right := thetaLower_naturality_left/right d d`,
`θ_hexagon := thetaLower_hexagon_weak d d d`; then
`exact (S.θ_leftUnitor_iff_involutive_unit M).mpr (thetaLower_involutive_weak d d M (𝟙 A))`;
(ii) replay the two abstract proofs at `d` (about 40 lines): `θ_id_comp_eq`, `θ_id_eq`, `θ_rightUnitor_of_hexagon` with
`thetaLower_hexagon_weak d d d`, `thetaLower_naturality_left/right d d`, `Bicategory.triangle`, `cancel_epi`, the `bicategory`
tactic, then `rw [← cancel_mono (Sh.map (ρ_ M).hom)]` and the involutivity.
For a family `δ : ∀ A, ShadowDatum .lower A` (the use in `ShadowEitherSideShadowWeak`) route (i) is the pre-structure
`{θ := thetaLower (δ _) (δ _), …}` on `B` itself.

Conventions: composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` its `α ; β`); `λ_`, `ρ_` are the unitors
`l°`, `r°` of `B` for `⊙`; `◁`, `▷` the whiskerings.

Imports: the modules of the node's statement dependencies (`ShadowEitherSide`, `ShadowIsomorphism`, `Weak.Symmetric`,
`DualizableWeak`, `Shadow`) and of its stated proof dependencies (`ShadowUnitIffInvolutive`, `ShadowEitherSideNatural`); the
hexagon twin and the involutivity twin add their import lines when they are stated (`stages/2-statements.md` §3.7).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- **The first unit triangle of the lower shadow over a weak symmetric monoidal bicategory** (DAG node
`lem_shadow_either_side_unit_lower_weak`; Campbell–Ponto, proof of Proposition 6.11, Figure 6.15, `iterated_traces.tex`
lines 1110-1111; Definition 2.12 (ii), lines 324-329): `θ_{M,U_A} ; Sh(l°_M) = Sh(r°_M)` as 2-cells `Sh(M ⊙ U_A) ⇒ Sh(M)`,
where `Sh = shadowFunctor d` is the lower shadow functor of the datum `d` and `θ_{M,U} = thetaLower d d M (𝟙 A)`; the field
`θ_leftUnitor` of `ShadowDatum.shadowStructure_weak`. The weak twin of `thetaLower_leftUnitor`: the same text over
`SymmetricMonoidalBicategoryWeak B`, every structure cell genuine.

**Proof** (the module docstring, steps 1-5). The triangle does not follow from the hexagon and the naturality alone (the
`ℤ/2` counterexample, step 1). By `lem_shadow_unit_left_of_hexagon` the other triangle `θ_{U,M} ; Sh(r°_M) = Sh(l°_M)` does
follow from them, so the claim is equivalent to `θ_{M,U} ; θ_{U,M} = id` (`ShadowPreStructure.θ_leftUnitor_iff_involutive_unit`,
`lem_shadow_unit_right_iff_involutive` (b), at the one-object pre-structure of `d`: `θ := thetaLower d d`,
(N) `thetaLower_naturality_left/right d d`, (H) `thetaLower_hexagon_weak d d d`). That involutivity is
`lem_shadow_isomorphism_involutive_lower_weak` at `(M, U)`: the cusps cancel, and `γ_{M,U} ; γ_{U,M} = id` is the
involutivity of the necklace swap (`lem_necklace_swap_involutive_lower_weak`: the modification axiom of the syllepsis
region by region, the structure-only identity at the cyclic shift, the unit cells). Lean, when both inputs exist:
`(S.θ_leftUnitor_iff_involutive_unit M).mpr (thetaLower_involutive_weak d d M (𝟙 A))` with `S` the pre-structure of `d` on
`InducedBicategory B (fun _ : PUnit => A)`, or a 40-line replay of the abstract proofs at `d`.
(2026-11-14, G3 hand UE, at the proof: the involutivity twin's declaration is named `thetaLower_involutive_weak`, module
`Cattrace.Bicategory.Monoidal.ShadowIsomorphismInvolutiveWeak`, per G4 hand S1's INTERFACE.md of 05:2xZ — the three
references above were updated from the expected `thetaLower_involutive`; nothing else of the text changed.) -/
theorem thetaLower_leftUnitor_weak :
    (thetaLower d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ M).hom =
      (shadowFunctor d).map (ρ_ M).hom := by
  -- steps 2 + 4 of the docstring with the sibling node's theorem in place of re-deriving it: the other unit triangle
  -- `thetaLower_rightUnitor_weak` (`lem_shadow_either_side_unit_left_lower_weak`) rewrites `Sh(l°_M)` as
  -- `θ_{U,M} ; Sh(r°_M)`, and the involutivity `θ_{M,U} ; θ_{U,M} = 𝟙` (`lem_shadow_isomorphism_involutive_lower_weak`
  -- at `(M, U)`) finishes
  rw [← thetaLower_rightUnitor_weak d M, ← Category.assoc, thetaLower_involutive_weak d d M (𝟙 A), Category.id_comp]

end ShadowDatum

end Cattrace
