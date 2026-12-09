import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Paper.ShadowEitherSideUnitLeftUpperWeak
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismInvolutiveUpperWeak

/-!
# The unit axiom of the upper shadow isomorphism, `U_A` on the right — the weak twin (statement)

DAG node `lem_shadow_either_side_unit_upper_weak` (G3's; the weak twin, `dag/README.md`'s `_weak` rule, of
`lem_shadow_either_side_unit_upper` = `thetaUpper_leftUnitor` of `Cattrace.Paper.ShadowEitherSideUnitUpper`): the same
statement, word for word, over a symmetric monoidal bicategory in the FULLY WEAK sense of Definitions 6.3 and 6.10
(`Cattrace.SymmetricMonoidalBicategoryWeak`, `def_symmetric_monoidal_bicategory_weak`; the human's direction of
2026-11-11, `SETUP.md`), for the upper shadow functor `Sh_A = shadowFunctor d` (`Cattrace.Paper.ShadowEitherSide`,
bound `[BraidedMonoidalBicategoryStructWeak B]` in S14's generalization set) and the upper shadow isomorphism
`θ^{up} = thetaUpper` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`, bound `[SymmetricMonoidalBicategoryWeak B]`
there): for an upper one-sided dualizability datum `d` for `A` and `M ∈ B(A, A)`,

`θ^{up}_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)` as 2-cells `Sh_A(M ⊙ U_A) ⇒ Sh_A(M)`,

the shape of the field `Cattrace.ShadowStructure.θ_leftUnitor` (`Cattrace.Bicategory.Shadow`), taken by the weak upper
shadow structure `shadowStructureUpper_weak` (`Cattrace.Paper.ShadowEitherSideShadowUpperWeak`) in one application.
This module states the theorem; its proof is the named `sorry` below, with the plan in the docstring. Conventions as
in `Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper` and the quasistrict module.
(2026-11-14: PROVED — steps (2)-(4) of the plan in one `rw` chain from the other triangle `thetaUpper_rightUnitor_weak` and G1's
involutivity `thetaUpper_involutive_weak` at `(M, U)`; imports of those two modules added.)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- **Axiom (U), first triangle of Definition 2.12 (ii), for the upper shadow isomorphism over a weak symmetric
monoidal bicategory** (DAG node `lem_shadow_either_side_unit_upper_weak`, the weak twin of `thetaUpper_leftUnitor`,
`Cattrace.Paper.ShadowEitherSideUnitUpper`): `θ^{up}_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)`.

SOURCE: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
`literature/iterated_traces-src/iterated_traces.tex`: proof of Theorem 6.18, lines 1244-1257 ("Proposition 6.11 implies
there is a second shadow", PDF Figure 6.26 (B)), read as the mirror of the proof of Proposition 6.11 (lines 1090-1111;
the unit condition is Figure 6.15, line 1110, `fig:shadow_isomorphism_unit`) with the braiding before `M`; Definition
2.12 (ii), lines 324-329; over the weak Definitions 6.3 and 6.10 (lines 940-1000).

PROOF PLAN (the node's steps 1-4 = G4's re-plan of 2026-11-12 for the lower side, mirrored). Write `Sh = shadowFunctor d`,
`θ = thetaUpper d d`, `U = 𝟙 A`. This triangle does NOT follow from the hexagon and the other triangle (the ℤ/2 model
of the node: `θ_{e,·} = id`, `θ_{s,e} = θ_{s,s} = swap` satisfies both but not this); given them it is EQUIVALENT to
the involutivity of `θ^{up}`.
(1) The upper pre-structure at `A`: naturality of `θ` in both variables (`lem_shadow_either_side_natural_upper_weak`,
Lean `thetaUpper_naturality_left/right d d`, S14's re-bound `Cattrace.Paper.ShadowEitherSideNaturalUpper` l. 101, 153)
and the hexagon (G1's `lem_shadow_either_side_assoc_upper_weak`, Lean `thetaUpper_hexagon_weak d d d`), hence the other
triangle `θ_{U,X} ; Sh(r°_X) = Sh(l°_X)` (`thetaUpper_rightUnitor_weak`, `Cattrace.Paper.ShadowEitherSideUnitLeftUpperWeak`).
(2) `lem_shadow_unit_right_iff_involutive` (b) at the pair `(M, U)`: `θ_{M,U} ; Sh(l°_M) = Sh(r°_M) ⟺ θ_{M,U} ; θ_{U,M} = 𝟙`
— substitute `Sh(l°_M) = θ_{U,M} ; Sh(r°_M)` from (1) and cancel the isomorphism `Sh(r°_M)` (`cancel_mono`); Lean
`Cattrace.ShadowPreStructure.θ_leftUnitor_iff_involutive_unit` (`Cattrace.Bicategory.ShadowUnitIffInvolutive` l. 138),
a four-line proof whose one-datum transcription at `A` is the same four lines.
(3) Involutivity at `(M, U)`: `θ^{up}_{M,U} ; θ^{up}_{U,M} = 𝟙` — G1's `lem_shadow_isomorphism_involutive_upper_weak`
(there reduced, cancelling the two cusp cells and the transports `β` of `θ^{up} = β⁻¹ ; θ° ; β`, to the involutivity of
the mirrored necklace swap, `lem_necklace_swap_involutive_upper_weak`: the modification axiom of the syllepsis `ν` at the
boxes, coevaluations and evaluations, `lem_cyclic_shift_braiding_syllepsis_compat_mirror` at `P^{mir}`,
`lem_syllepsis_unit_unit_weak` at the ends). This is where the symmetry of `B` enters.
(4) (2) ⇐ with (3) is the claim. With data at every 0-cell the same route is `ShadowPreStructure.toShadowStructure`
(`θ_leftUnitor X := (θ_leftUnitor_iff_involutive_unit X).mpr (h X (𝟙 _))`), the form `shadowStructureUpper_weak` can use.
WEAK CONTENT: the hexagon twin's cocycle (G2's `lem_shadow_rearrangement_cocycle_upper_weak`; residue twins (O°)
`lem_shadow_three_block_openings_agree_upper_weak`, (Σ°) `lem_shadow_three_block_swaps_compose_upper_weak`,
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.2, md5 ebec281a94dac1f533371d6a85d28a6b) and the involutivity
twin; here nothing beyond (2). Estimate: 0.2-0.3 hd once both twins are landed (route (ii), direct); route (i),
strictification, is not used — the quasistrict unit proof (contraction/rotation/zigzag, `Cattrace.Paper.ShadowEitherSideUnitUpper`)
is NOT re-proved: the re-plan replaces it.
EDGE CASES CHECKED: `M = U`: `Sh(λ_ U) = Sh(ρ_ U)` (`unitors_equal`), so the claim is `θ^{up}_{U,U} = 𝟙`, which (2) turns
into `θ_{U,U} ; θ_{U,U} = 𝟙` given `θ_{U,U} ; Sh(r°) = Sh(l°)`: consistent. Typing: `thetaUpper d d M (𝟙 A) :
Sh(M ⊙ U) ≅ Sh(U ⊙ M)`, `(λ_ M).hom : U ⊙ M ⟶ M`, `(ρ_ M).hom : M ⊙ U ⟶ M`, both sides `Sh(M ⊙ U) ⟶ Sh(M)` —
the original's text verbatim. -/
theorem thetaUpper_leftUnitor_weak :
    (thetaUpper d d M (𝟙 A)).hom ≫ (shadowFunctor d).map (λ_ M).hom = (shadowFunctor d).map (ρ_ M).hom := by
  rw [← thetaUpper_rightUnitor_weak d M, ← Category.assoc,
    thetaUpper_involutive_weak (dR := d) (dS := d) (M := M) (N := 𝟙 A), Category.id_comp]

end ShadowDatum

end Cattrace
