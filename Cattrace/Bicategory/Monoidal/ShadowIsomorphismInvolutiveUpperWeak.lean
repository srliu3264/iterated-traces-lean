import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveUpperWeak

/-!
# Involutivity of the upper shadow isomorphism `θ^{up}` over a WEAK symmetric monoidal bicategory

DAG node `lem_shadow_isomorphism_involutive_upper_weak` (G1; the upper mirror of G4's `lem_shadow_isomorphism_involutive_lower_weak`,
`Cattrace.Bicategory.Monoidal.ShadowIsomorphismInvolutiveWeak`, `thetaLower_involutive_weak`): over a symmetric monoidal bicategory `B` in
the FULLY WEAK sense of Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`; every constraint a genuine cell),

`θ^{up}_{M,N} ; θ^{up}_{N,M} = id_{Sh_R(M ⊙ N)}`

for upper data `dR`, `dS` and `M : R ⟶ S`, `N : S ⟶ R`, where `θ^{up}_{M,N} = thetaUpper dR dS M N : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)`
(`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`, `def_shadow_isomorphism_either_side_upper`, re-typed over the weak class by the
in-place generalization set, landing 20261114T014010-G1-421123).

Source: as for `lem_necklace_swap_involutive_upper_weak` — the agent's statement, the upper mirror of G4's re-plan of 2026-11-12: it
replaces the region `A2 → A3` of Campbell–Ponto's Figure 6.15 (proof of Proposition 6.11, `iterated_traces.tex` l. 1090-1111), read for
the second shadow of Theorem 6.18 (l. 1244-1257). With the hexagon (`thetaUpper_hexagon_weak`) and the naturality of `θ^{up}`, this
involutivity is equivalent to the unit axiom `θ^{up}_{M,U} ; Sh(l°) = Sh(r°)` (`lem_shadow_unit_right_iff_involutive`,
`Cattrace.Bicategory.ShadowUnitIffInvolutive`), which does not follow from the hexagon alone (the `ℤ/2` counterexample).

## The statement

`(thetaUpper dR dS M N).hom ≫ (thetaUpper dS dR N M).hom = 𝟙 ((shadowFunctor dR).obj (M ≫ N))`, an endo-2-cell of
`Sh_R(M ⊙ N)` in `B(I, I)`. No quasistrict lemma of this content exists in the library (the quasistrict unit route proves the unit axiom
directly through the pair-swap cast chain).

## Proof (the node's four steps)

1. **Unfold** `θ^{up}` at `(M, N)` and at `(N, M)` (`thetaUpper_hom`): `θ^{up}_{M,N} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ^{up}_{M,N} ;
   Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))` and `θ^{up}_{N,M} = Sh_S(N ◁ (l°_M⁻¹ ; (△_R ▷ M))) ; γ^{up}_{N,M} ; Sh_R(M ◁ ((△_S⁻¹ ▷ N) ; l°_N))`.
2. **The cusps cancel.** The middle factor `Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; Sh_S(N ◁ (l°_M⁻¹ ; (△_R ▷ M)))` is `Sh_S(N ◁ ((△_R⁻¹ ; △_R) ▷ M))
   = id` (`Functor.map_comp`, `whiskerLeft_comp`, `comp_whiskerRight`, `Iso.inv_hom_id`); so `θ^{up}_{M,N} ; θ^{up}_{N,M} =
   Sh_R(ins) ; γ^{up}_{M,N} ; γ^{up}_{N,M} ; Sh_R(ins)⁻¹` with `ins = M ◁ (l°_N⁻¹ ; (△_S ▷ N))`, and the claim is equivalent to
   `γ^{up}_{M,N} ; γ^{up}_{N,M} = id` (conjugation by the isomorphism `Sh_R(ins)`).
3. **`γ^{up}`-involutivity is `σ°`-involutivity.** `γ^{up}_{M,N} = β⁻¹ ; γ°_{M,N} ; β` (`gammaUpper_eq`,
   `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`; `β = shadowTransportIso`, `Cattrace.Paper.ShadowUpperTransport`), so
   `γ^{up}_{M,N} ; γ^{up}_{N,M} = β⁻¹ ; γ°_{M,N} ; γ°_{N,M} ; β` (`Iso.hom_inv_id_assoc`), and `γ°_{M,N} = κ°_{R,S}(M,N) ; σ°_{R,S}(M,N) ;
   κ°_{S,R}(N,M)⁻¹` (`gammaMirror_eq`), so `γ°_{M,N} ; γ°_{N,M} = κ° ; σ°_{R,S}(M,N) ; σ°_{S,R}(N,M) ; κ°⁻¹` (`Iso.inv_hom_id_assoc`): the
   claim is equivalent to `σ°_{R,S}(M,N) ; σ°_{S,R}(N,M) = id`.
4. **That is `sigmaMirror_involutive_weak dR dS M N`** (`Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveUpperWeak`,
   `lem_necklace_swap_involutive_upper_weak`: region by region from the modification axiom of the syllepsis at the coevaluations, the
   boxes and the evaluations, the structure-only identity at the mirrored cyclic shift, and `syllepsis_unit_unit_weak` at the ends).
   Lean (stage 3, G1 hand S14, G4's recipe for `thetaLower_involutive_weak`): `simp only [thetaUpper, gammaUpper, gammaMirror,
   thetaRemove_eq, Iso.trans_hom, Iso.symm_hom, Category.assoc]` unfolds everything (the three are definitions, `thetaRemove_eq` is
   rfl); then `simp only [Iso.inv_hom_id_assoc, reassoc_of% sigmaMirror_involutive_weak dR dS M N, Iso.hom_inv_id_assoc, Iso.hom_inv_id]`
   cancels the cusps, `β`, `κ°` and the insertion around the involutive swap. The only `sorry` in the axiom trail is
   `sigmaMirror_involutive_weak` (the necklace twin's named sorry).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **Involutivity of the upper shadow isomorphism over a weak symmetric monoidal bicategory** (DAG node
`lem_shadow_isomorphism_involutive_upper_weak`; the upper mirror of G4's `thetaLower_involutive_weak`; replaces the region `A2 → A3` of
Campbell–Ponto's Figure 6.15, proof of Proposition 6.11, l. 1090-1111, read for the second shadow of Theorem 6.18):
`θ^{up}_{M,N} ; θ^{up}_{N,M} = id_{Sh_R(M ⊙ N)}`, with `θ^{up} = thetaUpper` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`).

**Proof** (the module docstring, steps 1-4). Unfold both `θ^{up}` (`thetaUpper_hom`); the two cusp factors in the middle cancel
(`Sh_S(N ◁ ((△_R⁻¹ ; △_R) ▷ M)) = id`), leaving `Sh_R(ins) ; γ^{up}_{M,N} ; γ^{up}_{N,M} ; Sh_R(ins)⁻¹`; by `gammaUpper_eq` and
`gammaMirror_eq` the middle is `β⁻¹ ; κ° ; σ°_{R,S}(M,N) ; σ°_{S,R}(N,M) ; κ°⁻¹ ; β`, and `σ°_{R,S}(M,N) ; σ°_{S,R}(N,M) = id` is
`sigmaMirror_involutive_weak dR dS M N` (`lem_necklace_swap_involutive_upper_weak`: the syllepsis modification axiom region by region,
the structure-only identity at `P^{mir}`, `syllepsis_unit_unit_weak` at the ends). The conjugations collapse to the identity. ∎ -/
theorem thetaUpper_involutive_weak :
    (thetaUpper dR dS M N).hom ≫ (thetaUpper dS dR N M).hom = 𝟙 _ := by
  -- (1) unfold `θ^{up}`, `γ^{up}` and `γ°` (all definitions); (θ3) at `(R, S)` is the inverse of (θ1) at `(S, R)`
  -- (`thetaRemove_eq`, rfl); the mirror of G4's `thetaLower_involutive_weak`, with the transports `β` in addition.
  simp only [thetaUpper, gammaUpper, gammaMirror, thetaRemove_eq, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- (2) the cusps cancel, (3) `β_S ; β_S⁻¹` and `κ°_{S,R}(N,M)⁻¹ ; κ°_{S,R}(N,M)` cancel, (4) the mirrored necklace
  -- swap is involutive, then `κ°_{R,S}(M,N)`, `β_R⁻¹ ; β_R` and the insertion `Sh_R(ins)` cancel against their inverses.
  simp only [Iso.inv_hom_id_assoc, reassoc_of% sigmaMirror_involutive_weak dR dS M N, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id]

end ShadowDatum

end Cattrace
