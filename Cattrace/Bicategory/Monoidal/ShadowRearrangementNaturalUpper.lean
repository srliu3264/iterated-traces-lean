import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.ShadowTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalMirror

/-!
# Naturality of the rearrangement `γ^{up}` (upper side)

DAG node `lem_shadow_rearrangement_natural_upper` (G1's split by side of `lem_shadow_rearrangement_natural`;
the lower side is `Cattrace.Bicategory.Monoidal.ShadowRearrangementNatural`, G3; the `sorry` of the upper side is the
child node `lem_shadow_rearrangement_natural_mirror`, `Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalMirror`). Campbell–Ponto, *Iterated
traces in 2-categories and Lefschetz theorems*: not stated; implicit in the "natural isomorphism `θ`" of
Definition 2.12 applied to the arrow `γ` of Figure `fig:shadow_isomorphism` (PDF Figure 6.13, p. 21), whose
regions "commute by the naturality of the monoidal symmetry map and the unit maps" (line 1111), read for the
second shadow of Theorem 6.18 (lines 1244-1257, PDF Figure 6.26(B)) through the mirror dictionary of
`def_shadow_functor_either_side`.

Setting as in `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`: `B` a symmetric monoidal bicategory,
upper data `dR : ShadowDatum .upper R`, `dS : ShadowDatum .upper S` with duals `R' = dR.dual`, `S' = dS.dual`,
`C'_R = dR.coev : I → R' ⊗ R`, `E'_R = dR.ev : R ⊗ R' → I`, triangle 1-cells `T_R = dR.T`, `T_S = dS.T`; the upper
shadow functors `Sh_R`, `Sh_S` (braiding before `M`, `Cattrace.Paper.ShadowEitherSide`), the mirror functors
`Sh°_R`, `Sh°_S` (braiding after `M`) and the transport `β : Sh° ≅ Sh` with components
`β_X = shadowTransportIso d X` (`Cattrace.Paper.ShadowUpperTransport`); the mirror rearrangement
`γ°_{M,N} = gammaMirror dR dS M N : Sh°_R(M ⊙ (T_S ⊙ N)) ≅ Sh°_S(N ⊙ (T_R ⊙ M))`, `κ° ; σ° ; κ°⁻¹`, and the upper
rearrangement `γ^{up}_{M,N} = gammaUpper dR dS M N = β_{M ⊙ (T_S ⊙ N)}⁻¹ ; γ°_{M,N} ; β_{N ⊙ (T_R ⊙ M)}`
(`gammaUpper_eq`). Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); for 2-cells `α : M ⇒ M'`,
`β : N ⇒ N'` the node writes `α ⊙ β := (α ▷ N) ; (M' ◁ β)`, so
`ξ := α ⊙ (T_S ◁ β) = (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β)) : M ⊙ (T_S ⊙ N) ⇒ M' ⊙ (T_S ⊙ N')` and
`ξ' := β ⊙ (T_R ◁ α) : N ⊙ (T_R ⊙ M) ⇒ N' ⊙ (T_R ⊙ M')`.

## Statements

* `gammaMirror_natural` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalMirror`, node
  `lem_shadow_rearrangement_natural_mirror`, the one `sorry`, imported): `Sh°_R(ξ) ; γ°_{M',N'} = γ°_{M,N} ; Sh°_S(ξ')`,
  the lower proof read through the mirror dictionary.
* `gammaUpper_natural` (**proved** from it; the node's step 5, the conjugation by the transport `β`):
  `Sh_R(ξ) ; γ^{up}_{M',N'} = γ^{up}_{M,N} ; Sh_S(ξ')` as 2-cells `Sh_R(M ⊙ (T_S ⊙ N)) ⇒ Sh_S(N' ⊙ (T_R ⊙ M'))`, the
  exact shape of `gammaLower_natural` with upper data and `gammaUpper`.
* `gammaUpper_natural_left`, `gammaUpper_natural_right`: the two one-variable cases (`β = 1_N`, `α = 1_M`),
  as on the lower side.

This module has no `sorry`: the genuine content, the naturality of `γ°` on the mirror functors (every
cell of `κ°`, `σ°` is a structure 2-cell natural in the 1-cells it involves), is the child module's theorem; the
passage to `γ^{up}` is formal and is formalized here, as G2 proposed (`gammaUpper_eq_transport`,
`shadowTransportIso_naturality`).

## Conventions

As in `ShadowRearrangementUpper`: `1 := U_{R'}`, `1' := U_{S'}`, `I := unitObj B`; `a•`, `L•`, `R•` are `assocInv`,
`lunitInv`, `runitInv`; `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)

/-- The naturality of the transport read for its inverse: `Sh_A(ζ) ; β_Y⁻¹ = β_X⁻¹ ; Sh°_A(ζ)` for
`ζ : X ⇒ Y` (the node's step 3, Mathlib's `NatIso.naturality_1`, from `shadowTransportIso_naturality`). -/
theorem shadowFunctor_map_comp_shadowTransportIso_inv {A : B} (d : ShadowDatum .upper A) {X Y : A ⟶ A}
    (ζ : X ⟶ Y) :
    (shadowFunctor d).map ζ ≫ (shadowTransportIso d Y).inv =
      (shadowTransportIso d X).inv ≫ (mirrorShadowFunctor d).map ζ := by
  rw [Iso.comp_inv_eq, Category.assoc, shadowTransportIso_naturality, Iso.inv_hom_id_assoc]

/-- **`γ^{up}` is natural in `M` and `N`** (DAG node `lem_shadow_rearrangement_natural_upper`; Campbell–Ponto,
implicit in the "natural isomorphism `θ`" of Definition 2.12 applied to Figure 6.13, PDF p. 21, read for the
second shadow of Theorem 6.18): for 1-cells `M, M' : R → S`, `N, N' : S → R` and 2-cells `α : M ⇒ M'`,
`β : N ⇒ N'`, `Sh_R(α ⊙ (T_S ◁ β)) ; γ^{up}_{M',N'} = γ^{up}_{M,N} ; Sh_S(β ⊙ (T_R ◁ α))` as 2-cells
`Sh_R(M ⊙ (T_S ⊙ N)) ⇒ Sh_S(N' ⊙ (T_R ⊙ M'))`, where `α ⊙ (T_S ◁ β) = (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β))` (the
node's `α ⊙ β := (α ▷ N) ; (M' ◁ β)`); the upper analogue of `gammaLower_natural`.

Proof (the node's step 3, the conjugation by the transport `β`; step 2 is `gammaMirror_natural` of the child module).
`γ^{up}_{M,N} = β_{M ⊙ (T_S ⊙ N)}⁻¹ ; γ°_{M,N} ; β_{N ⊙ (T_R ⊙ M)}` (`gammaUpper_eq`). Then
`Sh_R(ξ) ; γ^{up}_{M',N'} = Sh_R(ξ) ; β⁻¹_{M' ⊙ (T_S ⊙ N')} ; γ°_{M',N'} ; β_{N' ⊙ (T_R ⊙ M')}
= β⁻¹_{M ⊙ (T_S ⊙ N)} ; Sh°_R(ξ) ; γ°_{M',N'} ; β_{N' ⊙ (T_R ⊙ M')}` (naturality of `β⁻¹` at `ξ`,
`shadowFunctor_map_comp_shadowTransportIso_inv`) `= β⁻¹_{M ⊙ (T_S ⊙ N)} ; γ°_{M,N} ; Sh°_S(ξ') ; β_{N' ⊙ (T_R ⊙ M')}`
(`gammaMirror_natural`) `= β⁻¹_{M ⊙ (T_S ⊙ N)} ; γ°_{M,N} ; β_{N ⊙ (T_R ⊙ M)} ; Sh_S(ξ')` (naturality of `β` at `ξ'`,
`shadowTransportIso_naturality`) `= γ^{up}_{M,N} ; Sh_S(ξ')`. -/
theorem gammaUpper_natural {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    (shadowFunctor dR).map (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) ≫ (gammaUpper dR dS M' N').hom =
      (gammaUpper dR dS M N).hom ≫ (shadowFunctor dS).map (β ▷ (dR.T ≫ M) ≫ N' ◁ (dR.T ◁ α)) := by
  have h1 := shadowFunctor_map_comp_shadowTransportIso_inv dR (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β))
  have h2 := shadowTransportIso_naturality dS (β ▷ (dR.T ≫ M) ≫ N' ◁ (dR.T ◁ α))
  have h3 := gammaMirror_natural dR dS α β
  simp only [gammaUpper, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((mirrorShadowFunctor dR).map _), h3]
  simp only [Category.assoc]
  rw [h2]

/-- Naturality of `γ^{up}` in `M` alone (`β = 1_N` in `gammaUpper_natural`):
`Sh_R(α ▷ (T_S ⊙ N)) ; γ^{up}_{M',N} = γ^{up}_{M,N} ; Sh_S(N ◁ (T_R ◁ α))`. -/
theorem gammaUpper_natural_left {M M' : R ⟶ S} (N : S ⟶ R) (α : M ⟶ M') :
    (shadowFunctor dR).map (α ▷ (dS.T ≫ N)) ≫ (gammaUpper dR dS M' N).hom =
      (gammaUpper dR dS M N).hom ≫ (shadowFunctor dS).map (N ◁ (dR.T ◁ α)) := by
  simpa using gammaUpper_natural dR dS α (𝟙 N)

/-- Naturality of `γ^{up}` in `N` alone (`α = 1_M` in `gammaUpper_natural`):
`Sh_R(M ◁ (T_S ◁ β)) ; γ^{up}_{M,N'} = γ^{up}_{M,N} ; Sh_S(β ▷ (T_R ⊙ M))`. -/
theorem gammaUpper_natural_right (M : R ⟶ S) {N N' : S ⟶ R} (β : N ⟶ N') :
    (shadowFunctor dR).map (M ◁ (dS.T ◁ β)) ≫ (gammaUpper dR dS M N').hom =
      (gammaUpper dR dS M N).hom ≫ (shadowFunctor dS).map (β ▷ (dR.T ≫ M)) := by
  simpa using gammaUpper_natural dR dS (𝟙 M) β

end ShadowDatum

end Cattrace
