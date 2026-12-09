import Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNaturalMirror

/-!
# Naturality of the mirror rearrangement `γ°` (upper side, on the mirror functors)

DAG node `lem_shadow_rearrangement_natural_mirror` (the child of `lem_shadow_rearrangement_natural_upper`
carrying its `sorry`, AGENTS.md §5): the lower proof of `lem_shadow_rearrangement_natural_lower`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementNatural`, G3) read through the mirror dictionary of
`def_shadow_functor_either_side` on the mirror functors `Sh°`. Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems*: not stated; implicit in the "natural isomorphism `θ`" of Definition
2.12 applied to the arrow `γ` of Figure `fig:shadow_isomorphism` (PDF Figure 6.13, p. 21), whose regions
"commute by the naturality of the monoidal symmetry map and the unit maps" (line 1111), read for the second
shadow of Theorem 6.18 (lines 1244-1257, PDF Figure 6.26(B)).

Setting as in `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`: `B` a symmetric monoidal bicategory,
upper data `dR : ShadowDatum .upper R`, `dS : ShadowDatum .upper S` with duals `R' = dR.dual`, `S' = dS.dual`,
`C'_R = dR.coev : I → R' ⊗ R`, `E'_R = dR.ev : R ⊗ R' → I`, triangle 1-cells `T_R = dR.T`, `T_S = dS.T`; the mirror
functors `Sh°_R`, `Sh°_S` (`Cattrace.Paper.ShadowUpperTransport`, braiding after `M`) and the mirror
rearrangement `γ°_{M,N} = gammaMirror dR dS M N : Sh°_R(M ⊙ (T_S ⊙ N)) ≅ Sh°_S(N ⊙ (T_R ⊙ M))`, `κ° ; σ° ; κ°⁻¹`
(`gammaMirror_eq`). Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); for 2-cells `α : M ⇒ M'`,
`β : N ⇒ N'` the node writes `α ⊙ β := (α ▷ N) ; (M' ◁ β)`, so
`ξ := α ⊙ (T_S ◁ β) = (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β)) : M ⊙ (T_S ⊙ N) ⇒ M' ⊙ (T_S ⊙ N')` and
`ξ' := β ⊙ (T_R ◁ α) : N ⊙ (T_R ⊙ M) ⇒ N' ⊙ (T_R ⊙ M')`.

## Statement

`gammaMirror_natural`: `Sh°_R(ξ) ; γ°_{M',N'} = γ°_{M,N} ; Sh°_S(ξ')` as 2-cells
`Sh°_R(M ⊙ (T_S ⊙ N)) ⇒ Sh°_S(N' ⊙ (T_R ⊙ M'))`. Its conjugate by the transport `β : Sh° ≅ Sh` is the naturality
of the upper rearrangement `γ^{up}`, proved from it in `Cattrace.Bicategory.Monoidal.ShadowRearrangementNaturalUpper`
(`gammaUpper_natural`, node `lem_shadow_rearrangement_natural_upper`, which imports this module).

## Proof (the node's steps 1-3, the mirrors of the lower steps 1-3)

Write `Φ^{mir}(α, β) := necklaceMapMirror dR dS α β = R•_I ◁ ((C'_R ⊗ C'_S) ◁ (((1 ⊗ α) ⊗ (1' ⊗ β)) ▷
(P^{mir}_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I)))` for the action of `α, β` on the mirrored necklace
`Φ^{mir}_{R,S}(M, N) = necklaceMirror dR dS M N`, and `Φ'^{mir}(β, α) = necklaceMapMirror dS dR β α` for the same on
`Φ^{mir}_{S,R}(N, M)` with `(1' ⊗ β) ⊗ (1 ⊗ α)` (`1 := U_{R'}`, `1' := U_{S'}`). Every step is a *transport
square* `Transports e e' ξ ζ` (`ξ ; e' = e ; ζ`, `Cattrace.Bicategory.TransportSquare`, `lem_transport_square_calculus`).

1. **`κ°` is natural**: `Sh°_R(ξ) ; κ°_{R,S}(M', N') = κ°_{R,S}(M, N) ; Φ^{mir}(α, β)`: `kappaMirror_natural` of
   `Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNaturalMirror` (node
   `lem_shadow_rearrangement_kappa_natural_mirror`), cell by cell through the twenty cells of `κ°`.
2. **`σ°` is natural** (`sigmaMirror_natural`): `Φ^{mir}(α, β) ; σ°_{R,S}(M', N') = σ°_{R,S}(M, N) ; Φ'^{mir}(β, α)`.
   Of `s1Mirror`, `s2Mirror`, (s3°) `cyclicShiftMirrorBraid` (`Θ^{mir}`, `lem_cyclic_shift_braiding_compat_mirror`),
   `s4Mirror` only `s2° = (braidNat (1' ⊗ N) (1 ⊗ M)).symm` meets `M`, `N`; it is natural by `braidNat_natural`
   (`lem_braiding_naturality_2cell_natural`, as `braidNat_transports`), which carries `(1 ⊗ α) ⊗ (1' ⊗ β)` to
   `(1' ⊗ β) ⊗ (1 ⊗ α)` (`s2Mirror_transports`); `s1°` (`braidUnitRunitInvIso`, `lem_braiding_unit`, and
   `b_{(C'_S,C'_R)}⁻¹`), (s3°), `s4°` pass by the interchange law (`Transports.whiskerRight_exchange`,
   `Transports.whiskerLeft_exchange`, `mathlib_whisker_exchange`), and the coherence cells of `≪⊗≫` are natural
   (`Transports.bicategoricalIsoComp`, the `bicategory` tactic, `mathlib_associator_unitor_naturality`).
3. **Assembly**: `γ° = κ° ≪≫ σ° ≪≫ κ°⁻¹` (`gammaMirror_eq`). Steps 1–2 give
   `Sh°_R(ξ) ; κ°_{R,S}(M', N') ; σ°_{R,S}(M', N') = κ°_{R,S}(M, N) ; σ°_{R,S}(M, N) ; Φ'^{mir}(β, α)`, and step 1 for
   `(S, R, N, M)` with `(β, α)` gives `Sh°_S(ξ') ; κ°_{S,R}(N', M') = κ°_{S,R}(N, M) ; Φ'^{mir}(β, α)`, i.e.
   `Φ'^{mir}(β, α) ; κ°_{S,R}(N', M')⁻¹ = κ°_{S,R}(N, M)⁻¹ ; Sh°_S(ξ')` (`kappaMirror_natural_inv`, `Iso.comp_inv_eq`).
   Composing gives the claim.

## Conventions

As in `ShadowRearrangementUpper`: `1 := U_{R'}`, `1' := U_{S'}`, `I := unitObj B`; `a•`, `L•`, `R•` are `assocInv`,
`lunitInv`, `runitInv`; `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'`. Every 2-cell `U ⊗ η` is written with its type,
`(tensorFun B).map₂ ((𝟙 (𝟙 X) ×ₘ η : _ ⟶ _))`, because a bare `𝟙 (𝟙 X) ×ₘ η` does not elaborate when its expected
type is still unknown.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)

/-- (s2°) is natural in `M` and `N`: `b_{(1' ⊗ N, 1 ⊗ M)}⁻¹` carries `b ◁ ((1 ⊗ α) ⊗ (1' ⊗ β))` to
`((1' ⊗ β) ⊗ (1 ⊗ α)) ▷ b` (`braidNat_natural`, `lem_braiding_naturality_2cell_natural`). -/
theorem s2Mirror_transports {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    Transports (s2Mirror dR dS M N) (s2Mirror dR dS M' N')
      (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ◁ (tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N')))))
      ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) : ((𝟙 dS.dual ⊗ₘ N) ×ₘ (𝟙 dR.dual ⊗ₘ M)) ⟶ ((𝟙 dS.dual ⊗ₘ N') ×ₘ (𝟙 dR.dual ⊗ₘ M')))) ▷ braid (dS.dual ⊗ R) (dR.dual ⊗ S)) :=
  (braidNat_transports ((tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N')))) ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))))).symm

/-- **`σ°` is natural in `M` and `N`** (step 2 of the node): `Φ^{mir}(α, β) ; σ°_{R,S}(M', N') = σ°_{R,S}(M, N) ;
Φ'^{mir}(β, α)`. -/
theorem sigmaMirror_natural {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    necklaceMapMirror dR dS α β ≫ (sigmaMirror dR dS M' N').hom =
      (sigmaMirror dR dS M N).hom ≫ necklaceMapMirror dS dR β α := by
  have h : Transports (sigmaMirror dR dS M N) (sigmaMirror dR dS M' N')
      (necklaceMapMirror dR dS α β) (necklaceMapMirror dS dR β α) := by
    unfold sigmaMirror
    refine Transports.bicategoricalIsoComp (Transports.refl _) ?_
      (Transports.bicategoricalIsoComp
        (Transports.whiskerRight_exchange (s1Mirror dR dS)
          ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N')))) ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ?_
      (Transports.bicategoricalIsoComp
        (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft (dS.coev ⊗ₘ dR.coev)
          (Transports.whiskerRight (s2Mirror_transports dR dS α β) _))) ?_
      (Transports.bicategoricalIsoComp
        (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft (dS.coev ⊗ₘ dR.coev)
          (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) : ((𝟙 dS.dual ⊗ₘ N) ×ₘ (𝟙 dR.dual ⊗ₘ M)) ⟶ ((𝟙 dS.dual ⊗ₘ N') ×ₘ (𝟙 dR.dual ⊗ₘ M'))))) _))) ?_
      (Transports.bicategoricalIsoComp
        (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft (dS.coev ⊗ₘ dR.coev)
          (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) : ((𝟙 dS.dual ⊗ₘ N) ×ₘ (𝟙 dR.dual ⊗ₘ M)) ⟶ ((𝟙 dS.dual ⊗ₘ N') ×ₘ (𝟙 dR.dual ⊗ₘ M'))))) _))) ?_
        (Transports.refl _)))))
    all_goals
      unfold Transports
      simp only [necklaceMapMirror]
      bicategory
  exact h

/-- The naturality of `κ°` read for its inverse: `Φ^{mir}(α, β) ; κ°_{M',N'}⁻¹ = κ°_{M,N}⁻¹ ; Sh°_R(ξ)`
(`Iso.comp_inv_eq` applied to `kappaMirror_natural`). -/
theorem kappaMirror_natural_inv {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    necklaceMapMirror dR dS α β ≫ (kappaMirror dR dS M' N').inv =
      (kappaMirror dR dS M N).inv ≫ (mirrorShadowFunctor dR).map (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) := by
  rw [Iso.comp_inv_eq, Category.assoc, kappaMirror_natural, Iso.inv_hom_id_assoc]

/-- **`γ°` is natural in `M` and `N`** (DAG node `lem_shadow_rearrangement_natural_mirror`): for 1-cells
`M, M' : R → S`, `N, N' : S → R` and 2-cells `α : M ⇒ M'`, `β : N ⇒ N'`,
`Sh°_R(α ⊙ (T_S ◁ β)) ; γ°_{M',N'} = γ°_{M,N} ; Sh°_S(β ⊙ (T_R ◁ α))` as 2-cells
`Sh°_R(M ⊙ (T_S ⊙ N)) ⇒ Sh°_S(N' ⊙ (T_R ⊙ M'))` on the mirror functors, where
`α ⊙ (T_S ◁ β) = (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β))`.

Proof: `γ° = κ° ; σ° ; κ°⁻¹` (`gammaMirror_eq`); `κ°` is natural (`kappaMirror_natural`, step 1), `σ°` is natural
(`sigmaMirror_natural`, step 2), and the naturality of `κ°_{S,R}(N, M)` at `(β, α)` inverted
(`kappaMirror_natural_inv`) is the naturality of `κ°⁻¹` (step 3); the three squares compose. -/
theorem gammaMirror_natural {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    (mirrorShadowFunctor dR).map (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) ≫
        (gammaMirror dR dS M' N').hom =
      (gammaMirror dR dS M N).hom ≫
        (mirrorShadowFunctor dS).map (β ▷ (dR.T ≫ M) ≫ N' ◁ (dR.T ◁ α)) := by
  simp only [gammaMirror, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, kappaMirror_natural, Category.assoc, ← Category.assoc (necklaceMapMirror dR dS α β),
    sigmaMirror_natural, Category.assoc, kappaMirror_natural_inv]
  simp only [Category.assoc]

end ShadowDatum

end Cattrace
