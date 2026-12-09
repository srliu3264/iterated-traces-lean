import Cattrace.Bicategory.Monoidal.ShadowRearrangementSigmaNatural

/-!
# Naturality of the rearrangement `γ` (lower side)

DAG node `lem_shadow_rearrangement_natural` (lower half; the upper half waits for the mirrored cyclic
shift, as `def_shadow_rearrangement_either_side` does). Campbell–Ponto, *Iterated traces in 2-categories
and Lefschetz theorems*: not stated; implicit in the "natural isomorphism `θ`" of Definition 2.12 applied
to the arrow `γ` of Figure `fig:shadow_isomorphism` (PDF Figure 6.13, p. 21), whose regions "commute by
the naturality of the monoidal symmetry map and the unit maps" (line 1111).

Setting as in `Cattrace.Bicategory.Monoidal.ShadowRearrangement`: `B` a symmetric monoidal bicategory,
lower data `dR : ShadowDatum .lower R`, `dS : ShadowDatum .lower S` with duals `R' = dR.dual`, `S' = dS.dual`,
`C'_R = dR.coev`, `E'_R = dR.ev`, triangle 1-cells `T_R = dR.T`, `T_S = dS.T`, shadow functors `Sh_R`, `Sh_S`
(`Cattrace.Paper.ShadowEitherSide`), and `γ_{M,N} = gammaLower dR dS M N : Sh_R(M ⊙ (T_S ⊙ N)) ≅ Sh_S(N ⊙ (T_R ⊙ M))`.
Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); for 2-cells `α : M ⇒ M'`, `β : N ⇒ N'` the node
writes `α ⊙ β := (α ▷ N) ; (M' ◁ β)`, so `α ⊙ (T_S ◁ β) = (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β)) :
M ⊙ (T_S ⊙ N) ⇒ M' ⊙ (T_S ⊙ N')`.

## Statement

`gammaLower_natural`: `Sh_R(α ⊙ (T_S ◁ β)) ; γ_{M',N'} = γ_{M,N} ; Sh_S(β ⊙ (T_R ◁ α))` as 2-cells
`Sh_R(M ⊙ (T_S ⊙ N)) ⇒ Sh_S(N' ⊙ (T_R ⊙ M'))`; `gammaLower_natural_left`, `gammaLower_natural_right` are the
two one-variable cases (`β = 1_N`, `α = 1_M`), which follow.

## Proof (the node's three steps)

Write `Φ(α, β) := L•_I ◁ ((C'_S ⊗ C'_R) ◁ (((β ⊗ 1_{1'}) ⊗ (α ⊗ 1_1)) ▷ (P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I)))` for the
action of `α, β` on the necklace `Φ_{R,S}(M, N) = necklaceLower dR dS M N` (the 2-cell
`(tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙))` whiskered into place), and
`Φ'(β, α)` for the same on `Φ_{S,R}(N, M)` with `((α ⊗ 1) ⊗ (β ⊗ 1'))`.

1. **`κ` is natural**: `Sh_R(α ⊙ (T_S ◁ β)) ; κ_{R,S}(M', N') = κ_{R,S}(M, N) ; Φ(α, β)`. `κ` is the composite of
   the twenty cells `k1`–`k20` of `kappaLower`, each whiskered into place and glued by `≪⊗≫` (associators and
   unitors of `B`). Move the 2-cell placed on the source past the cells one at a time: `Sh_R(α ⊙ (T_S ◁ β))`
   is `C'_R ◁ (((α ⊙ (T_S ◁ β)) ⊗ 1_1) ▷ (b ⊙ E'_R))` (`shadowFunctor_lower_map`), and
   - `k1` (six inverse tensorators `tensorRightComp`) turns `(α ⊙ (T_S ◁ β)) ⊗ 1_1` into
     `(α ⊗ 1_1) ⊙ ⋯ ⊙ (β ⊗ 1_1)` by the naturality of the tensorator, `(tensorFun B).mapComp_natural_left/right`
     (`lem_tensorator_natural`, Mathlib `Pseudofunctor.mapComp_naturality_left/right`); after this step `α` sits
     on the factor `M ⊗ 1` and `β` on `N ⊗ 1` and every later cell meets at most one of them;
   - `k2`, `k9` (naturality of `L•`, `R` at `M`, `N`, under `− ⊗ 1`): the pseudonaturality 2-cells of `L•`, `R`
     are natural in the 1-cell, `StrongTrans.naturality_naturality` (`mathlib_pseudonatural_transformation`), and the
     tensorators around them by `lem_tensorator_natural`; `α` moves from `M ⊗ 1` to `(U_I ⊗ M) ⊗ 1`, `β` from
     `N ⊗ 1` to `(N ⊗ U_I) ⊗ 1`;
   - `k3`, `k10` (`blockInterchange`): `unitBlockMerge`, `blockUnitMerge` are natural in both blocks (tensorator
     naturality and the naturality of `l°`, `r°`, `mathlib_associator_unitor_naturality`), so `blockInterchange` is;
   - `k8`, `k11`, `k12` (naturality of `a`, `a•` at a triple containing `M` or `N`, with `tensorIdRight`):
     `StrongTrans.naturality_naturality` for `a`, `a•` and the naturality of `(tensorFun B).map₂`;
   - `k13` (`unitBlockMerge (N ⊗ 1') (M ⊗ 1)`): natural in both blocks; the 2-cells `β ⊗ 1_{1'}`, `α ⊗ 1_1`
     combine into `(β ⊗ 1_{1'}) ⊗ (α ⊗ 1_1)`;
   - `k4`–`k7`, `k14`–`k20` involve neither `M` nor `N` (fixed cells: `lunitInvTensor`, `k5`, `k6`,
     `unitBlockMerge dS.coev dR.coev`, `k14`, `pentagonInvPair`, `k16`, `rightTwoUnitor`, `k18`,
     `unitBlockMerge dR.ev dS.ev`, `unitorsAgreeIso`): the 2-cell on `M`, `N` sits on another factor of the
     composite and passes by the interchange law, `whisker_exchange` (`mathlib_whisker_exchange`);
   - the coherence isomorphisms inserted by `≪⊗≫` are natural (`bicategory` tactic / the naturality of `α_`, `λ_`,
     `ρ_`).
   Formally: `(shadowFunctor dR).map (α ▷ _ ≫ M' ◁ (dS.T ◁ β)) ≫ (kappaLower dR dS M' N').hom =
   (kappaLower dR dS M N).hom ≫ Φ(α, β)`: `Cattrace.ShadowDatum.kappaLower_natural` of
   `Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNatural` (node `lem_shadow_rearrangement_kappa_natural_lower`,
   with `Φ(α, β) = necklaceMap dR dS α β`), proved by a backward induction over the tails `kappaTail_j` of `κ`, one
   cell at a time.
2. **`σ` is natural**: `Φ(α, β) ; σ_{R,S}(M', N') = σ_{R,S}(M, N) ; Φ'(β, α)`. Of `s1`, `s2`, (s3)
   `cyclicShiftBraid`, `s4` only `s2 = (braidNat (M ⊗ 1) (N ⊗ 1')).symm` meets `M`, `N`; it is natural by
   `braidNat_natural_inv` (`lem_braiding_naturality_2cell_natural`, `Cattrace.Bicategory.Monoidal.BraidingNaturality`),
   which also turns `(β ⊗ 1_{1'}) ⊗ (α ⊗ 1_1)` into `(α ⊗ 1_1) ⊗ (β ⊗ 1_{1'})`; `s1`, (s3), `s4` pass by
   `whisker_exchange`, the coherence isomorphisms by naturality: `Cattrace.ShadowDatum.sigmaLower_natural` of
   `Cattrace.Bicategory.Monoidal.ShadowRearrangementSigmaNatural` (node `lem_shadow_rearrangement_sigma_natural_lower`).
3. **Assembly** (this module; `kappaLower_natural_inv` is the inverse form of step 1): `γ = κ ≪≫ σ ≪≫ κ⁻¹` (`gammaLower_eq`). Steps 1–2 give
   `Sh_R(α ⊙ (T_S ◁ β)) ; κ_{R,S}(M', N') ; σ_{R,S}(M', N') = κ_{R,S}(M, N) ; σ_{R,S}(M, N) ; Φ'(β, α)`, and step 1
   for `(S, R, N, M)` gives `Sh_S(β ⊙ (T_R ◁ α)) ; κ_{S,R}(N', M') = κ_{S,R}(N, M) ; Φ'(β, α)`, i.e.
   `Φ'(β, α) ; κ_{S,R}(N', M')⁻¹ = κ_{S,R}(N, M)⁻¹ ; Sh_S(β ⊙ (T_R ◁ α))` (an inverse of a natural
   isomorphism is natural; `Iso.inv_comp_eq`, `Iso.comp_inv_eq`). Composing gives the claim.

Conventions as in `ShadowRearrangement`: `1 := U_{R'}`, `1' := U_{S'}`, `I := unitObj B`; `a•`, `L•`, `R•` are
`assocInv`, `lunitInv`, `runitInv`; `P_{R,S} = cyclicShift R R' S S'`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S)

/-- The inverse form of step 1 (`kappaLower_natural`): an inverse of a natural isomorphism is natural,
`Φ(α, β) ; κ_{M',N'}⁻¹ = κ_{M,N}⁻¹ ; Sh_R(α ⊙ (T_S ◁ β))`. -/
theorem kappaLower_natural_inv {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    necklaceMap dR dS α β ≫ (kappaLower dR dS M' N').inv =
      (kappaLower dR dS M N).inv ≫ (shadowFunctor dR).map (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) := by
  rw [Iso.comp_inv_eq, Category.assoc, kappaLower_natural, Iso.inv_hom_id_assoc]

/-- **`γ` is natural in `M` and `N`** (DAG node `lem_shadow_rearrangement_natural`, lower side; Campbell–Ponto,
implicit in the "natural isomorphism `θ`" of Definition 2.12 applied to Figure 6.13, PDF p. 21): for 1-cells
`M, M' : R → S`, `N, N' : S → R` and 2-cells `α : M ⇒ M'`, `β : N ⇒ N'`,
`Sh_R(α ⊙ (T_S ◁ β)) ; γ_{M',N'} = γ_{M,N} ; Sh_S(β ⊙ (T_R ◁ α))` as 2-cells
`Sh_R(M ⊙ (T_S ⊙ N)) ⇒ Sh_S(N' ⊙ (T_R ⊙ M'))`, where `α ⊙ (T_S ◁ β) = (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β))` (the
node's `α ⊙ β := (α ▷ N) ; (M' ◁ β)`).

Proof (the node's three steps; the details are in the module docstring): `γ = κ ; σ ; κ⁻¹`
(`gammaLower_eq`), and every factor of `κ` (`k1`–`k20`) and of `σ` (`s1`, `s2`, `cyclicShiftBraid`, `s4`) is
one of: a tensorator cell (`tensorRightComp`, `unitBlockMerge`, …), natural in the 1-cells by
`Pseudofunctor.mapComp_naturality_left/right` and the naturality of `(tensorFun B).map₂`
(`lem_tensorator_natural`); a pseudonaturality 2-cell of `L•`, `R`, `a`, `a•` (`k2`, `k9`, `k8`, `k11`, `k12`) or
of `b` (`s2`), natural in the 1-cell by `StrongTrans.naturality_naturality`
(`mathlib_pseudonatural_transformation`) resp. `braidNat_natural_inv` (`lem_braiding_naturality_2cell_natural`);
an associator or unitor of `B` for `⊙`, natural (`mathlib_associator_unitor_naturality`, the coherence cells of
`≪⊗≫`); or a fixed cell involving neither `M` nor `N` (`k4`–`k7`, `k14`–`k20`, `s1`, (s3), `s4`), past which the
2-cell on `M`, `N` moves by the interchange law (`mathlib_whisker_exchange`). Hence (1)
`Sh_R(α ⊙ (T_S ◁ β)) ; κ_{R,S}(M', N') = κ_{R,S}(M, N) ; Φ(α, β)` with `Φ(α, β)` the 2-cell
`((β ⊗ 1) ⊗ (α ⊗ 1))` whiskered onto the necklace, (2) `Φ(α, β) ; σ(M', N') = σ(M, N) ; Φ'(β, α)`, (3) the same as
(1) for `κ_{S,R}(N, M)`, inverted (`Iso.comp_inv_eq`); composing (1), (2), (3) is the claim. -/
theorem gammaLower_natural {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    (shadowFunctor dR).map (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) ≫ (gammaLower dR dS M' N').hom =
      (gammaLower dR dS M N).hom ≫ (shadowFunctor dS).map (β ▷ (dR.T ≫ M) ≫ N' ◁ (dR.T ◁ α)) := by
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, kappaLower_natural, Category.assoc, ← Category.assoc (necklaceMap dR dS α β),
    sigmaLower_natural, Category.assoc, kappaLower_natural_inv]
  simp only [Category.assoc]

/-- Naturality of `γ` in `M` alone (`β = 1_N` in `gammaLower_natural`):
`Sh_R(α ▷ (T_S ⊙ N)) ; γ_{M',N} = γ_{M,N} ; Sh_S(N ◁ (T_R ◁ α))`. -/
theorem gammaLower_natural_left {M M' : R ⟶ S} (N : S ⟶ R) (α : M ⟶ M') :
    (shadowFunctor dR).map (α ▷ (dS.T ≫ N)) ≫ (gammaLower dR dS M' N).hom =
      (gammaLower dR dS M N).hom ≫ (shadowFunctor dS).map (N ◁ (dR.T ◁ α)) := by
  simpa using gammaLower_natural dR dS α (𝟙 N)

/-- Naturality of `γ` in `N` alone (`α = 1_M` in `gammaLower_natural`):
`Sh_R(M ◁ (T_S ◁ β)) ; γ_{M,N'} = γ_{M,N} ; Sh_S(β ▷ (T_R ⊙ M))`. -/
theorem gammaLower_natural_right (M : R ⟶ S) {N N' : S ⟶ R} (β : N ⟶ N') :
    (shadowFunctor dR).map (M ◁ (dS.T ◁ β)) ≫ (gammaLower dR dS M N').hom =
      (gammaLower dR dS M N).hom ≫ (shadowFunctor dS).map (β ▷ (dR.T ≫ M)) := by
  simpa using gammaLower_natural dR dS (𝟙 M) β

end ShadowDatum

end Cattrace
