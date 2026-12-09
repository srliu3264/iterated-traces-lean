import Cattrace.Bicategory.Monoidal.StructureCellsTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper

/-!
# Naturality of `κ°` (upper side, mirror functors): the mirror shadow of `M ⊙ T_S ⊙ N` to the mirrored necklace

DAG node `lem_shadow_rearrangement_kappa_natural_mirror` (step 1 of `lem_shadow_rearrangement_natural_mirror`; the
mirror, through the dictionary of `def_shadow_rearrangement_either_side`, of G3's
`lem_shadow_rearrangement_kappa_natural_lower`, `Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNatural`).
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*: not stated; implicit in the "natural
isomorphism `θ`" of Definition 2.12 applied to the arrow `γ` of Figure 6.13 (PDF p. 21), whose regions "commute by
the naturality of the monoidal symmetry map and the unit maps" (line 1111), read for the second shadow of Theorem
6.18 (lines 1244-1257, PDF Figure 6.26(B)).

Setting as in `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`: `B` a symmetric monoidal bicategory, upper
data `dR : ShadowDatum .upper R`, `dS : ShadowDatum .upper S` with duals `R' = dR.dual`, `S' = dS.dual`,
`C'_R = dR.coev : I → R' ⊗ R`, `E'_R = dR.ev : R ⊗ R' → I`, triangle 1-cell `T_S = dS.T`, the mirror functor
`Sh°_R = mirrorShadowFunctor dR` (`Sh°_R(X) = C'_R ⊙ (1 ⊗ X) ⊙ b_{R',R} ⊙ E'_R`, `1 := U_{R'}`), the mirrored necklace
`Φ^{mir}_{R,S}(M, N) = necklaceMirror dR dS M N = R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ (1' ⊗ N)) ⊙ P^{mir}_{R,S} ⊙
(E'_S ⊗ E'_R) ⊙ R_I` and the opening `κ°_{R,S}(M, N) = kappaMirror dR dS M N : Sh°_R(M ⊙ (T_S ⊙ N)) ≅ Φ^{mir}_{R,S}(M, N)`,
the composite `eqToIso ≪⊗≫ k1° ≪⊗≫ ⋯ ≪⊗≫ k20° ≪⊗≫ refl` of twenty mirrored cells whiskered into place. Composition is
diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); for 2-cells `α : M ⇒ M'`, `β : N ⇒ N'`,
`α ⊙ (T_S ◁ β) := (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β))`, and `1 ⊗ α := (tensorFun B).map₂ (𝟙 (𝟙 R') ×ₘ α)`.

## Statement

`kappaMirror_natural`: `Sh°_R(α ⊙ (T_S ◁ β)) ; κ°_{R,S}(M', N') = κ°_{R,S}(M, N) ; Φ^{mir}(α, β)`, where
`Φ^{mir}(α, β) = necklaceMapMirror dR dS α β = R•_I ◁ ((C'_R ⊗ C'_S) ◁ (((1 ⊗ α) ⊗ (1' ⊗ β)) ▷ (P^{mir}_{R,S} ⊙
(E'_S ⊗ E'_R) ⊙ R_I)))` is `α`, `β` placed on the factor `(1 ⊗ M) ⊗ (1' ⊗ N)` of the necklace (the mirror of G3's
`necklaceMap`, `(β ⊗ 1') ⊗ (α ⊗ 1)`).

## Proof

Every step is a *transport square* `Transports e e' ξ ζ` (`ξ ; e' = e ; ζ`, `Cattrace.Bicategory.TransportSquare`,
`lem_transport_square_calculus`), the squares being glued through `≪⊗≫` by `Transports.bicategoricalIsoComp`.

1. **The cells against `α`, `β`** (`k1Mirror_transports`, `k2Mirror_transports`, `k3Mirror_transports`,
   `k8Mirror_transports`, `k9Mirror_transports`, `k10Mirror_transports`, `k11Mirror_transports`,
   `k12Mirror_transports`; (k13°) is `blockUnitMerge_transports`): each cell of `κ°` that meets `M` or `N` is natural in
   it. (k1°), (k2°), (k3°), (k9°), (k10°), (k11°) are tensorator cells `tensorLeftComp` around an inner cell, natural
   by the mirror forms `tensorLeftComp_transports_left/right` proved here (the mirrors of G3's
   `tensorRightComp_natural_left/right` of `lem_tensorator_cells_natural`, which has no left-whiskered form); their
   inner cells are the pseudonaturality 2-cells of `R•`, `L`, `a•` (natural by `StrongTrans.naturality_naturality`,
   `mathlib_pseudonatural_transformation`) and the block cells `blockInterchange` (`lem_tensorator_cells_natural`);
   (k8°), (k12°) are pseudonaturality cells of `a` with a unit constraint `tensorIdLeft` (natural: `tensorIdLeft_transports`,
   the mirror of `tensorIdRight_natural`). After (k1°) the 2-cell `α` sits on `1 ⊗ M` and `β` on `1 ⊗ N`, and every
   later cell meets at most one of them.
2. **The tails of `κ°`**: `kappaMirrorTail_j dR dS M N = (k_j°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` (j = 1, …, 20), so that
   `kappaMirror dR dS M N = eqToIso _ ≪⊗≫ kappaMirrorTail_1 dR dS M N` by definition (`kappaMirror_eq_tail`, `rfl`).
3. **Backward induction** (`kappaMirrorTail_j_transports`, j = 20, …, 1): the 2-cell before (k_j°), whiskered into the
   context of (k_j°) — the part on `M` first, the part on `N` after it, the merged cell `(1 ⊗ α) ⊗ (1' ⊗ β)` from j = 14
   on — is carried by `kappaMirrorTail_j` to `Φ^{mir}(α, β)`. Each step unfolds one layer `kappaMirrorTail_j = W_j ≪⊗≫
   kappaMirrorTail_{j+1}`, moves the 2-cell past the whiskered cell `W_j` (by the cell's naturality of step 1 when it
   meets `M` or `N`, `Transports.whiskerLeft₂`/`whiskerRight₂`; by the interchange law when it does not,
   `Transports.whiskerLeft_exchange`/`whiskerRight_exchange`, `mathlib_whisker_exchange`: (k4°)–(k7°), (k14°)–(k20°),
   and the other 2-cell at (k2°), (k3°), (k8°)–(k12°)), applies the induction hypothesis, and discharges the junction
   (the two placements of the same 2-cell across the coherence cell inserted by `≪⊗≫`) with the `bicategory` tactic
   (naturality of the associators and unitors of `B`, `mathlib_associator_unitor_naturality`).
4. `kappaMirror_natural` is `kappaMirrorTail_1_transports` glued to the leading `eqToIso` (an identity), read through
   `mirrorShadowFunctor_map`.

Conventions as in `ShadowRearrangementUpper`: `1 := U_{R'}`, `1' := U_{S'}`, `I := unitObj B`; `a•`, `L•`, `R•` are
`assocInv`, `lunitInv`, `runitInv`; `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

/-! ### Mirror forms of the tensorator naturalities

The left-whiskered tensorator `tensorLeftComp X s₁ s₂ : (U_X ⊗ s₁) ⊙ (U_X ⊗ s₂) ≅ U_X ⊗ (s₁ ⊙ s₂)` and the unit
constraint `tensorIdLeft` are natural in their 1-cell arguments: the mirrors of `tensorRightComp_natural_left/right`
and `tensorIdRight_natural` of `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`, which states the
right-whiskered forms only; proved here as the mirror needs them (the naturality of the tensorator in each argument,
`Pseudofunctor.map₂_whisker_right/left`, `lem_tensorator_natural`, and the functoriality of `⊗` on 2-cells). -/

section MirrorCells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] (X : B) {Y Z W : B}

/-- `tensorLeftComp X s₁ s₂` is natural in `s₁`: it carries `(U_X ⊗ η) ▷ (U_X ⊗ s₂)` to `U_X ⊗ (η ▷ s₂)`. -/
theorem tensorLeftComp_transports_left {s₁ s₁' : Y ⟶ Z} (η : s₁ ⟶ s₁') (s₂ : Z ⟶ W) :
    Transports (tensorLeftComp X s₁ s₂) (tensorLeftComp X s₁' s₂)
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ▷ (𝟙 X ⊗ₘ s₂)) ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η ▷ s₂))) := by
  unfold Transports tensorLeftComp
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  rw [Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv]
  simp only [Category.assoc]
  congr 1
  show (tensorFun B).map₂ _ ≫ (tensorFun B).map₂ _ = (tensorFun B).map₂ _ ≫ (tensorFun B).map₂ _
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `tensorLeftComp X s₁ s₂` is natural in `s₂`: it carries `(U_X ⊗ s₁) ◁ (U_X ⊗ θ)` to `U_X ⊗ (s₁ ◁ θ)`. -/
theorem tensorLeftComp_transports_right (s₁ : Y ⟶ Z) {s₂ s₂' : Z ⟶ W} (θ : s₂ ⟶ s₂') :
    Transports (tensorLeftComp X s₁ s₂) (tensorLeftComp X s₁ s₂')
      ((𝟙 X ⊗ₘ s₁) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ)) ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (s₁ ◁ θ))) := by
  unfold Transports tensorLeftComp
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  rw [Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv]
  simp only [Category.assoc]
  congr 1
  show (tensorFun B).map₂ _ ≫ (tensorFun B).map₂ _ = (tensorFun B).map₂ _ ≫ (tensorFun B).map₂ _
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `tensorLeftComp X s₁ s₂` is natural in both arguments: it carries `((U_X ⊗ η) ▷ (U_X ⊗ s₂)) ; ((U_X ⊗ s₁') ◁
(U_X ⊗ θ))` to `U_X ⊗ ((η ▷ s₂) ; (s₁' ◁ θ))`. -/
theorem tensorLeftComp_transports {s₁ s₁' : Y ⟶ Z} {s₂ s₂' : Z ⟶ W} (η : s₁ ⟶ s₁') (θ : s₂ ⟶ s₂') :
    Transports (tensorLeftComp X s₁ s₂) (tensorLeftComp X s₁' s₂')
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η) ▷ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₁') ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ))
      ((tensorFun B).map₂ ((𝟙 (𝟙 X) ×ₘ (η ▷ s₂ ≫ s₁' ◁ θ) : (𝟙 X ×ₘ (s₁ ≫ s₂)) ⟶ (𝟙 X ×ₘ (s₁' ≫ s₂'))))) := by
  have h := (tensorLeftComp_transports_left X η s₂).comp (tensorLeftComp_transports_right X s₁' θ)
  have e : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (η ▷ s₂)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (s₁' ◁ θ)) =
      (tensorFun B).map₂ ((𝟙 (𝟙 X) ×ₘ (η ▷ s₂ ≫ s₁' ◁ θ) : (𝟙 X ×ₘ (s₁ ≫ s₂)) ⟶ (𝟙 X ×ₘ (s₁' ≫ s₂')))) := by
    rw [← (tensorFun B).map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl
  rwa [e] at h

variable {X}

/-- The unit constraint `tensorIdLeft X Y s : (U_X ⊗ U_Y) ⊗ s ≅ U_{X⊗Y} ⊗ s` is natural in `s`. -/
theorem tensorIdLeft_transports (X Y : B) {s s' : Z ⟶ W} (θ : s ⟶ s') :
    Transports (tensorIdLeft X Y s) (tensorIdLeft X Y s')
      ((tensorFun B).map₂ (𝟙 (𝟙 X ⊗ₘ 𝟙 Y) ×ₘ θ)) ((tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ θ)) :=
  Transports.map₂ _ ((Transports.id _).prod (Transports.refl θ))

end MirrorCells

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)

/-! ### The cells of `κ°` that meet `M` or `N` -/

/-- (k1°) is natural in `M` and `N`: the 2-cell `1 ⊗ (α ⊙ (T_S ◁ β))` becomes `1 ⊗ α` on the first factor and
`1 ⊗ β` on the last. -/
theorem k1Mirror_transports {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    Transports (k1Mirror dR dS M N) (k1Mirror dR dS M' N')
      ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) : (𝟙 dR.dual ×ₘ (M ≫ (dS.T ≫ N))) ⟶ (𝟙 dR.dual ×ₘ (M' ≫ (dS.T ≫ N'))))))
      ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ▷
          ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
            (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N)) ≫
        (𝟙 dR.dual ⊗ₘ M') ◁ ((𝟙 dR.dual ⊗ₘ runitInv S) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ◁
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁
            ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N'))))))))) := by
  unfold k1Mirror
  refine Transports.bicategoricalIsoComp
    ((tensorLeftComp_transports dR.dual α (dS.T ◁ β)).symm.trans
      (Transports.whiskerLeft₂ _
        ((tensorLeftComp_transports_right dR.dual dS.T β).symm.trans (Transports.whiskerRight_exchange _ _))))
    ?_ (Transports.refl _)
  unfold Transports
  bicategory

/-- (k2°) is natural in `M`: `(1 ⊗ M) ⊙ (1 ⊗ R•_S) ≅ (1 ⊗ R•_R) ⊙ (1 ⊗ (M ⊗ U_I))` against `α : M ⇒ M'`. -/
theorem k2Mirror_transports {M M' : R ⟶ S} (α : M ⟶ M') :
    Transports (k2Mirror dR M) (k2Mirror dR M')
      ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ▷ (𝟙 dR.dual ⊗ₘ runitInv S))
      ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (unitObj B)) : (M ×ₘ 𝟙 (unitObj B)) ⟶ (M' ×ₘ 𝟙 (unitObj B)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (unitObj B))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (unitObj B)))))) := by
  unfold k2Mirror
  exact (tensorLeftComp_transports_left dR.dual α (runitInv S)).trans
    ((tensorLeftMap₂_transports dR.dual (runitInvNat_transports α)).trans
      (tensorLeftComp_transports_right dR.dual (runitInv R) _).symm)

/-- (k3°) is natural in `M`: the interchange of the blocks `M` and `C'_S` under `1 ⊗ −` against `α`. -/
theorem k3Mirror_transports {M M' : R ⟶ S} (α : M ⟶ M') :
    Transports (k3Mirror dR dS M) (k3Mirror dR dS M')
      ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (unitObj B)) : (M ×ₘ 𝟙 (unitObj B)) ⟶ (M' ×ₘ 𝟙 (unitObj B)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (unitObj B))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (unitObj B))))) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)))
      ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) := by
  unfold k3Mirror
  exact (tensorLeftComp_transports_left dR.dual _ _).trans
    ((tensorLeftMap₂_transports dR.dual (blockInterchange_transports_left α dS.coev).symm).trans
      (tensorLeftComp_transports_right dR.dual _ _).symm)

/-- (k8°) is natural in `M`: the naturality of `a` at `(U_{R'}, M, U_{S'⊗S})` against `α`. -/
theorem k8Mirror_transports {M M' : R ⟶ S} (α : M ⟶ M') :
    Transports (k8Mirror dR dS M) (k8Mirror dR dS M')
      (assoc dR.dual R (dS.dual ⊗ S) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))))))
      ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S)))) ▷ assoc dR.dual S (dS.dual ⊗ S)) :=
  (assocNat_transports (𝟙 (𝟙 dR.dual)) α (𝟙 (𝟙 (dS.dual ⊗ S)))).symm

/-- (k9°) is natural in `N`: `(1 ⊗ L_S) ⊙ (1 ⊗ N) ≅ (1 ⊗ (U_I ⊗ N)) ⊙ (1 ⊗ L_R)` against `β : N ⇒ N'`. -/
theorem k9Mirror_transports {N N' : S ⟶ R} (β : N ⟶ N') :
    Transports (k9Mirror dR N) (k9Mirror dR N')
      ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N'))))
      ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 (unitObj B)) ×ₘ β : (𝟙 (unitObj B) ×ₘ N) ⟶ (𝟙 (unitObj B) ×ₘ N'))) : (𝟙 dR.dual ×ₘ (𝟙 (unitObj B) ⊗ₘ N)) ⟶ (𝟙 dR.dual ×ₘ (𝟙 (unitObj B) ⊗ₘ N')))) ▷ (𝟙 dR.dual ⊗ₘ lunit R)) := by
  unfold k9Mirror
  exact (tensorLeftComp_transports_right dR.dual (lunit S) β).trans
    ((tensorLeftMap₂_transports dR.dual (lunitNat_transports β).symm).trans
      (tensorLeftComp_transports_left dR.dual _ (lunit R)).symm)

/-- (k10°) is natural in `N`: the interchange of the blocks `E'_S` and `N` under `1 ⊗ −` against `β`. -/
theorem k10Mirror_transports {N N' : S ⟶ R} (β : N ⟶ N') :
    Transports (k10Mirror dR dS N) (k10Mirror dR dS N')
      ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 (unitObj B)) ×ₘ β : (𝟙 (unitObj B) ×ₘ N) ⟶ (𝟙 (unitObj B) ×ₘ N'))) : (𝟙 dR.dual ×ₘ (𝟙 (unitObj B) ⊗ₘ N)) ⟶ (𝟙 dR.dual ×ₘ (𝟙 (unitObj B) ⊗ₘ N')))))
      ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ β : (𝟙 (S ⊗ dS.dual) ×ₘ N) ⟶ (𝟙 (S ⊗ dS.dual) ×ₘ N'))) : (𝟙 dR.dual ×ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N)) ⟶ (𝟙 dR.dual ×ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N')))) ▷ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R))) := by
  unfold k10Mirror
  exact (tensorLeftComp_transports_right dR.dual _ _).trans
    ((tensorLeftMap₂_transports dR.dual (blockInterchange_transports_right dS.ev β).symm).trans
      (tensorLeftComp_transports_left dR.dual _ _).symm)

/-- (k11°) is natural in `N`: the unit constraint `U_S ⊗ U_{S'} ≅ U_{S⊗S'}` and the naturality of `a•` at
`(U_S, U_{S'}, N)` under `1 ⊗ −`, against `β`. -/
theorem k11Mirror_transports {N N' : S ⟶ R} (β : N ⟶ N') :
    Transports (k11Mirror dR dS N) (k11Mirror dR dS N')
      ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ β : (𝟙 (S ⊗ dS.dual) ×ₘ N) ⟶ (𝟙 (S ⊗ dS.dual) ×ₘ N'))) : (𝟙 dR.dual ×ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N)) ⟶ (𝟙 dR.dual ×ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N')))))
      ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : (𝟙 S ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ (𝟙 S ×ₘ (𝟙 dS.dual ⊗ₘ N')))) : (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ⟶ (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R)) := by
  have hid : (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ 𝟙 (𝟙 dS.dual)) = 𝟙 (𝟙 S ⊗ₘ 𝟙 dS.dual) :=
    (tensorFun B).map₂_id (𝟙 S ×ₘ 𝟙 dS.dual)
  have h := (assocInvNat_transports (𝟙 (𝟙 S)) (𝟙 (𝟙 dS.dual)) β).symm
  rw [hid] at h
  unfold k11Mirror
  exact (tensorLeftComp_transports_right dR.dual _ _).trans
    ((tensorLeftMap₂_transports dR.dual
        ((Transports.whiskerLeft _ (tensorIdLeft_transports S dS.dual β).symm).trans h)).trans
      (tensorLeftComp_transports_left dR.dual _ _).symm)

/-- (k12°) is natural in `N`: the naturality of `a` at `(U_{R'}, U_S, U_{S'} ⊗ N)` and the unit constraint
`tensorIdLeft`, against `β`. -/
theorem k12Mirror_transports {N N' : S ⟶ R} (β : N ⟶ N') :
    Transports (k12Mirror dR dS N) (k12Mirror dR dS N')
      (assoc dR.dual S (dS.dual ⊗ S) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : (𝟙 S ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ (𝟙 S ×ₘ (𝟙 dS.dual ⊗ₘ N')))) : (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ⟶ (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N'))))))
      ((tensorFun B).map₂ ((𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : (𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ (𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ N')))) ▷ assoc dR.dual S (dS.dual ⊗ R)) := by
  have hid : (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ 𝟙 (𝟙 S)) = 𝟙 (𝟙 dR.dual ⊗ₘ 𝟙 S) :=
    (tensorFun B).map₂_id (𝟙 dR.dual ×ₘ 𝟙 S)
  have h := (assocNat_transports (𝟙 (𝟙 dR.dual)) (𝟙 (𝟙 S)) ((tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))))).symm
  rw [hid] at h
  unfold k12Mirror
  exact h.trans (Transports.whiskerRight (tensorIdLeft_transports dR.dual S _) _)

/-! ### `Φ^{mir}(α, β)` -/

/-- `Φ^{mir}(α, β)`: the 2-cells `α`, `β` placed on the mirrored necklace, on its factor `(1 ⊗ M) ⊗ (1' ⊗ N)`
(the mirror of G3's `necklaceMap`). -/
def necklaceMapMirror {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    necklaceMirror dR dS M N ⟶ necklaceMirror dR dS M' N' :=
  runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁
    ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N')))) ▷
      (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))


section Tails

/-! ### The tails of `κ°`

`kappaMirrorTail_j dR dS M N = (k_j°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl`, written so that each is literally
`W_j ≪⊗≫ kappaMirrorTail_{j+1}` with `W_j` the j-th whiskered cell of `kappaMirror` (the mirror of G3's
`kappaTail_j`). -/

variable (M : R ⟶ S) (N : S ⟶ R)

/-- The tail `(k20°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_20 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B) ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ assoc dS.dual R dR.dual)) (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual)) (whiskerLeftIso ((dS.ev ⊗ₘ dR.ev)) (unitorsAgreeIso))))))))) ≪⊗≫
    Iso.refl (necklaceMirror dR dS M N)

/-- The tail `(k19°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_19 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ ((dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev)) ≫ lunit (unitObj B) ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ assoc dS.dual R dR.dual)) (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual)) (whiskerRightIso (blockUnitMerge dS.ev dR.ev) (lunit (unitObj B)))))))))) ≪⊗≫
    kappaMirrorTail_20 dR dS M N

/-- The tail `(k18°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_18 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ lunit (R ⊗ dR.dual) ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ assoc dS.dual R dR.dual)) (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual)) (whiskerLeftIso ((dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))) (k18Mirror dR))))))))) ≪⊗≫
    kappaMirrorTail_19 dR dS M N

/-- The tail `(k17°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_17 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ (lunit R ⊗ₘ 𝟙 dR.dual)) ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ assoc dS.dual R dR.dual)) (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual)) (whiskerLeftIso ((dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))) (whiskerRightIso (leftTwoUnitorAssocInv R dR.dual) (dR.ev)))))))))) ≪⊗≫
    kappaMirrorTail_18 dR dS M N

/-- The tail `(k16°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_16 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ assoc dS.dual R dR.dual)) (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual)) (whiskerRightIso (k16Mirror dR dS) ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))))))))) ≪⊗≫
    kappaMirrorTail_17 dR dS M N

/-- The tail `(k15°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_15 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ (assocInv S dS.dual R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual) (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)))))) ≪⊗≫
    kappaMirrorTail_16 dR dS M N

/-- The tail `(k14°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_14 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R) ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerRightIso (k14Mirror dR dS) (dR.ev))))) ≪⊗≫
    kappaMirrorTail_15 dR dS M N

/-- The tail `(k13°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_13 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerRightIso (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    kappaMirrorTail_14 dR dS M N

/-- The tail `(k12°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_12 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) (whiskerRightIso (k12Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    kappaMirrorTail_13 dR dS M N

/-- The tail `(k11°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_11 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N))) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S)) (whiskerRightIso (k11Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    kappaMirrorTail_12 dR dS M N

/-- The tail `(k10°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_10 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (whiskerRightIso (k10Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    kappaMirrorTail_11 dR dS M N

/-- The tail `(k9°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_9 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N)) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerLeftIso (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))) (whiskerRightIso (k9Mirror dR N) (braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    kappaMirrorTail_10 dR dS M N

/-- The tail `(k8°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_8 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S)))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev)) (whiskerRightIso (k8Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    kappaMirrorTail_9 dR dS M N

/-- The tail `(k7°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_7 :
    runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev)) ≫ assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev) (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    kappaMirrorTail_8 dR dS M N

/-- The tail `(k6°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_6 :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (k6Mirror dR dS) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    kappaMirrorTail_7 dR dS M N

/-- The tail `(k5°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_5 :
    (dR.coev ≫ runitInv (dR.dual ⊗ R)) ≫ assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫
    kappaMirrorTail_6 dR dS M N

/-- The tail `(k4°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_4 :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (dR.coev) (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    kappaMirrorTail_5 dR dS M N

/-- The tail `(k3°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_3 :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (dR.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ runitInv R)) (whiskerRightIso (k3Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    kappaMirrorTail_4 dR dS M N

/-- The tail `(k2°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_2 :
    dR.coev ≫ ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (dR.coev) (whiskerRightIso (k2Mirror dR M) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    kappaMirrorTail_3 dR dS M N

/-- The tail `(k1°) ≪⊗≫ ⋯ ≪⊗≫ (k20°) ≪⊗≫ refl` of `kappaMirror`. -/
def kappaMirrorTail_1 :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ≫ braid dR.dual R ≫ dR.ev ≅
      necklaceMirror dR dS M N :=
  whiskerLeftIso (dR.coev) (whiskerRightIso (k1Mirror dR dS M N) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
    kappaMirrorTail_2 dR dS M N

/-- `kappaMirror` is the chain of its tails: `κ° = eqToIso ≪⊗≫ kappaMirrorTail_1`, by definition. -/
theorem kappaMirror_eq_tail :
    kappaMirror dR dS M N =
      eqToIso (mirrorShadowFunctor_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫ kappaMirrorTail_1 dR dS M N := rfl

end Tails

section Natural

/-! ### Naturality of the tails, from (k20°) back to (k1°), by backward induction -/

variable {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N')

/-- Naturality of `kappaMirrorTail_20`: the 2-cell before (k20°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_20_transports :
    Transports (kappaMirrorTail_20 dR dS M N) (kappaMirrorTail_20 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B)))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_20
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) _))) ?_
    (Transports.refl _)
  unfold Transports
  simp only [necklaceMapMirror, cyclicShiftMirror]
  bicategory

/-- Naturality of `kappaMirrorTail_19`: the 2-cell before (k19°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_19_transports :
    Transports (kappaMirrorTail_19 dR dS M N) (kappaMirrorTail_19 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ ((dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev)) ≫ lunit (unitObj B)))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_19
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) _))) ?_
    (kappaMirrorTail_20_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_18`: the 2-cell before (k18°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_18_transports :
    Transports (kappaMirrorTail_18 dR dS M N) (kappaMirrorTail_18 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ lunit (R ⊗ dR.dual) ≫ dR.ev))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_18
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) _))) ?_
    (kappaMirrorTail_19_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_17`: the 2-cell before (k17°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_17_transports :
    Transports (kappaMirrorTail_17 dR dS M N) (kappaMirrorTail_17 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ (lunit R ⊗ₘ 𝟙 dR.dual)) ≫ dR.ev))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_17
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) _))) ?_
    (kappaMirrorTail_18_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_16`: the 2-cell before (k16°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_16_transports :
    Transports (kappaMirrorTail_16 dR dS M N) (kappaMirrorTail_16 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ assoc S (dS.dual ⊗ R) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ≫ assocInv S dS.dual (R ⊗ dR.dual) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_16
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) _))) ?_
    (kappaMirrorTail_17_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_15`: the 2-cell before (k15°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_15_transports :
    Transports (kappaMirrorTail_15 dR dS M N) (kappaMirrorTail_15 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ (assocInv S dS.dual R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_15
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) _))) ?_
    (kappaMirrorTail_16_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_14`: the 2-cell before (k14°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_14_transports :
    Transports (kappaMirrorTail_14 dR dS M N) (kappaMirrorTail_14 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R) ≫ dR.ev))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_14
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft_exchange ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) _))) ?_
    (kappaMirrorTail_15_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_13`: the 2-cell before (k13°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_13_transports :
    Transports (kappaMirrorTail_13 dR dS M N) (kappaMirrorTail_13 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S)))) ▷ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ ((𝟙 dR.dual ⊗ₘ M') ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (tensorFun B).map₂ ((𝟙 (𝟙 (dR.dual ⊗ S)) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : (𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ (𝟙 (dR.dual ⊗ S) ×ₘ (𝟙 dS.dual ⊗ₘ N'))))) ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_13
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerRight (blockUnitMerge_transports ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M')))) ((tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))))) _))) ?_
    (kappaMirrorTail_14_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_12`: the 2-cell before (k12°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_12_transports :
    Transports (kappaMirrorTail_12 dR dS M N) (kappaMirrorTail_12 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) ▷ ((assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≫ ((𝟙 dR.dual ⊗ₘ M') ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((assoc dR.dual S (dS.dual ⊗ S) ◁ ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 S) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 dS.dual) ×ₘ β : (𝟙 dS.dual ×ₘ N) ⟶ (𝟙 dS.dual ×ₘ N'))) : (𝟙 S ×ₘ (𝟙 dS.dual ⊗ₘ N)) ⟶ (𝟙 S ×ₘ (𝟙 dS.dual ⊗ₘ N')))) : (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ⟶ (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N'))))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_12
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft₂ ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) (Transports.whiskerRight (k12Mirror_transports dR dS β) _)))) ?_
    (kappaMirrorTail_13_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_11`: the 2-cell before (k11°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_11_transports :
    Transports (kappaMirrorTail_11 dR dS M N) (kappaMirrorTail_11 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N))) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≫ ((𝟙 dR.dual ⊗ₘ M') ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ (((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ β : (𝟙 (S ⊗ dS.dual) ×ₘ N) ⟶ (𝟙 (S ⊗ dS.dual) ×ₘ N'))) : (𝟙 dR.dual ×ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N)) ⟶ (𝟙 dR.dual ×ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N')))))) ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_11
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft₂ ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) (Transports.whiskerLeft (assoc dR.dual S (dS.dual ⊗ S)) (Transports.whiskerRight (k11Mirror_transports dR dS β) _))))) ?_
    (kappaMirrorTail_12_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_10`: the 2-cell before (k10°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_10_transports :
    Transports (kappaMirrorTail_10 dR dS M N) (kappaMirrorTail_10 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ≫ ((𝟙 dR.dual ⊗ₘ M') ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 (unitObj B)) ×ₘ β : (𝟙 (unitObj B) ×ₘ N) ⟶ (𝟙 (unitObj B) ×ₘ N'))) : (𝟙 dR.dual ×ₘ (𝟙 (unitObj B) ⊗ₘ N)) ⟶ (𝟙 dR.dual ×ₘ (𝟙 (unitObj B) ⊗ₘ N')))))) ▷ ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_10
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft₂ ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) (Transports.whiskerLeft (assoc dR.dual S (dS.dual ⊗ S)) (Transports.whiskerLeft ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (Transports.whiskerRight (k10Mirror_transports dR dS β) _)))))) ?_
    (kappaMirrorTail_11_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_9`: the 2-cell before (k9°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_9_transports :
    Transports (kappaMirrorTail_9 dR dS M N) (kappaMirrorTail_9 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ ((𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N)) ≫ braid dR.dual R ≫ dR.ev) ≫ ((𝟙 dR.dual ⊗ₘ M') ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ (((𝟙 dR.dual ⊗ₘ lunit S) ◁ ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N'))))) ▷ (braid dR.dual R ≫ dR.ev))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_9
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerLeft₂ ((tensorFun B).map₂ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M'))) ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : ((𝟙 dR.dual ⊗ₘ M) ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ ((𝟙 dR.dual ⊗ₘ M') ×ₘ 𝟙 (dS.dual ⊗ S))))) (Transports.whiskerLeft (assoc dR.dual S (dS.dual ⊗ S)) (Transports.whiskerLeft ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)) (Transports.whiskerLeft ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))) (Transports.whiskerRight (k9Mirror_transports dR β) _))))))) ?_
    (kappaMirrorTail_10_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_8`: the 2-cell before (k8°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_8_transports :
    Transports (kappaMirrorTail_8 dR dS M N) (kappaMirrorTail_8 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((assoc dR.dual R (dS.dual ⊗ S) ◁ ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ≫ (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_8
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ dS.coev)) (Transports.whiskerRight₂ (k8Mirror_transports dR dS α) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev)))))))) ?_
    (kappaMirrorTail_9_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_7`: the 2-cell before (k7°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_7_transports :
    Transports (kappaMirrorTail_7 dR dS M N) (kappaMirrorTail_7 dR dS M' N')
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev)) ◁ (assoc dR.dual R (dS.dual ⊗ S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≫ assoc dR.dual R (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev)))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_7
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerRight_exchange _ (assoc dR.dual R (dS.dual ⊗ S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≫ assoc dR.dual R (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev))))))))) ?_
    (kappaMirrorTail_8_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_6`: the 2-cell before (k6°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_6_transports :
    Transports (kappaMirrorTail_6 dR dS M N) (kappaMirrorTail_6 dR dS M' N')
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ≫ (𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev)))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_6
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (runitInv (unitObj B)) (Transports.whiskerLeft ((dR.coev ⊗ₘ 𝟙 (unitObj B))) (Transports.whiskerRight_exchange _ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ≫ (𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev))))))))) ?_
    (kappaMirrorTail_7_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_5`: the 2-cell before (k5°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_5_transports :
    Transports (kappaMirrorTail_5 dR dS M N) (kappaMirrorTail_5 dR dS M' N')
      ((dR.coev ≫ runitInv (dR.dual ⊗ R)) ◁ (assoc dR.dual R (unitObj B) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≫ assoc dR.dual R (unitObj B) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ ((𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev)))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_5
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerRight_exchange _ (assoc dR.dual R (unitObj B) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≫ assoc dR.dual R (unitObj B) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ ((𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev))))))))) ?_
    (kappaMirrorTail_6_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_4`: the 2-cell before (k4°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_4_transports :
    Transports (kappaMirrorTail_4 dR dS M N) (kappaMirrorTail_4 dR dS M' N')
      (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ ((𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev)))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_4
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (dR.coev) (Transports.whiskerRight_exchange _ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S)) : (M ×ₘ 𝟙 (dS.dual ⊗ S)) ⟶ (M' ×ₘ 𝟙 (dS.dual ⊗ S)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S)))))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ◁ ((𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev))))))))) ?_
    (kappaMirrorTail_5_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_3`: the 2-cell before (k3°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_3_transports :
    Transports (kappaMirrorTail_3 dR dS M N) (kappaMirrorTail_3 dR dS M' N')
      (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ ((((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ ((α ×ₘ 𝟙 (𝟙 (unitObj B)) : (M ×ₘ 𝟙 (unitObj B)) ⟶ (M' ×ₘ 𝟙 (unitObj B)))) : (𝟙 dR.dual ×ₘ (M ⊗ₘ 𝟙 (unitObj B))) ⟶ (𝟙 dR.dual ×ₘ (M' ⊗ₘ 𝟙 (unitObj B)))))) ▷ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) ▷ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ≫ ((𝟙 dR.dual ⊗ₘ (M' ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_3
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (dR.coev) (Transports.whiskerLeft ((𝟙 dR.dual ⊗ₘ runitInv R)) (Transports.whiskerRight₂ (k3Mirror_transports dR dS α) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev)))))))) ?_
    (kappaMirrorTail_4_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_2`: the 2-cell before (k2°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_2_transports :
    Transports (kappaMirrorTail_2 dR dS M N) (kappaMirrorTail_2 dR dS M' N')
      (dR.coev ◁ ((((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ α : (𝟙 dR.dual ×ₘ M) ⟶ (𝟙 dR.dual ×ₘ M')))) ▷ (𝟙 dR.dual ⊗ₘ runitInv S)) ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ≫ ((𝟙 dR.dual ⊗ₘ M') ≫ (𝟙 dR.dual ⊗ₘ runitInv S)) ◁ ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev))))))))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_2
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (dR.coev) (Transports.whiskerRight₂ (k2Mirror_transports dR α) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((𝟙 dR.dual ⊗ₘ lunit S) ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ β : (𝟙 dR.dual ×ₘ N) ⟶ (𝟙 dR.dual ×ₘ N')))) ▷ (braid dR.dual R ≫ dR.ev)))))))) ?_
    (kappaMirrorTail_3_transports dR dS α β)
  unfold Transports
  bicategory

/-- Naturality of `kappaMirrorTail_1`: the 2-cell before (k1°), whiskered into its context, is carried to
`Φ^{mir}(α, β)`. -/
theorem kappaMirrorTail_1_transports :
    Transports (kappaMirrorTail_1 dR dS M N) (kappaMirrorTail_1 dR dS M' N')
      (dR.coev ◁ (((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) : (𝟙 dR.dual ×ₘ (M ≫ (dS.T ≫ N))) ⟶ (𝟙 dR.dual ×ₘ (M' ≫ (dS.T ≫ N')))))) ▷ (braid dR.dual R ≫ dR.ev)))
      (necklaceMapMirror dR dS α β) := by
  unfold kappaMirrorTail_1
  refine Transports.bicategoricalIsoComp
    (Transports.whiskerLeft (dR.coev) (Transports.whiskerRight (k1Mirror_transports dR dS α β) _)) ?_
    (kappaMirrorTail_2_transports dR dS α β)
  unfold Transports
  bicategory

end Natural

/-- **`κ°` is natural in `M` and `N`** (step 1 of `lem_shadow_rearrangement_natural_mirror`):
`Sh°_R(α ⊙ (T_S ◁ β)) ; κ°_{M',N'} = κ°_{M,N} ; Φ^{mir}(α, β)`. -/
theorem kappaMirror_natural {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    (mirrorShadowFunctor dR).map (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) ≫ (kappaMirror dR dS M' N').hom =
      (kappaMirror dR dS M N).hom ≫ necklaceMapMirror dR dS α β := by
  have h : Transports (kappaMirror dR dS M N) (kappaMirror dR dS M' N')
      (dR.coev ◁ ((tensorFun B).map₂ ((𝟙 (𝟙 dR.dual) ×ₘ (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) : (𝟙 dR.dual ×ₘ (M ≫ (dS.T ≫ N))) ⟶ (𝟙 dR.dual ×ₘ (M' ≫ (dS.T ≫ N'))))) ▷ (braid dR.dual R ≫ dR.ev)))
      (necklaceMapMirror dR dS α β) := by
    rw [kappaMirror_eq_tail, kappaMirror_eq_tail]
    refine Transports.bicategoricalIsoComp
      (Transports.eqToIso
        (X := dR.coev ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ≫ (braid dR.dual R ≫ dR.ev)))
        (X' := dR.coev ≫ ((𝟙 dR.dual ⊗ₘ (M' ≫ (dS.T ≫ N'))) ≫ (braid dR.dual R ≫ dR.ev))) _ _ _) ?_
      (kappaMirrorTail_1_transports dR dS α β)
    unfold Transports
    bicategory
  exact h

end Cattrace.ShadowDatum
