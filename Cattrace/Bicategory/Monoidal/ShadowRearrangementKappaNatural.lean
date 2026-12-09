import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# Naturality of `κ` (lower side): the shadow of `M ⊙ T_S ⊙ N` to the necklace

DAG node `lem_shadow_rearrangement_kappa_natural_lower` (step 1 of `lem_shadow_rearrangement_natural_lower`).
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*: not stated; implicit in the "natural
isomorphism `θ`" of Definition 2.12 applied to the arrow `γ` of Figure 6.13 (PDF p. 21), whose regions "commute by
the naturality of the monoidal symmetry map and the unit maps" (line 1111).

Setting as in `Cattrace.Bicategory.Monoidal.ShadowRearrangement`: `B` a symmetric monoidal bicategory, lower data
`dR : ShadowDatum .lower R`, `dS : ShadowDatum .lower S` with duals `R' = dR.dual`, `S' = dS.dual`, `C'_R = dR.coev`,
`E'_R = dR.ev`, triangle 1-cells `T_S = dS.T`, shadow functor `Sh_R = shadowFunctor dR`, the necklace
`Φ_{R,S}(M, N) = necklaceLower dR dS M N = L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`
and the rearrangement `κ_{R,S}(M, N) = kappaLower dR dS M N : Sh_R(M ⊙ (T_S ⊙ N)) ≅ Φ_{R,S}(M, N)`, the composite
`eqToIso ≪⊗≫ k1 ≪⊗≫ ⋯ ≪⊗≫ k20 ≪⊗≫ refl` of twenty cells whiskered into place. Composition is diagrammatic
(`f ≫ g` is the paper's `f ⊙ g`); for 2-cells `α : M ⇒ M'`, `β : N ⇒ N'`,
`α ⊙ (T_S ◁ β) := (α ▷ (T_S ⊙ N)) ; (M' ◁ (T_S ◁ β))`.

## Statement

`kappaLower_natural`: `Sh_R(α ⊙ (T_S ◁ β)) ; κ_{R,S}(M', N') = κ_{R,S}(M, N) ; Φ(α, β)`, where
`Φ(α, β) = necklaceMap dR dS α β = L•_I ◁ ((C'_S ⊗ C'_R) ◁ (((β ⊗ 1_{1'}) ⊗ (α ⊗ 1_1)) ▷ (P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I)))`
is `α`, `β` placed on the factor `(N ⊗ 1') ⊗ (M ⊗ 1)` of the necklace.

## Proof

1. **The cells against `α`, `β`** (`k1_natural`, `k2_natural`, `k3_natural`, `k8_natural`, `k9_natural`,
   `k10_natural`, `k11_natural`, `k12_natural`; (k13) is `unitBlockMerge_natural'`): each cell of `κ` that meets `M` or
   `N` is natural in it. (k1), (k2), (k3), (k9), (k10), (k11) are tensorator cells `tensorRightComp` around an inner
   cell, natural by `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural` (`lem_tensorator_cells_natural`); their
   inner cells are the pseudonaturality 2-cells of `L•`, `R`, `a` (natural by `StrongTrans.naturality_naturality`,
   `mathlib_pseudonatural_transformation`) and the block cells `blockInterchange`; (k8), (k12) are pseudonaturality
   cells of `a•` with a unit constraint. After (k1) the 2-cell `α` sits on `M ⊗ 1` and `β` on `N ⊗ 1`, and every
   later cell meets at most one of them.
2. **The tails of `κ`**: `kappaTail_j dR dS M N = (k_j) ≪⊗≫ ⋯ ≪⊗≫ (k20) ≪⊗≫ refl` (j = 1, …, 20), so that
   `kappaLower dR dS M N = eqToIso _ ≪⊗≫ kappaTail₁ dR dS M N` by definition (`kappaLower_eq_tail`, `rfl`) and
   `(kappaLower dR dS M N).hom = (kappaTail₁ dR dS M N).hom` (`kappaLower_hom`: the leading `eqToIso` of a `rfl`
   equation is an identity).
3. **Backward induction** (`kappaTail_j_natural`, j = 20, …, 1): the 2-cell before (k_j), whiskered into the
   context of (k_j) — `α` first and `β` after it for j ≤ 8, `β` first for 9 ≤ j ≤ 12, the merged cell
   `(β ⊗ 1') ⊗ (α ⊗ 1)` from j = 14 on — followed by `kappaTail_j` at `(M', N')`, equals `kappaTail_j` at `(M, N)`
   followed by `Φ(α, β)`. Each step unfolds one layer `kappaTail_j = W_j ≪⊗≫ kappaTail_{j+1}`, moves the 2-cell past
   the whiskered cell `W_j` (by the cell's naturality of step 1 when it meets `M` or `N`, by the interchange law
   `whisker_exchange` (`mathlib_whisker_exchange`) when it does not: (k4)–(k7), (k14)–(k20), and once for the other
   2-cell at (k2), (k3), (k8)–(k12)), applies the induction hypothesis, and discharges the remaining equation of the
   two placements of the same 2-cell across the coherence cell inserted by `≪⊗≫` with the `bicategory` tactic
   (naturality of the associators and unitors of `B`, `mathlib_associator_unitor_naturality`).
4. `kappaLower_natural` is `kappaTail₁_natural` through `kappaLower_hom`.

Conventions as in `ShadowRearrangement`: `1 := U_{R'}`, `1' := U_{S'}`, `I := unitObj B`; `a•`, `L•`, `R•` are
`assocInv`, `lunitInv`, `runitInv`; `P_{R,S} = cyclicShift R R' S S'`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S)

/-- (k8) is natural in `M`. -/
theorem k8_natural {M M' : R ⟶ S} (α : M ⟶ M') :
    assocInv (S ⊗ dS.dual) R dR.dual ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
      (k8 dR dS M').hom =
    (k8 dR dS M).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷
        assocInv (S ⊗ dS.dual) S dR.dual := by
  have h := (assocEquiv B).inv.naturality_naturality (a := ((S ⊗ dS.dual), R, dR.dual))
    (b := ((S ⊗ dS.dual), S, dR.dual)) (f := 𝟙 (S ⊗ dS.dual) ×ₘ (M ×ₘ 𝟙 dR.dual))
    (g := 𝟙 (S ⊗ dS.dual) ×ₘ (M' ×ₘ 𝟙 dR.dual)) (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (α ×ₘ 𝟙 (𝟙 dR.dual)))
  have h' : (tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷
        assocInv (S ⊗ dS.dual) S dR.dual ≫ (assocInvNat (𝟙 (S ⊗ dS.dual)) M' (𝟙 dR.dual)).hom =
      (assocInvNat (𝟙 (S ⊗ dS.dual)) M (𝟙 dR.dual)).hom ≫ assocInv (S ⊗ dS.dual) R dR.dual ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) := h
  simp only [k8, Iso.symm_hom]
  rw [Iso.comp_inv_eq, Category.assoc, h', Iso.inv_hom_id_assoc]


/-- (k9) is natural in `N`: `((R_S ⊗ 1) ⊙ (N ⊗ 1) ≅ ((N ⊗ U_I) ⊗ 1) ⊙ (R_R ⊗ 1))` against `β : N ⇒ N'`. -/
theorem k9_natural {N N' : S ⟶ R} (β : N ⟶ N') :
    (runit S ⊗ₘ 𝟙 dR.dual) ◁ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (k9 dR N').hom =
      (k9 dR N).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (unitObj B))) ×ₘ 𝟙 (𝟙 dR.dual)) ▷
          (runit R ⊗ₘ 𝟙 dR.dual) := by
  simp only [k9, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  rw [tensorRightComp_natural_right_assoc, map₂_mkHom_comp_id_assoc, runitNat_inv_natural,
    ← map₂_mkHom_comp_id_assoc, tensorRightComp_inv_natural_left]

/-- (k2), unfolded. -/
theorem k2_hom (M : R ⟶ S) :
    (k2 dR M).hom =
      (tensorRightComp M (lunitInv S) dR.dual).hom ≫
        (tensorFun B).map₂ (((lunitEquiv B).inv.naturality M).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (lunitInv R) (𝟙 (unitObj B) ⊗ₘ M) dR.dual).inv := rfl

/-- (k2) is natural in `M`: `(M ⊗ 1) ⊙ (L•_S ⊗ 1) ≅ (L•_R ⊗ 1) ⊙ ((U_I ⊗ M) ⊗ 1)` against `α : M ⇒ M'`. -/
theorem k2_natural {M M' : R ⟶ S} (α : M ⟶ M') :
    (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ (k2 dR M').hom =
      (k2 dR M).hom ≫
        (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) := by
  rw [k2_hom, k2_hom, tensorRightComp_natural_left_assoc]
  erw [map₂_mkHom_comp_id_assoc, lunitInvNat_natural, ← map₂_mkHom_comp_id_assoc]
  rw [Category.assoc]
  erw [tensorRightComp_inv_natural_right]
  exact congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm

/-- (k3), unfolded. -/
theorem k3_hom (M : R ⟶ S) :
    (k3 dR dS M).hom =
      (tensorRightComp (𝟙 (unitObj B) ⊗ₘ M) (dS.coev ⊗ₘ 𝟙 S) dR.dual).hom ≫
        (tensorFun B).map₂ ((blockInterchange dS.coev M).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (dS.coev ⊗ₘ 𝟙 R) (𝟙 (S ⊗ dS.dual) ⊗ₘ M) dR.dual).inv := rfl

/-- (k3) is natural in `M`. -/
theorem k3_natural {M M' : R ⟶ S} (α : M ⟶ M') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) ▷
        ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (k3 dR dS M').hom =
      (k3 dR dS M).hom ≫
        ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁
          (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) := by
  rw [k3_hom, k3_hom, tensorRightComp_natural_left_assoc]
  erw [map₂_mkHom_comp_id_assoc, blockInterchange_natural_right, ← map₂_mkHom_comp_id_assoc]
  rw [Category.assoc]
  erw [tensorRightComp_inv_natural_right]
  exact congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm

/-- (k10), unfolded. -/
theorem k10_hom (N : S ⟶ R) :
    (k10 dR dS N).hom =
      (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (N ⊗ₘ 𝟙 (unitObj B)) dR.dual).hom ≫
        (tensorFun B).map₂ ((blockInterchange N dS.ev).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp (N ⊗ₘ 𝟙 (dS.dual ⊗ S)) (𝟙 R ⊗ₘ dS.ev) dR.dual).inv := rfl

/-- (k10) is natural in `N`. -/
theorem k10_natural {N N' : S ⟶ R} (β : N ⟶ N') :
    ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (unitObj B))) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (k10 dR dS N').hom =
      (k10 dR dS N).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S))) ×ₘ 𝟙 (𝟙 dR.dual)) ▷
          ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) := by
  rw [k10_hom, k10_hom, tensorRightComp_natural_right_assoc]
  erw [map₂_mkHom_comp_id_assoc, blockInterchange_natural_left, ← map₂_mkHom_comp_id_assoc]
  rw [Category.assoc]
  erw [tensorRightComp_inv_natural_left]
  exact congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm

/-- The inner cell of (k11), `a ⊙ (N ⊗ U_{S'⊗S}) ≅ ((N ⊗ U_{S'}) ⊗ U_S) ⊙ a`, is natural in `N`. -/
theorem k11_inner_natural {N N' : S ⟶ R} (β : N ⟶ N') :
    assoc S dS.dual S ◁ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S))) ≫
        (whiskerLeftIso (assoc S dS.dual S) (tensorIdRight N' dS.dual S).symm ≪≫
          (assocNat N' (𝟙 dS.dual) (𝟙 S)).symm).hom =
      (whiskerLeftIso (assoc S dS.dual S) (tensorIdRight N dS.dual S).symm ≪≫
          (assocNat N (𝟙 dS.dual) (𝟙 S)).symm).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S)) ▷
          assoc R dS.dual S := by
  have h := (assocEquiv B).hom.naturality_naturality (a := (S, dS.dual, S)) (b := (R, dS.dual, S))
    (f := N ×ₘ (𝟙 dS.dual ×ₘ 𝟙 S)) (g := N' ×ₘ (𝟙 dS.dual ×ₘ 𝟙 S)) (β ×ₘ 𝟙 (𝟙 dS.dual ×ₘ 𝟙 S))
  have h' : (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S)) ▷
        assoc R dS.dual S ≫ (assocNat N' (𝟙 dS.dual) (𝟙 S)).hom =
      (assocNat N (𝟙 dS.dual) (𝟙 S)).hom ≫
        assoc S dS.dual S ◁
          (tensorFun B).map₂ (β ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 dS.dual ×ₘ 𝟙 S))) := h
  rw [PrelaxFunctor.map₂_id] at h'
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, tensorIdRight_inv_natural, whiskerLeft_comp_assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, h', Iso.inv_hom_id_assoc]

/-- (k11), unfolded. -/
theorem k11_hom (N : S ⟶ R) :
    (k11 dR dS N).hom =
      (tensorRightComp (assoc S dS.dual S) (N ⊗ₘ 𝟙 (dS.dual ⊗ S)) dR.dual).hom ≫
        (tensorFun B).map₂
          ((whiskerLeftIso (assoc S dS.dual S) (tensorIdRight N dS.dual S).symm ≪≫
            (assocNat N (𝟙 dS.dual) (𝟙 S)).symm).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (assoc R dS.dual S) dR.dual).inv := rfl

/-- (k11) is natural in `N`. -/
theorem k11_natural {N N' : S ⟶ R} (β : N ⟶ N') :
    (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S))) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (k11 dR dS N').hom =
      (k11 dR dS N).hom ≫
        (tensorFun B).map₂
          ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S)) ×ₘ
            𝟙 (𝟙 dR.dual)) ▷ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) := by
  rw [k11_hom, k11_hom, tensorRightComp_natural_right_assoc]
  erw [map₂_mkHom_comp_id_assoc, k11_inner_natural, ← map₂_mkHom_comp_id_assoc]
  rw [Category.assoc]
  erw [tensorRightComp_inv_natural_left]
  exact congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm

/-- (k12) is natural in `N`. -/
theorem k12_natural {N N' : S ⟶ R} (β : N ⟶ N') :
    assocInv (S ⊗ dS.dual) S dR.dual ◁
        (tensorFun B).map₂
          ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S)) ×ₘ
            𝟙 (𝟙 dR.dual)) ≫ (k12 dR dS N').hom =
      (k12 dR dS N).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual))) ▷
          assocInv (R ⊗ dS.dual) S dR.dual := by
  have h := (assocEquiv B).inv.naturality_naturality (a := ((S ⊗ dS.dual), S, dR.dual))
    (b := ((R ⊗ dS.dual), S, dR.dual)) (f := (N ⊗ₘ 𝟙 dS.dual) ×ₘ (𝟙 S ×ₘ 𝟙 dR.dual))
    (g := (N' ⊗ₘ 𝟙 dS.dual) ×ₘ (𝟙 S ×ₘ 𝟙 dR.dual))
    ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S ×ₘ 𝟙 dR.dual))
  have h' : (tensorFun B).map₂
        ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 S ×ₘ 𝟙 dR.dual))) ▷
          assocInv (R ⊗ dS.dual) S dR.dual ≫
        (assocInvNat (N' ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom =
      (assocInvNat (N ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom ≫
        assocInv (S ⊗ dS.dual) S dR.dual ◁
          (tensorFun B).map₂
            ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S)) ×ₘ
              𝟙 (𝟙 dR.dual)) := h
  rw [PrelaxFunctor.map₂_id] at h'
  have e1 : assocInv (S ⊗ dS.dual) S dR.dual ◁
        (tensorFun B).map₂
          ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S)) ×ₘ
            𝟙 (𝟙 dR.dual)) ≫ (assocInvNat (N' ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).inv =
      (assocInvNat (N ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S ⊗ₘ 𝟙 dR.dual)) ▷
          assocInv (R ⊗ dS.dual) S dR.dual := by
    rw [Iso.comp_inv_eq, Category.assoc, h', Iso.inv_hom_id_assoc]
  have e2 : (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S ⊗ₘ 𝟙 dR.dual)) ▷
        assocInv (R ⊗ dS.dual) S dR.dual ≫
        (tensorIdRight (N' ⊗ₘ 𝟙 dS.dual) S dR.dual).hom ▷ assocInv (R ⊗ dS.dual) S dR.dual =
      (tensorIdRight (N ⊗ₘ 𝟙 dS.dual) S dR.dual).hom ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual))) ▷
          assocInv (R ⊗ dS.dual) S dR.dual := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, tensorIdRight_natural]
  simp only [k12, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [← Category.assoc, e1, Category.assoc, e2]

/-- (k1) is natural in `M` and `N`: the 2-cell `(α ⊙ (T_S ◁ β)) ⊗ 1` becomes `α ⊗ 1` on the first factor
and `β ⊗ 1` on the last. -/
theorem k1_natural {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    (tensorFun B).map₂ ((α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (k1 dR dS M' N').hom =
      (k1 dR dS M N).hom ≫
        (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ▷
          ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
            (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫
        (M' ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
            ((runit S ⊗ₘ 𝟙 dR.dual) ◁ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual))))))) := by
  simp only [k1, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.comp_id]
  erw [← map₂_mkHom_comp_id_assoc, tensorRightComp_inv_natural_right_assoc,
    tensorRightComp_inv_natural_left_assoc]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  erw [tensorRightComp_inv_natural_right_assoc]
  rw [whisker_exchange]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
  bicategory

/-! ### `Φ(α, β)` and the tails of `κ` -/

/-- `Φ(α, β)`: the 2-cells `α`, `β` placed on the necklace, on its factor `(N ⊗ 1') ⊗ (M ⊗ 1)`. -/
def necklaceMap {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    necklaceLower dR dS M N ⟶ necklaceLower dR dS M' N' :=
  lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁
    ((tensorFun B).map₂
        ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷
      (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))

section Tails

/-! The tails `kappaTail_j = (k_j) ≪⊗≫ … ≪⊗≫ (k20) ≪⊗≫ refl`, written so that each is literally
`W_j ≪⊗≫ kappaTail_{j+1}` with `W_j` the j-th whiskered cell of `kappaLower`. -/
variable (M : R ⟶ S) (N : S ⟶ R)
/-- The tail `(k20) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₂₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm)))))))) ≪⊗≫
    Iso.refl _
/-- The tail `(k19) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B)))))))))) ≪⊗≫
    kappaTail₂₀ dR dS M N
/-- The tail `(k18) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR))))))))) ≪⊗≫
    kappaTail₁₉ dR dS M N
/-- The tail `(k17) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₇ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (rightTwoUnitorTgt dR.dual R ≫ dR.ev) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev))))))))) ≪⊗≫
    kappaTail₁₈ dR dS M N
/-- The tail `(k16) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₆ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S) (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S) (whiskerRightIso (k16 dR dS) ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ≪⊗≫
    kappaTail₁₇ dR dS M N
/-- The tail `(k15) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₅ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫
    kappaTail₁₆ dR dS M N
/-- The tail `(k14) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₄ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual) (whiskerRightIso (k14 dR dS) dR.ev)))) ≪⊗≫
    kappaTail₁₅ dR dS M N
/-- The tail `(k13) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₃ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)) (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    kappaTail₁₄ dR dS M N
/-- The tail `(k12) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₂ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerRightIso (k12 dR dS N) ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    kappaTail₁₃ dR dS M N
/-- The tail `(k11) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₁ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerRightIso (k11 dR dS N) (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    kappaTail₁₂ dR dS M N
/-- The tail `(k10) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁₀ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k10 dR dS N) ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    kappaTail₁₁ dR dS M N
/-- The tail `(k9) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₉ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    kappaTail₁₀ dR dS M N
/-- The tail `(k8) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₈ :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (k8 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    kappaTail₉ dR dS M N
end Tails

section Natural

/-! ### Naturality of the tails, from (k20) back to (k8) -/
variable {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N')

/-- Naturality of `kappaTail₂₀`: the 2-cell before (k20) passes to `Φ(α, β)`. -/
theorem kappaTail₂₀_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))))) ≫ (kappaTail₂₀ dR dS M' N').hom =
      (kappaTail₂₀ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₂₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  simp only [whiskerLeft_comp, Category.assoc, necklaceMap]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₉`: the 2-cell before (k19) passes to `Φ(α, β)`. -/
theorem kappaTail₁₉_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))))) ≫ (kappaTail₁₉ dR dS M' N').hom =
      (kappaTail₁₉ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  rw [← kappaTail₂₀_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₈`: the 2-cell before (k18) passes to `Φ(α, β)`. -/
theorem kappaTail₁₈_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ (runit (dR.dual ⊗ R) ≫ dR.ev)))) ≫ (kappaTail₁₈ dR dS M' N').hom =
      (kappaTail₁₈ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  rw [← kappaTail₁₉_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₇`: the 2-cell before (k17) passes to `Φ(α, β)`. -/
theorem kappaTail₁₇_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ ((assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ runit R)) ≫ dR.ev)))) ≫ (kappaTail₁₇ dR dS M' N').hom =
      (kappaTail₁₇ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  rw [← kappaTail₁₈_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₆`: the 2-cell before (k16) passes to `Φ(α, β)`. -/
theorem kappaTail₁₆_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫ ((assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev))) ≫ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))) ≫ (kappaTail₁₆ dR dS M' N').hom =
      (kappaTail₁₆ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  rw [← kappaTail₁₇_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₅`: the 2-cell before (k15) passes to `Φ(α, β)`. -/
theorem kappaTail₁₅_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))) ≫ (kappaTail₁₅ dR dS M' N').hom =
      (kappaTail₁₅ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  rw [← kappaTail₁₆_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₄`: the 2-cell before (k14) passes to `Φ(α, β)`. -/
theorem kappaTail₁₄_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫ dR.ev)))) ≫ (kappaTail₁₄ dR dS M' N').hom =
      (kappaTail₁₄ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  rw [← kappaTail₁₅_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₃`: the 2-cell before (k13) passes to `Φ(α, β)`. -/
theorem kappaTail₁₃_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((N' ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ (kappaTail₁₃ dR dS M' N').hom =
      (kappaTail₁₃ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← comp_whiskerRight, ← comp_whiskerRight, unitBlockMerge_natural', comp_whiskerRight]
  rw [← kappaTail₁₄_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₂`: the 2-cell before (k12) passes to `Φ(α, β)`. -/
theorem kappaTail₁₂_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (((assocInv (S ⊗ dS.dual) S dR.dual) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dS.dual)) ×ₘ 𝟙 (𝟙 S)) ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N' ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ (kappaTail₁₂ dR dS M' N').hom =
      (kappaTail₁₂ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← comp_whiskerRight, k12_natural, comp_whiskerRight]
  rw [← kappaTail₁₃_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₁`: the 2-cell before (k11) passes to `Φ(α, β)`. -/
theorem kappaTail₁₁_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S))) ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (S ⊗ dS.dual) S dR.dual ≫ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N' ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≫ (kappaTail₁₁ dR dS M' N').hom =
      (kappaTail₁₁ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← comp_whiskerRight, k11_natural, comp_whiskerRight]
  rw [← kappaTail₁₂_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁₀`: the 2-cell before (k10) passes to `Φ(α, β)`. -/
theorem kappaTail₁₀_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (unitObj B))) ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))))) ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N' ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))))) ≫ (kappaTail₁₀ dR dS M' N').hom =
      (kappaTail₁₀ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁₀
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← comp_whiskerRight, k10_natural, comp_whiskerRight]
  rw [← kappaTail₁₁_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₉`: the 2-cell before (k9) passes to `Φ(α, β)`. -/
theorem kappaTail₉_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((assocInv (S ⊗ dS.dual) S dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (((runit S ⊗ₘ 𝟙 dR.dual) ◁ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev))))))) ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual))) ▷ (assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N' ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ (kappaTail₉ dR dS M' N').hom =
      (kappaTail₉ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₉
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← whisker_exchange]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← comp_whiskerRight, k9_natural, comp_whiskerRight]
  rw [← kappaTail₁₀_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₈`: the 2-cell before (k8) passes to `Φ(α, β)`. -/
theorem kappaTail₈_natural :
    lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ (((assocInv (S ⊗ dS.dual) R dR.dual) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual))) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M') ⊗ₘ 𝟙 dR.dual)) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev))))))) ≫ (kappaTail₈ dR dS M' N').hom =
      (kappaTail₈ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [whisker_exchange]
  rw [← comp_whiskerRight_assoc, k8_natural, comp_whiskerRight_assoc]
  rw [← whisker_exchange]
  rw [← kappaTail₉_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

end Natural

section Head

/-! ### The tails from (k1) to (k7), and `kappaLower` as `eqToIso ≪⊗≫ kappaTail₁` -/
variable (M : R ⟶ S) (N : S ⟶ R)
/-- The tail `(k7) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₇ :
    lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    kappaTail₈ dR dS M N
/-- The tail `(k6) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₆ :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dS) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    kappaTail₇ dR dS M N
/-- The tail `(k5) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₅ :
    (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ≫ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      necklaceLower dR dS M N :=
  whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≪⊗≫
    kappaTail₆ dR dS M N
/-- The tail `(k4) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₄ :
    dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    kappaTail₅ dR dS M N
/-- The tail `(k3) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₃ :
    dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    kappaTail₄ dR dS M N
/-- The tail `(k2) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₂ :
    dR.coev ≫ (((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso dR.coev (whiskerRightIso (k2 dR M) (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≪⊗≫
    kappaTail₃ dR dS M N
/-- The tail `(k1) ≪⊗≫ … ≪⊗≫ (k20)` of `kappaLower`. -/
def kappaTail₁ :
    dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≅
      necklaceLower dR dS M N :=
  whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dS M N) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
    kappaTail₂ dR dS M N

/-- `kappaLower` is the chain of its tails: `κ = eqToIso ≪⊗≫ kappaTail₁`, by definition. -/
theorem kappaLower_eq_tail :
    kappaLower dR dS M N =
      eqToIso (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫ kappaTail₁ dR dS M N := rfl

end Head

section HeadNatural

/-! ### Naturality of the tails from (k7) back to (k1), and of `κ` -/
variable {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N')

/-- Naturality of `kappaTail₇`: the 2-cell before (k7) passes to `Φ(α, β)`. -/
theorem kappaTail₇_natural :
    lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁ (assocInv (S ⊗ dS.dual) R dR.dual ◁ (((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M') ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev))))))))) ≫ (kappaTail₇ dR dS M' N').hom =
      (kappaTail₇ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₇
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [whisker_exchange]
  rw [← kappaTail₈_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₆`: the 2-cell before (k6) passes to `Φ(α, β)`. -/
theorem kappaTail₆_natural :
    lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ◁ (((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M') ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev))))))))) ≫ (kappaTail₆ dR dS M' N').hom =
      (kappaTail₆ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₆
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [whisker_exchange]
  rw [← kappaTail₇_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₅`: the 2-cell before (k5) passes to `Φ(α, β)`. -/
theorem kappaTail₅_natural :
    (dR.coev ≫ lunitInv (R ⊗ dR.dual)) ◁ ((assocInv (unitObj B) R dR.dual ◁ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) ≫ (assocInv (unitObj B) R dR.dual ◁ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M') ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev))))))))) ≫ (kappaTail₅ dR dS M' N').hom =
      (kappaTail₅ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₅
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  rw [whisker_exchange_assoc]
  rw [← kappaTail₆_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₄`: the 2-cell before (k4) passes to `Φ(α, β)`. -/
theorem kappaTail₄_natural :
    dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (S ⊗ dS.dual)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M') ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev))))))))) ≫ (kappaTail₄ dR dS M' N').hom =
      (kappaTail₄ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₄
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [whisker_exchange]
  rw [← kappaTail₅_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₃`: the 2-cell before (k3) passes to `Φ(α, β)`. -/
theorem kappaTail₃_natural :
    dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) ≫
      dR.coev ◁ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ ((((𝟙 (unitObj B) ⊗ₘ M') ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev))))))) ≫ (kappaTail₃ dR dS M' N').hom =
      (kappaTail₃ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₃
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [whisker_exchange]
  rw [← comp_whiskerRight_assoc, k3_natural, comp_whiskerRight_assoc]
  rw [← kappaTail₄_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₂`: the 2-cell before (k2) passes to `Φ(α, β)`. -/
theorem kappaTail₂_natural :
    dR.coev ◁ (((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ▷ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫
      dR.coev ◁ (((M' ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ◁ (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev))))))) ≫ (kappaTail₂ dR dS M' N').hom =
      (kappaTail₂ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₂
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [whisker_exchange]
  rw [← comp_whiskerRight_assoc, k2_natural, comp_whiskerRight_assoc]
  rw [← kappaTail₃_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- Naturality of `kappaTail₁`: the 2-cell before (k1) passes to `Φ(α, β)`. -/
theorem kappaTail₁_natural :
    dR.coev ◁ ((tensorFun B).map₂ ((α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev)) ≫ (kappaTail₁ dR dS M' N').hom =
      (kappaTail₁ dR dS M N).hom ≫ necklaceMap dR dS α β := by
  unfold kappaTail₁
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  rw [← comp_whiskerRight, k1_natural, comp_whiskerRight, comp_whiskerRight]
  rw [← kappaTail₂_natural dR dS α β]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  bicategory

/-- The `hom` of `κ` is that of its first tail: the leading `eqToIso` is an identity, and the coherence cell
after it is one between equal 1-cells. -/
theorem kappaLower_hom (M : R ⟶ S) (N : S ⟶ R) :
    (kappaLower dR dS M N).hom = (kappaTail₁ dR dS M N).hom := by
  rw [kappaLower_eq_tail]
  simp only [bicategoricalIsoComp, Iso.trans_hom, eqToIso.hom, Category.assoc]
  erw [show eqToHom (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ N))) = 𝟙 _ from rfl, Category.id_comp]
  bicategory

/-- **`κ` is natural in `M` and `N`** (step 1 of the node): `Sh_R(α ⊙ (T_S ◁ β)) ; κ_{M',N'} = κ_{M,N} ; Φ(α, β)`. -/
theorem kappaLower_natural :
    (shadowFunctor dR).map (α ▷ (dS.T ≫ N) ≫ M' ◁ (dS.T ◁ β)) ≫ (kappaLower dR dS M' N').hom =
      (kappaLower dR dS M N).hom ≫ necklaceMap dR dS α β := by
  rw [kappaLower_hom, kappaLower_hom]
  exact kappaTail₁_natural dR dS α β

end HeadNatural

end Cattrace.ShadowDatum
