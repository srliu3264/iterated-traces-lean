import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivialization
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates

/-!
# The unit companion "Prefix" of (Σ), part `PrefixUnitSplit`

Region L3: `lunitInvUnitSplit` (Stay's `λ_{I,I}` for `L•` and the naturality of `L•` at `L•_I`) is `L•_I ◁ pxSplitIso`, the stock form
through the counit of `U ⊗ L_I` and `tauIsoAssocInv`.

DAG node `lem_three_block_swaps_residue_prefix_units` (G2's node, the unit companion "Prefix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand PX under the text protocol, split `REGIONS.md` of 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the region
decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `b = b_{I,I}`, `b₂ = b_{I⊗I,I}`, `b₂' = b_{I,I⊗I}`, `a = a_{I,I,I}`; the canonical stock is `β := braidUnitBetaIso`,
`b₂a := Shuffle22.b₂aTriv β : b₂ ≅ a`, `b₂'ā := Shuffle22.b₂'āTriv β : b₂' ≅ a•`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- The stock form of the split: `L•_I ⊗ U ≅ (U ⊗ L•_I) ⊙ a•`, through the counit of `U ⊗ L_I` and `τ' ≅ a•` (`tauIsoAssocInv`). -/
def pxSplitIso : (lunitInv I ⊗ₘ 𝟙 I) ≅ (𝟙 I ⊗ₘ lunitInv I) ≫ assocInv I I I :=
  (λ_ _).symm ≪≫ whiskerRightIso (whiskerLeftEquivCounit I (lunitCounit I)).symm (lunitInv I ⊗ₘ 𝟙 I) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 I ⊗ₘ lunitInv I) tauIsoAssocInv

/-- The counit compatibility of the squares of `L` at an adjoint pair (the twin for the left unitor of `braidNat_counit_paste_weak`): `L_{e'}` pasted
with `L_e` and closed by the counit `e' ⊙ e ≅ U` is the whiskered counit `(U ⊗ e') ⊙ (U ⊗ e) ≅ U` — the naturality of `L` in 2-cells at `εe`
(`lunitNat_natural`), its square at a composite (`lunitNat_comp_hom`) and at an identity (`lunitNat_id`). -/
private theorem lunitNat_counit_paste {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (εe : e' ≫ e ≅ 𝟙 Y') :
    (squarePaste (lunitNat e') (lunitNat e)).hom ≫ lunit Y' ◁ εe.hom =
      (whiskerLeftEquivCounit I εe).hom ▷ lunit Y' ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h2 := DualPair.lunitNat_natural εe.hom
  rw [lunitNat_comp_hom, lunitNat_id, unitSwapIso_hom] at h2
  simp only [Iso.refl_inv, whiskerLeft_id, Category.comp_id, Category.assoc] at h2
  rw [squarePaste_hom]
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
    comp_whiskerRight]
  rw [h2]
  simp only [hom_inv_whiskerRight_assoc]

/-- `τ' ≅ a•` through `θ₁`: `tauIsoAssocInv` is `θ₁ ▷ (L•_I ⊗ U)` followed by `Swallowtail.lunitAssocInv I I : L_{I⊗I} ⊙ (L•_I ⊗ U) ≅ a•` — by the
definition `θ₂ = λ_{I,I} ; a ◁ θ₁⁻¹ ; μ⁻¹` the two `μ` cancel, and the inverse counit of `a` passes `θ₁` (one interchange). -/
private theorem tauIsoAssocInv_hom_eq_lunitAssocInv :
    (tauIsoAssocInv (B := B)).hom =
      unitorsAgreeStep₁.hom ▷ (lunitInv I ⊗ₘ 𝟙 I) ≫ (Swallowtail.lunitAssocInv I I).hom := by
  have hη : (whiskerRightEquivUnit lunitUnitI I).inv =
      (tensorRightComp (lunit I) (lunitInv I) I).hom ≫ (tensorFun B).map₂ ((lunitUnit I).inv ×ₘ 𝟙 (𝟙 I)) ≫
        ((tensorFun B).mapId (I ⊗ I, I)).hom := by
    simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  have ex := whisker_exchange (assocCounit I I I).inv ((unitorsAgreeStep₁ (B := B)).hom ▷ (lunitInv I ⊗ₘ 𝟙 I))
  rw [lunitAssocInv_hom_comp]
  simp only [tauIsoAssocInv, unitorsAgreeStep₂, varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  trans (𝟙 _ ⊗≫ (assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
      assocInv I I I ◁ (((middleTwoUnitor I I).inv ≫ (middleTwoUnitor I I).hom) ▷ (lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
      (assocInv I I I ≫ assoc I I I) ◁ (unitorsAgreeStep₁.hom ▷ (lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
      assocInv I I I ◁ ((leftTwoUnitor I I).inv ▷ (lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
      assocInv I I I ◁ (whiskerRightEquivUnit lunitUnitI I).inv ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.inv_hom_id]
  trans (𝟙 _ ⊗≫ ((assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I)) ≫
        (assocInv I I I ≫ assoc I I I) ◁ (unitorsAgreeStep₁.hom ▷ (lunitInv I ⊗ₘ 𝟙 I))) ⊗≫
      assocInv I I I ◁ ((leftTwoUnitor I I).inv ▷ (lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
      assocInv I I I ◁ (whiskerRightEquivUnit lunitUnitI I).inv ⊗≫ 𝟙 _)
  · bicategory
  rw [← ex, hη]
  bicategory

/-- The square of `L` at `L•_I` through `θ₁`: `L_{L•_I} : (U ⊗ L•_I) ⊙ L_{I⊗I} ≅ L_I ⊙ L•_I` is `θ₁⁻¹`, then the counit of `U ⊗ L_I`, then the unit
of `L_I` — `lunitNat_counit_paste` at the counit of `L_I`, with `L_{L_I} = θ₁ ▷ L_I` (`whiskerRight_rightCancel`), the left triangle of `L_I`
(`lunit_whiskerLeft_counit_inv`), and the cancellation of `▷ L_I` (`rightCancel_whiskerRight`). -/
private theorem lunitNat_lunitInv_eq_unit :
    lunitNat (lunitInv I) =
      whiskerLeftIso (𝟙 I ⊗ₘ lunitInv I) (unitorsAgreeStep₁ (B := B)).symm ≪≫ whiskerLeftEquivCounit I (lunitCounit I) ≪≫
        lunitUnit I := by
  have h2 := lunitNat_counit_paste (lunitCounit I)
  have hθ : (lunitNat (lunit I)).hom = (unitorsAgreeStep₁ (B := B)).hom ▷ lunit I :=
    (Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) I)
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) ((lunitEquiv B).app I).left_triangle_hom
      (lunitNat (lunit I)).hom).symm
  have hL := lunit_whiskerLeft_counit_inv I
  rw [squarePaste_hom, hθ] at h2
  have key : (lunitNat (lunitInv I)).hom ▷ lunit I =
      ((𝟙 I ⊗ₘ lunitInv I) ◁ unitorsAgreeStep₁.inv ≫ (whiskerLeftEquivCounit I (lunitCounit I)).hom ≫
        (lunitUnit I).hom) ▷ lunit I := by
    calc (lunitNat (lunitInv I)).hom ▷ lunit I
        = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunitInv I) ◁ ((unitorsAgreeStep₁.inv ≫ unitorsAgreeStep₁.hom) ▷ lunit I) ⊗≫
            (lunitNat (lunitInv I)).hom ▷ lunit I ⊗≫ lunit I ◁ ((lunitCounit I).hom ≫ (lunitCounit I).inv) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.inv ▷ lunit I) ⊗≫
            (((α_ _ _ _).hom ≫ (𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.hom ▷ lunit I) ≫ (α_ _ _ _).inv ≫
              (lunitNat (lunitInv I)).hom ▷ lunit I ≫ (α_ _ _ _).hom) ≫ lunit I ◁ (lunitCounit I).hom) ⊗≫
            lunit I ◁ (lunitCounit I).inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.inv ▷ lunit I) ⊗≫
            ((whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ lunit I ≫ (λ_ _).hom ≫ (ρ_ _).inv) ⊗≫
            lunit I ◁ (lunitCounit I).inv ⊗≫ 𝟙 _ := by rw [h2]
      _ = 𝟙 _ ⊗≫ (𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.inv ▷ lunit I) ⊗≫
            (whiskerLeftEquivCounit I (lunitCounit I)).hom ▷ lunit I ⊗≫ (lunitUnit I).hom ▷ lunit I ⊗≫ 𝟙 _ := by
          rw [hL]; bicategory
      _ = _ := by bicategory
  have h := congrArg (Bicategory.rightCancel (lunitUnit I)) key
  rw [Bicategory.rightCancel_whiskerRight, Bicategory.rightCancel_whiskerRight] at h
  ext
  simpa only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom] using h

/-- The naturality of `L•` at `L•_I` through `θ₁`: `(L•)_{L•_I} : L•_I ⊙ L•_{I⊗I} ≅ L•_I ⊙ (U ⊗ L•_I)` is `L•_I ◁ -` of "insert `(U ⊗ L•_I) ⊙ (U ⊗ L_I)` by
its counit, `θ₁`, remove `L_{I⊗I} ⊙ L•_{I⊗I}` by its unit" — the mate form `lunitInvNaturality_hom_eq`, the square `lunitNat_lunitInv_eq_unit`, and
the right triangle of `L_I` (its inserted counit meets the removed unit). -/
private theorem lunitInvNatLunitInv_hom_eq_unit :
    (lunitInvNatLunitInv (B := B)).hom =
      𝟙 _ ⊗≫ lunitInv I ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunitInv (I ⊗ I)) ⊗≫
        lunitInv I ◁ ((𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.hom ▷ lunitInv (I ⊗ I))) ⊗≫
        lunitInv I ◁ ((𝟙 I ⊗ₘ lunitInv I) ◁ (lunitUnit (I ⊗ I)).inv) ⊗≫ 𝟙 _ := by
  have hN : (lunitInvNatLunitInv (B := B)).hom = (lunitInvNaturality (lunitInv I)).hom := rfl
  have hR : (lunitCounit I).inv ▷ lunitInv I ≫ (α_ _ _ _).hom ≫ lunitInv I ◁ (lunitUnit I).inv =
      (λ_ (lunitInv I)).hom ≫ (ρ_ (lunitInv I)).inv := by
    have h : lunitInv I ◁ (lunitUnit I).hom ≫ (α_ _ _ _).inv ≫ (lunitCounit I).hom ▷ lunitInv I =
        (ρ_ (lunitInv I)).hom ≫ (λ_ (lunitInv I)).inv := ((lunitEquiv B).app I).adj.right_triangle_explicit
    rw [← cancel_epi (lunitInv I ◁ (lunitUnit I).hom ≫ (α_ _ _ _).inv ≫ (lunitCounit I).hom ▷ lunitInv I)]
    conv_rhs => rw [h]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv, Iso.hom_inv_id]
  rw [hN, lunitInvNaturality_hom_eq, lunitNat_lunitInv_eq_unit]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
  trans (𝟙 _ ⊗≫
      ((lunitCounit I).inv ▷ lunitInv I ≫ (α_ _ _ _).hom ≫ lunitInv I ◁ (lunitUnit I).inv) ▷ lunitInv (I ⊗ I) ⊗≫
      lunitInv I ◁ ((whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunitInv (I ⊗ I)) ⊗≫
      lunitInv I ◁ ((𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.hom ▷ lunitInv (I ⊗ I))) ⊗≫
      lunitInv I ◁ ((𝟙 I ⊗ₘ lunitInv I) ◁ (lunitUnit (I ⊗ I)).inv) ⊗≫ 𝟙 _)
  · bicategory
  rw [hR]
  bicategory

/-- The inverse counit of `L_{I⊗I}` followed by the cell of `lunitInvNatLunitInv_hom_eq_unit` on its first letter is the inverse counit of
`U ⊗ L_I` followed by `θ₁`: the inverse counit passes the first two cells (interchange) and cancels the removed unit (left triangle of `L_{I⊗I}`,
`lunit_whiskerLeft_counit_inv`). -/
private theorem lunitCounit_inv_unitSplit_whisker :
    (lunitCounit (I ⊗ I)).inv ≫
        (𝟙 _ ⊗≫ (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunitInv (I ⊗ I) ⊗≫
          (𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.hom ▷ lunitInv (I ⊗ I)) ⊗≫
          (𝟙 I ⊗ₘ lunitInv I) ◁ (lunitUnit (I ⊗ I)).inv ⊗≫ 𝟙 _ :
          lunitInv (I ⊗ I) ⟶ (𝟙 I ⊗ₘ lunitInv I)) ▷ lunit (I ⊗ I) =
      (whiskerLeftEquivCounit I (lunitCounit I)).inv ≫ (𝟙 I ⊗ₘ lunitInv I) ◁ unitorsAgreeStep₁.hom := by
  obtain ⟨M, hM⟩ : ∃ x : (𝟙 (I ⊗ I) ⟶ (𝟙 I ⊗ₘ lunitInv I) ≫ lunit (I ⊗ I)), x =
      (whiskerLeftEquivCounit I (lunitCounit I)).inv ≫ (𝟙 I ⊗ₘ lunitInv I) ◁ unitorsAgreeStep₁.hom := ⟨_, rfl⟩
  have exM := whisker_exchange M (lunitCounit (I ⊗ I)).inv
  rw [← hM]
  trans (𝟙 _ ⊗≫ (𝟙 (I ⊗ I) ◁ (lunitCounit (I ⊗ I)).inv ≫ M ▷ (lunitInv (I ⊗ I) ≫ lunit (I ⊗ I))) ⊗≫
      (𝟙 I ⊗ₘ lunitInv I) ◁ ((lunitUnit (I ⊗ I)).inv ▷ lunit (I ⊗ I)) ⊗≫ 𝟙 _)
  · subst hM; bicategory
  rw [exM]
  trans (𝟙 _ ⊗≫ M ⊗≫ (𝟙 I ⊗ₘ lunitInv I) ◁ (lunit (I ⊗ I) ◁ (lunitCounit (I ⊗ I)).inv) ⊗≫
      (𝟙 I ⊗ₘ lunitInv I) ◁ ((lunitUnit (I ⊗ I)).inv ▷ lunit (I ⊗ I)) ⊗≫ 𝟙 _)
  · bicategory
  rw [lunit_whiskerLeft_counit_inv (I ⊗ I)]
  trans (𝟙 _ ⊗≫ M ⊗≫
      (𝟙 I ⊗ₘ lunitInv I) ◁ (((lunitUnit (I ⊗ I)).hom ≫ (lunitUnit (I ⊗ I)).inv) ▷ lunit (I ⊗ I)) ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.hom_inv_id]
  bicategory

/-- **L3.** `lunitInvUnitSplit` (Stay's `λ_{I,I}` for `L•` and the naturality of `L•` at `L•_I`) is `L•_I ◁ pxSplitIso`. -/
theorem lunitInvUnitSplit_eq_stock :
    (lunitInvUnitSplit (B := B)) = whiskerLeftIso (lunitInv I) pxSplitIso := by
  ext
  simp only [lunitInvUnitSplit, pxSplitIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [lunitInvTensor_hom_comp, lunitInvNatLunitInv_hom_eq_unit, tauIsoAssocInv_hom_eq_lunitAssocInv]
  -- the cell of the naturality of `L•` at `L•_I` on its first letter, as one cell
  obtain ⟨K, hK⟩ : ∃ x : (lunitInv (I ⊗ I) ⟶ (𝟙 I ⊗ₘ lunitInv I)), x =
      𝟙 _ ⊗≫ (whiskerLeftEquivCounit I (lunitCounit I)).inv ▷ lunitInv (I ⊗ I) ⊗≫
        (𝟙 I ⊗ₘ lunitInv I) ◁ (unitorsAgreeStep₁.hom ▷ lunitInv (I ⊗ I)) ⊗≫
        (𝟙 I ⊗ₘ lunitInv I) ◁ (lunitUnit (I ⊗ I)).inv ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  have KF : (lunitCounit (I ⊗ I)).inv ≫ K ▷ lunit (I ⊗ I) =
      (whiskerLeftEquivCounit I (lunitCounit I)).inv ≫ (𝟙 I ⊗ₘ lunitInv I) ◁ unitorsAgreeStep₁.hom := by
    subst hK
    exact lunitCounit_inv_unitSplit_whisker
  have exK := whisker_exchange K (Swallowtail.lunitAssocInv I I).hom
  -- `L_{I⊗I} ⊙ (L•_I ⊗ U) ≅ a•` (the tail of `λ•_{I,I}`) passes `K` (interchange)
  trans (𝟙 _ ⊗≫ lunitInv I ◁ ((lunitCounit (I ⊗ I)).inv ▷ (lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
      lunitInv I ◁ (lunitInv (I ⊗ I) ◁ (Swallowtail.lunitAssocInv I I).hom ≫ K ▷ assocInv I I I) ⊗≫ 𝟙 _)
  · subst hK; bicategory
  rw [exK]
  -- the inverse counit of `L_{I⊗I}` and `K`: the inverse counit of `U ⊗ L_I` and `θ₁`
  trans (𝟙 _ ⊗≫ lunitInv I ◁ (((lunitCounit (I ⊗ I)).inv ≫ K ▷ lunit (I ⊗ I)) ▷ (lunitInv I ⊗ₘ 𝟙 I)) ⊗≫
      lunitInv I ◁ ((𝟙 I ⊗ₘ lunitInv I) ◁ (Swallowtail.lunitAssocInv I I).hom) ⊗≫ 𝟙 _)
  · bicategory
  rw [KF]
  bicategory

end Braided

end Cattrace.BraidedMonoidalBicategory
