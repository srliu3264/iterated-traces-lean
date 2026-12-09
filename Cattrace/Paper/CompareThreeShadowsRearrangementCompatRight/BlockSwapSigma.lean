import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenUnits
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# `CompareThreeShadowsRearrangementCompatRight.BlockSwapSigma`: the Σ-rows of the block swap's injected bricks

The engine route of the right block swap (`BlockSwapSteps`, `rcR_blockSwapOp`) uses four bricks the Σ-commutation library had no rows for
(G3, right residue worker, 2026-10-31; the hand leaf `rcR_blockSwap_eq_sort` and the κ census cite them):

* `sinkSrcSwapAbove F' S` (step 1, `E*_y` past `E_6`) and `sinkSrcSwapBelow F S'` (step 44 backwards, `C*_2` past `C_1`) are one `Σ` each
  between casts: `sinkSrcSwapAbove_hom_eq_sigma`, `sinkSrcSwapBelow_hom_eq_sigma` write their `hom`s as the explicit composites their
  `≪⊗≫`-chains unfold to (the style of `NecklaceSigma/Swaps`), with exactly one `blockInterchange` — `Σ_{S,F'}` resp. `Σ_{F,S'}⁻¹`; the
  `CastConj` forms `castConj_sinkSrcSwapAbove`, `castConj_sinkSrcSwapBelow` (and the inverses) erase the casts.
* `crossTopSinkPast b F'` (step 5) and `crossTopInsert b S'` (step 8 backwards) are casts whenever their `Σ` is — in particular at a braid
  `b = b_{a,c}` (QS.3): `isCast_crossTopSinkPast_of/_braid`, `isCast_crossTopInsert_of/_braid`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The two sink/source bricks at the empty stacking are one `Σ` -/

/-- **`sinkSrcSwapAbove F' S` is one `Σ`**: `L_S`, the counit `L•_I ⊙ R_I ≅ U_I`, the naturality of `R` at `S`, of `L•` at `F'`,
`blockInterchange S F'` under `L•_W` (the source `S` on top of the pair the sink `F'` consumes), the unit of `a` and `topPairUnnest`,
between associators. -/
theorem sinkSrcSwapAbove_hom_eq_sigma {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (sinkSrcSwapAbove F' S).hom =
      F' ◁ (λ_ S).inv ≫
        F' ◁ lunitInvRunitCounit.inv ▷ S ≫
        F' ◁ (α_ (lunitInv (unitObj B)) (runit (unitObj B)) S).hom ≫
        F' ◁ lunitInv (unitObj B) ◁ (runitNat S).inv ≫
        (α_ F' (lunitInv (unitObj B)) ((S ⊗ₘ 𝟙 (unitObj B)) ≫ runit (z₁ ⊗ z₂))).inv ≫
        (lunitInvNaturality F').hom ▷ ((S ⊗ₘ 𝟙 (unitObj B)) ≫ runit (z₁ ⊗ z₂)) ≫
        (α_ (lunitInv W) (𝟙 (unitObj B) ⊗ₘ F') ((S ⊗ₘ 𝟙 (unitObj B)) ≫ runit (z₁ ⊗ z₂))).hom ≫
        lunitInv W ◁ (α_ (𝟙 (unitObj B) ⊗ₘ F') (S ⊗ₘ 𝟙 (unitObj B)) (runit (z₁ ⊗ z₂))).inv ≫
        lunitInv W ◁ ((blockInterchange S F').hom ▷ runit (z₁ ⊗ z₂)) ≫
        lunitInv W ◁ (α_ (S ⊗ₘ 𝟙 W) (𝟙 (z₁ ⊗ z₂) ⊗ₘ F') (runit (z₁ ⊗ z₂))).hom ≫
        lunitInv W ◁ (S ⊗ₘ 𝟙 W) ◁ (λ_ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ runit (z₁ ⊗ z₂))).inv ≫
        lunitInv W ◁ (S ⊗ₘ 𝟙 W) ◁ (assocUnit z₁ z₂ W).hom ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ runit (z₁ ⊗ z₂)) ≫
        lunitInv W ◁ (S ⊗ₘ 𝟙 W) ◁ (α_ (assoc z₁ z₂ W) (assocInv z₁ z₂ W) ((𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ runit (z₁ ⊗ z₂))).hom ≫
        lunitInv W ◁ (α_ (S ⊗ₘ 𝟙 W) (assoc z₁ z₂ W) (assocInv z₁ z₂ W ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ runit (z₁ ⊗ z₂))).inv ≫
        (α_ (lunitInv W) ((S ⊗ₘ 𝟙 W) ≫ assoc z₁ z₂ W) (assocInv z₁ z₂ W ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ F') ≫ runit (z₁ ⊗ z₂))).inv ≫
        srcEv S W ◁ (topPairUnnest z₁ z₂ F').inv := by
  simp only [sinkSrcSwapAbove, bicategoricalIsoComp, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.refl_inv, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, Category.id_comp,
    Category.comp_id, Category.assoc, id_whiskerRight, whiskerLeft_comp]

/-- **`sinkSrcSwapBelow F S'` is one `Σ`**: `L_{S'}`, the counit `R•_I ⊙ L_I ≅ U_I`, the naturality of `L` at `S'`, of `R•` at `F`,
`blockInterchange F S'` backwards under `R•_{y₁ ⊗ y₂}` (the source `S'` below the pair the sink `F` consumes), the unit of `a` and
`topInsertUnnest`, between associators. -/
theorem sinkSrcSwapBelow_hom_eq_sigma {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    (sinkSrcSwapBelow F S').hom =
      F ◁ (λ_ S').inv ≫
        F ◁ runitInvLunitCounit.inv ▷ S' ≫
        F ◁ (α_ (runitInv (unitObj B)) (lunit (unitObj B)) S').hom ≫
        F ◁ runitInv (unitObj B) ◁ (lunitNat S').inv ≫
        (α_ F (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ S') ≫ lunit z)).inv ≫
        (runitInvNaturality F).hom ▷ ((𝟙 (unitObj B) ⊗ₘ S') ≫ lunit z) ≫
        (α_ (runitInv (y₁ ⊗ y₂)) (F ⊗ₘ 𝟙 (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ S') ≫ lunit z)).hom ≫
        runitInv (y₁ ⊗ y₂) ◁ (α_ (F ⊗ₘ 𝟙 (unitObj B)) (𝟙 (unitObj B) ⊗ₘ S') (lunit z)).inv ≫
        runitInv (y₁ ⊗ y₂) ◁ ((blockInterchange F S').inv ▷ lunit z) ≫
        runitInv (y₁ ⊗ y₂) ◁ (α_ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S') (F ⊗ₘ 𝟙 z) (lunit z)).hom ≫
        runitInv (y₁ ⊗ y₂) ◁ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S') ◁ (λ_ ((F ⊗ₘ 𝟙 z) ≫ lunit z)).inv ≫
        runitInv (y₁ ⊗ y₂) ◁ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S') ◁ (assocUnit y₁ y₂ z).hom ▷ ((F ⊗ₘ 𝟙 z) ≫ lunit z) ≫
        runitInv (y₁ ⊗ y₂) ◁ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S') ◁ (α_ (assoc y₁ y₂ z) (assocInv y₁ y₂ z) ((F ⊗ₘ 𝟙 z) ≫ lunit z)).hom ≫
        runitInv (y₁ ⊗ y₂) ◁ (α_ (𝟙 (y₁ ⊗ y₂) ⊗ₘ S') (assoc y₁ y₂ z) (sinkEv F z)).inv ≫
        (α_ (runitInv (y₁ ⊗ y₂)) ((𝟙 (y₁ ⊗ y₂) ⊗ₘ S') ≫ assoc y₁ y₂ z) (sinkEv F z)).inv ≫
        (topInsertUnnest y₁ y₂ S').inv ▷ sinkEv F z := by
  simp only [sinkSrcSwapBelow, bicategoricalIsoComp, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.refl_inv, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, Category.id_comp,
    Category.comp_id, Category.assoc, id_whiskerRight, whiskerLeft_comp]

/-! ### Their `CastConj` forms -/

/-- The counit `L•_I ⊙ R_I ≅ U_I` is a cast (`λ_I ≅ ρ_I` at the inverses and the counit of `R`). -/
theorem isCast_lunitInvRunitCounit : IsCastIso (lunitInvRunitCounit (B := B)) := by
  unfold lunitInvRunitCounit
  exact IsCastIso.trans (IsCastIso.whiskerRightIso isCast_swallowtail_lunitInvIsoRunitInv_hom _) (isCast_runitEquiv_counit _)

/-- The counit `R•_I ⊙ L_I ≅ U_I` is a cast. -/
theorem isCast_runitInvLunitCounit : IsCastIso (runitInvLunitCounit (B := B)) := by
  unfold runitInvLunitCounit
  exact IsCastIso.trans (IsCastIso.whiskerRightIso (IsCastIso.symm isCast_swallowtail_lunitInvIsoRunitInv_hom) _)
    (isCast_lunitEquiv_counit _)

/-- The brick `sinkSrcSwapAbove F' S` is its Σ-core `L•_W ◁ Σ_{S,F'} ▷ R_{z₁ ⊗ z₂}` up to casts. -/
theorem castConj_sinkSrcSwapAbove {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (lunitInv W ◁ ((blockInterchange S F').hom ▷ runit (z₁ ⊗ z₂))) (sinkSrcSwapAbove F' S).hom := by
  rw [sinkSrcSwapAbove_hom_eq_sigma]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.leftUnitor _).inv) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight isCast_lunitInvRunitCounit.inv _)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_runitNat S).inv)) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerRight (xqs_isCast_lunitInvNaturality F') _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  kit_closure

/-- The brick `sinkSrcSwapBelow F S'` is its Σ-core `R•_{y₁ ⊗ y₂} ◁ Σ_{F,S'}⁻¹ ▷ L_z` up to casts. -/
theorem castConj_sinkSrcSwapBelow {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    CastConj (runitInv (y₁ ⊗ y₂) ◁ ((blockInterchange F S').inv ▷ lunit z)) (sinkSrcSwapBelow F S').hom := by
  rw [sinkSrcSwapBelow_hom_eq_sigma]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.leftUnitor _).inv) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight isCast_runitInvLunitCounit.inv _)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_lunitNat S').inv)) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerRight (xqs_isCast_runitInvNaturality F) _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  kit_closure

/-- The inverse brick `(sinkSrcSwapAbove F' S).inv` is `L•_W ◁ Σ_{S,F'}⁻¹ ▷ R` up to casts. -/
theorem castConj_sinkSrcSwapAbove_inv {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (lunitInv W ◁ ((blockInterchange S F').inv ▷ runit (z₁ ⊗ z₂))) (sinkSrcSwapAbove F' S).inv :=
  CastConj.inv (W := whiskerLeftIso (lunitInv W) (whiskerRightIso (blockInterchange S F') (runit (z₁ ⊗ z₂))))
    (e := sinkSrcSwapAbove F' S) (castConj_sinkSrcSwapAbove F' S)

/-- The inverse brick `(sinkSrcSwapBelow F S').inv` (the engine's `(sinkSrcSwapBelow F S').symm`) is `R•_{y₁ ⊗ y₂} ◁ Σ_{F,S'} ▷ L_z` up to
casts. -/
theorem castConj_sinkSrcSwapBelow_inv {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    CastConj (runitInv (y₁ ⊗ y₂) ◁ ((blockInterchange F S').hom ▷ lunit z)) (sinkSrcSwapBelow F S').inv :=
  CastConj.inv (W := whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange F S').symm (lunit z)))
    (e := sinkSrcSwapBelow F S') (castConj_sinkSrcSwapBelow F S')

/-! ### The two crossing bricks are casts when their `Σ` is -/

/-- `crossTopSinkPast b F'` is a cast when `blockInterchange b F'` is (its other factors are unit/associator casts). -/
theorem isCast_crossTopSinkPast_of {y₁ y₂ z₁ z₂ W : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (F' : W ⟶ unitObj B)
    (hb : IsCastIso (blockInterchange b F')) : IsCastIso (crossTopSinkPast b F') := by
  unfold crossTopSinkPast
  kit_closure

/-- At a braid `b = b_{a,c}`: `crossTopSinkPast (braid a c) F'` is a cast (QS.3). -/
theorem isCast_crossTopSinkPast_braid {a c W : B} (F' : W ⟶ unitObj B) : IsCastIso (crossTopSinkPast (braid a c) F') :=
  isCast_crossTopSinkPast_of _ _ (isCast_blockInterchange_braid_fst F')

/-- `crossTopInsert b S'` is a cast when `blockInterchange b S'` is. -/
theorem isCast_crossTopInsert_of {y₁ y₂ z₁ z₂ z : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (S' : unitObj B ⟶ z)
    (hb : IsCastIso (blockInterchange b S')) : IsCastIso (crossTopInsert b S') := by
  unfold crossTopInsert
  kit_closure

/-- At a braid `b = b_{a,c}`: `crossTopInsert (braid a c) S'` is a cast (QS.3). -/
theorem isCast_crossTopInsert_braid {a c z : B} (S' : unitObj B ⟶ z) : IsCastIso (crossTopInsert (braid a c) S') :=
  isCast_crossTopInsert_of _ _ (isCast_blockInterchange_braid_fst S')

end Cattrace.MonoidalBicategory
