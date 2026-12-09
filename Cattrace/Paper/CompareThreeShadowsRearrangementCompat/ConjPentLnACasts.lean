import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnATools
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenUnits
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSrcTop
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The conjugation ladder of `rcL_conjPentLnA`: the Σ-bricks (the cast-conjugation calculus)

The two slot-touching steps of `pentLnA` whose replay is not `slotPast_sinkSrc`: step 7 (the bottom source `Cc` past the bare slot) and step 12
(the top insertion `C1` past the slot under two strands). Each brick identity (the hypothesis of `rcLg1c_slotSq3`) is proved under the quasistrict
fields by G4's cast-conjugation calculus (`CastConj`, NecklaceSigma): both sides are the same word of two `Σ`'s (`blockInterchange`) between casts,
so they are equal (`CastConj.square_of_castConj`). The rows: the swap cells as one `Σ` between casts (`*_hom_eq_sigma` + `cast_conj`), the GM2 split
of a `Σ` at a composite (`blockInterchange_comp_*_castConj`), the whisker re-associations (`CastConj.whiskerLeft_whiskerRight`, …), and the
1-cell equalities of the prefixes/suffixes (the kit's `*_eqToHom`). SCOPE_CONJ.md §2 (b); G1 hand CL, 2026-10-31.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section Brick7
variable {z₁ z₂ : B} (F : z₁ ⊗ z₂ ⟶ unitObj B) (S S' : unitObj B ⟶ z₁ ⊗ z₂)

/-- The top opening is a cast (its tensorators and the unit of `R`). -/
theorem rcLg1c_isCast_topOpen {x y : B} (F : x ⊗ y ⟶ unitObj B) (S : unitObj B ⟶ x ⊗ y) : IsCastIso (TwoDualizableData.rcLg1c_topOpen x y F S) := by
  unfold TwoDualizableData.rcLg1c_topOpen; kit_closure

/-- `srcBottomPast S E` is one `Σ` between casts: `L•_R ◁ (Σ_{S,E} ▷ a)` (`srcBottomPast_hom_eq_sigma`). -/
theorem rcLg1c_castConj_srcBottomPast {R R' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    CastConj (lunitInv R ◁ ((blockInterchange S E).hom ▷ assoc z₁ z₂ R')) (srcBottomPast S E).hom := by
  rw [srcBottomPast_hom_eq_sigma]
  cast_conj
  all_goals sb_cast

/-- `srcEmptyPast S S'` is one `Σ` between casts: `L•_I ◁ (Σ_{S',S} ▷ a)` (`srcEmptyPast_hom_eq_sigma`). -/
theorem rcLg1c_castConj_srcEmptyPast {Z : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (lunitInv (unitObj B) ◁ ((blockInterchange S' S).hom ▷ assoc z₁ z₂ Z)) (srcEmptyPast S S').hom := by
  rw [srcEmptyPast_hom_eq_sigma]
  cast_conj
  all_goals sb_cast

/-- Two conjugates around a cast: the word's middle cast is `eqToHom p` for the (unique) equality of its ends. -/
theorem rcLg1c_castConj_comp3 {X Y : B} {s₁ t₁ s₃ t₃ s₁' t₁' s₃' t₃' : X ⟶ Y} {W₁ : s₁ ⟶ t₁} {W₃ : s₃ ⟶ t₃} {θ₁ : s₁' ⟶ t₁'} {κ : t₁' ⟶ s₃'}
    {θ₃ : s₃' ⟶ t₃'} (h₁ : CastConj W₁ θ₁) (hκ : IsCast κ) (h₃ : CastConj W₃ θ₃) (p : t₁ = s₃) :
    CastConj (W₁ ≫ eqToHom p ≫ W₃) (θ₁ ≫ κ ≫ θ₃) := by
  obtain ⟨p₁, q₁, rfl⟩ := h₁; obtain ⟨pκ, rfl⟩ := hκ; obtain ⟨p₃, q₃, rfl⟩ := h₃
  exact ⟨p₁, q₃, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- `sinkSrcSwapAbove F' S` is one `Σ` between casts: `L•_W ◁ (Σ_{S,F'} ▷ R_{z₁⊗z₂})`. -/
theorem rcLg1c_castConj_sinkSrcSwapAbove {W : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (lunitInv W ◁ ((blockInterchange S F').hom ▷ runit (z₁ ⊗ z₂))) (sinkSrcSwapAbove F' S).hom := by
  simp only [sinkSrcSwapAbove, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, id_whiskerRight, whiskerLeft_id, comp_whiskerRight, whiskerLeft_comp]
  cast_conj
  all_goals sb_cast

/-- E1: the prefix of `Σ_{S,S'}` on the two sides. -/
theorem rcLg1c_E1 : lunitInv (z₁ ⊗ z₂) ≫ (𝟙 (unitObj B) ⊗ₘ F) = F ≫ lunitInv (unitObj B) := by
  simp only [lunitInv_eqToHom, id_tensorHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

/-- E2: the suffix of `Σ_{S,F}` on the two sides. -/
theorem rcLg1c_E2 : (𝟙 (z₁ ⊗ z₂) ⊗ₘ S') ≫ assoc z₁ z₂ (z₁ ⊗ z₂) = runit (z₁ ⊗ z₂) ≫ srcTopEv z₁ z₂ S' := by
  simp only [srcTopEv, assoc_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← id_tensorHom_id z₁ z₂, tensorHom_assoc]
  simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

/-- **The Σ-brick of step 7** (`Cc` past the bare slot `C2 ≫ C5`): the landed `srcBottomPast Cc (C2 ≫ C5)` followed by the top opening of the
slot equals the replay's `srcEmptyPast C5 Cc` (`Cc` past `C5`) and `sinkSrcSwapAbove C2 Cc` (`Cc` past `C2`) across the bare opening. Under the
quasistrict fields both sides are the word `Σ_{Cc,C5} · Σ_{Cc,C2}` conjugated by casts (`CastConj`): GM2 splits the landed `Σ_{Cc, C2 ≫ C5}`
(`blockInterchange_comp_right_castConj`), the prefixes and suffixes of the two `Σ`'s agree as 1-cells (`rcLg1c_E1`, `rcLg1c_E2`). -/
theorem rcLg1c_brick7 :
    srcBottomPast S (F ≫ S') ≪≫ whiskerLeftIso (srcEv S (z₁ ⊗ z₂)) (TwoDualizableData.rcLg1c_topOpen z₁ z₂ F S') =
      whiskerRightIso (Iso.refl (F ≫ S')) (srcEv S (z₁ ⊗ z₂)) ≪≫ α_ F S' (srcEv S (z₁ ⊗ z₂)) ≪≫ whiskerLeftIso F (srcEmptyPast S' S) ≪≫
        (α_ F S (srcTopEv z₁ z₂ S')).symm ≪≫ whiskerRightIso (sinkSrcSwapAbove F S) (srcTopEv z₁ z₂ S') ≪≫
        α_ (srcEv S (z₁ ⊗ z₂)) (sinkTopEv z₁ z₂ F) (srcTopEv z₁ z₂ S') := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.assoc]
  have p : ((lunitInv (z₁ ⊗ z₂) ≫ (𝟙 (unitObj B) ⊗ₘ F)) ≫ ((S ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S'))) ≫ assoc z₁ z₂ (z₁ ⊗ z₂) = (lunitInv (z₁ ⊗ z₂) ≫ ((𝟙 (unitObj B) ⊗ₘ F) ≫ (S ⊗ₘ 𝟙 (unitObj B)))) ≫ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S') ≫ assoc z₁ z₂ (z₁ ⊗ z₂)) := by
    simp only [Bicategory.Strict.assoc]
  -- the left side
  have L1 := rcLg1c_castConj_srcBottomPast S (F ≫ S')
  have L2 := ((CastConj.blockInterchange_comp_right_castConj S F S').whiskerRight (assoc z₁ z₂ (z₁ ⊗ z₂))).whiskerLeft (lunitInv (z₁ ⊗ z₂))
  have L3 := (L1.trans L2).comp_right (IsCast.whiskerLeft (srcEv S (z₁ ⊗ z₂)) (rcLg1c_isCast_topOpen F S'))
  have L4 : CastConj (lunitInv (z₁ ⊗ z₂) ◁ (((𝟙 (unitObj B) ⊗ₘ F) ◁ (blockInterchange S S').hom) ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ≫
      lunitInv (z₁ ⊗ z₂) ◁ ((α_ (𝟙 (unitObj B) ⊗ₘ F) (S ⊗ₘ 𝟙 (unitObj B)) (𝟙 (z₁ ⊗ z₂) ⊗ₘ S')).inv ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) ≫
      lunitInv (z₁ ⊗ z₂) ◁ (((blockInterchange S F).hom ▷ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S')) ▷ assoc z₁ z₂ (z₁ ⊗ z₂)))
      ((srcBottomPast S (F ≫ S')).hom ≫ srcEv S (z₁ ⊗ z₂) ◁ (TwoDualizableData.rcLg1c_topOpen z₁ z₂ F S').hom) :=
    L3.of_W_eq (by simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc])
  have P1 : CastConj (((lunitInv (z₁ ⊗ z₂) ≫ (𝟙 (unitObj B) ⊗ₘ F)) ◁ (blockInterchange S S').hom) ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) (lunitInv (z₁ ⊗ z₂) ◁ (((𝟙 (unitObj B) ⊗ₘ F) ◁ (blockInterchange S S').hom) ▷ assoc z₁ z₂ (z₁ ⊗ z₂))) :=
    (CastConj.whiskerLeft_whiskerRight (lunitInv (z₁ ⊗ z₂)) ((𝟙 (unitObj B) ⊗ₘ F) ◁ (blockInterchange S S').hom) (assoc z₁ z₂ (z₁ ⊗ z₂))).symm.trans
      ((CastConj.whiskerLeft_whiskerLeft (lunitInv (z₁ ⊗ z₂)) (𝟙 (unitObj B) ⊗ₘ F) (blockInterchange S S').hom).whiskerRight (assoc z₁ z₂ (z₁ ⊗ z₂)))
  have P3 : CastConj ((lunitInv (z₁ ⊗ z₂) ◁ (blockInterchange S F).hom) ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S') ≫ assoc z₁ z₂ (z₁ ⊗ z₂))) (lunitInv (z₁ ⊗ z₂) ◁ (((blockInterchange S F).hom ▷ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S')) ▷ assoc z₁ z₂ (z₁ ⊗ z₂))) :=
    ((CastConj.whiskerRight_whiskerRight (blockInterchange S F).hom (𝟙 (z₁ ⊗ z₂) ⊗ₘ S') (assoc z₁ z₂ (z₁ ⊗ z₂))).whiskerLeft (lunitInv (z₁ ⊗ z₂))).trans
      (CastConj.whiskerLeft_whiskerRight (lunitInv (z₁ ⊗ z₂)) (blockInterchange S F).hom ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S') ≫ assoc z₁ z₂ (z₁ ⊗ z₂))).symm
  have hL := L4.trans (rcLg1c_castConj_comp3 P1 (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _).inv _)) P3 p)
  -- the right side
  have R1 := (rcLg1c_castConj_srcEmptyPast S' S).whiskerLeft F
  have R1' : CastConj (((F ≫ lunitInv (unitObj B)) ◁ (blockInterchange S S').hom) ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) (F ◁ (lunitInv (unitObj B) ◁ ((blockInterchange S S').hom ▷ assoc z₁ z₂ (z₁ ⊗ z₂)))) :=
    ((CastConj.whiskerLeft_whiskerRight (lunitInv (unitObj B)) (blockInterchange S S').hom (assoc z₁ z₂ (z₁ ⊗ z₂))).symm.whiskerLeft F).trans
      ((CastConj.whiskerLeft_whiskerRight F (lunitInv (unitObj B) ◁ (blockInterchange S S').hom) (assoc z₁ z₂ (z₁ ⊗ z₂))).symm.trans
        ((CastConj.whiskerLeft_whiskerLeft F (lunitInv (unitObj B)) (blockInterchange S S').hom).whiskerRight (assoc z₁ z₂ (z₁ ⊗ z₂))))
  have R1c : CastConj (((lunitInv (z₁ ⊗ z₂) ≫ (𝟙 (unitObj B) ⊗ₘ F)) ◁ (blockInterchange S S').hom) ▷ assoc z₁ z₂ (z₁ ⊗ z₂)) (F ◁ (srcEmptyPast S' S).hom) :=
    (R1.trans R1').trans (CastConj.whiskerRight_congr (CastConj.whiskerLeft_congr (rcLg1c_E1 F) (CastConj.refl (blockInterchange S S').hom)) rfl)
  have R3 := (rcLg1c_castConj_sinkSrcSwapAbove F S).whiskerRight (srcTopEv z₁ z₂ S')
  have R3' : CastConj ((lunitInv (z₁ ⊗ z₂) ◁ (blockInterchange S F).hom) ▷ (runit (z₁ ⊗ z₂) ≫ srcTopEv z₁ z₂ S')) ((lunitInv (z₁ ⊗ z₂) ◁ ((blockInterchange S F).hom ▷ runit (z₁ ⊗ z₂))) ▷ srcTopEv z₁ z₂ S') :=
    ((CastConj.whiskerLeft_whiskerRight (lunitInv (z₁ ⊗ z₂)) (blockInterchange S F).hom (runit (z₁ ⊗ z₂))).symm.whiskerRight (srcTopEv z₁ z₂ S')).trans
      (CastConj.whiskerRight_whiskerRight (lunitInv (z₁ ⊗ z₂) ◁ (blockInterchange S F).hom) (runit (z₁ ⊗ z₂)) (srcTopEv z₁ z₂ S'))
  have R3c : CastConj ((lunitInv (z₁ ⊗ z₂) ◁ (blockInterchange S F).hom) ▷ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S') ≫ assoc z₁ z₂ (z₁ ⊗ z₂))) ((sinkSrcSwapAbove F S).hom ▷ srcTopEv z₁ z₂ S' ≫ (α_ (srcEv S (z₁ ⊗ z₂)) (sinkTopEv z₁ z₂ F) (srcTopEv z₁ z₂ S')).hom) :=
    ((R3.trans R3').trans (CastConj.whiskerRight_congr (CastConj.refl (lunitInv (z₁ ⊗ z₂) ◁ (blockInterchange S F).hom)) (rcLg1c_E2 S'))).comp_right (IsCastIso.associator _ _ _)
  have hR := CastConj.comp_left (IsCastIso.associator _ _ _) (rcLg1c_castConj_comp3 R1c (IsCastIso.associator _ _ _).inv R3c p)
  exact CastConj.square_of_castConj hL hR


end Brick7

section Rows
variable (x : B) {y₁ y₂ z : B}

/-- `slotTopInsert Z S'` is one `Σ⁻¹` between casts: `R•_{y₁⊗y₂} ◁ (Σ_{Z,S'}⁻¹ ▷ a)`. -/
theorem rcLg1c_castConj_slotTopInsert (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (S' : unitObj B ⟶ z) :
    CastConj (runitInv (y₁ ⊗ y₂) ◁ ((blockInterchange Z S').inv ▷ assoc y₁ y₂ z)) (slotTopInsert Z S').hom := by
  simp only [slotTopInsert, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, id_whiskerRight, whiskerLeft_id, comp_whiskerRight, whiskerLeft_comp]
  cast_conj
  all_goals sb_cast

/-- `srcTopPastCore F S` is one `Σ` between casts: `R•_{y₁⊗y₂} ◁ (Σ_{F,S} ▷ L_{z₁⊗z₂})` (`srcTopPastCore_hom_eq_sigma`). -/
theorem rcLg1c_castConj_srcTopPastCore {z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (runitInv (y₁ ⊗ y₂) ◁ ((blockInterchange F S).hom ▷ lunit (z₁ ⊗ z₂))) (srcTopPastCore F S).hom := by
  rw [srcTopPastCore_hom_eq_sigma]
  simp only [whiskerLeftIso_hom, whiskerRightIso_hom]
  cast_conj
  all_goals sb_cast

/-- `srcTopPast F S` under the strand `x` is the inverse of `U_x ⊗ srcTopPastCore F S` between casts (its definition). -/
theorem rcLg1c_castConj_srcTopPast {z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (tlWhisk x (srcTopPastCore F S)).inv (srcTopPast (x := x) F S).hom := by
  simp only [srcTopPast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, Category.id_comp, Category.comp_id, Category.assoc, tlWhisk_symm]
  cast_conj
  all_goals sb_cast

/-- `U_x ⊗ −` of a left-whiskered cell: the strand enters the whisker (the tensorators are casts). -/
theorem rcLg1c_castConj_tlWhisk_wl {Y Z W : B} (u : Y ⟶ Z) {a b : Z ⟶ W} (e : a ≅ b) :
    CastConj ((𝟙 x ⊗ₘ u) ◁ (tlWhisk x e).hom) (tlWhisk x (whiskerLeftIso u e)).hom := by
  rw [tlWhisk_whiskerLeftIso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  exact CastConj.comp_left (isCast_tensorLeftComp x u a).inv ((CastConj.refl _).comp_right (isCast_tensorLeftComp x u b))

/-- `U_x ⊗ −` of a right-whiskered cell. -/
theorem rcLg1c_castConj_tlWhisk_wr {Y Z W : B} {a b : Y ⟶ Z} (e : a ≅ b) (v : Z ⟶ W) :
    CastConj ((tlWhisk x e).hom ▷ (𝟙 x ⊗ₘ v)) (tlWhisk x (whiskerRightIso e v)).hom := by
  rw [tlWhisk_whiskerRightIso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  exact CastConj.comp_left (isCast_tensorLeftComp x a v).inv ((CastConj.refl _).comp_right (isCast_tensorLeftComp x b v))

/-- `tlComp₂₂ x e` is `tlWhisk x e` between the tensorators. -/
theorem rcLg1c_castConj_tlComp₂₂ {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (e : a ≫ b ≅ a' ≫ b') :
    CastConj (tlWhisk x e).hom (tlComp₂₂ x e).hom := by
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom]
  exact CastConj.comp_left (isCast_tensorLeftComp x a b) ((CastConj.refl _).comp_right (isCast_tensorLeftComp x a' b').inv)

/-- GM2 for a composite box, inverted: `Σ_{u ≫ v, G}⁻¹` is conjugate to `(u ⊗ U) ◁ Σ_{v,G}⁻¹ ≫ (α_).inv ≫ Σ_{u,G}⁻¹ ▷ (v ⊗ U)`. -/
theorem rcLg1c_castConj_sigma_left_inv {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    CastConj ((u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv ≫ (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y')).inv ≫ (blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y'))
      (blockInterchange (u ≫ v) G).inv := by
  have h := CastConj.inv (W := whiskerRightIso (blockInterchange u G) (v ⊗ₘ 𝟙 Y') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (u ⊗ₘ 𝟙 Y) (blockInterchange v G))
    (e := blockInterchange (u ≫ v) G)
    (by simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using CastConj.blockInterchange_comp_left_castConj u v G)
  simpa only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using h

/-- Two left whiskers and a right whisker merged. -/
theorem rcLg1c_castConj_nest2 {a m₁ m₂ n b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m₂) {s t : m₂ ⟶ n} (θ : s ⟶ t) (v : n ⟶ b) :
    CastConj (((u₁ ≫ u₂) ◁ θ) ▷ v) (u₁ ◁ (u₂ ◁ (θ ▷ v))) :=
  ((CastConj.whiskerLeft_whiskerRight u₂ θ v).symm.whiskerLeft u₁).trans
    ((CastConj.whiskerLeft_whiskerRight u₁ (u₂ ◁ θ) v).symm.trans ((CastConj.whiskerLeft_whiskerLeft u₁ u₂ θ).whiskerRight v))

/-- Two left whiskers around a right whisker merged. -/
theorem rcLg1c_castConj_nest2' {a m₁ m₂ n b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m₂) {s t : m₂ ⟶ n} (θ : s ⟶ t) (v : n ⟶ b) :
    CastConj (((u₁ ≫ u₂) ◁ θ) ▷ v) (u₁ ◁ ((u₂ ◁ θ) ▷ v)) :=
  (CastConj.whiskerLeft_whiskerRight u₁ (u₂ ◁ θ) v).symm.trans ((CastConj.whiskerLeft_whiskerLeft u₁ u₂ θ).whiskerRight v)

/-- Three left whiskers and a right whisker merged. -/
theorem rcLg1c_castConj_nest3 {a m₁ m₂ m₃ n b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m₂) (u₃ : m₂ ⟶ m₃) {s t : m₃ ⟶ n} (θ : s ⟶ t) (v : n ⟶ b) :
    CastConj (((u₁ ≫ u₂ ≫ u₃) ◁ θ) ▷ v) (u₁ ◁ (u₂ ◁ (u₃ ◁ (θ ▷ v)))) :=
  ((rcLg1c_castConj_nest2 u₂ u₃ θ v).whiskerLeft u₁).trans
    ((CastConj.whiskerLeft_whiskerRight u₁ ((u₂ ≫ u₃) ◁ θ) v).symm.trans ((CastConj.whiskerLeft_whiskerLeft u₁ (u₂ ≫ u₃) θ).whiskerRight v))

/-- A right whisker split, the inner one under the left whisker. -/
theorem rcLg1c_castConj_nestR' {a m n₁ n₂ b : B} (u : a ⟶ m) {s t : m ⟶ n₁} (θ : s ⟶ t) (v₁ : n₁ ⟶ n₂) (v₂ : n₂ ⟶ b) :
    CastConj ((u ◁ θ) ▷ (v₁ ≫ v₂)) ((u ◁ (θ ▷ v₁)) ▷ v₂) :=
  ((CastConj.whiskerLeft_whiskerRight u θ v₁).symm.whiskerRight v₂).trans (CastConj.whiskerRight_whiskerRight (u ◁ θ) v₁ v₂)

/-- A right whisker split and re-nested under a left whisker. -/
theorem rcLg1c_castConj_nestR {a m n₁ n₂ b : B} (u : a ⟶ m) {s t : m ⟶ n₁} (θ : s ⟶ t) (v₁ : n₁ ⟶ n₂) (v₂ : n₂ ⟶ b) :
    CastConj ((u ◁ θ) ▷ (v₁ ≫ v₂)) (u ◁ ((θ ▷ v₁) ▷ v₂)) :=
  ((CastConj.whiskerRight_whiskerRight θ v₁ v₂).whiskerLeft u).trans (CastConj.whiskerLeft_whiskerRight u θ (v₁ ≫ v₂)).symm

end Rows

section Brick12
variable (x : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S S' : unitObj B ⟶ y₁ ⊗ y₂)

/-- The two rung casts of the brick are casts. -/
theorem rcLg1c_isCast_topOpenCore : IsCastIso (TwoDualizableData.rcLg1c_topOpenCore x F S) := by
  unfold TwoDualizableData.rcLg1c_topOpenCore; kit_closure

theorem rcLg1c_isCast_tlComp₁₂_slotSinkSrc : IsCastIso (tlComp₁₂ x (slotSinkSrc F S (y₁ ⊗ y₂))) := by
  kit_closure

/-- E3: the prefix of `Σ_{S,S'}` on the two sides. -/
theorem rcLg1c_E3 : (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ≫ (𝟙 x ⊗ₘ (F ⊗ₘ 𝟙 (unitObj B))) =
    ((𝟙 x ⊗ₘ F) ≫ runit x) ≫ runitInv x ≫ (𝟙 x ⊗ₘ lunitInv (unitObj B)) := by
  simp only [runitInv_eqToHom, runit_eqToHom, lunitInv_eqToHom, tensorHom_id, id_tensorHom_comp, id_tensorHom_eqToHom,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

/-- E4: the suffix of `Σ_{F,S'}` on the two sides. -/
theorem rcLg1c_E4 : (𝟙 x ⊗ₘ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫ (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂)) =
    (𝟙 x ⊗ₘ lunit (y₁ ⊗ y₂)) ≫ (𝟙 x ⊗ₘ srcEv S (y₁ ⊗ y₂)) := by
  simp only [srcEv, lunit_eqToHom, lunitInv_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

/-- **The Σ-brick of step 12, at depth 1** (the top insertion `S'` past the bare slot `F ≫ S` under the strand `x`; the landed step is this
under one more strand, `rcLg1c_liftH`): `tlComp₂₂ x (slotTopInsert (F ≫ S) S')` followed by the F-form opening of the slot equals the replay's
`srcEmptyPast S' S` backwards (lifted under `x`, `S'` past `S`) then `srcTopPast F S'` (`S'` past `F`) across the top opening `rcLg1c_topOpenCore`.
Under the quasistrict fields both sides are the word `(U_x ⊗ Σ_{S,S'}⁻¹) · (U_x ⊗ Σ_{F,S'}⁻¹)` conjugated by casts: GM2 splits the landed
`Σ_{F ≫ S, S'}⁻¹` (`rcLg1c_castConj_sigma_left_inv`), `U_x ⊗ −` is carried through the whiskers (`rcLg1c_castConj_tlWhisk_wl/wr`), the prefixes
and suffixes of the two `Σ`'s agree as 1-cells (`rcLg1c_E3`, `rcLg1c_E4`). -/
theorem rcLg1c_brick12 :
    tlComp₂₂ x (slotTopInsert (F ≫ S) S') ≪≫ whiskerLeftIso (𝟙 x ⊗ₘ srcTopEv y₁ y₂ S') (tlComp₁₂ x (slotSinkSrc F S (y₁ ⊗ y₂))) =
      whiskerRightIso (TwoDualizableData.rcLg1c_topOpenCore x F S) (𝟙 x ⊗ₘ srcTopEv y₁ y₂ S') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ F) ≫ runit x)
          ((α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x) (tlComp₂₂ x (srcEmptyPast S' S)) ≪≫ (α_ _ _ _).symm).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (srcTopPast (x := x) F S') (𝟙 x ⊗ₘ srcEv S (y₁ ⊗ y₂)) ≪≫ α_ _ _ _ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc]
  have p : (((𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ≫ (𝟙 x ⊗ₘ (F ⊗ₘ 𝟙 (unitObj B)))) ≫ (𝟙 x ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ S') ≫ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))))) ≫
        (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂)) =
      ((𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ≫ (𝟙 x ⊗ₘ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ S')))) ≫
        ((𝟙 x ⊗ₘ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫ (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))) := by
    simp only [id_tensorHom_comp, Bicategory.Strict.assoc]
  have q : (𝟙 x ⊗ₘ (F ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 x ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ S') ≫ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂)))) =
      (𝟙 x ⊗ₘ ((F ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ S'))) ≫ (𝟙 x ⊗ₘ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))) := by
    simp only [id_tensorHom_comp, Bicategory.Strict.assoc]
  -- the left side
  have L1 := rcLg1c_castConj_slotTopInsert (F ≫ S) S'
  have L2 := ((rcLg1c_castConj_sigma_left_inv F S S').whiskerRight (assoc y₁ y₂ (y₁ ⊗ y₂))).whiskerLeft (runitInv (y₁ ⊗ y₂))
  have L3 : CastConj (whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (whiskerRightIso (blockInterchange F S') (S ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (F ⊗ₘ 𝟙 (unitObj B)) (blockInterchange S S')).symm (assoc y₁ y₂ (y₁ ⊗ y₂)))).hom
      (slotTopInsert (F ≫ S) S').hom :=
    (L1.trans L2).of_W_eq (by simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Category.assoc])
  have L4 := (rcLg1c_castConj_tlComp₂₂ x (slotTopInsert (F ≫ S) S')).trans (CastConj.tlWhisk_congr x L3)
  have L5 := L4.trans (rcLg1c_castConj_tlWhisk_wl x (runitInv (y₁ ⊗ y₂)) _)
  have L6 := L5.trans ((rcLg1c_castConj_tlWhisk_wr x _ (assoc y₁ y₂ (y₁ ⊗ y₂))).whiskerLeft (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)))
  have e8 : (tlWhisk x (whiskerRightIso (blockInterchange F S') (S ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (F ⊗ₘ 𝟙 (unitObj B)) (blockInterchange S S')).symm).hom =
      (tlWhisk x (whiskerLeftIso (F ⊗ₘ 𝟙 (unitObj B)) (blockInterchange S S').symm)).hom ≫
        (tlWhisk x (α_ (F ⊗ₘ 𝟙 (unitObj B)) (𝟙 (unitObj B) ⊗ₘ S') (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))).symm).hom ≫
        (tlWhisk x (whiskerRightIso (blockInterchange F S').symm (S ⊗ₘ 𝟙 (y₁ ⊗ y₂)))).hom := by
    rw [Iso.trans_symm, Iso.trans_symm, whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq, tlWhisk_trans, tlWhisk_trans]
    simp only [Iso.trans_hom, Category.assoc]
  have L8 := (rcLg1c_castConj_comp3 (rcLg1c_castConj_tlWhisk_wl x (F ⊗ₘ 𝟙 (unitObj B)) (blockInterchange S S').symm)
    (IsCastIso.tlWhisk x (IsCastIso.associator _ _ _).symm)
    (rcLg1c_castConj_tlWhisk_wr x (blockInterchange F S').symm (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))) q).of_eq e8
  have L9 := L6.trans ((L8.whiskerRight (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))).whiskerLeft (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)))
  have L10 := L9.comp_right (IsCast.whiskerLeft (𝟙 x ⊗ₘ srcTopEv y₁ y₂ S') (rcLg1c_isCast_tlComp₁₂_slotSinkSrc x F S))
  have L11 : CastConj ((𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ◁ (((𝟙 x ⊗ₘ (F ⊗ₘ 𝟙 (unitObj B))) ◁ (tlWhisk x (blockInterchange S S').symm).hom) ▷ (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))) ≫
      (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ◁ (eqToHom q ▷ (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))) ≫
      (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ◁ (((tlWhisk x (blockInterchange F S').symm).hom ▷ (𝟙 x ⊗ₘ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂)))) ▷ (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))))
      ((tlComp₂₂ x (slotTopInsert (F ≫ S) S')).hom ≫ (𝟙 x ⊗ₘ srcTopEv y₁ y₂ S') ◁ (tlComp₁₂ x (slotSinkSrc F S (y₁ ⊗ y₂))).hom) :=
    L10.of_W_eq (by simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc])
  have hL := L11.trans (rcLg1c_castConj_comp3
    (rcLg1c_castConj_nest2' (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) (𝟙 x ⊗ₘ (F ⊗ₘ 𝟙 (unitObj B))) _ _)
    (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom q) _))
    (rcLg1c_castConj_nestR (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) _ (𝟙 x ⊗ₘ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))) (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))) p)
  -- the right side
  have R1 : CastConj (whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockInterchange S S').symm (assoc y₁ y₂ (y₁ ⊗ y₂)))).hom
      (srcEmptyPast S' S).symm.hom := by
    have h := CastConj.inv (W := whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockInterchange S S') (assoc y₁ y₂ (y₁ ⊗ y₂))))
      (e := srcEmptyPast S' S) (by simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using rcLg1c_castConj_srcEmptyPast S' S)
    simpa only [whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] using h
  have R2 := (rcLg1c_castConj_tlComp₂₂ x (srcEmptyPast S' S).symm).trans (CastConj.tlWhisk_congr x R1)
  have R3 : CastConj ((𝟙 x ⊗ₘ lunitInv (unitObj B)) ◁ ((tlWhisk x (blockInterchange S S').symm).hom ▷ (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))))
      (tlComp₂₂ x (srcEmptyPast S' S)).inv :=
    ((R2.trans (rcLg1c_castConj_tlWhisk_wl x (lunitInv (unitObj B)) _)).trans
      ((rcLg1c_castConj_tlWhisk_wr x _ (assoc y₁ y₂ (y₁ ⊗ y₂))).whiskerLeft (𝟙 x ⊗ₘ lunitInv (unitObj B)))).of_eq
      (by rw [tlComp₂₂_symm]; rfl)
  have R4 := (CastConj.comp_left (IsCastIso.associator _ _ _) ((R3.whiskerLeft (runitInv x)).comp_right (IsCastIso.associator _ _ _).inv)).whiskerLeft
    ((𝟙 x ⊗ₘ F) ≫ runit x)
  have R1c : CastConj ((((𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ≫ (𝟙 x ⊗ₘ (F ⊗ₘ 𝟙 (unitObj B)))) ◁ (tlWhisk x (blockInterchange S S').symm).hom) ▷
      (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂)))
      (((𝟙 x ⊗ₘ F) ≫ runit x) ◁ ((α_ (runitInv x) (𝟙 x ⊗ₘ S) (𝟙 x ⊗ₘ srcTopEv y₁ y₂ S')).hom ≫
        runitInv x ◁ (tlComp₂₂ x (srcEmptyPast S' S)).inv ≫ (α_ (runitInv x) (𝟙 x ⊗ₘ S') (𝟙 x ⊗ₘ srcEv S (y₁ ⊗ y₂))).inv)) :=
    (R4.trans (rcLg1c_castConj_nest3 ((𝟙 x ⊗ₘ F) ≫ runit x) (runitInv x) (𝟙 x ⊗ₘ lunitInv (unitObj B)) _ _)).trans
      (CastConj.whiskerRight_congr (CastConj.whiskerLeft_congr (rcLg1c_E3 x F) (CastConj.refl _)) rfl)
  have T1 : CastConj (whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange F S').symm (lunit (y₁ ⊗ y₂)))).hom
      (srcTopPastCore F S').symm.hom := by
    have h := CastConj.inv (W := whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange F S') (lunit (y₁ ⊗ y₂))))
      (e := srcTopPastCore F S') (by simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using rcLg1c_castConj_srcTopPastCore F S')
    simpa only [whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] using h
  have T2 := (rcLg1c_castConj_srcTopPast x F S').trans (CastConj.tlWhisk_congr x T1)
  have T3 : CastConj ((𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ◁ ((tlWhisk x (blockInterchange F S').symm).hom ▷ (𝟙 x ⊗ₘ lunit (y₁ ⊗ y₂))))
      (srcTopPast (x := x) F S').hom :=
    (T2.trans (rcLg1c_castConj_tlWhisk_wl x (runitInv (y₁ ⊗ y₂)) _)).trans
      ((rcLg1c_castConj_tlWhisk_wr x _ (lunit (y₁ ⊗ y₂))).whiskerLeft (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)))
  have R3c : CastConj (((𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) ◁ (tlWhisk x (blockInterchange F S').symm).hom) ▷
      ((𝟙 x ⊗ₘ (S ⊗ₘ 𝟙 (y₁ ⊗ y₂))) ≫ (𝟙 x ⊗ₘ assoc y₁ y₂ (y₁ ⊗ y₂))))
      ((srcTopPast (x := x) F S').hom ▷ (𝟙 x ⊗ₘ srcEv S (y₁ ⊗ y₂)) ≫
        (α_ (𝟙 x ⊗ₘ srcTopEv y₁ y₂ S') (𝟙 x ⊗ₘ sinkEv F (y₁ ⊗ y₂)) (𝟙 x ⊗ₘ srcEv S (y₁ ⊗ y₂))).hom) :=
    (((T3.whiskerRight (𝟙 x ⊗ₘ srcEv S (y₁ ⊗ y₂))).trans
        (rcLg1c_castConj_nestR' (𝟙 x ⊗ₘ runitInv (y₁ ⊗ y₂)) _ (𝟙 x ⊗ₘ lunit (y₁ ⊗ y₂)) (𝟙 x ⊗ₘ srcEv S (y₁ ⊗ y₂)))).trans
      (CastConj.whiskerRight_congr (CastConj.refl _) (rcLg1c_E4 x S))).comp_right (IsCastIso.associator _ _ _)
  have hR := CastConj.comp_left (IsCast.whiskerRight (rcLg1c_isCast_topOpenCore x F S) _)
    (CastConj.comp_left (IsCastIso.associator _ _ _) (rcLg1c_castConj_comp3 R1c (IsCastIso.associator _ _ _).inv R3c p))
  exact CastConj.square_of_castConj hL hR

end Brick12

end Cattrace
