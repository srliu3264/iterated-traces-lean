import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII

/-!
# Lifts of un-nestings (block (25, 1) of `gamma1Slot_eq`, side A) — the JumpStageIII-dependent part

Generic lemmas of G3 worker a0426 for the REF identities of block (25, 1) that use the tensorator lemmas
`tlWhisk_whiskerRightIso`, `tlWhisk_whiskerLeftIso`, `tlWhisk_associator` of `JumpStageIII` (hence a part of their own,
since `Hex25Unit` cannot import `JumpStageIII`). Namespace `Cattrace.MonoidalBicategory`, section `Lift`,
`[SyllepticMonoidalBicategory B]`:

* `tlComp₂₂_whiskerLeft_first`, `tlComp₂₂_whiskerRight_only`: whiskerings pulled out of `tlComp₂₂`;
* `unnestEdge_natural`, `unnestEdge_natural_symm_assoc`: the un-nesting edge is natural in the letters after the insertion;
* `unnestEdge_tensorLeftComp`, `unnestEdge_tensorLeftComp_assoc`, `unnestEdge_tensorLeftComp_symm_assoc`: the un-nesting
  edge against the fusion of the letter after the insertion with a further letter;
* `topInsertUnnest'_eq_slotKappa`: the single un-nesting written with the slot square `slotKappa`;
* `srcNestRightIns_symm_eq` (SR): the two un-nestings of a nested right insertion agree — `srcNestRightIns` (the
  `ρ•`-cocycle `srcNestRunitInv` and the two slot squares) read backwards is the tower of two `topInsertUnnest'` with the
  fusion of the nest letters.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Lift

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- A whiskering of the first letter pulled out of `tlComp₂₂` at the front (the twin of `tlComp₂₂_whiskerLeft`). -/
theorem tlComp₂₂_whiskerLeft_first (W : B) {Y Z Z' V : B} {a : Y ⟶ Z} {b₀ b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (φ : b₀ ≅ b) (h : a ≫ b ≅ a' ≫ b') :
    tlComp₂₂ W (whiskerLeftIso a φ ≪≫ h) = whiskerLeftIso (𝟙 W ⊗ₘ a) (tlWhisk W φ) ≪≫ tlComp₂₂ W h := by
  ext
  simp only [tlComp₂₂, tlWhisk_trans, tlWhisk_whiskerLeftIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- `tlComp₂₂` of a pure right whiskering is the right whiskering of the lifted letter. -/
theorem tlComp₂₂_whiskerRight_only (W : B) {Y Z V : B} {a₀ a : Y ⟶ Z} (ψ : a₀ ≅ a) (b : Z ⟶ V) :
    tlComp₂₂ W (whiskerRightIso ψ b) = whiskerRightIso (tlWhisk W ψ) (𝟙 W ⊗ₘ b) := by
  ext
  simp only [tlComp₂₂, tlWhisk_whiskerRightIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Naturality of the un-nesting edge in the letters after the insertion.** -/
theorem unnestEdge_natural (X Y : B) {z₁ z₂ Y₁ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {s s' : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁}
    (e : s ≅ s') :
    unnestEdge X Y S s ≪≫ tlWhisk X (whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ S)) e) =
      whiskerLeftIso (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S)) (whiskerLeftIso (assoc X Y (z₁ ⊗ z₂)) (tlWhisk X e)) ≪≫
        unnestEdge X Y S s' := by
  ext
  simp only [unnestEdge, tlWhisk_whiskerLeftIso, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight, Iso.hom_inv_id_assoc]
  rw [← whisker_exchange_assoc]
  bicategory

/-- `unnestEdge_natural` read backwards, with a continuation. -/
theorem unnestEdge_natural_symm_assoc (X Y : B) {z₁ z₂ Y₁ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {s s' : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁}
    (e : s ≅ s') {k : X ⊗ Y ⟶ X ⊗ Y₁}
    (κ : (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S)) ≫ (assoc X Y (z₁ ⊗ z₂) ≫ (𝟙 X ⊗ₘ s')) ≅ k) :
    tlWhisk X (whiskerLeftIso (runitInv Y ≫ (𝟙 Y ⊗ₘ S)) e) ≪≫ (unnestEdge X Y S s').symm ≪≫ κ =
      (unnestEdge X Y S s).symm ≪≫
        whiskerLeftIso (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S)) (whiskerLeftIso (assoc X Y (z₁ ⊗ z₂)) (tlWhisk X e)) ≪≫
        κ := by
  have h' := trans_symm_eq_symm_trans_of_eq (unnestEdge_natural X Y S e)
  rw [← Iso.trans_assoc, h', Iso.trans_assoc]

/-- **Naturality of the un-nesting edge in the letter after the insertion**: the un-nesting at `s` followed by the fusion
of `s` with a further letter `m` under `U_X ⊗ −` is the fusion of `s` with `m` inside, then the un-nesting at `s ⊙ m`. -/
theorem unnestEdge_tensorLeftComp (X Y : B) {z₁ z₂ Y₁ Y₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (s : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁)
    (m : Y₁ ⟶ Y₂) :
    whiskerRightIso (unnestEdge X Y S s) (𝟙 X ⊗ₘ m) ≪≫ tensorLeftComp X ((runitInv Y ≫ (𝟙 Y ⊗ₘ S)) ≫ s) m ≪≫
        tlWhisk X (α_ _ _ _) =
      α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S))
        (α_ _ _ _ ≪≫ whiskerLeftIso (assoc X Y (z₁ ⊗ z₂)) (tensorLeftComp X s m)) ≪≫ unnestEdge X Y S (s ≫ m) := by
  ext
  simp only [unnestEdge, tlWhisk_associator, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  bicategory

/-- `unnestEdge_tensorLeftComp` with a continuation. -/
theorem unnestEdge_tensorLeftComp_assoc (X Y : B) {z₁ z₂ Y₁ Y₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    (s : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁) (m : Y₁ ⟶ Y₂) {k : X ⊗ Y ⟶ X ⊗ Y₂}
    (κ : (𝟙 X ⊗ₘ ((runitInv Y ≫ (𝟙 Y ⊗ₘ S)) ≫ (s ≫ m))) ≅ k) :
    whiskerRightIso (unnestEdge X Y S s) (𝟙 X ⊗ₘ m) ≪≫ tensorLeftComp X ((runitInv Y ≫ (𝟙 Y ⊗ₘ S)) ≫ s) m ≪≫
        tlWhisk X (α_ _ _ _) ≪≫ κ =
      α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S))
        (α_ _ _ _ ≪≫ whiskerLeftIso (assoc X Y (z₁ ⊗ z₂)) (tensorLeftComp X s m)) ≪≫
        unnestEdge X Y S (s ≫ m) ≪≫ κ := by
  have e := congrArg (· ≪≫ κ) (unnestEdge_tensorLeftComp X Y S s m)
  simpa only [Iso.trans_assoc] using e

/-- `unnestEdge_tensorLeftComp` solved for the fused un-nesting, with a continuation. -/
theorem unnestEdge_tensorLeftComp_symm_assoc (X Y : B) {z₁ z₂ Y₁ Y₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)
    (s : Y ⊗ (z₁ ⊗ z₂) ⟶ Y₁) (m : Y₁ ⟶ Y₂) {k : X ⊗ Y ⟶ X ⊗ Y₂}
    (κ : (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S)) ≫ (assoc X Y (z₁ ⊗ z₂) ≫ (𝟙 X ⊗ₘ (s ≫ m))) ≅ k) :
    tensorLeftComp X ((runitInv Y ≫ (𝟙 Y ⊗ₘ S)) ≫ s) m ≪≫ tlWhisk X (α_ _ _ _) ≪≫
        (unnestEdge X Y S (s ≫ m)).symm ≪≫ κ =
      (whiskerRightIso (unnestEdge X Y S s) (𝟙 X ⊗ₘ m)).symm ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv (X ⊗ Y) ≫ (𝟙 (X ⊗ Y) ⊗ₘ S))
          (α_ _ _ _ ≪≫ whiskerLeftIso (assoc X Y (z₁ ⊗ z₂)) (tensorLeftComp X s m)) ≪≫ κ := by
  have h' := trans_symm_eq_symm_trans_of_eq₂ (unnestEdge_tensorLeftComp X Y S s m)
  have e := congrArg (· ≪≫ κ) h'
  simpa only [Iso.trans_assoc] using e

/-- The un-nesting of a right insertion, written with the slot square `slotKappa` of the re-nesting letter. -/
theorem topInsertUnnest'_eq_slotKappa (X Y : B) {W : B} (S : unitObj B ⟶ W) :
    topInsertUnnest' X Y S =
      (tensorLeftComp X (runitInv Y) (𝟙 Y ⊗ₘ S)).symm ≪≫
        whiskerRightIso (runitInvTensor X Y) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ S)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv (X ⊗ Y)) (slotKappa X Y S).symm := by
  unfold topInsertUnnest' slotKappa
  rw [Iso.trans_symm, whiskerRightIso_symm'', Iso.symm_symm_eq]

/-- **The two un-nestings of a nested right insertion agree**: `srcNestRightIns` (the `ρ•`-cocycle and the two slot
squares) read backwards is the tower of two single un-nestings `topInsertUnnest'` with the fusion of the nest letters. -/
theorem srcNestRightIns_symm_eq (z₁ z₂ r : B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (srcNestRightIns z₁ z₂ r S).symm =
      tlWhisk z₁ (topInsertUnnest' z₂ r S) ≪≫
        tlComp₁₂ z₁ (α_ (runitInv (z₂ ⊗ r)) (𝟙 (z₂ ⊗ r) ⊗ₘ S) (assoc z₂ r (z₁ ⊗ z₂))).symm ≪≫
        whiskerRightIso (topInsertUnnest' z₁ (z₂ ⊗ r) S) (𝟙 z₁ ⊗ₘ assoc z₂ r (z₁ ⊗ z₂)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv (z₁ ⊗ (z₂ ⊗ r))) (α_ _ _ _) ≪≫ (α_ _ _ _).symm := by
  rw [topInsertUnnest'_eq_slotKappa, topInsertUnnest'_eq_slotKappa]
  unfold srcNestRightIns srcNestRunitInv tlComp₁₂
  rw [← tlComp₂₂_eq_whiskerNatLeft]
  unfold tlComp₂₂
  ext
  simp only [tlWhisk_trans, tlWhisk_symm, tlWhisk_whiskerRightIso, tlWhisk_whiskerLeftIso, tlWhisk_associator, compNat,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  conv_rhs => rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]
  bicategory

end Lift

end Cattrace.MonoidalBicategory
