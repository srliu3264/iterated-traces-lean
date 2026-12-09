import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares

/-!
# `ConjShapesR5`: the top insertion's bricks in Σ-pass form (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3)

The inserted source carried past a slot (`slotTopInsert`) and the replay's bricks `srcTopPast` (through `srcTopPastCore`) and
`srcEmptyPast`, each as a Σ-pass `κ₁ ◁ (blockInterchange v S).inv ▷ κ₂`; the two unit-form spellings of a brick under a strand
(`rcR_cj_srcTopPast`, `rcR_cj_runit_wrap`); a splice under a whisker (`rcR_cj_splice_whiskerLeft`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The Σ-form of the inverse of `srcTopPastCore`. -/
theorem rcR_cj_srcTopPastCore_inv {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (runitInv (y₁ ⊗ y₂) ◁ ((blockInterchange F S).inv ▷ lunit (z₁ ⊗ z₂))) (srcTopPastCore F S).inv :=
  CastConj.inv (W := whiskerLeftIso _ (whiskerRightIso (blockInterchange F S) _)) (xrs_castConj_srcTopPastCore F S)

/-- The Σ-form of the inverse of `srcEmptyPast`. -/
theorem rcR_cj_srcEmptyPast_inv {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (lunitInv (unitObj B) ◁ ((blockInterchange S' S).inv ▷ assoc z₁ z₂ Z)) (srcEmptyPast S S').inv :=
  CastConj.inv (W := whiskerLeftIso _ (whiskerRightIso (blockInterchange S' S) _)) (xrs_castConj_srcEmptyPast S S')

/-- A splice under a whisker is the splice of the whiskered brick. -/
theorem rcR_cj_splice_whiskerLeft {a a' b₁ b₂ c e : B} (u : a' ⟶ a) {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c}
    (θ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) (R : c ⟶ e) :
    CastConj ((α_ u (f₁ ≫ f₂) R).inv ≫ (u ◁ θ) ▷ R ≫ (α_ u (g₁ ≫ g₂) R).hom)
      (u ◁ ((α_ f₁ f₂ R).inv ≫ θ ▷ R ≫ (α_ g₁ g₂ R).hom)) := by
  rw [whisker_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  refine CastConj.cast_left (by kit_closure) (CastConj.cast_left (by kit_closure) (CastConj.comp_left (by kit_closure) ?_))
  exact CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (by kit_closure)) (by kit_closure)

/-- The replay's spelling of a lifted brick with the unit `R x` on the strand: `R_x ◁ (R•_x ◁ (U_x ⊗ e))` is `U_x ⊗ e`. -/
theorem rcR_cj_runit_wrap (x : B) {Z Z' V : B} {a : unitObj B ⟶ Z} {b : Z ⟶ V} {a' : unitObj B ⟶ Z'} {b' : Z' ⟶ V}
    (e : a ≫ b ≅ a' ≫ b') :
    CastConj (tlComp₂₂ x e.symm).hom
      (whiskerLeftIso (runit x) (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv x) (tlComp₂₂ x e) ≪≫ (α_ _ _ _).symm).symm).hom := by
  rw [tlComp₂₂_symm_hom]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, whiskerLeft_comp, Category.assoc]
  refine CastConj.comp_left (by kit_closure) (CastConj.comp_right ?_ (by kit_closure))
  refine CastConj.trans (CastConj.trans (CastConj.whiskerLeft_whiskerLeft (runit x) (runitInv x) _)
    (CastConj.whiskerLeft_congr (runit_comp_runitInv x).symm (CastConj.refl _))) ?_
  rw [id_whiskerLeft]
  exact CastConj.comp_left (IsCastIso.leftUnitor _) (CastConj.comp_right (CastConj.refl _) (IsCastIso.leftUnitor _).inv)

/-- The Σ-form of `slotTopInsert`: the inserted source past the slot content is the interchanger between the unit dressings. -/
theorem rcR_cj_slotTopInsert_sigma {y₁ y₂ z : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (S : unitObj B ⟶ z) :
    CastConj (runitInv (y₁ ⊗ y₂) ◁ ((blockInterchange Z S).inv ▷ assoc y₁ y₂ z)) (slotTopInsert Z S).hom := by
  unfold slotTopInsert
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  iterate 7 (refine CastConj.comp_left (by kit_closure) ?_)
  exact CastConj.comp_right (CastConj.refl _) (by kit_closure)

/-- `srcTopPast F S` under the strand `x` is the lift of (the inverse of) `srcTopPastCore F S` up to casts. -/
theorem rcR_cj_srcTopPast (x : B) {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    CastConj (tlComp₂₂ x (srcTopPastCore F S).symm).hom (srcTopPast (x := x) F S).hom := by
  unfold srcTopPast
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_id, Category.assoc, tlComp₂₂]
  iterate 4 (refine CastConj.comp_left (by kit_closure) ?_)
  exact CastConj.refl _

/-- A whisker by a letter under three strands passes into the lifted brick. -/
theorem rcR_cj_tl3_whiskerLeft (x₁ x₂ x₃ : B) {Y Z Z₁ Z₂ V : B} (u : Y ⟶ Z) {a : Z ⟶ Z₁} {b : Z₁ ⟶ V} {a' : Z ⟶ Z₂}
    {b' : Z₂ ⟶ V} (τ : a ≫ b ≅ a' ≫ b') :
    CastConj ((𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ u))) ◁ (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ τ))).hom)
      (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (whiskerLeftIso u τ)))).hom :=
  CastConj.tlComp₂₂_whiskerLeft x₁ (CastConj.tlComp₂₂_whiskerLeft x₂ (CastConj.tlComp₂₂_whiskerLeft x₃ (CastConj.refl _)))

end Generic

end Cattrace
