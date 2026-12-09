import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# Slot straddles as cast conjugates (hand CL for the rcL_sideB leaf's slot steps, 2026-10-31)

In the κ-words of the unit-slot steps an event `k` passes a slot `Z` (`slotPast Z k`) once with the slot's two conjugating crossings
as separate letters, `b ◁ ((slotPast Z k).inv ▷ b')`, and once with the crossings absorbed into the slot, `(slotPast (b ≫ Z ≫ b') k).inv`.
The two are cast-conjugate (`castConj_slotPast_inv_straddle`; the hom direction `castConj_slotPast_hom_straddle`): both are the
interchanger `blockInterchange` of the fused slot (`blockInterchange_comp_left_castConj`, the crossing's interchanger a cast by
`isCast_blockInterchange_braid_fst`) conjugated by the associators (`rcL_castConj_slotPast_inv`, `rcL_castConj_merge3`). The depth
wrappers `tlComp₂₂ x` on both bricks are passed by `castConj_tlComp₂₂_lift_straddle` (`rcL_castConj_tlWhisk_tlComp₂₂`,
`rcL_castConj_tlWhisk_whisker`, `isCast_tensorLeftComp`). Two such letters of opposite braids cancel as 1-cells (`crossLetter_cancel`,
`braid_braid_eq_id`). The crossing letters are bracketed as the κ-words spell them, `(a• ⊙ (b ⊗ U)) ⊙ a`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory Cattrace.TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The slot straddle, inverse direction: `k` passing the slot `Z` between its two conjugating crossing letters is cast-conjugate to
`k` passing the conjugated slot `b ≫ Z ≫ b'`. Sources: `blockInterchange_comp_left_castConj`, `isCast_blockInterchange_braid_fst`,
`rcL_castConj_slotPast_inv`, `rcL_castConj_merge3`, `assoc_comp_assocInv`, `rcL_assoc_assocInv_cancel`. -/
theorem castConj_slotPast_inv_straddle (y₁ y₂ R R' : B) (Z : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁) (k : R ⟶ R') :
    CastConj (((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ≫ assoc y₂ y₁ R) ◁
        ((slotPast Z k).inv ▷ ((assocInv y₂ y₁ R' ≫ (braid y₂ y₁ ⊗ₘ 𝟙 R')) ≫ assoc y₁ y₂ R')))
      (slotPast (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) k).inv := by
  have h2 := CastConj.blockInterchange_comp_left_castConj Z (braid y₂ y₁) k
  have h2' : CastConj ((blockInterchange Z k).hom ▷ (braid y₂ y₁ ⊗ₘ 𝟙 R')) (blockInterchange (Z ≫ braid y₂ y₁) k).hom :=
    h2.trans (CastConj.comp_right (CastConj.refl _)
      (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_blockInterchange_braid_fst k))))
  have h1 := CastConj.blockInterchange_comp_left_castConj (braid y₁ y₂) (Z ≫ braid y₂ y₁) k
  have h1' : CastConj ((braid y₁ y₂ ⊗ₘ 𝟙 R) ◁ (blockInterchange (Z ≫ braid y₂ y₁) k).hom)
      (blockInterchange (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) k).hom :=
    h1.trans (CastConj.comp_left (IsCast.whiskerRight (isCast_blockInterchange_braid_fst k) _)
      (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.refl _)))
  have hc : CastConj (whiskerLeftIso (braid y₁ y₂ ⊗ₘ 𝟙 R) (whiskerRightIso (blockInterchange Z k) (braid y₂ y₁ ⊗ₘ 𝟙 R'))).hom
      (blockInterchange (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) k).hom :=
    h1'.trans (h2'.whiskerLeft _)
  have hci := hc.inv
  simp only [Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv] at hci
  have hθ := rcL_castConj_slotPast_inv (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) k
  have hW := rcL_castConj_slotPast_inv Z k
  simp only [Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv] at hθ hW
  have hθ2 := hθ.trans ((hci.whiskerRight (assoc y₁ y₂ R')).whiskerLeft (assocInv y₁ y₂ R))
  have hθ3 := hθ2.trans (rcL_castConj_merge3 (assocInv y₁ y₂ R) (braid y₁ y₂ ⊗ₘ 𝟙 R) (blockInterchange Z k).inv
    (braid y₂ y₁ ⊗ₘ 𝟙 R') (assoc y₁ y₂ R'))
  have hWa := (hW.whiskerRight ((assocInv y₂ y₁ R' ≫ (braid y₂ y₁ ⊗ₘ 𝟙 R')) ≫ assoc y₁ y₂ R')).whiskerLeft
    ((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ≫ assoc y₂ y₁ R)
  have hWb := hWa.trans (rcL_castConj_merge3 ((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ≫ assoc y₂ y₁ R) (assocInv y₂ y₁ R)
    (blockInterchange Z k).inv (assoc y₂ y₁ R') ((assocInv y₂ y₁ R' ≫ (braid y₂ y₁ ⊗ₘ 𝟙 R')) ≫ assoc y₁ y₂ R'))
  have hX : CastConj ((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ◁
        ((blockInterchange Z k).inv ▷ ((braid y₂ y₁ ⊗ₘ 𝟙 R') ≫ assoc y₁ y₂ R')))
      ((((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ≫ assoc y₂ y₁ R) ≫ assocInv y₂ y₁ R) ◁
        ((blockInterchange Z k).inv ▷ (assoc y₂ y₁ R' ≫ ((assocInv y₂ y₁ R' ≫ (braid y₂ y₁ ⊗ₘ 𝟙 R')) ≫ assoc y₁ y₂ R')))) :=
    CastConj.whiskerLeft_congr (by simp only [Category.assoc, assoc_comp_assocInv, Category.comp_id])
      ((CastConj.refl _).whiskerRight_congr (by simp only [Category.assoc, rcL_assoc_assocInv_cancel]))
  exact hWb.of_both (hX.of_both hθ3)

/-- The slot straddle, hom direction: the inverse of `castConj_slotPast_inv_straddle` (`CastConj.inv`). -/
theorem castConj_slotPast_hom_straddle (y₁ y₂ R R' : B) (Z : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁) (k : R ⟶ R') :
    CastConj (((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ≫ assoc y₂ y₁ R) ◁
        ((slotPast Z k).hom ▷ ((assocInv y₂ y₁ R' ≫ (braid y₂ y₁ ⊗ₘ 𝟙 R')) ≫ assoc y₁ y₂ R')))
      (slotPast (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) k).hom := by
  have h : CastConj (whiskerLeftIso ((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ≫ assoc y₂ y₁ R)
      (whiskerRightIso (slotPast Z k).symm ((assocInv y₂ y₁ R' ≫ (braid y₂ y₁ ⊗ₘ 𝟙 R')) ≫ assoc y₁ y₂ R'))).hom
      (slotPast (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) k).symm.hom :=
    castConj_slotPast_inv_straddle y₁ y₂ R R' Z k
  have h' := h.inv
  simpa only [Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Iso.symm_inv] using h'

/-- A straddle conjugacy lifted under one depth wrapper: the bricks wrapped by `tlComp₂₂ x`, the outer letters whiskered by `𝟙 x ⊗ₘ −`.
Sources: `rcL_castConj_tlWhisk_tlComp₂₂`, `rcL_castConj_tlWhisk_whisker`, `isCast_tensorLeftComp`. -/
theorem castConj_tlComp₂₂_lift_straddle (x : B) {Y₀ Y Z Z' W W₀ Z₁ Z₁' : B} (u : Y₀ ⟶ Y) {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'}
    {b' : Z' ⟶ W} (σ : a ≫ b ≅ a' ≫ b') (v : W ⟶ W₀) {c : Y₀ ⟶ Z₁} {d : Z₁ ⟶ W₀} {c' : Y₀ ⟶ Z₁'} {d' : Z₁' ⟶ W₀}
    {e : c ≫ d ≅ c' ≫ d'} (h : CastConj (u ◁ (σ.hom ▷ v)) e.hom) :
    CastConj ((𝟙 x ⊗ₘ u) ◁ ((tlComp₂₂ x σ).hom ▷ (𝟙 x ⊗ₘ v))) (tlComp₂₂ x e).hom := by
  have h1 : CastConj (tlWhisk x (whiskerLeftIso u (whiskerRightIso σ v))).hom (tlComp₂₂ x e).hom :=
    rcL_castConj_tlWhisk_tlComp₂₂ x h
  have h3 := h1.trans (rcL_castConj_tlWhisk_whisker x u σ v)
  show CastConj ((𝟙 x ⊗ₘ u) ◁ (((tensorLeftComp x a b).hom ≫ (tlWhisk x σ).hom ≫ (tensorLeftComp x a' b').inv) ▷ (𝟙 x ⊗ₘ v))) _
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  exact CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp x a b) _))
    (CastConj.cast_right h3 (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensorLeftComp x a' b').inv _)))

/-- The crossing letter of `braid y₁ y₂` on `R` followed by that of `braid y₂ y₁`: the identity, bracketed as the κ-words spell the two
letters. Sources: `braid_braid_eq_id`, `assoc_comp_assocInv` (as `rcL_assoc_assocInv_cancel`), `assocInv_comp_assoc`, `comp_tensorHom_id`,
`id_tensorHom_id`. -/
theorem crossLetter_cancel (y₁ y₂ R : B) :
    ((assocInv y₁ y₂ R ≫ (braid y₁ y₂ ⊗ₘ 𝟙 R)) ≫ assoc y₂ y₁ R) ≫ ((assocInv y₂ y₁ R ≫ (braid y₂ y₁ ⊗ₘ 𝟙 R)) ≫ assoc y₁ y₂ R) =
      𝟙 (y₁ ⊗ (y₂ ⊗ R)) := by
  simp only [Category.assoc]
  rw [rcL_assoc_assocInv_cancel, ← Category.assoc (braid y₁ y₂ ⊗ₘ 𝟙 R), ← comp_tensorHom_id, braid_braid_eq_id, id_tensorHom_id,
    Category.id_comp, assocInv_comp_assoc]

end Cattrace.MonoidalBicategory
