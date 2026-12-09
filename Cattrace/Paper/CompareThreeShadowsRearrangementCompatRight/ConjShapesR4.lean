import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1SigmaBricks
import Cattrace.Bicategory.Monoidal.SlotUnitForms

/-!
# `ConjShapesR4`: the Σ-pass and its composite law (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3)

Every pass of a mover `G` past a letter `v` of the slot is, up to casts, the Σ-pass `κ₁ ◁ (blockInterchange v G).inv ▷ κ₂` (the
interchanger of `v` and `G` between the cast dressings `κ₁`, `κ₂` of the letter). `rcR_cj_sig_star` is its composite law: the Σ-pass
past `u ≫ v` is `rcR_star` of two passes whose Σ-forms are given (`gm2a_inv_castConj`, the inverse of `blockInterchange_comp_left_castConj`). The Σ-forms of
the inverse carries `sinkBottomPast`, `srcBottomPast` (`xrs_castConj_*`) and of `slotPast` (`slotPast_eq_compNat`) are recorded in this
spelling.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The Σ-form of the inverse sink carry. -/
theorem rcR_cj_sinkBottomPast_inv {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    CastConj (assocInv y₁ y₂ R ◁ ((blockInterchange F E).inv ▷ lunit R')) (sinkBottomPast F E).inv :=
  CastConj.inv (W := whiskerLeftIso _ (whiskerRightIso (blockInterchange F E) _)) (xrs_castConj_sinkBottomPast F E)

/-- The Σ-form of the inverse source carry. -/
theorem rcR_cj_srcBottomPast_inv {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    CastConj (lunitInv R ◁ ((blockInterchange S E).inv ▷ assoc z₁ z₂ R')) (srcBottomPast S E).inv :=
  CastConj.inv (W := whiskerLeftIso _ (whiskerRightIso (blockInterchange S E) _)) (xrs_castConj_srcBottomPast S E)

/-- The Σ-form of the inverse slot pass (`slotPast_eq_compNat`; the squares `κ`, `κ⁻` are casts). -/
theorem rcR_cj_slotPast_inv {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    CastConj (assocInv y₁ y₂ R ◁ ((blockInterchange Z G).inv ▷ assoc y₁ y₂ R')) (slotPast Z G).inv := by
  rw [slotPast_eq_compNat]
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeft_comp, Category.assoc]
  refine CastConj.comp_left (by kit_closure) (CastConj.comp_left (by kit_closure) (CastConj.comp_left (by kit_closure) ?_))
  refine CastConj.comp_left (by kit_closure) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  refine IsCast.comp (by kit_closure) (IsCast.comp (by kit_closure) (IsCast.comp ?_ (by kit_closure)))
  simp only [slotKappaInv]; kit_closure

/-- **The composite law of the Σ-pass.** The mover `G` crosses `u ≫ v` leftwards: first `v` (the pass `e₂`, under the letter `L₁` of
`u`), then `u` (the pass `e₁`); `μ, μi` and `ν, νi` are the mutually inverse dressings between the two letters at `R` and at `R'`. -/
theorem rcR_cj_sig_star {X X' X'' R R' Y Y₀ Y' Y'' M M' : B} (κ₁ : Y ⟶ X ⊗ R) (u : X ⟶ X') (v : X' ⟶ X'') (G : R ⟶ R')
    (κ₂ : X'' ⊗ R' ⟶ Y'') (μ : X' ⊗ R ⟶ M) (μi : M ⟶ X' ⊗ R) (hμ : μ ≫ μi = 𝟙 _)
    (ν : X' ⊗ R' ⟶ M') (νi : M' ⟶ X' ⊗ R') (hν : ν ≫ νi = 𝟙 _)
    {L₁ : Y ⟶ M} {L₂ : M ⟶ Y₀} {g₀ : Y₀ ⟶ Y''} {g₁ : M ⟶ M'} {g₂ : Y ⟶ Y'} {L₁' : Y' ⟶ M'} {L₂' : M' ⟶ Y''}
    (hL₁ : L₁ = κ₁ ≫ ((u ⊗ₘ 𝟙 R) ≫ μ)) (hL₂' : L₂' = νi ≫ ((v ⊗ₘ 𝟙 R') ≫ κ₂))
    {e₁ : L₁ ≫ g₁ ≅ g₂ ≫ L₁'} {e₂ : L₂ ≫ g₀ ≅ g₁ ≫ L₂'}
    (h₁ : CastConj (κ₁ ◁ ((blockInterchange u G).inv ▷ ν)) e₁.hom)
    (h₂ : CastConj (μi ◁ ((blockInterchange v G).inv ▷ κ₂)) e₂.hom) :
    CastConj (κ₁ ◁ ((blockInterchange (u ≫ v) G).inv ▷ κ₂)) (rcR_star e₁ e₂).hom := by
  have hW := CastConj.whiskerLeft κ₁ (CastConj.whiskerRight (gm2a_inv_castConj u v G) κ₂)
  refine CastConj.trans ?_ hW.symm
  unfold rcR_star
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  rw [whisker_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  refine CastConj.cast_left (by kit_closure) (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
  refine CastConj.comp ?_ ?_
  · -- the pass past `v` under the letter of `u`
    have hX : CastConj (κ₁ ◁ ((u ⊗ₘ 𝟙 R) ◁ ((blockInterchange v G).inv ▷ κ₂)))
        (L₁ ◁ (μi ◁ ((blockInterchange v G).inv ▷ κ₂))) := by
      refine CastConj.trans (CastConj.trans (CastConj.whiskerLeft_whiskerLeft L₁ μi _)
        (CastConj.whiskerLeft_congr ?_ (CastConj.refl _))) (CastConj.whiskerLeft_whiskerLeft κ₁ (u ⊗ₘ 𝟙 R) _).symm
      rw [hL₁]; simp only [Category.assoc, hμ, Category.comp_id]
    exact CastConj.trans (CastConj.whiskerLeft L₁ h₂) hX
  · -- the pass past `u`, whiskered by the letter of `v`
    refine CastConj.cast_left (by kit_closure) (CastConj.cast_left (by kit_closure)
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))))
    have hY : CastConj (κ₁ ◁ (((blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 R')) ▷ κ₂))
        ((κ₁ ◁ ((blockInterchange u G).inv ▷ ν)) ▷ L₂') := by
      rw [whisker_assoc]
      refine CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right ?_ (IsCastIso.associator _ _ _).inv)
      refine CastConj.whiskerLeft κ₁ ?_
      have e1 : ((blockInterchange u G).inv ▷ ν) ▷ L₂' =
          (α_ _ _ _).hom ≫ (blockInterchange u G).inv ▷ (ν ≫ L₂') ≫ (α_ _ _ _).inv := by
        rw [whiskerRight_comp]; simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have e2 : ((blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 R')) ▷ κ₂ =
          (α_ _ _ _).hom ≫ (blockInterchange u G).inv ▷ ((v ⊗ₘ 𝟙 R') ≫ κ₂) ≫ (α_ _ _ _).inv := by
        rw [whiskerRight_comp]; simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [e1, e2]
      refine CastConj.cast_left (IsCastIso.associator _ _ _) (CastConj.cast_right ?_ (IsCastIso.associator _ _ _).inv)
      refine CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right ?_ (IsCastIso.associator _ _ _).inv)
      refine CastConj.whiskerRight_congr (CastConj.refl _) ?_
      rw [hL₂']; simp only [← Category.assoc, hν, Category.id_comp]
    exact CastConj.trans (h₁.whiskerRight L₂') hY

end Generic

end Cattrace
