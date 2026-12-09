import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR2

/-!
# `ConjShapesR3`: the pass of a mover past two letters (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3)

A *pass* is an iso `e : L ≫ g ≅ g' ≫ L'` (the mover `g` crosses the letter `L`). `rcR_star e₁ e₂` is the pass past `L₁ ≫ L₂` built
from the passes past `L₂` (under `L₁`) and past `L₁`. Three generic facts: the splice of `rcR_star` into a word is the two splices
(`rcR_cj_splice_star`); `rcR_star` lifts through a strand `𝟙 x ⊗ₘ −` (`rcR_cj_star_tl`, four strands `rcR_cj_star_tl4`); and it respects
cast conjugacy of its two passes (`rcR_cj_star_congr`). All statements are `CastConj`: the casts between the spellings are implicit.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The pass of the mover past `L₁ ≫ L₂`: past `L₂` under `L₁`, then past `L₁`. -/
def rcR_star {a b c d e f : B} {L₁ : a ⟶ b} {L₂ : b ⟶ c} {g₀ : c ⟶ d} {g₁ : b ⟶ e} {L₂' : e ⟶ d} {g₂ : a ⟶ f} {L₁' : f ⟶ e}
    (e₁ : L₁ ≫ g₁ ≅ g₂ ≫ L₁') (e₂ : L₂ ≫ g₀ ≅ g₁ ≫ L₂') : (L₁ ≫ L₂) ≫ g₀ ≅ g₂ ≫ (L₁' ≫ L₂') :=
  α_ L₁ L₂ g₀ ≪≫ whiskerLeftIso L₁ e₂ ≪≫ (α_ L₁ g₁ L₂').symm ≪≫ whiskerRightIso e₁ L₂' ≪≫ α_ g₂ L₁' L₂'

/-- The splice of `rcR_star e₁ e₂` into a word is the splice of `e₂` under `L₁`, then the splice of `e₁` (rest `L₂' ≫ Rs`). -/
theorem rcR_cj_splice_star {a b c d e f t : B} {L₁ : a ⟶ b} {L₂ : b ⟶ c} {g₀ : c ⟶ d} {g₁ : b ⟶ e} {L₂' : e ⟶ d} {g₂ : a ⟶ f}
    {L₁' : f ⟶ e} (e₁ : L₁ ≫ g₁ ≅ g₂ ≫ L₁') (e₂ : L₂ ≫ g₀ ≅ g₁ ≫ L₂') (Rs : d ⟶ t) :
    CastConj (L₁ ◁ ((α_ L₂ g₀ Rs).inv ≫ e₂.hom ▷ Rs ≫ (α_ g₁ L₂' Rs).hom) ≫
        ((α_ L₁ g₁ (L₂' ≫ Rs)).inv ≫ e₁.hom ▷ (L₂' ≫ Rs) ≫ (α_ g₂ L₁' (L₂' ≫ Rs)).hom))
      ((α_ (L₁ ≫ L₂) g₀ Rs).inv ≫ (rcR_star e₁ e₂).hom ▷ Rs ≫ (α_ g₂ (L₁' ≫ L₂') Rs).hom) := by
  unfold rcR_star
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  rw [whisker_assoc, whiskerRight_comp]
  simp only [Category.assoc]
  refine CastConj.cast_left (by kit_closure) (CastConj.comp_left (by kit_closure) (CastConj.comp_left (by kit_closure)
    (CastConj.comp_left (by kit_closure) ?_)))
  refine CastConj.comp (CastConj.refl _) ?_
  refine CastConj.cast_left (by kit_closure) (CastConj.cast_left (by kit_closure) (CastConj.cast_left (by kit_closure) ?_))
  refine CastConj.comp_left (by kit_closure) (CastConj.comp_left (by kit_closure) ?_)
  exact CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (by kit_closure)) (by kit_closure)

/-- `rcR_star` under a strand: the star of the lifted passes is the lift of the star. -/
theorem rcR_cj_star_tl (x : B) {a b c d e f : B} {L₁ : a ⟶ b} {L₂ : b ⟶ c} {g₀ : c ⟶ d} {g₁ : b ⟶ e} {L₂' : e ⟶ d} {g₂ : a ⟶ f}
    {L₁' : f ⟶ e} (e₁ : L₁ ≫ g₁ ≅ g₂ ≫ L₁') (e₂ : L₂ ≫ g₀ ≅ g₁ ≫ L₂') :
    CastConj (rcR_star (tlComp₂₂ x e₁) (tlComp₂₂ x e₂)).hom (tlComp₂₂ x (rcR_star e₁ e₂)).hom := by
  unfold rcR_star
  rw [tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  refine CastConj.cast_left (IsCastIso.associator _ _ _) (CastConj.comp_left (isCast_tlComp₂₂_of x _ (IsCastIso.associator _ _ _)) ?_)
  refine CastConj.comp (CastConj.tlComp₂₂_whiskerLeft x (CastConj.refl _)) ?_
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv
    (CastConj.comp_left (isCast_tlComp₂₂_of x _ (IsCastIso.associator _ _ _).symm) ?_)
  refine CastConj.comp (rcR_cj_tlComp₂₂_whiskerRight x e₁ L₂') ?_
  exact rcR_cj_of_casts (IsCastIso.associator _ _ _) (isCast_tlComp₂₂_of x _ (IsCastIso.associator _ _ _))
    (by simp only [id_tensorHom_comp])

/-- `rcR_star` under the four strands `x₁, x₂, x₃, x₄`. -/
theorem rcR_cj_star_tl4 (x₁ x₂ x₃ x₄ : B) {a b c d e f : B} {L₁ : a ⟶ b} {L₂ : b ⟶ c} {g₀ : c ⟶ d} {g₁ : b ⟶ e} {L₂' : e ⟶ d}
    {g₂ : a ⟶ f} {L₁' : f ⟶ e} (e₁ : L₁ ≫ g₁ ≅ g₂ ≫ L₁') (e₂ : L₂ ≫ g₀ ≅ g₁ ≫ L₂') :
    CastConj (rcR_star (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ e₁))))
        (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ e₂))))).hom
      (tlComp₂₂ x₁ (tlComp₂₂ x₂ (tlComp₂₂ x₃ (tlComp₂₂ x₄ (rcR_star e₁ e₂))))).hom :=
  (CastConj.tlComp₂₂_congr x₁ ((CastConj.tlComp₂₂_congr x₂ ((CastConj.tlComp₂₂_congr x₃ (rcR_cj_star_tl x₄ e₁ e₂)).trans
    (rcR_cj_star_tl x₃ _ _))).trans (rcR_cj_star_tl x₂ _ _))).trans (rcR_cj_star_tl x₁ _ _)

/-- `rcR_star` respects cast conjugacy of its passes (the letters `L₁`, `L₂'` of the two spellings equal). -/
theorem rcR_cj_star_congr {a b c d e f : B} {L₁ : a ⟶ b} {L₂ : b ⟶ c} {g₀ : c ⟶ d} {g₁ : b ⟶ e} {L₂' : e ⟶ d} {g₂ : a ⟶ f}
    {L₁' : f ⟶ e} {e₁ : L₁ ≫ g₁ ≅ g₂ ≫ L₁'} {e₂ : L₂ ≫ g₀ ≅ g₁ ≫ L₂'}
    {c' f' : B} {M₁ : a ⟶ b} {M₂ : b ⟶ c'} {h₀ : c' ⟶ d} {h₁ : b ⟶ e} {M₂' : e ⟶ d} {h₂ : a ⟶ f'} {M₁' : f' ⟶ e}
    {e₁' : M₁ ≫ h₁ ≅ h₂ ≫ M₁'} {e₂' : M₂ ≫ h₀ ≅ h₁ ≫ M₂'}
    (k₁ : CastConj e₁.hom e₁'.hom) (k₂ : CastConj e₂.hom e₂'.hom) (hL : L₁ = M₁) (hR : L₂' = M₂') :
    CastConj (rcR_star e₁ e₂).hom (rcR_star e₁' e₂').hom := by
  obtain ⟨p₁, q₁, _⟩ := id k₁
  unfold rcR_star
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  refine CastConj.cast_left (IsCastIso.associator _ _ _) (CastConj.comp_left (IsCastIso.associator _ _ _) ?_)
  refine CastConj.comp (CastConj.whiskerLeft_congr hL k₂) ?_
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
  refine CastConj.comp (CastConj.whiskerRight_congr k₁ hR) ?_
  exact rcR_cj_of_casts (IsCastIso.associator _ _ _) (IsCastIso.associator _ _ _) (by rw [q₁, hR])

end Generic

end Cattrace
