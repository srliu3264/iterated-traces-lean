import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-! # `XiRebrConjCastIc2`: the interchanger with a coherence word in its SECOND argument is a cast

G3 (D2 core hand), 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc2` (a tool module, sorry-free), the
mirror of `XiRebrConjCastIc`'s `isCast_blockInterchange_eval` for the second argument, for G3's SEG-A hand: for every 1-cell `k` and every
coherence word `u : Word s s'` (`ThreeFoldBraidCompat.Words`), `blockInterchange k u.eval` and `interchanger k u.eval` are casts
(`isCast_blockInterchange_eval_snd`, `isCast_interchanger_eval_snd`). The induction on `u` mirrors the first-argument one: the identity
and associator letters by `isCast_blockInterchange_id_snd`/`isCast_blockInterchange_eqToHom_snd` (`Quasistrict`), the braiding letter
by (QS.3) `isCast_blockInterchange_braid_snd`, a composite by G4's `blockInterchange_comp_right_hom` (`NecklaceSigma/Basic`; whiskers,
associators, `tensorLeftComp`, all casts), the whiskers by the Gray laws (GM4) `interchanger_tensorHom_id_id_tensorHom_heq`
(`Σ_{f, U_Z ⊗ k} = Σ_{f ⊗ U_Z, k}`, the first argument absorbing the strand) and `interchanger_tensorHom_id_heq`
(`Σ_{f, k ⊗ U_Z} = Σ_{f,k} ⊗ U_Z`), transported by `IsCastIso.of_heq_hom` over the casts of `tensorObj_assoc` with the 1-cell
equalities `heq_src/tgt_tensorHom_id_interchanger` (of `XiRebrConjCastIc`) and `heq_src/tgt_interchanger_tensorHom_id` (here).
Nothing here is an instance or a simp lemma; strictness only through the local instances of this module (§5.3). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] Cattrace.MonoidalBicategory.strict Cattrace.MonoidalBicategory.isGrayMonoid

namespace BraidedMonoidalBicategory

/-- `Σ_{f,g}` is a cast when `g` is a cast 1-cell given by an equation (the associator letters in the second argument). -/
theorem isCast_blockInterchange_of_eq_eqToHom_snd {X X' Y Y' : B} (f : X ⟶ X') {g : Y ⟶ Y'} (q : Y = Y')
    (hg : g = eqToHom q) : IsCastIso (blockInterchange f g) := by
  subst hg
  exact isCast_blockInterchange_eqToHom_snd f q

/-- The source 1-cells of `Σ_{f,k} ⊗ U_Z` and of `Σ_{f, k ⊗ U_Z}` agree up to the casts of `tensorObj_assoc`
(`(a ⊙ b) ⊗ U_Z = (a ⊗ U_Z) ⊙ (b ⊗ U_Z)`, `(f ⊗ U_Y) ⊗ U_Z = f ⊗ U_{Y ⊗ Z}`, `(U_{X'} ⊗ k) ⊗ U_Z = U_{X'} ⊗ (k ⊗ U_Z)`). -/
theorem heq_src_interchanger_tensorHom_id {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    HEq (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ⊗ₘ 𝟙 Z) ((f ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ (𝟙 X' ⊗ₘ (k ⊗ₘ 𝟙 Z))) := by
  refine heq_of_eq_conj (tensorObj_assoc X Y Z) (tensorObj_assoc X' Y' Z) ?_
  rw [comp_tensorHom_id, tensorHom_id_id_assoc, id_tensorHom_id_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]

/-- The target side of `heq_src_interchanger_tensorHom_id`. -/
theorem heq_tgt_interchanger_tensorHom_id {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    HEq (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ⊗ₘ 𝟙 Z) ((𝟙 X ⊗ₘ (k ⊗ₘ 𝟙 Z)) ≫ (f ⊗ₘ 𝟙 (Y' ⊗ Z))) := by
  refine heq_of_eq_conj (tensorObj_assoc X Y Z) (tensorObj_assoc X' Y' Z) ?_
  rw [comp_tensorHom_id, id_tensorHom_id_assoc, tensorHom_id_id_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]

/-- **Every coherence word in the second argument interchanges by a cast**: for every 1-cell `k` and every `u : Word s s'`,
`blockInterchange k u.eval` is a cast (the mirror of `isCast_blockInterchange_eval`; the induction generalizes `k`, which the
whisker cases change). -/
theorem isCast_blockInterchange_eval_snd {X X' : B} (k : X ⟶ X') {s s' : Obj B} (u : Word s s') :
    IsCastIso (blockInterchange k u.eval) := by
  induction u generalizing X X' k with
  | id s => exact isCast_blockInterchange_id_snd k _
  | assoc s t r => exact isCast_blockInterchange_of_eq_eqToHom_snd k _ (assoc_eqToHom _ _ _)
  | assocInv s t r => exact isCast_blockInterchange_of_eq_eqToHom_snd k _ (assocInv_eqToHom _ _ _)
  | braid s t => exact isCast_blockInterchange_braid_snd k
  | comp f g ihf ihg =>
    show IsCast (blockInterchange k (f.eval ≫ g.eval)).hom
    rw [blockInterchange_comp_right_hom]
    exact IsCast.comp (IsCast.whiskerRight (isCast_tensorLeftComp _ _ _).inv _)
      (IsCast.comp (IsCastIso.associator _ _ _)
        (IsCast.comp (IsCast.whiskerLeft _ (ihg k))
          (IsCast.comp (IsCastIso.associator _ _ _).inv
            (IsCast.comp (IsCast.whiskerRight (ihf k) _)
              (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_tensorLeftComp _ _ _)))))))
  | whiskerL p f ih =>
    show IsCastIso (blockInterchange k (𝟙 p.eval ⊗ₘ f.eval))
    refine isCast_blockInterchange_of_interchanger _ _ ?_
    exact IsCastIso.of_heq_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
      (heq_src_tensorHom_id_interchanger k p.eval f.eval).symm (heq_tgt_tensorHom_id_interchanger k p.eval f.eval).symm
      (interchanger_tensorHom_id_id_tensorHom_heq k p.eval f.eval)
      (isCast_interchanger_of_blockInterchange _ _ (ih (k ⊗ₘ 𝟙 p.eval)))
  | whiskerR f q ih =>
    show IsCastIso (blockInterchange k (f.eval ⊗ₘ 𝟙 q.eval))
    refine isCast_blockInterchange_of_interchanger _ _ ?_
    exact IsCastIso.of_heq_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
      (heq_src_interchanger_tensorHom_id k f.eval q.eval) (heq_tgt_interchanger_tensorHom_id k f.eval q.eval)
      (interchanger_tensorHom_id_heq k f.eval q.eval)
      (IsCastIso.tensor_map₂_prod (isCast_interchanger_of_blockInterchange _ _ (ih k)) (IsCastIso.refl _))

/-- `interchanger k u.eval` is a cast for every 1-cell `k` and every coherence word `u`. -/
theorem isCast_interchanger_eval_snd {X X' : B} (k : X ⟶ X') {s s' : Obj B} (u : Word s s') :
    IsCastIso (interchanger k u.eval) :=
  isCast_interchanger_of_blockInterchange _ _ (isCast_blockInterchange_eval_snd k u)

end BraidedMonoidalBicategory

end Braided

end Cattrace
