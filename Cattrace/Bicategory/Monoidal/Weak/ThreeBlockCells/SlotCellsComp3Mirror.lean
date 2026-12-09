import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# MIRROR — S2° for `tensorIdCompRight` at a composite block in the first argument (the `comp_right` chain)

Toolkit bricks (ThreeBlockCells) for the upper post chain of `lem_three_block_openings_eval_link_upper_post`: the mirrors of the five
`tensorIdCompLeft_comp_left*` lemmas of `SlotCellsComp3` — `tensorIdCompRight f (g₁ ⊙ g₂) h` split at the composite block `g₁ ⊙ g₂`
(`χ = tensorRightComp − − X`), as an equation of homs, of isomorphisms, of inverses, and the two inverse forms read forwards from the split
(`tensorIdCompRight_inv_comp_right'`, cited twice by `post_top_inner_collapse_mirror`) and with the split cancelled
(`tensorIdCompRight_inv_comp_right''`). `map₂_fst_id_comp`/`map₂_snd_id_comp` are each other's mirrors and `k16Gen_natural`'s mirror
`k6Gen_natural` is landed (`KappaMirrorGenericCellsComp`): not re-stated. Over `[MonoidalBicategoryWeak B]`.

Mirror, under the design's dictionary (CANONICAL_FORMS.md §5 v3.4, UPPER_NOTES.md §1), of the landed `SlotCellsComp3.lean` (md5 7f671956), generated from its text by G4 hand U1's `tools/gen_u1.py` (su's token mirror + gen_lv's tactic mirror; lean/.sandbox/G4/g2_upper_post/U1/) at 2026-11-15T01:51Z: statements, bodies and proofs are the token-level mirror and are authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `tensorIdCompLeft_comp_left` (`SlotCellsComp3.lean` l. 47): S2 for `tensorIdCompLeft` at a composite block in the FIRST argument:
`tensorIdCompLeft f (g₁ ⊙ g₂) h = (χ⁻¹_{g₁,g₂} ▷ (f ⊗ h)) ; α ; ((U_X ⊗ g₁) ◁ tensorIdCompLeft f g₂ h) ; tensorIdCompLeft f g₁ (g₂ ⊙ h) ; (𝟙 f ⊗ a⁻¹)`,
`χ = tensorLeftComp X`. -/
theorem tensorIdCompRight_comp_right {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompRight f (g₁ ≫ g₂) h).hom =
      (tensorRightComp g₁ g₂ X).inv ▷ (h ⊗ₘ f) ≫ (α_ _ _ _).hom ≫ (g₁ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f g₂ h).hom ≫ (tensorIdCompRight f g₁ (g₂ ≫ h)).hom ≫ (tensorFun B).map₂ ((α_ g₁ g₂ h).inv ×ₘ 𝟙 f) := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c), (tensorFun B).map₂ η ▷ (tensorFun B).map z = ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z), (tensorFun B).map x ◁ (tensorFun B).map₂ η = ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [tensorIdCompRight, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  have hh := (tensorFun B).mapComp_assoc_left_inv (g₁ ×ₘ 𝟙 X) (g₂ ×ₘ 𝟙 X) (h ×ₘ f)
  have h' : (α_ _ _ _).hom ≫ (tensorFun B).map (g₁ ×ₘ 𝟙 X) ◁ ((tensorFun B).mapComp (g₂ ×ₘ 𝟙 X) (h ×ₘ f)).inv ≫ ((tensorFun B).mapComp (g₁ ×ₘ 𝟙 X) ((g₂ ×ₘ 𝟙 X) ≫ (h ×ₘ f))).inv = (((tensorFun B).mapComp (g₁ ×ₘ 𝟙 X) (g₂ ×ₘ 𝟙 X)).inv ▷ (tensorFun B).map (h ×ₘ f) ≫ ((tensorFun B).mapComp ((g₁ ×ₘ 𝟙 X) ≫ (g₂ ×ₘ 𝟙 X)) (h ×ₘ f)).inv) ≫ (tensorFun B).map₂ (α_ (g₁ ×ₘ 𝟙 X) (g₂ ×ₘ 𝟙 X) (h ×ₘ f)).hom := by
    rw [hh]
    simp only [Category.assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id]
  rw [reassoc_of% h']
  simp only [hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `tensorIdCompLeft_comp_left_iso` (`SlotCellsComp3.lean` l. 79): `tensorIdCompLeft_comp_right` as an equation of isomorphisms. -/
theorem tensorIdCompRight_comp_right_iso {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    tensorIdCompRight f (g₁ ≫ g₂) h =
      (whiskerRightIso (tensorRightComp g₁ g₂ X) (h ⊗ₘ f)).symm ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (g₁ ⊗ₘ 𝟙 X) (tensorIdCompRight f g₂ h) ≪≫ tensorIdCompRight f g₁ (g₂ ≫ h) ≪≫ ((tensorFun B).map₂Iso (Iso.prod (α_ g₁ g₂ h) (Iso.refl f))).symm := by
  ext
  rw [tensorIdCompRight_comp_right]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]

/-- Mirror of `tensorIdCompLeft_comp_left_inv` (`SlotCellsComp3.lean` l. 90): Inverse form: `(tensorIdCompLeft f (g₁ ⊙ g₂) h)⁻¹ = (𝟙 f ⊗ a) ; (tensorIdCompLeft f g₁ (g₂ ⊙ h))⁻¹ ; ((U_X ⊗ g₁) ◁ (tensorIdCompLeft f g₂ h)⁻¹) ; α⁻¹ ; (χ_{g₁,g₂} ▷ (f ⊗ h))`. -/
theorem tensorIdCompRight_comp_right_inv {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompRight f (g₁ ≫ g₂) h).inv =
      (tensorFun B).map₂ ((α_ g₁ g₂ h).hom ×ₘ 𝟙 f) ≫ (tensorIdCompRight f g₁ (g₂ ≫ h)).inv ≫ (g₁ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f g₂ h).inv ≫ (α_ _ _ _).inv ≫ (tensorRightComp g₁ g₂ X).hom ▷ (h ⊗ₘ f) := by
  rw [tensorIdCompRight_comp_right_iso]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- Mirror of `tensorIdCompLeft_inv_comp_left'` (`SlotCellsComp3.lean` l. 0): The inverse form read forwards from the split: `(tensorIdCompLeft f g₁ (g₂ ⊙ h))⁻¹ ; ((U_X ⊗ g₁) ◁ (tensorIdCompLeft f g₂ h)⁻¹) ; α⁻¹ ;
(χ_{g₁,g₂} ▷ (f ⊗ h)) = (𝟙 f ⊗ a⁻¹) ; (tensorIdCompLeft f (g₁ ⊙ g₂) h)⁻¹`. -/
theorem tensorIdCompRight_inv_comp_right' {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompRight f g₁ (g₂ ≫ h)).inv ≫ (g₁ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f g₂ h).inv ≫ (α_ _ _ _).inv ≫ (tensorRightComp g₁ g₂ X).hom ▷ (h ⊗ₘ f) =
      (tensorFun B).map₂ ((α_ g₁ g₂ h).inv ×ₘ 𝟙 f) ≫ (tensorIdCompRight f (g₁ ≫ g₂) h).inv := by
  rw [tensorIdCompRight_comp_right_inv]
  slice_rhs 1 2 => rw [← map₂_snd_id_comp, Iso.inv_hom_id]
  rw [show (𝟙 (g₁ ≫ g₂ ≫ h) ×ₘ 𝟙 f : (g₁ ≫ g₂ ≫ h, f) ⟶ (g₁ ≫ g₂ ≫ h, f)) = 𝟙 (g₁ ≫ g₂ ≫ h, f) from rfl, PrelaxFunctor.map₂_id, Category.id_comp]
  simp only [Category.assoc]

/-- Mirror of `tensorIdCompLeft_inv_comp_left''` (`SlotCellsComp3.lean` l. 0): The inverse form with the split cancelled: `(tensorIdCompLeft f (g₁ ⊙ g₂) h)⁻¹ ; (χ⁻¹_{g₁,g₂} ▷ (f ⊗ h)) = (𝟙 f ⊗ a) ;
(tensorIdCompLeft f g₁ (g₂ ⊙ h))⁻¹ ; ((U_X ⊗ g₁) ◁ (tensorIdCompLeft f g₂ h)⁻¹) ; α⁻¹`. -/
theorem tensorIdCompRight_inv_comp_right'' {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompRight f (g₁ ≫ g₂) h).inv ≫ (tensorRightComp g₁ g₂ X).inv ▷ (h ⊗ₘ f) =
      (tensorFun B).map₂ ((α_ g₁ g₂ h).hom ×ₘ 𝟙 f) ≫ (tensorIdCompRight f g₁ (g₂ ≫ h)).inv ≫ (g₁ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f g₂ h).inv ≫ (α_ _ _ _).inv := by
  rw [tensorIdCompRight_comp_right_inv]
  simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]

end Cattrace.MonoidalBicategory
