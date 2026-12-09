import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# Upper mirror of `EvalWindowSlotCancel` (the lower module, G3 hand UE) under the mirror dictionary (CANONICAL_FORMS.md §5 / UPPER_NOTES.md §1), for
`lem_three_block_openings_eval_link_upper_post_assoc_k2a`; transcribed (mtools/mirror.py) and compiled by G2 hand et, 2026-11-15. The lower
header follows, transcribed; "N1/N2", pieces and letters are the lower's names read in the mirror.

# The window of a pair closed and re-opened inside a slot is nothing (brick for (K2))

For `lem_three_block_openings_eval_link_post_assoc_k2` (EVAL_LINK_PLAN.md §5e-(I'), (K2); the bottom route's pieces 3, 4 and 10 of N1).
Inside the slot `U_Y ⊗ (−)`, the window `a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X)` of the pair `(X', X)` is closed letter by letter —
`U_Y ⊗ k6Gen X' X g` (the letter `U_{X'} ⊗ (U_X ⊗ g)` becomes `U_{X'⊗X} ⊗ g` before `a_{X',X,I}`), then `U_Y ⊗ ρ_{X',X}⁻¹` (`a_{X',X,I} ⊙
(U_{X'} ⊗ r_X)` becomes `r_{X'⊗X}`), each with its tensorator sandwich `tensorRightComp` — and re-opened as one cell, `U_Y ⊗ evalWindowMirror X' X g`
with its sandwich `tensorRightComp`/`tensorRightComp₃`: the composite is the identity (an associator of the hom-category), since
`evalWindowMirror = ρ ; k6Gen⁻¹` (`EvalGenShift.evalWindow`) and the tensorators are natural (`tensorLeftComp_natural_left/right_weak`) and
associative (`(tensorRight Y).map₂_associator`). Over `[MonoidalBicategoryWeak B]`. G3 hand UE, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The window closed and re-opened in the slot `U_Y ⊗ (−)` is the identity.** `U_Y ⊗ k6Gen X' X g` with its tensorator sandwich
(closing the letter `U_{X'} ⊗ (U_X ⊗ g)`), then `U_Y ⊗ ρ_{X',X}⁻¹` with its sandwich (closing `a_{X',X,I} ⊙ (U_{X'} ⊗ r_X)` to `r_{X'⊗X}`),
then `U_Y ⊗ evalWindowMirror X' X g` with its sandwich (re-opening the window `a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X)`): the
associator of the hom-category. The bottom route's pieces 3, 4, 10 of N1 (EvalLinkAssocK2) at `Y = R'`, `X' = R ⊗ P'`, `X = P`, `g = E'_S`. -/
theorem slotWindow_close_open_mirror (Y X' X : B) {A : B} (g : A ⟶ unitObj B) :
    ((tensorRightComp (assocInv A X X') ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') Y).hom ≫
        (tensorFun B).map₂ ((k6Gen g X X').hom ×ₘ 𝟙 (𝟙 Y)) ≫
        (tensorRightComp (g ⊗ₘ 𝟙 (X ⊗ X')) (assocInv (unitObj B) X X') Y).inv) ▷ ((lunit X ⊗ₘ 𝟙 X') ⊗ₘ 𝟙 Y) ≫
      (α_ _ _ _).hom ≫
      ((g ⊗ₘ 𝟙 (X ⊗ X')) ⊗ₘ 𝟙 Y) ◁ ((tensorRightComp (assocInv (unitObj B) X X') (lunit X ⊗ₘ 𝟙 X') Y).hom ≫
        (tensorFun B).map₂ ((leftTwoUnitorAssocInv X X').hom ×ₘ 𝟙 (𝟙 Y))) ≫
      (tensorRightComp (g ⊗ₘ 𝟙 (X ⊗ X')) (lunit (X ⊗ X')) Y).hom ≫
      (tensorFun B).map₂ ((evalWindowMirror X' X g).hom ×ₘ 𝟙 (𝟙 Y)) ≫
      (tensorRightComp₃ (assocInv A X X') ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') (lunit X ⊗ₘ 𝟙 X') Y).inv =
    (α_ (assocInv A X X' ⊗ₘ 𝟙 Y) (((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ⊗ₘ 𝟙 Y) ((lunit X ⊗ₘ 𝟙 X') ⊗ₘ 𝟙 Y)).hom := by
  -- the pseudofunctor laws of `U_Y ⊗ −`, read on `⊗` applied to the pairs `(𝟙 (𝟙 Y), −)`
  have hsplit : ∀ {P Q : B} {f k l : P ⟶ Q} (p : f ⟶ k) (q : k ⟶ l),
      (tensorFun B).map₂ ((p ≫ q) ×ₘ 𝟙 (𝟙 Y) : (f ×ₘ 𝟙 Y) ⟶ (l ×ₘ 𝟙 Y)) =
        (tensorFun B).map₂ (p ×ₘ 𝟙 (𝟙 Y) : (f ×ₘ 𝟙 Y) ⟶ (k ×ₘ 𝟙 Y)) ≫
          (tensorFun B).map₂ (q ×ₘ 𝟙 (𝟙 Y) : (k ×ₘ 𝟙 Y) ⟶ (l ×ₘ 𝟙 Y)) := by
    intro P Q f k l p q
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext rfl (by simp)
  have hid : ∀ {P Q : B} (f : P ⟶ Q),
      (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 Y) : (f ×ₘ 𝟙 Y) ⟶ (f ×ₘ 𝟙 Y)) = 𝟙 _ := by
    intro P Q f
    exact (tensorFun B).map₂_id (f ×ₘ 𝟙 Y)
  have hassoc : ∀ {P Q R' S' : B} (a : P ⟶ Q) (b : Q ⟶ R') (c : R' ⟶ S'),
      (tensorRightComp (a ≫ b) c Y).inv ≫ (tensorRightComp a b Y).inv ▷ (c ⊗ₘ 𝟙 Y) ≫ (α_ _ _ _).hom =
        (tensorFun B).map₂ ((α_ a b c).hom ×ₘ 𝟙 (𝟙 Y)) ≫ (tensorRightComp a (b ≫ c) Y).inv ≫
          (a ⊗ₘ 𝟙 Y) ◁ (tensorRightComp b c Y).inv := by
    intro P Q R' S' a b c
    have h := (tensorRight Y).map₂_associator a b c
    have e : ∀ {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X''),
        ((tensorRight Y).mapComp f g).hom = (tensorRightComp f g Y).inv := fun f g => by
      rw [tensorRight_mapComp_eq]; rfl
    rw [e, e, tensorRight_mapComp_inv_eq, tensorRight_mapComp_inv_eq] at h
    simp only [tensorRight_map, tensorRight_map₂] at h
    rw [← cancel_mono ((a ⊗ₘ 𝟙 Y) ◁ (tensorRightComp b c Y).hom ≫ (tensorRightComp a (b ≫ c) Y).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
    exact h.symm
  simp only [evalWindowMirror, tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp, hsplit]
  -- the hom form of the associativity
  have hassoc' : ∀ {P Q R' S' : B} (a : P ⟶ Q) (b : Q ⟶ R') (c : R' ⟶ S'),
      (a ⊗ₘ 𝟙 Y) ◁ (tensorRightComp b c Y).hom ≫ (tensorRightComp a (b ≫ c) Y).hom ≫
          (tensorFun B).map₂ ((α_ a b c).inv ×ₘ 𝟙 (𝟙 Y)) =
        (α_ _ _ _).inv ≫ (tensorRightComp a b Y).hom ▷ (c ⊗ₘ 𝟙 Y) ≫ (tensorRightComp (a ≫ b) c Y).hom := by
    intro P Q R' S' a b c
    rw [← cancel_mono ((tensorRightComp (a ≫ b) c Y).inv ≫ (tensorRightComp a b Y).inv ▷ (c ⊗ₘ 𝟙 Y) ≫ (α_ _ _ _).hom)]
    simp only [Category.assoc]
    conv_lhs => rw [hassoc]
    rw [← reassoc_of% (hsplit (α_ a b c).inv (α_ a b c).hom), Iso.inv_hom_id, hid, Category.id_comp]
    simp only [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  -- (A) the slot's `ρ` and `ρ⁻¹` meet and cancel
  have hcan : ((g ⊗ₘ 𝟙 (X ⊗ X')) ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv X X').hom ×ₘ 𝟙 (𝟙 Y) :
        ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ×ₘ 𝟙 Y) ⟶ (lunit (X ⊗ X') ×ₘ 𝟙 Y)) ≫
      ((g ⊗ₘ 𝟙 (X ⊗ X')) ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ ((leftTwoUnitorAssocInv X X').inv ×ₘ 𝟙 (𝟙 Y) :
        (lunit (X ⊗ X') ×ₘ 𝟙 Y) ⟶ ((assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ×ₘ 𝟙 Y)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← hsplit, Iso.hom_inv_id, hid, whiskerLeft_id]
  rw [← tensorRightComp_natural_right_assoc, reassoc_of% hcan]
  -- (B) the tensorator's associativity on `e' ⊙ a_I ⊙ r`
  rw [reassoc_of% (hassoc' (g ⊗ₘ 𝟙 (X ⊗ X')) (assocInv (unitObj B) X X') (lunit X ⊗ₘ 𝟙 X'))]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  -- (C) `k6Gen⁻¹` through the tensorator, (D) the associativity on `a ⊙ e ⊙ r`, then the slot's `k6Gen` and `k6Gen⁻¹` cancel
  have hcan2 : (tensorFun B).map₂ ((k6Gen g X X').hom ×ₘ 𝟙 (𝟙 Y) :
        ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X')) ×ₘ 𝟙 Y) ⟶ (((g ⊗ₘ 𝟙 (X ⊗ X')) ≫ assocInv (unitObj B) X X') ×ₘ 𝟙 Y)) ▷
        ((lunit X ⊗ₘ 𝟙 X') ⊗ₘ 𝟙 Y) ≫
      (tensorFun B).map₂ ((k6Gen g X X').inv ×ₘ 𝟙 (𝟙 Y) :
        (((g ⊗ₘ 𝟙 (X ⊗ X')) ≫ assocInv (unitObj B) X X') ×ₘ 𝟙 Y) ⟶ ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X')) ×ₘ 𝟙 Y)) ▷
        ((lunit X ⊗ₘ 𝟙 X') ⊗ₘ 𝟙 Y) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← hsplit, Iso.hom_inv_id, hid, id_whiskerRight]
  rw [← tensorRightComp_natural_left_assoc, ← hassoc, Iso.hom_inv_id_assoc, reassoc_of% hcan2,
    hom_inv_whiskerRight_assoc]

end Cattrace.MonoidalBicategory
