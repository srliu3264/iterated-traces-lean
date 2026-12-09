import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# The window of a pair closed and re-opened inside a slot is nothing (brick for (K2))

For `lem_three_block_openings_eval_link_post_assoc_k2` (EVAL_LINK_PLAN.md §5e-(I'), (K2); the bottom route's pieces 3, 4 and 10 of N1).
Inside the slot `U_Y ⊗ (−)`, the window `a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X)` of the pair `(X', X)` is closed letter by letter —
`U_Y ⊗ k16Gen X' X g` (the letter `U_{X'} ⊗ (U_X ⊗ g)` becomes `U_{X'⊗X} ⊗ g` before `a_{X',X,I}`), then `U_Y ⊗ ρ_{X',X}⁻¹` (`a_{X',X,I} ⊙
(U_{X'} ⊗ r_X)` becomes `r_{X'⊗X}`), each with its tensorator sandwich `tensorLeftComp` — and re-opened as one cell, `U_Y ⊗ evalWindow X' X g`
with its sandwich `tensorLeftComp`/`tensorLeftComp₃`: the composite is the identity (an associator of the hom-category), since
`evalWindow = ρ ; k16Gen⁻¹` (`EvalGenShift.evalWindow`) and the tensorators are natural (`DualPair.tensorLeftComp_natural_left/right`) and
associative (`(tensorLeft Y).map₂_associator`). Over `[MonoidalBicategoryWeak B]`. G3 hand UE, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The window closed and re-opened in the slot `U_Y ⊗ (−)` is the identity.** `U_Y ⊗ k16Gen X' X g` with its tensorator sandwich
(closing the letter `U_{X'} ⊗ (U_X ⊗ g)`), then `U_Y ⊗ ρ_{X',X}⁻¹` with its sandwich (closing `a_{X',X,I} ⊙ (U_{X'} ⊗ r_X)` to `r_{X'⊗X}`),
then `U_Y ⊗ evalWindow X' X g` with its sandwich (re-opening the window `a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X)`): the
associator of the hom-category. The bottom route's pieces 3, 4, 10 of N1 (EvalLinkAssocK2) at `Y = R'`, `X' = R ⊗ P'`, `X = P`, `g = E'_S`. -/
theorem slotWindow_close_open (Y X' X : B) {A : B} (g : A ⟶ unitObj B) :
    ((tensorLeftComp Y (assoc X' X A) (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (k16Gen X' X g).hom) ≫
        (tensorLeftComp Y (𝟙 (X' ⊗ X) ⊗ₘ g) (assoc X' X (unitObj B))).inv) ▷ (𝟙 Y ⊗ₘ (𝟙 X' ⊗ₘ runit X)) ≫
      (α_ _ _ _).hom ≫
      (𝟙 Y ⊗ₘ (𝟙 (X' ⊗ X) ⊗ₘ g)) ◁ ((tensorLeftComp Y (assoc X' X (unitObj B)) (𝟙 X' ⊗ₘ runit X)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (rightTwoUnitor X' X).inv)) ≫
      (tensorLeftComp Y (𝟙 (X' ⊗ X) ⊗ₘ g) (runit (X' ⊗ X))).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (evalWindow X' X g).hom) ≫
      (tensorLeftComp₃ Y (assoc X' X A) (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) (𝟙 X' ⊗ₘ runit X)).inv =
    (α_ (𝟙 Y ⊗ₘ assoc X' X A) (𝟙 Y ⊗ₘ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g))) (𝟙 Y ⊗ₘ (𝟙 X' ⊗ₘ runit X))).hom := by
  -- the pseudofunctor laws of `U_Y ⊗ −`, read on `⊗` applied to the pairs `(𝟙 (𝟙 Y), −)`
  have hsplit : ∀ {P Q : B} {f k l : P ⟶ Q} (p : f ⟶ k) (q : k ⟶ l),
      (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (p ≫ q) : (𝟙 Y ×ₘ f) ⟶ (𝟙 Y ×ₘ l)) =
        (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ p : (𝟙 Y ×ₘ f) ⟶ (𝟙 Y ×ₘ k)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ q : (𝟙 Y ×ₘ k) ⟶ (𝟙 Y ×ₘ l)) := by
    intro P Q f k l p q
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl
  have hid : ∀ {P Q : B} (f : P ⟶ Q),
      (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ 𝟙 f : (𝟙 Y ×ₘ f) ⟶ (𝟙 Y ×ₘ f)) = 𝟙 _ := by
    intro P Q f
    exact (tensorFun B).map₂_id (𝟙 Y ×ₘ f)
  have hassoc : ∀ {P Q R' S' : B} (a : P ⟶ Q) (b : Q ⟶ R') (c : R' ⟶ S'),
      (tensorLeftComp Y (a ≫ b) c).inv ≫ (tensorLeftComp Y a b).inv ▷ (𝟙 Y ⊗ₘ c) ≫ (α_ _ _ _).hom =
        (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (α_ a b c).hom) ≫ (tensorLeftComp Y a (b ≫ c)).inv ≫
          (𝟙 Y ⊗ₘ a) ◁ (tensorLeftComp Y b c).inv := by
    intro P Q R' S' a b c
    have h := (tensorLeft Y).map₂_associator a b c
    have e : ∀ {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X''),
        ((tensorLeft Y).mapComp f g).hom = (tensorLeftComp Y f g).inv := fun f g => by
      rw [tensorLeft_mapComp_eq]; rfl
    rw [e, e, tensorLeft_mapComp_inv_eq, tensorLeft_mapComp_inv_eq] at h
    simp only [tensorLeft_map, tensorLeft_map₂] at h
    rw [← cancel_mono ((𝟙 Y ⊗ₘ a) ◁ (tensorLeftComp Y b c).hom ≫ (tensorLeftComp Y a (b ≫ c)).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
    exact h.symm
  simp only [evalWindow, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp, hsplit]
  -- the hom form of the associativity
  have hassoc' : ∀ {P Q R' S' : B} (a : P ⟶ Q) (b : Q ⟶ R') (c : R' ⟶ S'),
      (𝟙 Y ⊗ₘ a) ◁ (tensorLeftComp Y b c).hom ≫ (tensorLeftComp Y a (b ≫ c)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (α_ a b c).inv) =
        (α_ _ _ _).inv ≫ (tensorLeftComp Y a b).hom ▷ (𝟙 Y ⊗ₘ c) ≫ (tensorLeftComp Y (a ≫ b) c).hom := by
    intro P Q R' S' a b c
    rw [← cancel_mono ((tensorLeftComp Y (a ≫ b) c).inv ≫ (tensorLeftComp Y a b).inv ▷ (𝟙 Y ⊗ₘ c) ≫ (α_ _ _ _).hom)]
    simp only [Category.assoc]
    conv_lhs => rw [hassoc]
    rw [← reassoc_of% (hsplit (α_ a b c).inv (α_ a b c).hom), Iso.inv_hom_id, hid, Category.id_comp]
    simp only [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  -- (A) the slot's `ρ` and `ρ⁻¹` meet and cancel
  have hcan : (𝟙 Y ⊗ₘ (𝟙 (X' ⊗ X) ⊗ₘ g)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (rightTwoUnitor X' X).inv :
        (𝟙 Y ×ₘ rightTwoUnitorTgt X' X) ⟶ (𝟙 Y ×ₘ rightTwoUnitorSrc X' X)) ≫
      (𝟙 Y ⊗ₘ (𝟙 (X' ⊗ X) ⊗ₘ g)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (rightTwoUnitor X' X).hom :
        (𝟙 Y ×ₘ rightTwoUnitorSrc X' X) ⟶ (𝟙 Y ×ₘ rightTwoUnitorTgt X' X)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← hsplit, Iso.inv_hom_id, hid, whiskerLeft_id]
  rw [← reassoc_of% DualPair.tensorLeftComp_natural_right, reassoc_of% hcan]
  -- (B) the tensorator's associativity on `e' ⊙ a_I ⊙ r`
  rw [reassoc_of% (hassoc' (𝟙 (X' ⊗ X) ⊗ₘ g) (assoc X' X (unitObj B)) (𝟙 X' ⊗ₘ runit X))]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  -- (C) `k16Gen⁻¹` through the tensorator, (D) the associativity on `a ⊙ e ⊙ r`, then the slot's `k16Gen` and `k16Gen⁻¹` cancel
  have hcan2 : (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (k16Gen X' X g).hom :
        (𝟙 Y ×ₘ (assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)))) ⟶ (𝟙 Y ×ₘ ((𝟙 (X' ⊗ X) ⊗ₘ g) ≫ assoc X' X (unitObj B)))) ▷
        (𝟙 Y ⊗ₘ (𝟙 X' ⊗ₘ runit X)) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (k16Gen X' X g).inv :
        (𝟙 Y ×ₘ ((𝟙 (X' ⊗ X) ⊗ₘ g) ≫ assoc X' X (unitObj B))) ⟶ (𝟙 Y ×ₘ (assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g))))) ▷
        (𝟙 Y ⊗ₘ (𝟙 X' ⊗ₘ runit X)) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← hsplit, Iso.hom_inv_id, hid, id_whiskerRight]
  rw [← reassoc_of% DualPair.tensorLeftComp_natural_left, ← hassoc, Iso.hom_inv_id_assoc, reassoc_of% hcan2,
    hom_inv_whiskerRight_assoc]

end Cattrace.MonoidalBicategory
