import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

/-!
# S2 toolkit (9): `k11Gen` and `k12Gen` at a composite box

The two remaining S2 decompositions of `lem_three_block_openings_sort_bot` (the first two are `BoxMoveGenericCells.k9Gen_comp`,
`k10Gen_comp`): the cells `k11Gen` (`a` past the box with the unit constraint `tensorIdRight`) and `k12Gen` (`a•` past the box) at a
composite box `g₁ ⊙ g₂` as the pastings of the cells at the factors. Beyond `AssocSlotComp.assocNat_comp_id_id_hom` and
`AssocInvSlotCompFirst.assocInvNat_comp_id_id`, the unit constraint `tensorIdRight f A' A : f ⊗ (U_{A'} ⊗ U_A) ≅ f ⊗ U_{A'⊗A}` at the
composite must be carried to the factors: `tensorIdRight_inv_split` is the identity of `⊗`-coherence that does it (the tensorators of
the two bracketings against `mapId` and the unit axiom `map₂_left_unitor` of `⊗`, the unit components `λ_ (𝟙 A')` of the slot).
Generic over `MonoidalBicategoryStruct`. G4 hand SB (text protocol for G2), 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The unit constraint at a composite box, split to the factors: `(tensorIdRight (g₁ ⊙ g₂) A' A)⁻¹ : (g₁ ⊙ g₂) ⊗ U_{A'⊗A} ⟶ (g₁ ⊙ g₂) ⊗ (U_{A'} ⊗ U_A)`
equals the box split by `tensorRightComp g₁ g₂ (A' ⊗ A)`, the constraints at the factors, and the merge by the tensorator of `⊗` at
`(g₁, U_{A'} ⊗ U_A), (g₂, U_{A'} ⊗ U_A)` with the identity slot's `tensorRightComp (𝟙 A') (𝟙 A') A` and `λ_ (𝟙 A')` (the target constraint of
`assocNat_comp_id_id_hom`). Pure `⊗`-pseudofunctor coherence: the unit axiom `map₂_left_unitor` and the naturality of `λ_`. -/
theorem tensorIdRight_inv_split (A' A : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) :
    (tensorRightComp g₁ g₂ (A' ⊗ A)).inv ≫ (tensorIdRight g₁ A' A).inv ▷ (g₂ ⊗ₘ 𝟙 (A' ⊗ A)) ≫
        (g₁ ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)) ◁ (tensorIdRight g₂ A' A).inv ≫
        ((tensorFun B).mapComp (g₁ ×ₘ (𝟙 A' ⊗ₘ 𝟙 A)) (g₂ ×ₘ (𝟙 A' ⊗ₘ 𝟙 A))).inv ≫
        (tensorFun B).map₂ (𝟙 (g₁ ≫ g₂) ×ₘ ((tensorRightComp (𝟙 A') (𝟙 A') A).hom ≫
          (tensorFun B).map₂ ((λ_ (𝟙 A')).hom ×ₘ 𝟙 (𝟙 A)))) =
      (tensorIdRight (g₁ ≫ g₂) A' A).inv := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  have u : ((tensorFun B).mapComp (𝟙 A' ×ₘ 𝟙 A) (𝟙 A' ×ₘ 𝟙 A)).inv ≫
      (tensorFun B).map₂ ((λ_ (𝟙 A')).hom ×ₘ (λ_ (𝟙 A)).hom) =
        ((tensorFun B).mapId (A', A)).hom ▷ (𝟙 A' ⊗ₘ 𝟙 A) ≫ (λ_ (𝟙 A' ⊗ₘ 𝟙 A)).hom := by
    have e : ((λ_ (𝟙 A')).hom ×ₘ (λ_ (𝟙 A)).hom : (𝟙 A' ×ₘ 𝟙 A) ≫ (𝟙 A' ×ₘ 𝟙 A) ⟶ 𝟙 A' ×ₘ 𝟙 A) =
        (λ_ (𝟙 (A', A))).hom := Prod.ext (by simp) (by simp)
    have h := (tensorFun B).map₂_left_unitor (𝟙 (A', A))
    rw [e]
    erw [h]
    simp
  simp only [tensorRightComp, tensorIdRight, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    Category.assoc]
  simp only [c1, c2, Category.assoc, Iso.hom_inv_id_assoc]
  have e2 : (tensorFun B).map₂ ((𝟙 (𝟙 A' ≫ 𝟙 A') ×ₘ (λ_ (𝟙 A)).hom :
        (𝟙 A' ≫ 𝟙 A') ×ₘ (𝟙 A ≫ 𝟙 A) ⟶ (𝟙 A' ≫ 𝟙 A') ×ₘ 𝟙 A)) ≫
      (tensorFun B).map₂ (((λ_ (𝟙 A')).hom ×ₘ 𝟙 (𝟙 A) : (𝟙 A' ≫ 𝟙 A') ×ₘ 𝟙 A ⟶ 𝟙 A' ×ₘ 𝟙 A)) =
        (tensorFun B).map₂ (((λ_ (𝟙 A')).hom ×ₘ (λ_ (𝟙 A)).hom :
          (𝟙 A' ≫ 𝟙 A') ×ₘ (𝟙 A ≫ 𝟙 A) ⟶ 𝟙 A' ×ₘ 𝟙 A)) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [e2, u]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  apply Prod.ext
  · simp
  · simp
    rw [whisker_exchange_assoc]
    simp only [rightUnitor_inv_naturality_assoc, leftUnitor_naturality]
    rw [← unitors_inv_equal]
    simp

/-- The inner cell of `k11Gen` at a composite: with `θ f := assoc X A' A ◁ (tensorIdRight f A' A)⁻¹ ≫ (assocNat f (𝟙 A') (𝟙 A))⁻¹`
(the cell `k11Gen` lifts into the slot), `θ (g₁ ⊙ g₂)` is the pasting of `θ g₁`, `θ g₂` with the box split in front by
`tensorRightComp g₁ g₂ (A' ⊗ A)` and merged behind by `tensorRightComp (g₁ ⊗ U_{A'}) (g₂ ⊗ U_{A'}) A` and `tensorRightComp g₁ g₂ A'`:
`assocNat_comp_id_id_hom` inverted, the unit constraints carried to the factors by `tensorIdRight_inv_split`, `whisker_exchange`. -/
theorem k11_inner_comp (A' A : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) :
    assoc X A' A ◁ (tensorIdRight (g₁ ≫ g₂) A' A).inv ≫ (assocNat (g₁ ≫ g₂) (𝟙 A') (𝟙 A)).inv =
      assoc X A' A ◁ (tensorRightComp g₁ g₂ (A' ⊗ A)).inv ≫ (α_ _ _ _).inv ≫
        (assoc X A' A ◁ (tensorIdRight g₁ A' A).inv ≫ (assocNat g₁ (𝟙 A') (𝟙 A)).inv) ▷ (g₂ ⊗ₘ 𝟙 (A' ⊗ A)) ≫
        (α_ _ _ _).hom ≫
        ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ◁ (assoc Y A' A ◁ (tensorIdRight g₂ A' A).inv ≫ (assocNat g₂ (𝟙 A') (𝟙 A)).inv) ≫
        (α_ _ _ _).inv ≫
        ((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).hom ≫
          (tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A))) ▷ assoc Z A' A := by
  have hc : (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A) :
        ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A)) ≫
      (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A) :
        ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A ⟶ ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp]
    have e : ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A) :
          ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A) ≫
        ((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A) :
          ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A ⟶ ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A) = 𝟙 _ :=
      Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id]
  have hcw : (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A) :
        ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A)) ▷ assoc Z A' A ≫
      (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A) :
        ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A ⟶ ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A)) ▷ assoc Z A' A = 𝟙 _ := by
    rw [← comp_whiskerRight, hc, id_whiskerRight]
  rw [Iso.comp_inv_eq, assocNat_comp_id_id_hom]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, reassoc_of% hcw, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc]
  simp only [inv_hom_whiskerRight_assoc]
  rw [whisker_assoc, comp_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp]
  rw [tensorIdRight_inv_split]

/-- **S2 for (k11) at a composite box**: `k11Gen A' A (g₁ ⊙ g₂) W` is the pasting of `k11Gen A' A g₁ W` and `k11Gen A' A g₂ W`, the box
`(g₁ ⊙ g₂) ⊗ U_{A'⊗A}` split in front (the slot lift of `tensorRightComp g₁ g₂ (A' ⊗ A)`, then `tensorRightComp (g₁ ⊗ U_{A'⊗A}) (g₂ ⊗ U_{A'⊗A}) W`)
and the box `((g₁ ⊙ g₂) ⊗ U_{A'}) ⊗ U_A` merged behind (`tensorRightComp` at the three nestings). By `k11_inner_comp` and
`tensorRight_slot_pasting`. -/
theorem k11Gen_comp (A' A : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k11Gen A' A (g₁ ≫ g₂) W).hom =
      (assoc X A' A ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorRightComp g₁ g₂ (A' ⊗ A)).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (assoc X A' A ⊗ₘ 𝟙 W) ◁
          (tensorRightComp (g₁ ⊗ₘ 𝟙 (A' ⊗ A)) (g₂ ⊗ₘ 𝟙 (A' ⊗ A)) W).inv ≫
        (α_ _ _ _).inv ≫ (k11Gen A' A g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 (A' ⊗ A)) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (k11Gen A' A g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (tensorRightComp ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) W).hom ▷ (assoc Z A' A ⊗ₘ 𝟙 W) ≫
        (tensorFun B).map₂ (((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).hom ≫
          (tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A))) ×ₘ 𝟙 (𝟙 W)) ▷
          (assoc Z A' A ⊗ₘ 𝟙 W) := by
  have P := tensorRight_slot_pasting (assoc X A' A) (assoc Y A' A) (assoc Z A' A) (g₁ ⊗ₘ 𝟙 (A' ⊗ A))
    (g₂ ⊗ₘ 𝟙 (A' ⊗ A)) ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) (tensorRightComp g₁ g₂ (A' ⊗ A)).inv
    ((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).hom ≫
      (tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A)))
    (assoc X A' A ◁ (tensorIdRight g₁ A' A).inv ≫ (assocNat g₁ (𝟙 A') (𝟙 A)).inv)
    (assoc Y A' A ◁ (tensorIdRight g₂ A' A).inv ≫ (assocNat g₂ (𝟙 A') (𝟙 A)).inv) W
  simp only [k11Gen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [k11_inner_comp]
  simpa only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] using P

/-- The naturality of `a•` in the 2-cell `tensorRightComp g₁ g₂ A'` of its first slot: `a•_{((g₁ ⊙ g₂) ⊗ U_{A'}, U_A, U_W)}` against
`a•_{((g₁ ⊗ U_{A'}) ⊙ (g₂ ⊗ U_{A'}), U_A, U_W)}` (`StrongTrans.naturality_naturality` of `(assocEquiv B).inv`). -/
theorem assocInvNat_tensorRightComp_slot (A' A : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 W)) ▷ assocInv (Z ⊗ A') A W ≫
        (assocInvNat ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') (𝟙 A) (𝟙 W)).hom =
      (assocInvNat ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) (𝟙 A) (𝟙 W)).hom ≫
        assocInv (X ⊗ A') A W ◁
          (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W)) := by
  have h := (assocEquiv B).inv.naturality_naturality (a := (X ⊗ A', A, W)) (b := (Z ⊗ A', A, W))
    (f := ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ×ₘ 𝟙 W)) (g := ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ×ₘ 𝟙 W))
    ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A ×ₘ 𝟙 W))
  have e1 : (assocTarget B (tensorFun B)).map₂ (((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A ×ₘ 𝟙 W) :
        ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ×ₘ 𝟙 W) ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ×ₘ 𝟙 W))) =
      (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 W) :
        ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W))) := by
    show (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A ×ₘ 𝟙 W)) :
        ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W))) = _
    rw [PrelaxFunctor.map₂_id]
  rw [e1] at h
  exact h

/-- **S2 for (k12) at a composite box**: `k12Gen A' A (g₁ ⊙ g₂) W` is the pasting of `k12Gen A' A g₁ W` and `k12Gen A' A g₂ W`, the box
`(((g₁ ⊙ g₂) ⊗ U_{A'}) ⊗ U_A) ⊗ U_W` split in front (`tensorRightComp` at the three nestings) and the box `((g₁ ⊙ g₂) ⊗ U_{A'}) ⊗ U_{A⊗W}` merged
behind (`tensorRightComp (g₁ ⊗ U_{A'}) (g₂ ⊗ U_{A'}) (A ⊗ W)` then `tensorRightComp g₁ g₂ A'` in the slot). By
`assocInvNat_tensorRightComp_slot` (the composite in the first slot is `(g₁ ⊗ U_{A'}) ⊙ (g₂ ⊗ U_{A'})` up to the tensorator),
`assocInvNat_comp_id_id`, `tensorIdRight_inv_split` and `whisker_exchange`. -/
theorem k12Gen_comp (A' A : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k12Gen A' A (g₁ ≫ g₂) W).hom =
      assocInv (X ⊗ A') A W ◁
          ((tensorFun B).map₂ ((tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorFun B).map₂ ((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).inv ×ₘ 𝟙 (𝟙 W)) ≫
            (tensorRightComp ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) W).inv) ≫
        (α_ _ _ _).inv ≫ (k12Gen A' A g₁ W).hom ▷ (((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k12Gen A' A g₂ W).hom ≫ (α_ _ _ _).inv ≫
        ((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') (A ⊗ W)).hom ≫
          (tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 (A ⊗ W)))) ▷ assocInv (Z ⊗ A') A W := by
  -- the two tensorator cancellations in the slot of `assocInv ◁ (−)`
  have hc1 : assocInv (X ⊗ A') A W ◁ (tensorFun B).map₂ (((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).hom ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W ⟶ (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) ≫
      assocInv (X ⊗ A') A W ◁ (tensorFun B).map₂ (((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).inv ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
    have e : ((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).hom ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W ⟶ (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W) ≫
        ((tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') A).inv ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ×ₘ 𝟙 W) = 𝟙 _ :=
      Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id]
  have hc2 : assocInv (X ⊗ A') A W ◁
        (tensorFun B).map₂ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) ≫
      assocInv (X ⊗ A') A W ◁
        (tensorFun B).map₂ (((tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
    have e : ((tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W) ≫
        ((tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W) :
          (((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ×ₘ 𝟙 W ⟶ (((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ×ₘ 𝟙 W) = 𝟙 _ := by
      refine Prod.ext ?_ (by simp)
      show (tensorFun B).map₂ _ ≫ (tensorFun B).map₂ _ = 𝟙 _
      rw [← PrelaxFunctor.map₂_comp]
      have e' : ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A) :
            ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A) ≫
          ((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A) :
            ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ 𝟙 A ⟶ ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ 𝟙 A) = 𝟙 _ :=
        Prod.ext (by simp) (by simp)
      rw [e', PrelaxFunctor.map₂_id]
    rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id]
  have hFF : (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 W) :
        ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶ ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv (Z ⊗ A') A W ≫
      (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 W) :
        ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv (Z ⊗ A') A W =
      𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
    have e : ((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 W) :
          ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶ ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W)) ≫
        ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 W) :
          ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶ ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W)) = 𝟙 _ :=
      Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, id_whiskerRight]
  have hh : (assocInvNat ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') (𝟙 A) (𝟙 W)).hom =
      (tensorFun B).map₂ (((tensorRightComp g₁ g₂ A').inv ×ₘ 𝟙 (𝟙 A ⊗ₘ 𝟙 W) :
        ((g₁ ≫ g₂) ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶ ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W))) ▷ assocInv (Z ⊗ A') A W ≫
        (assocInvNat ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) (𝟙 A) (𝟙 W)).hom ≫
        assocInv (X ⊗ A') A W ◁
          (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorRightComp g₁ g₂ A').hom ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W)) := by
    rw [← assocInvNat_tensorRightComp_slot, ← Category.assoc, hFF, Category.id_comp]
  simp only [k12Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  rw [Iso.inv_comp_eq, hh, assocInvNat_comp_id_id]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, reassoc_of% hc2, reassoc_of% hc1,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [← whiskerRight_comp_assoc, whisker_exchange_assoc]
  simp only [whiskerLeft_hom_inv_assoc]
  have wa : ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ◁ ((tensorIdRight (g₂ ⊗ₘ 𝟙 A') A W).hom ▷ assocInv (Z ⊗ A') A W) =
      (α_ _ _ _).inv ≫ (((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ◁ (tensorIdRight (g₂ ⊗ₘ 𝟙 A') A W).hom) ▷
        assocInv (Z ⊗ A') A W ≫ (α_ _ _ _).hom := by
    rw [whisker_assoc]; simp
  rw [whiskerRight_comp, wa]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
  congr 1
  -- the ⊗-identity: the unit constraints at the factors against the one at the composite
  have q : (tensorFun B).map₂ (((λ_ (𝟙 A)).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 A ×ₘ 𝟙 W ⟶ (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W)) ≫
      (tensorRightComp (𝟙 A) (𝟙 A) W).inv ≫ (tensorRightComp (𝟙 A) (𝟙 A) W).hom ≫
      (tensorFun B).map₂ (((λ_ (𝟙 A)).hom ×ₘ 𝟙 (𝟙 W) : (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W ⟶ 𝟙 A ×ₘ 𝟙 W)) = 𝟙 _ := by
    rw [Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
    have e : ((λ_ (𝟙 A)).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 A ×ₘ 𝟙 W ⟶ (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W) ≫
        ((λ_ (𝟙 A)).hom ×ₘ 𝟙 (𝟙 W) : (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W ⟶ 𝟙 A ×ₘ 𝟙 W) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id]
  have hCT : (tensorFun B).map₂ ((𝟙 ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ
          ((tensorFun B).map₂ (((λ_ (𝟙 A)).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 A ×ₘ 𝟙 W ⟶ (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W)) ≫
            (tensorRightComp (𝟙 A) (𝟙 A) W).inv) :
          ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶
            ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ ((𝟙 A ⊗ₘ 𝟙 W) ≫ (𝟙 A ⊗ₘ 𝟙 W)))) ≫
      (tensorFun B).map₂ ((𝟙 ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ ((tensorRightComp (𝟙 A) (𝟙 A) W).hom ≫
          (tensorFun B).map₂ (((λ_ (𝟙 A)).hom ×ₘ 𝟙 (𝟙 W) : (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W ⟶ 𝟙 A ×ₘ 𝟙 W))) :
          ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ ((𝟙 A ⊗ₘ 𝟙 W) ≫ (𝟙 A ⊗ₘ 𝟙 W)) ⟶
            ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W))) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp]
    have e : (𝟙 ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ
          ((tensorFun B).map₂ (((λ_ (𝟙 A)).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 A ×ₘ 𝟙 W ⟶ (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W)) ≫
            (tensorRightComp (𝟙 A) (𝟙 A) W).inv) :
          ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶
            ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ ((𝟙 A ⊗ₘ 𝟙 W) ≫ (𝟙 A ⊗ₘ 𝟙 W))) ≫
        (𝟙 ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ ((tensorRightComp (𝟙 A) (𝟙 A) W).hom ≫
          (tensorFun B).map₂ (((λ_ (𝟙 A)).hom ×ₘ 𝟙 (𝟙 W) : (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W ⟶ 𝟙 A ×ₘ 𝟙 W))) :
          ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ ((𝟙 A ⊗ₘ 𝟙 W) ≫ (𝟙 A ⊗ₘ 𝟙 W)) ⟶
            ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W)) = 𝟙 _ := by
      refine Prod.ext (by simp) ?_
      simpa using q
    rw [e, PrelaxFunctor.map₂_id]
  have S := tensorIdRight_inv_split A W (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A')
  have M : (tensorFun B).map₂ ((𝟙 ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ
          ((tensorFun B).map₂ (((λ_ (𝟙 A)).inv ×ₘ 𝟙 (𝟙 W) : 𝟙 A ×ₘ 𝟙 W ⟶ (𝟙 A ≫ 𝟙 A) ×ₘ 𝟙 W)) ≫
            (tensorRightComp (𝟙 A) (𝟙 A) W).inv) :
          ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ (𝟙 A ⊗ₘ 𝟙 W) ⟶
            ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) ×ₘ ((𝟙 A ⊗ₘ 𝟙 W) ≫ (𝟙 A ⊗ₘ 𝟙 W)))) ≫
      ((tensorFun B).mapComp ((g₁ ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W)) ((g₂ ⊗ₘ 𝟙 A') ×ₘ (𝟙 A ⊗ₘ 𝟙 W))).hom ≫
      ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (tensorIdRight (g₂ ⊗ₘ 𝟙 A') A W).hom ≫
      (tensorIdRight (g₁ ⊗ₘ 𝟙 A') A W).hom ▷ ((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ≫
      (tensorRightComp (g₁ ⊗ₘ 𝟙 A') (g₂ ⊗ₘ 𝟙 A') (A ⊗ W)).hom =
      (tensorIdRight ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) A W).hom := by
    rw [← cancel_mono (tensorIdRight ((g₁ ⊗ₘ 𝟙 A') ≫ (g₂ ⊗ₘ 𝟙 A')) A W).inv, Iso.hom_inv_id, ← S]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc]
    exact hCT
  rw [← whisker_exchange_assoc, reassoc_of% M]
  simp only [tensorIdRight, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
