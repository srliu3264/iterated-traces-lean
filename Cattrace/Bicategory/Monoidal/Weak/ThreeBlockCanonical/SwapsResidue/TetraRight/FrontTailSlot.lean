import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.BraidCancel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FrontTailRight

/-!
# The right tetrahedron T2 of (Σ), region F3: the bottom tail slot against the upper tail cell

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/FrontTailSlot` of the front-tail identity `tetraRight_front_tail` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

On the left side of the front-tail identity (after the landed tail pentagon) the bottom tail slot `openingsResidueBotTailSlot Y Y' Z Z' X X'` is
followed by the cells R0 of `Θ_R(X, X', W, Y')`, `pentagonCell Y' Y Z' Z` under `− ⊗ U_{Ex}`, its tensorator and the naturality of `a•` at
`(U_{Y'}, a_{Y,Z',Z}, U_{Ex})` of the upper tail cell. Together they are ONE pentagon cell, `pentagonCell Y' Y Ez Ex` inverted, behind the two
letters `U_{Y'} ⊗ a_{W,X',X}`, `U_{Y'} ⊗ (a_{Y,Z',Z} ⊗ U_{Ex})`:

* `pseudofunctor_unit_cell_cancel` (any pseudofunctor `F`): if `Q⁻¹ = θ ▷ x' ; φ ◁ η⁻¹` then the `F`-images of `θ`, `η⁻¹` and `Q` (with the
  constraints of `F`) compose to the identity — the pair `π(Y',Y,Z',Z)` under `− ⊗ U_{Ex}`;
* `counit_slide_unit_cell` (plain bicategory): the interchange and mate bookkeeping of the slot;
* `tetraRightFrontTail_botTailSlot_post`: the statement, by K1, K3 (the pair `π(Y',W,X',X)`), K5, K4 (the cells (4c)–(4f) of the slot are
  `pentVar₁ Y' Y Ez Ex` inverted), K2′ and the landed `assocInvNat_hom_mate`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {C D : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]

/-- If `Q⁻¹ = θ ▷ x' ; α ; φ ◁ η⁻¹ ; ρ` in `C`, then under a pseudofunctor `F` the image of `θ` split by the constraint of `F`, the image
of `η⁻¹` between the constraints, the image of `Q` and its splitting compose to the identity of `F k ≫ F x'`. -/
theorem pseudofunctor_unit_cell_cancel (F : Pseudofunctor C D) {a b c : C} {k : a ⟶ b} {φ : a ⟶ c} {x : c ⟶ b} {x' : b ⟶ c}
    (η : 𝟙 c ≅ x ≫ x') (θ : k ≅ φ ≫ x) (Q : φ ≅ k ≫ x')
    (h : Q.inv = θ.hom ▷ x' ≫ (α_ φ x x').hom ≫ φ ◁ η.inv ≫ (ρ_ φ).hom) :
    ((F.map₂ θ.hom ≫ (F.mapComp φ x).hom) ▷ F.map x' ≫ (α_ _ _ _).hom ≫
        F.map φ ◁ ((F.mapComp x x').inv ≫ F.map₂ η.inv ≫ (F.mapId c).hom) ≫ (ρ_ _).hom) ≫
      (F.map₂ Q.hom ≫ (F.mapComp k x').hom) = 𝟙 _ := by
  have hF := congrArg (fun t => (F.mapComp k x').inv ≫ F.map₂ t) h
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc] at hF
  have e : (F.map₂ θ.hom ≫ (F.mapComp φ x).hom) ▷ F.map x' ≫ (α_ _ _ _).hom ≫
      F.map φ ◁ ((F.mapComp x x').inv ≫ F.map₂ η.inv ≫ (F.mapId c).hom) ≫ (ρ_ _).hom =
        (F.mapComp k x').inv ≫ F.map₂ Q.inv := by
    rw [hF]
    simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [e]
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp, Iso.inv_hom_id]

end Generic

section Slot

variable {C : Type u} [Bicategory.{w, v} C] {O₁ O₂ O₃ O₄ O₅ O₆ : C}

/-- The bookkeeping of the slot on abstract cells: `n'` is the mate of `n` (`hn`), `V` is `Pinv` followed by the inverse unit (`hV`), the loop
`e₅ ; e₆` is trivial (`h3`); then the chain is `Pinv` behind `k₁`. -/
theorem counit_slide_unit_cell {aW : O₂ ⟶ O₁} {aW' : O₁ ⟶ O₂} {aV : O₄ ⟶ O₃} {aV' : O₃ ⟶ O₄} {k₁ : O₁ ⟶ O₃} {k₂ : O₂ ⟶ O₄}
    {q : O₃ ⟶ O₅} {t₁ : O₄ ⟶ O₆} {t₂ : O₆ ⟶ O₅} {φE : O₂ ⟶ O₆}
    (εW : aW' ≫ aW ≅ 𝟙 O₁) (ηV : 𝟙 O₄ ≅ aV ≫ aV') (n : aW ≫ k₁ ⟶ k₂ ≫ aV) (n' : k₁ ≫ aV' ≅ aW' ≫ k₂)
    (V : aV ≫ q ⟶ t₁ ≫ t₂) (Pinv : q ⟶ aV' ≫ t₁ ≫ t₂) (e₅ : k₂ ≫ t₁ ⟶ φE) (e₆ : φE ⟶ k₂ ≫ t₁)
    (hn : n'.hom = 𝟙 _ ⊗≫ εW.inv ▷ (k₁ ≫ aV') ⊗≫ aW' ◁ (n ▷ aV') ⊗≫ (aW' ≫ k₂) ◁ ηV.inv ⊗≫ 𝟙 _)
    (hV : V = 𝟙 _ ⊗≫ aV ◁ Pinv ⊗≫ ηV.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _)
    (h3 : e₅ ≫ e₆ = 𝟙 _) :
    (𝟙 _ ⊗≫ εW.inv ▷ (k₁ ≫ q) ⊗≫ aW' ◁ (𝟙 _ ⊗≫ n ▷ q ⊗≫ k₂ ◁ V ⊗≫ e₅ ▷ t₂ : aW ≫ k₁ ≫ q ⟶ φE ≫ t₂) ⊗≫
        (𝟙 _ ⊗≫ aW' ◁ (e₆ ▷ t₂) ⊗≫ n'.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ : aW' ≫ φE ≫ t₂ ⟶ k₁ ≫ aV' ≫ t₁ ≫ t₂) :
      k₁ ≫ q ⟶ k₁ ≫ aV' ≫ t₁ ≫ t₂) = k₁ ◁ Pinv := by
  subst hV
  calc _ = 𝟙 _ ⊗≫ ((𝟙 _ ⊗≫ εW.inv ▷ k₁ ⊗≫ aW' ◁ n ⊗≫ 𝟙 _ : k₁ ⟶ aW' ≫ k₂ ≫ aV) ▷ q ≫ (aW' ≫ k₂ ≫ aV) ◁ Pinv) ⊗≫
          (aW' ≫ k₂) ◁ (ηV.inv ▷ (t₁ ≫ t₂)) ⊗≫ aW' ◁ ((e₅ ≫ e₆) ▷ t₂) ⊗≫ n'.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k₁ ◁ Pinv ≫ (𝟙 _ ⊗≫ εW.inv ▷ k₁ ⊗≫ aW' ◁ n ⊗≫ 𝟙 _ : k₁ ⟶ aW' ≫ k₂ ≫ aV) ▷ (aV' ≫ t₁ ≫ t₂)) ⊗≫
          (aW' ≫ k₂) ◁ (ηV.inv ▷ (t₁ ≫ t₂)) ⊗≫ aW' ◁ ((e₅ ≫ e₆) ▷ t₂) ⊗≫ n'.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ k₁ ◁ Pinv ⊗≫
          (𝟙 _ ⊗≫ εW.inv ▷ (k₁ ≫ aV') ⊗≫ aW' ◁ (n ▷ aV') ⊗≫ (aW' ≫ k₂) ◁ ηV.inv ⊗≫ 𝟙 _ : k₁ ≫ aV' ⟶ aW' ≫ k₂) ▷ (t₁ ≫ t₂) ⊗≫
          aW' ◁ ((e₅ ≫ e₆) ▷ t₂) ⊗≫ n'.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ k₁ ◁ Pinv ⊗≫ n'.hom ▷ (t₁ ≫ t₂) ⊗≫ aW' ◁ (𝟙 (k₂ ≫ t₁) ▷ t₂) ⊗≫ n'.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ := by
        rw [← hn, h3]
    _ = 𝟙 _ ⊗≫ k₁ ◁ Pinv ⊗≫ (n'.hom ≫ n'.inv) ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- `counit_slide_unit_cell` behind a cancelling pair `Pc⁻¹`, `Pc` (`whiskerLeft_counitInv_cell_cancel`): the form in which the slot occurs. -/
theorem counit_slide_unit_cell_whisker {T₀ : C} {p : T₀ ⟶ O₂} {u : T₀ ⟶ O₁}
    {aW : O₂ ⟶ O₁} {aW' : O₁ ⟶ O₂} {aV : O₄ ⟶ O₃} {aV' : O₃ ⟶ O₄} {k₁ : O₁ ⟶ O₃} {k₂ : O₂ ⟶ O₄}
    {q : O₃ ⟶ O₅} {t₁ : O₄ ⟶ O₆} {t₂ : O₆ ⟶ O₅} {φE : O₂ ⟶ O₆}
    (Pc : p ≅ u ≫ aW') (εW : aW' ≫ aW ≅ 𝟙 O₁) (ηV : 𝟙 O₄ ≅ aV ≫ aV') (n : aW ≫ k₁ ⟶ k₂ ≫ aV) (n' : k₁ ≫ aV' ≅ aW' ≫ k₂)
    (V : aV ≫ q ⟶ t₁ ≫ t₂) (Pinv : q ⟶ aV' ≫ t₁ ≫ t₂) (e₅ : k₂ ≫ t₁ ⟶ φE) (e₆ : φE ⟶ k₂ ≫ t₁)
    (hn : n'.hom = 𝟙 _ ⊗≫ εW.inv ▷ (k₁ ≫ aV') ⊗≫ aW' ◁ (n ▷ aV') ⊗≫ (aW' ≫ k₂) ◁ ηV.inv ⊗≫ 𝟙 _)
    (hV : V = 𝟙 _ ⊗≫ aV ◁ Pinv ⊗≫ ηV.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _)
    (h3 : e₅ ≫ e₆ = 𝟙 _) :
    (𝟙 _ ⊗≫ u ◁ (εW.inv ▷ (k₁ ≫ q)) ⊗≫ Pc.inv ▷ (aW ≫ k₁ ≫ q) ⊗≫
        p ◁ (𝟙 _ ⊗≫ n ▷ q ⊗≫ k₂ ◁ V ⊗≫ e₅ ▷ t₂ : aW ≫ k₁ ≫ q ⟶ φE ≫ t₂) ⊗≫ Pc.hom ▷ (φE ≫ t₂) ⊗≫
        u ◁ (𝟙 _ ⊗≫ aW' ◁ (e₆ ▷ t₂) ⊗≫ n'.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ : aW' ≫ φE ≫ t₂ ⟶ k₁ ≫ aV' ≫ t₁ ≫ t₂) ⊗≫ 𝟙 _ :
      u ≫ k₁ ≫ q ⟶ u ≫ k₁ ≫ aV' ≫ t₁ ≫ t₂) = u ◁ (k₁ ◁ Pinv) :=
  Eq.trans (by bicategory) (whiskerLeft_counitInv_cell_cancel Pc εW
    (𝟙 _ ⊗≫ n ▷ q ⊗≫ k₂ ◁ V ⊗≫ e₅ ▷ t₂ : aW ≫ k₁ ≫ q ⟶ φE ≫ t₂)
    (𝟙 _ ⊗≫ aW' ◁ (e₆ ▷ t₂) ⊗≫ n'.inv ▷ (t₁ ≫ t₂) ⊗≫ 𝟙 _ : aW' ≫ φE ≫ t₂ ⟶ k₁ ≫ aV' ≫ t₁ ≫ t₂)
    (Eq.trans (by bicategory) (counit_slide_unit_cell εW ηV n n' V Pinv e₅ e₆ hn hV h3)))

end Slot

-- PIECE INSTANCE
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The bottom tail slot against the upper tail cell.** `openingsResidueBotTailSlot Y Y' Z Z' X X'`, then R0 of `Θ_R(X, X', W, Y')` inverted,
`pentagonCell Y' Y Z' Z` under `− ⊗ U_{Ex}`, the inverse tensorator and the naturality of `a•` at `(U_{Y'}, a_{Y,Z',Z}, U_{Ex})` inverted (the
second to fifth cells of the upper tail cell, without their left whisker `U_{Y'} ⊗ ρ`), is `pentagonCell Y' Y Ez Ex` inverted behind
`U_{Y'} ⊗ a_{W,X',X}` and `U_{Y'} ⊗ (a_{Y,Z',Z} ⊗ U_{Ex})`. -/
theorem tetraRightFrontTail_botTailSlot_post (X X' Y Y' Z Z' : B) :
    (openingsResidueBotTailSlot Y Y' Z Z' X X').hom ⊗≫
        (cyclicShiftPentR0 X X' ((Y ⊗ Z') ⊗ Z) Y').inv ▷ (((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫
        ((𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X) ≫ assocInv Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X)) ◁ ((tensorRightIso₁₁ (pentagonCell Y' Y Z' Z) (X' ⊗ X)).hom ▷ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫
        ((𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X) ≫ assocInv Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X)) ◁
          ((tensorRightComp (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (X' ⊗ X)).inv ▷ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫
        (𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X) ◁
          ((assocInvNat (𝟙 Y') (assoc Y Z' Z) (𝟙 (X' ⊗ X))).inv ▷ ((assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X))) ⊗≫ 𝟙 _ =
      (𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X) ◁ ((𝟙 Y' ⊗ₘ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ◁ (pentagonCell Y' Y (Z' ⊗ Z) (X' ⊗ X)).inv) := by
  have hK2 : (pentagonCell Y' Y Z' Z).inv = (closePhi Y Y' Z Z').hom ▷ assocInv Y' Y (Z' ⊗ Z) ≫ (α_ _ _ _).hom ≫
      (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ◁ (assocUnit Y' Y (Z' ⊗ Z)).inv ≫ (ρ_ _).hom := by
    have h := congrArg Iso.hom (pentagonCell_symm_eq_pentagonInvPair_unit Y' Y Z' Z)
    rw [Iso.symm_hom] at h
    rw [h]
    simp only [closePhi, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have h3 : (((tensorFun B).map₂ (a := (Y' ⊗ ((Y ⊗ Z') ⊗ Z), (X' ⊗ X))) (b := (Y' ⊗ (Y ⊗ (Z' ⊗ Z)), (X' ⊗ X))) ((closePhi Y Y' Z Z').hom ×ₘ 𝟙 (𝟙 (X' ⊗ X))) ≫
          (tensorRightComp (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z)) (X' ⊗ X)).inv) ▷ (assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (α_ _ _ _).hom ≫
        ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)) ◁ ((tensorRightComp (assoc Y' Y (Z' ⊗ Z)) (assocInv Y' Y (Z' ⊗ Z)) (X' ⊗ X)).hom ≫
          (tensorFun B).map₂ (a := ((Y' ⊗ Y) ⊗ (Z' ⊗ Z), (X' ⊗ X))) (b := ((Y' ⊗ Y) ⊗ (Z' ⊗ Z), (X' ⊗ X))) ((assocUnit Y' Y (Z' ⊗ Z)).inv ×ₘ 𝟙 (𝟙 (X' ⊗ X))) ≫
          ((tensorFun B).mapId ((Y' ⊗ Y) ⊗ (Z' ⊗ Z), (X' ⊗ X))).hom) ≫ (ρ_ _).hom) ≫
      ((tensorFun B).map₂ (a := (Y' ⊗ ((Y ⊗ Z') ⊗ Z), (X' ⊗ X))) (b := ((Y' ⊗ Y) ⊗ (Z' ⊗ Z), (X' ⊗ X))) ((pentagonCell Y' Y Z' Z).hom ×ₘ 𝟙 (𝟙 (X' ⊗ X))) ≫
        (tensorRightComp (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (X' ⊗ X)).inv) = 𝟙 _ := by
    have h := pseudofunctor_unit_cell_cancel (tensorRight (X' ⊗ X)) (assocUnit Y' Y (Z' ⊗ Z)) (closePhi Y Y' Z Z') (pentagonCell Y' Y Z' Z) hK2
    simp only [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_hom, Iso.symm_inv] at h
    exact h
  have hV : (pentVar₁ Y' Y (Z' ⊗ Z) (X' ⊗ X)).symm.hom = 𝟙 _ ⊗≫ assoc Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X) ◁ (pentagonCell Y' Y (Z' ⊗ Z) (X' ⊗ X)).inv ⊗≫
      (assocUnit Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X)).inv ▷ ((assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ⊗≫ 𝟙 _ := by
    rw [pentVar₁_eq_unit_pentagonCell]
    simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv]
    bicategory
  have hn : (assocInvNat (𝟙 Y') (assoc Y Z' Z) (𝟙 (X' ⊗ X))).hom = 𝟙 _ ⊗≫
      (assocCounit Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X)).inv ▷ ((𝟙 Y' ⊗ₘ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ≫ assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ⊗≫
      assocInv Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X) ◁ ((assocNat (𝟙 Y') (assoc Y Z' Z) (𝟙 (X' ⊗ X))).inv ▷ assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ⊗≫
      (assocInv Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X) ≫ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ⊗ₘ 𝟙 (X' ⊗ X))) ◁ (assocUnit Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X)).inv ⊗≫ 𝟙 _ := by
    rw [assocInvNat_hom_mate]; bicategory
  refine Eq.trans ?_ (counit_slide_unit_cell_whisker (pentagonCell Y' ((Y ⊗ Z') ⊗ Z) X' X) (assocCounit Y' ((Y ⊗ Z') ⊗ Z) (X' ⊗ X))
    (assocUnit Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X)) (assocNat (𝟙 Y') (assoc Y Z' Z) (𝟙 (X' ⊗ X))).inv (assocInvNat (𝟙 Y') (assoc Y Z' Z) (𝟙 (X' ⊗ X)))
    (pentVar₁ Y' Y (Z' ⊗ Z) (X' ⊗ X)).symm.hom (pentagonCell Y' Y (Z' ⊗ Z) (X' ⊗ X)).inv _ _ hn hV h3)
  rw [cyclicShiftPentR0_eq_pentagonCell_symm, ← pentShiftRight_units_eq_pentVar₁_symm]
  simp only [openingsResidueBotTailSlot, pentagonInvPair_eq_counit_pentagonCell, tensorRightIso₁₁, whiskerRightEquivCounit,
    whiskerLeftEquivCounit, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv]
  bicategory

end Cattrace.BraidedMonoidalBicategory
