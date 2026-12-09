import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TwoHoleTransport

/-! The box-tail hexagon of the slide's crossing (36Blk331's split piece): proof module. The statement
`slideCrossNat_box_tail_hex` is the frozen one (`HandoffBoxTailHex_frozen_7bb85371.lean`, byte-identical). -/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

omit [SymmetricMonoidalBicategory B] in
/-- **From the two-mover modification to the hexagon of pastings**: a modification `h` from the pasting of the swap `g_s`
of two movers before a word with the pass `σ_P'` of the second, to the pass `σ_P` of the first pasted with the swap `g_t`
after the word, along the passes `θ`, `θ'` of the other mover, gives the hexagon in the form of `squarePaste`s. -/
theorem hsNatBT_squarePaste_of_isModif {A A₁ A₁' A₂ D D₁ D₁' D₂ : B} {a : A ⟶ A₁} {b : A₁ ⟶ A₂} {b' : A ⟶ A₁'} {a' : A₁' ⟶ A₂}
    {W : A ⟶ D} {W₁ : A₁ ⟶ D₁} {W₁' : A₁' ⟶ D₁'} {W₂ : A₂ ⟶ D₂} {Ph : D ⟶ D₁} {eh : D₁ ⟶ D₂} {eh' : D ⟶ D₁'} {Ph' : D₁' ⟶ D₂}
    {σP : a ≫ W₁ ≅ W ≫ Ph} {θ : b ≫ W₂ ≅ W₁ ≫ eh} {θ' : b' ≫ W₁' ≅ W ≫ eh'} {σP' : a' ≫ W₂ ≅ W₁' ≫ Ph'}
    (gs : b' ≫ a' ≅ a ≫ b) (gt : eh' ≫ Ph' ≅ Ph ≫ eh)
    (h : IsModif (compNat gs.symm σP') (compNat σP gt.symm) θ.hom θ'.hom) :
    whiskerRightIso gs W₂ ≪≫ squarePaste σP θ = squarePaste θ' σP' ≪≫ whiskerLeftIso W gt := by
  have H := h
  unfold IsModif at H
  simp only [compNat_hom, Iso.symm_hom, Category.assoc] at H
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc]
  rw [← cancel_mono (W ◁ gt.inv ≫ (α_ W eh' Ph').inv)]
  simp only [Category.assoc]
  rw [H]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The source and target objects of the two-hole crossing word of the slide: strands `y₁ y₂`, the inner hole (the box's
strand `Z`), the outer hole (the tail `T`). -/
abbrev hsNatBT_src (y₁ y₂ : B) : Obj (Option (Option B)) :=
  .tensor (.atom (some (some y₁))) (.tensor (.atom (some (some y₂))) (.tensor (.atom (some none)) (.atom none)))
abbrev hsNatBT_tgt (y₁ y₂ : B) : Obj (Option (Option B)) :=
  .tensor (.atom (some none)) (.tensor (.atom (some (some y₁))) (.tensor (.atom (some (some y₂))) (.atom none)))
abbrev hsNatBT_yy (y₁ y₂ : B) : Obj (Option (Option B)) := .tensor (.atom (some (some y₁))) (.atom (some (some y₂)))
abbrev hsNatBT_holeI : Obj (Option (Option B)) := .atom (some none)
abbrev hsNatBT_holeO : Obj (Option (Option B)) := .atom none

/-- The two-hole crossing word of the slide (`slideCrossW` with the box's strand and the tail as the two holes). -/
abbrev hsNatBT_crossW (y₁ y₂ : B) : Word (hsNatBT_src y₁ y₂) (hsNatBT_tgt y₁ y₂) :=
  Word.comp (Word.comp (Word.comp
      (Word.assocInv (.atom (some (some y₁))) (.atom (some (some y₂))) (.tensor hsNatBT_holeI hsNatBT_holeO))
      (Word.assocInv (hsNatBT_yy y₁ y₂) hsNatBT_holeI hsNatBT_holeO))
    (Word.whiskerR (Word.braid (hsNatBT_yy y₁ y₂) hsNatBT_holeI) hsNatBT_holeO))
    (Word.comp (Word.assoc hsNatBT_holeI (hsNatBT_yy y₁ y₂) hsNatBT_holeO)
      (Word.whiskerL hsNatBT_holeI (Word.assoc (.atom (some (some y₁))) (.atom (some (some y₂))) hsNatBT_holeO)))

/-- The inner transport along the crossing word is the slide's crossing square of the box (tail idle). -/
theorem hsNatBT_transportI (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) (T : B) :
    Word.transportI P (Obj.atom T) (hsNatBT_crossW y₁ y₂) = slideCrossNat y₁ y₂ P (𝟙 T) := rfl

/-- The outer transport along the crossing word is the slide's crossing square of the tail event (box idle). -/
theorem hsNatBT_transportO (y₁ y₂ : B) (Z : B) {T T' : B} (e : T ⟶ T') :
    Word.transportO (σ := Obj.atom T) (σ' := Obj.atom T') e Z (hsNatBT_crossW y₁ y₂) = slideCrossNat y₁ y₂ (𝟙 Z) e := rfl

/-- `Obj.swap₂` before the crossing is the inverse of the interchange of the box with the tail event under the pair
(`BoxCross.swap₂_eq` with trivial merges). -/
theorem hsNatBT_swap₂_src (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T T' : B} (e : T ⟶ T') :
    Obj.swap₂ (σ := Obj.atom T) (σ' := Obj.atom T') P e (hsNatBT_src y₁ y₂) =
      (tlComp₂₂ y₁ (tlComp₂₂ y₂ (blockInterchange P e))).symm := by
  show tlComp₂₂ y₁ (tlComp₂₂ y₂ (postNat (tensorFun B) (Iso.prod (idNat P)
      (whiskerRightIso (Iso.refl (𝟙 T)) e ≪≫ (λ_ e ≪≫ (ρ_ e).symm) ≪≫ whiskerLeftIso e (Iso.refl (𝟙 T')).symm) :
        (P ×ₘ 𝟙 T) ≫ (𝟙 Z ×ₘ e) ≅ (𝟙 Z ×ₘ e) ≫ (P ×ₘ 𝟙 T')))) = _
  have h₀ : (whiskerRightIso (Iso.refl (𝟙 T)) e ≪≫ (λ_ e ≪≫ (ρ_ e).symm) ≪≫ whiskerLeftIso e (Iso.refl (𝟙 T')).symm) =
      unitSwapIso (Iso.refl (𝟙 T)) (Iso.refl (𝟙 T')) e := by
    rw [Iso.trans_assoc]; rfl
  rw [h₀, postNat_idNat_unitSwapIso, map₂Iso_prod_refl, map₂Iso_prod_refl, Iso.refl_symm, whiskerRightIso_refl',
    whiskerLeftIso_refl', Iso.refl_trans, Iso.trans_refl, tlComp₂₂_symm, tlComp₂₂_symm]

/-- `Obj.swap₂` after the crossing is the inverse of the swap of the two letters `P ⊗ (U ⊗ (U ⊗ U_T))`, `U_Z ⊗ (U ⊗ (U ⊗ e))`. -/
theorem hsNatBT_swap₂_tgt (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T T' : B} (e : T ⟶ T') :
    Obj.swap₂ (σ := Obj.atom T) (σ' := Obj.atom T') P e (hsNatBT_tgt y₁ y₂) =
      (postNat (tensorFun B) (Iso.prod (λ_ P ≪≫ (ρ_ P).symm)
            (postNat (tensorFun B) (Iso.prod (idNat (𝟙 y₁))
              (postNat (tensorFun B) (Iso.prod (idNat (𝟙 y₂)) (idNat e)))))) :
            (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≫ (P ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T'))) ≅
              (P ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T))) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e)))).symm := by
  show postNat (tensorFun B) (Iso.prod (idNat P) (tlComp₂₂ y₁ (tlComp₂₂ y₂
      (whiskerRightIso (Iso.refl (𝟙 T)) e ≪≫ (λ_ e ≪≫ (ρ_ e).symm) ≪≫ whiskerLeftIso e (Iso.refl (𝟙 T')).symm))) :
      (P ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T))) ≫ (𝟙 Z ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≅
        (𝟙 Z ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≫ (P ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T')))) = _
  rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat]
  ext
  simp only [postNat, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv, Iso.prod_hom, Iso.prod_inv, idNat_hom,
    idNat_inv, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]

/-- The box `P` on the strand `Z` and a tail event `e : T ⟶ T'` pass the slide's crossing `slideCrossW y₁ y₂ Z` in either
order: the two pastings of `slideCrossNat` agree up to the interchange of the two letters before (`blockInterchange P e`
under the pair) and after the crossing (the swap of `P ⊗ (U ⊗ (U ⊗ U_T))` with `U_Z ⊗ (U ⊗ (U ⊗ e))`). -/
theorem slideCrossNat_box_tail_hex (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T T' : B} (e : T ⟶ T') :
    whiskerRightIso (tlComp₂₂ y₁ (tlComp₂₂ y₂ (blockInterchange P e))) (slideCrossW y₁ y₂ Z T') ≪≫
        squarePaste (slideCrossNat y₁ y₂ P (𝟙 T)) (slideCrossNat y₁ y₂ (𝟙 Z) e) =
      squarePaste (slideCrossNat y₁ y₂ (𝟙 Z) e) (slideCrossNat y₁ y₂ P (𝟙 T')) ≪≫
        whiskerLeftIso (slideCrossW y₁ y₂ Z T)
          (postNat (tensorFun B) (Iso.prod (λ_ P ≪≫ (ρ_ P).symm)
            (postNat (tensorFun B) (Iso.prod (idNat (𝟙 y₁))
              (postNat (tensorFun B) (Iso.prod (idNat (𝟙 y₂)) (idNat e)))))) :
            (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≫ (P ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T'))) ≅
              (P ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T))) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e)))) := by
  have H := transport₂_hex (σ := Obj.atom T) (σ' := Obj.atom T') P e (hsNatBT_crossW y₁ y₂)
  rw [hsNatBT_transportI, hsNatBT_transportI, hsNatBT_transportO, hsNatBT_swap₂_src, hsNatBT_swap₂_tgt] at H
  exact hsNatBT_squarePaste_of_isModif _ _ H

end Cattrace.BraidedMonoidalBicategory
