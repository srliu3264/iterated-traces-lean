import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ5

/-! # `XiCoreL_S1Transport.ShapeZ6`: the Z shape (piece A), part 6 — the second column (`a•(u, Z, W⊗T)`) at the idle cells

`𝕋`'s `a•_{(F, eZ, U_W ⊗ eT)}` and `𝔼`'s unit-removal square of `a•(u,Z,W⊗T)` at `(eZ, eT)` are the identity-parameter squares of
`sinkRegroup F Z (W ⊗ T)`'s core (ShapeW1's `xcLS1_tw_core`) conjugated by the unit constraints `eZ ⊗ (U_W ⊗ eT) ≅ U_Z ⊗ U_{W⊗T}`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Col₂
variable (W : B) {Z T : Obj B} {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ι'' : 𝟙 W ⊗ₘ eT ≅ 𝟙 (W ⊗ T.eval))

/-- The unit constraint of the bundle with the rest, `eZ ⊗ (U_W ⊗ eT) ≅ U_Z ⊗ U_{W⊗T}` (the first factor of `xcLS1_tιTens ιZ ι''`). -/
abbrev xcLS1_tz_κ₂ : eZ ⊗ₘ (𝟙 W ⊗ₘ eT) ≅ 𝟙 Z.eval ⊗ₘ 𝟙 (W ⊗ T.eval) := (tensorFun B).map₂Iso (Iso.prod ιZ ι'')
/-- The same after `a•`: `(F ⊗ eZ) ⊗ (U_W ⊗ eT) ≅ (F ⊗ U_Z) ⊗ U_{W⊗T}`. -/
abbrev xcLS1_tz_κ₂' : (F ⊗ₘ eZ) ⊗ₘ (𝟙 W ⊗ₘ eT) ≅ (F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 (W ⊗ T.eval) :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ιZ)) ι'')

/-- `𝕋`'s `a•_{(F, eZ, U_W ⊗ eT)}` is `a•_{(F, U_Z, U_{W⊗T})}` conjugated by the unit constraints. -/
theorem xcLS1_tz_t₂conj :
    assocInvNat F eZ (𝟙 W ⊗ₘ eT) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) (xcLS1_tz_κ₂ W ιZ ι''))) _ ≪≫
        assocInvNat F (𝟙 Z.eval) (𝟙 (W ⊗ T.eval)) ≪≫ whiskerLeftIso _ (xcLS1_tz_κ₂' W F ιZ ι'').symm := by
  have h := assocInvNat_natural (𝟙 F) ιZ.hom ι''.hom
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, xcLS1_tz_κ₂, xcLS1_tz_κ₂',
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [reassoc_of% h, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
  have e : ((tensorFun B).map₂ (𝟙 F ×ₘ ιZ.hom) ×ₘ ι''.hom) ≫ ((tensorFun B).map₂ (𝟙 F ×ₘ ιZ.inv) ×ₘ ι''.inv) =
      𝟙 ((F ⊗ₘ eZ) ×ₘ (𝟙 W ⊗ₘ eT)) := by
    refine Prod.ext ?_ ?_
    · show (tensorFun B).map₂ (𝟙 F ×ₘ ιZ.hom) ≫ (tensorFun B).map₂ (𝟙 F ×ₘ ιZ.inv) = 𝟙 (F ⊗ₘ eZ)
      rw [← PrelaxFunctor.map₂_comp]
      have e' : (𝟙 F ×ₘ ιZ.hom) ≫ (𝟙 F ×ₘ ιZ.inv) = 𝟙 (F ×ₘ eZ) := Prod.ext (by simp) (by simp)
      rw [e', PrelaxFunctor.map₂_id]
    · show ι''.hom ≫ ι''.inv = 𝟙 (𝟙 W ⊗ₘ eT)
      rw [Iso.hom_inv_id]
  rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- The tensorator with the right unit, `Word.eraseTensR`, is natural in its outer factors. -/
theorem xcLS1_tz_eraseTensR_nat {X Y Z' V V' : B} {a a' : X ⟶ Y} (α : a ⟶ a') (b : Y ⟶ Z') {c c' : V ⟶ V'} (γ : c ⟶ c') :
    (tensorFun B).map₂ ((α ▷ b) ×ₘ γ) ≫ (Word.eraseTensR a' b c').hom =
      (Word.eraseTensR a b c).hom ≫ (tensorFun B).map₂ (α ×ₘ γ) ▷ (b ⊗ₘ 𝟙 V') := by
  simp only [Word.eraseTensR, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom]
  have hw := (tensorFun B).map₂_whisker_right (α ×ₘ γ : (a ×ₘ c : (X, V) ⟶ (Y, V')) ⟶ a' ×ₘ c') (b ×ₘ 𝟙 V')
  have hw' : (tensorFun B).map₂ (α ×ₘ γ) ▷ (b ⊗ₘ 𝟙 V') =
      ((tensorFun B).mapComp (a ×ₘ c) (b ×ₘ 𝟙 V')).inv ≫ (tensorFun B).map₂ ((α ×ₘ γ) ▷ (b ×ₘ 𝟙 V')) ≫
        ((tensorFun B).mapComp (a' ×ₘ c') (b ×ₘ 𝟙 V')).hom := by
    rw [hw]; simp
  rw [hw']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  slice_lhs 1 2 => rw [← PrelaxFunctor.map₂_comp]
  slice_rhs 1 2 => rw [← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext (by simp) ?_
  show γ ≫ (ρ_ c').inv = (ρ_ c).inv ≫ γ ▷ 𝟙 V'
  exact rightUnitor_inv_naturality γ

/-- `𝔼`'s unit-removal square of `a•(u, Z, W⊗T)` at the idle cells `eZ`, `eT` (the second factor of `xcLS1_tZ𝔼`). -/
abbrev xcLS1_tz_e₂ (eZ : Z.eval ⟶ Z.eval) (eT : T.eval ⟶ T.eval) :
    ((𝟙 (unitObj B) ⊗ₘ (eZ ⊗ₘ (𝟙 W ⊗ₘ eT))) ≫ lunit (Z.eval ⊗ (W ⊗ T.eval))) ≫ 𝟙 (Z.eval ⊗ (W ⊗ T.eval)) ≅
      assocInv (unitObj B) Z.eval (W ⊗ T.eval) ≫ (((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z.eval) ⊗ₘ (𝟙 W ⊗ₘ eT)) :=
  ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL Z.eval (W ⊗ T.eval)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocInvNat (𝟙 (unitObj B)) eZ (𝟙 W ⊗ₘ eT)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ eZ) (lunit Z.eval) (𝟙 W ⊗ₘ eT)).symm

/-- The conversion of the `𝔼`-row vertical after `a•(u,Z,W⊗T)`: `ℓ_Z ⊗ (U_W ⊗ eT) ≅ ((U_I ⊗ U_Z) ⊙ L_Z) ⊗ U_{W⊗T}`. -/
abbrev xcLS1_tz_κ₂'' : ((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z.eval) ⊗ₘ (𝟙 W ⊗ₘ eT) ≅
    ((𝟙 (unitObj B) ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) ⊗ₘ 𝟙 (W ⊗ T.eval) :=
  (tensorFun B).map₂Iso (Iso.prod (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl _) ιZ)) _) ι'')

/-- `𝔼`'s second square at `(eZ, eT)` is ShapeW1's identity-parameter square `xcLS1_tw_E₁core` conjugated by the unit constraints. -/
theorem xcLS1_tz_e₂conj :
    xcLS1_tz_e₂ W eZ eT =
      whiskerRightIso (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) (xcLS1_tz_κ₂ W ιZ ι''))) _) _ ≪≫
        xcLS1_tw_E₁core Z.eval (W ⊗ T.eval) ≪≫ whiskerLeftIso _ (xcLS1_tz_κ₂'' W ιZ ι'').symm := by
  ext
  simp only [xcLS1_tz_e₂, xcLS1_tw_E₁core, xcLS1_tz_κ₂'', xcLS1_tz_κ₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerRightIso_inv, Category.assoc]
  have hA := assocInvNat_natural (𝟙 (𝟙 (unitObj B))) ιZ.hom ι''.hom
  have hE := xcLS1_tz_eraseTensR_nat ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom :
      (𝟙 (unitObj B) ×ₘ eZ : (unitObj B, Z.eval) ⟶ (unitObj B, Z.eval)) ⟶ 𝟙 (unitObj B) ×ₘ 𝟙 Z.eval)) (lunit Z.eval) ι''.hom
  have hE' : (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom) ×ₘ ι''.hom) ▷ (lunit Z.eval ⊗ₘ 𝟙 (W ⊗ T.eval)) ≫
      (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (𝟙 (W ⊗ T.eval))).inv ≫
      (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.inv) ▷ lunit Z.eval) ×ₘ ι''.inv) =
      (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ eZ) (lunit Z.eval) (𝟙 W ⊗ₘ eT)).inv := by
    have hE2 : (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ eZ) (lunit Z.eval) (𝟙 W ⊗ₘ eT)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom) ▷ lunit Z.eval) ×ₘ ι''.hom) =
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom) ×ₘ ι''.hom) ▷ (lunit Z.eval ⊗ₘ 𝟙 (W ⊗ T.eval)) ≫
          (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (𝟙 (W ⊗ T.eval))).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hE, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← hE2, Category.assoc, ← PrelaxFunctor.map₂_comp]
    have e : (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom) ▷ lunit Z.eval) ×ₘ ι''.hom) ≫
        (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.inv) ▷ lunit Z.eval) ×ₘ ι''.inv) =
        𝟙 (((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z.eval) ×ₘ (𝟙 W ⊗ₘ eT)) := by
      refine Prod.ext ?_ ?_
      · show ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom :
              (𝟙 (unitObj B) ×ₘ eZ : (unitObj B, Z.eval) ⟶ (unitObj B, Z.eval)) ⟶ 𝟙 (unitObj B) ×ₘ 𝟙 Z.eval) ▷ lunit Z.eval) ≫
            ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.inv :
              (𝟙 (unitObj B) ×ₘ 𝟙 Z.eval : (unitObj B, Z.eval) ⟶ (unitObj B, Z.eval)) ⟶ 𝟙 (unitObj B) ×ₘ eZ) ▷ lunit Z.eval) = 𝟙 _
        rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
        have e' : (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom : (𝟙 (unitObj B) ×ₘ eZ : (unitObj B, Z.eval) ⟶ (unitObj B, Z.eval)) ⟶ _) ≫
            (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.inv : (𝟙 (unitObj B) ×ₘ 𝟙 Z.eval : (unitObj B, Z.eval) ⟶ (unitObj B, Z.eval)) ⟶ _) =
            𝟙 (𝟙 (unitObj B) ×ₘ eZ) :=
          Prod.ext (by simp) (by simp)
        rw [e', PrelaxFunctor.map₂_id, id_whiskerRight]
      · show ι''.hom ≫ ι''.inv = 𝟙 _
        rw [Iso.hom_inv_id]
    rw [e, PrelaxFunctor.map₂_id, Category.comp_id]
  rw [rightUnitor_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    hA, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, hE']

end Col₂

end

end TwoDualizableData

end Cattrace
