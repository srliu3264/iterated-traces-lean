import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ1

/-! # `XiCoreL_S1Transport.ShapeZ2`: the Z shape (piece A), part 2 — the idle rest `U_T ↦ eT` and the unit removal `L_Z ↦ (U_I ⊗ eZ) ⊙ L_Z`

The three middle letters at a generic hole 1-cell `f` with the idle rest `U_T`, conjugated to the rest `eT` by `ιT : eT ≅ U_T`
(`assocInvNat_natural`, `whiskerNatRight_conj_strand`, `assocNat_natural`), and the conversion `ℓ_Z = (U_I ⊗ eZ) ⊙ L_Z ≅ L_Z`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Rest
variable {X X' : B} (f : X ⟶ X') (W : B) {T : B} {eT : T ⟶ T} (ιT : eT ≅ 𝟙 T)

/-- The idle rest on the right of `f ⊗ U_W`: `(f ⊗ U_W) ⊗ U_T ≅ (f ⊗ U_W) ⊗ eT`. -/
abbrev xcLS1_tz_ρR : (f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T ≅ (f ⊗ₘ 𝟙 W) ⊗ₘ eT := (tensorFun B).map₂Iso (Iso.prod (Iso.refl _) ιT.symm)
/-- The idle rest inside `f ⊗ (U_W ⊗ −)`: `f ⊗ (U_W ⊗ U_T) ≅ f ⊗ (U_W ⊗ eT)`. -/
abbrev xcLS1_tz_ρL : f ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T) ≅ f ⊗ₘ (𝟙 W ⊗ₘ eT) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl _) ιT.symm)))
/-- The idle rest inside `(U_W ⊗ f) ⊗ −`. -/
abbrev xcLS1_tz_ρR' : (𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 T ≅ (𝟙 W ⊗ₘ f) ⊗ₘ eT := (tensorFun B).map₂Iso (Iso.prod (Iso.refl _) ιT.symm)
/-- The idle rest inside `U_W ⊗ (f ⊗ −)`. -/
abbrev xcLS1_tz_ρL' : 𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 T) ≅ 𝟙 W ⊗ₘ (f ⊗ₘ eT) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl _) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ιT.symm)))

/-- `a•_{(f, U_W, U_T)}` is `a•_{(f, U_W, eT)}` conjugated by the idle rest. -/
theorem xcLS1_tz_assocInvNat_T :
    assocInvNat f (𝟙 W) (𝟙 T) =
      whiskerRightIso (xcLS1_tz_ρL f W ιT) _ ≪≫ assocInvNat f (𝟙 W) eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρR f W ιT).symm := by
  have h := assocInvNat_natural (𝟙 f) (𝟙 (𝟙 W)) ιT.inv
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, xcLS1_tz_ρL, xcLS1_tz_ρR,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_inv]
  rw [reassoc_of% h, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
  have e : ((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 W)) ×ₘ ιT.inv) ≫ (𝟙 (f ⊗ₘ 𝟙 W) ×ₘ ιT.hom) = 𝟙 ((f ⊗ₘ 𝟙 W) ×ₘ 𝟙 T) := by
    refine Prod.ext ?_ ?_
    · show (tensorFun B).map₂ (𝟙 (f ×ₘ 𝟙 W)) ≫ 𝟙 (f ⊗ₘ 𝟙 W) = 𝟙 (f ⊗ₘ 𝟙 W)
      rw [PrelaxFunctor.map₂_id, Category.id_comp]
    · show ιT.inv ≫ ιT.hom = 𝟙 (𝟙 T)
      rw [Iso.inv_hom_id]
  rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- `b_{(f, U_W)} ▷ U_T` is `b_{(f, U_W)} ▷ eT` conjugated by the idle rest (`whiskerNatRight_conj_strand`). -/
theorem xcLS1_tz_braidNat_T :
    whiskerNatRight (braidNat f (𝟙 W)) (𝟙 T) =
      whiskerRightIso (xcLS1_tz_ρR f W ιT) _ ≪≫ whiskerNatRight (braidNat f (𝟙 W)) eT ≪≫
        whiskerLeftIso _ (xcLS1_tz_ρR' f W ιT).symm := by
  have h := congrArg Iso.hom (whiskerNatRight_conj_strand (braidNat f (𝟙 W)) ιT.symm)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, xcLS1_tz_ρR, xcLS1_tz_ρR']
  rw [reassoc_of% h, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- `a_{(U_W, f, U_T)}` is `a_{(U_W, f, eT)}` conjugated by the idle rest. -/
theorem xcLS1_tz_assocNat_T :
    assocNat (𝟙 W) f (𝟙 T) =
      whiskerRightIso (xcLS1_tz_ρR' f W ιT) _ ≪≫ assocNat (𝟙 W) f eT ≪≫ whiskerLeftIso _ (xcLS1_tz_ρL' f W ιT).symm := by
  have h := assocNat_natural (𝟙 (𝟙 W)) (𝟙 f) ιT.inv
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, xcLS1_tz_ρL', xcLS1_tz_ρR',
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_inv]
  have e0 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ 𝟙 f) ×ₘ ιT.inv = 𝟙 (𝟙 W ⊗ₘ f) ×ₘ ιT.inv := by
    show (tensorFun B).map₂ (𝟙 (𝟙 W ×ₘ f)) ×ₘ ιT.inv = _
    rw [PrelaxFunctor.map₂_id]
  rw [e0] at h
  rw [reassoc_of% h, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
  have e : (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 f ×ₘ ιT.inv)) ≫ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 f ×ₘ ιT.hom)) =
      𝟙 (𝟙 W ×ₘ (f ⊗ₘ 𝟙 T)) := by
    refine Prod.ext ?_ ?_
    · show 𝟙 (𝟙 W) ≫ 𝟙 (𝟙 W) = 𝟙 (𝟙 W)
      rw [Category.id_comp]
    · show (tensorFun B).map₂ (𝟙 f ×ₘ ιT.inv) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ ιT.hom) = 𝟙 (f ⊗ₘ 𝟙 T)
      rw [← PrelaxFunctor.map₂_comp]
      have e' : (𝟙 f ×ₘ ιT.inv) ≫ (𝟙 f ×ₘ ιT.hom) = 𝟙 (f ×ₘ 𝟙 T) := Prod.ext (by simp) (by simp)
      rw [e', PrelaxFunctor.map₂_id]
  rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

end Rest

section Erase
variable (Z : Obj B) {eZ : Z.eval ⟶ Z.eval} (ιZ : eZ ≅ 𝟙 Z.eval)

/-- The unit removal with the idle bundle, `ℓ_Z = (U_I ⊗ eZ) ⊙ L_Z`. -/
abbrev xcLS1_tz_ℓ (eZ : Z.eval ⟶ Z.eval) : unitObj B ⊗ Z.eval ⟶ Z.eval := (𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z.eval

/-- `ℓ_Z ≅ L_Z` (the unit constraint of `⊗` at `(U_I, eZ ≅ U_Z)` and the left unitor of `B`). -/
abbrev xcLS1_tz_ℓIso : xcLS1_tz_ℓ Z eZ ≅ lunit Z.eval :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl _) ιZ) ≪≫ (tensorFun B).mapId (unitObj B, Z.eval)) _ ≪≫ λ_ _

end Erase

end

end TwoDualizableData

end Cattrace
