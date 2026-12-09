import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.HoleFree
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandEraseRebr

/-! # `XiCoreL_S1UnitSide.Conj`: conjugation of square pastings by bookkeeping (G1)

Support for `xcLS1_unitSide`: a square pasting whose two squares are conjugated by isomorphisms of their 1-cells (the inner pair cancelling)
is the conjugate of the pasting (`xcLS1_u_squarePaste_conj`, coherence after the cancellation `xcLS1_t_wlwr_inv_hom_assoc` of
XiCoreL_S1Transport.HoleFree); `rebr_transport` and `rebr_eraseNat` as equations of isomorphisms (`xcLS1_u_transport_conj`,
`xcLS1_u_eraseNat_conj`): the transport / the unit removal of a word is that of a braids-equal word conjugated by the `rebr`s of the filled
/ erased words. Prefix `xcLS1_u`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory




section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- A square pasting whose two squares are conjugated by isomorphisms of their 1-cells (the inner pair cancelling) is the conjugate
of the pasting. -/
theorem xcLS1_u_squarePaste_conj {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w wL : X ⟶ Y} {w' w'L : X' ⟶ Y'} {w'' w''L : X'' ⟶ Y''} (e₁ : w' ≅ w'L) (e₂ : w ≅ wL) (e₃ : w'' ≅ w''L)
    (σ : a ≫ w'L ≅ wL ≫ a') (τ : b ≫ w''L ≅ w'L ≫ b') :
    squarePaste (whiskerLeftIso a e₁ ≪≫ σ ≪≫ whiskerRightIso e₂.symm a') (whiskerLeftIso b e₃ ≪≫ τ ≪≫ whiskerRightIso e₁.symm b') =
      whiskerLeftIso (a ≫ b) e₃ ≪≫ squarePaste σ τ ≪≫ whiskerRightIso e₂.symm (a' ≫ b') := by
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  rw [associator_inv_naturality_middle_assoc, xcLS1_t_wlwr_inv_hom_assoc]
  bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `rebr_transport` as an equation of isomorphisms: the transport of a word is the transport of a braids-equal word conjugated by the
bookkeeping of the filled words. -/
theorem xcLS1_u_transport_conj {X X' : B} (f : X ⟶ X') {s t : Obj (Option B)} (w₁ w₂ : Word s t)
    (h : (w₁.fill X).braids = (w₂.fill X).braids) (h' : (w₁.fill X').braids = (w₂.fill X').braids) :
    Word.transport f w₁ =
      whiskerLeftIso (s.hom f) (rebr (w₁.fill X') (w₂.fill X') h') ≪≫ Word.transport f w₂ ≪≫
        whiskerRightIso (rebr (w₁.fill X) (w₂.fill X) h).symm (t.hom f) := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← Category.assoc, rebr_transport f w₁ w₂ h h', Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- `rebr_eraseNat` as an equation of isomorphisms. -/
theorem xcLS1_u_eraseNat_conj {s t : Obj (Option B)} (w₁ w₂ : Word s t) (hp₁ : w₁.Proper) (hp₂ : w₂.Proper) (h : s.holes ≤ 1)
    (hE : (w₁.erase hp₁ h).braids = (w₂.erase hp₂ h).braids)
    (hI : (w₁.fill (unitObj B)).braids = (w₂.fill (unitObj B)).braids) :
    Word.eraseNat w₁ hp₁ h =
      whiskerLeftIso s.eraseHom (rebr (w₁.erase hp₁ h) (w₂.erase hp₂ h) hE) ≪≫ Word.eraseNat w₂ hp₂ h ≪≫
        whiskerRightIso (rebr (w₁.fill (unitObj B)) (w₂.fill (unitObj B)) hI).symm t.eraseHom := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← Category.assoc, rebr_eraseNat w₁ w₂ hp₁ hp₂ h hE hI, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

end

end TwoDualizableData

end Cattrace
