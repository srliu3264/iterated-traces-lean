import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1OpenDefs

/-! # XiRT1OpenA — the A half of the opening square: the slot cells commute with the opening of the slot (G3 a36fb8, 2026-10-27)

`xrs_t1_A : gamma1SlotRXi Z₁' ≪≫ xrs_t1_openB = g1eRAOp46A ≪≫ xrs_openCmp`. Both sides are the two whiskered Compare cells and the opening
cell `wR (lowerTriangleOpen) ≪≫ α_` at the slot factor, in different orders; the cells act on disjoint factors of the word, so the equation is
two instances of `whisker_exchange` with the associator bookkeeping of `gamma1SlotRXi`'s nesting: `xrs_t1_ex₁` (the Π₁ cell with its two
regroupings against the opening at the factor after it) and `xrs_t1_ex₂` (the opening against the Π₂ cell after the opened factors), both
proved by the coherence tactic on abstract 1-cells, then instantiated under the seven prefix whiskerings. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B]

/-- A cell `C` on the two factors before `rest` (with `gamma1SlotRXi`'s regroupings, two factors → three) passes a cell `o` on `rest`. -/
theorem xrs_t1_ex₁ {a b c₀ b' b'' d₀ : B} {f7 : a ⟶ b} {f8 : b ⟶ c₀} {g7 : a ⟶ b'} {g8 : b' ⟶ b''} {g9 : b'' ⟶ c₀}
    {rest rest' : c₀ ⟶ d₀} (C : f7 ≫ f8 ≅ g7 ≫ (g8 ≫ g9)) (o : rest ≅ rest') :
    whiskerLeftIso f7 (whiskerLeftIso f8 o) ≪≫
        ((α_ f7 f8 rest').symm ≪≫ whiskerRightIso C rest' ≪≫
          (whiskerLeftIso g7 (α_ g8 g9 rest').symm ≪≫ (α_ g7 (g8 ≫ g9) rest').symm).symm) =
      ((α_ f7 f8 rest).symm ≪≫ whiskerRightIso C rest ≪≫
          (whiskerLeftIso g7 (α_ g8 g9 rest).symm ≪≫ (α_ g7 (g8 ≫ g9) rest).symm).symm) ≪≫
        whiskerLeftIso g7 (whiskerLeftIso g8 (whiskerLeftIso g9 o)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp,
    associator_naturality_right, whiskerLeft_comp]

/-- `xrs_t1_ex₁` right-associated with a continuation `k` (the shape after `simp only [Iso.trans_assoc]`). -/
theorem xrs_t1_ex₁_assoc {a b c₀ b' b'' d₀ : B} {f7 : a ⟶ b} {f8 : b ⟶ c₀} {g7 : a ⟶ b'} {g8 : b' ⟶ b''} {g9 : b'' ⟶ c₀}
    {rest rest' : c₀ ⟶ d₀} (C : f7 ≫ f8 ≅ g7 ≫ (g8 ≫ g9)) (o : rest ≅ rest') {k₀ : a ⟶ d₀}
    (k : g7 ≫ (g8 ≫ (g9 ≫ rest')) ≅ k₀) :
    whiskerLeftIso f7 (whiskerLeftIso f8 o) ≪≫
        ((α_ f7 f8 rest').symm ≪≫ (whiskerRightIso C rest' ≪≫
          ((whiskerLeftIso g7 (α_ g8 g9 rest').symm ≪≫ (α_ g7 (g8 ≫ g9) rest').symm).symm ≪≫ k))) =
      (α_ f7 f8 rest).symm ≪≫ (whiskerRightIso C rest ≪≫
          ((whiskerLeftIso g7 (α_ g8 g9 rest).symm ≪≫ (α_ g7 (g8 ≫ g9) rest).symm).symm ≪≫
            (whiskerLeftIso g7 (whiskerLeftIso g8 (whiskerLeftIso g9 o)) ≪≫ k))) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    associator_naturality_right, whiskerLeft_comp_assoc]

/-- The opening `op : Z ≅ C5 ≫ E6` of the slot factor (`whiskerRightIso op t ≪≫ α_`) passes a cell `θ` on the factors after it. -/
theorem xrs_t1_ex₂ {c₀ e₀ e₁ d₀ : B} {Z : c₀ ⟶ e₁} {C5 : c₀ ⟶ e₀} {E6 : e₀ ⟶ e₁} (op : Z ≅ C5 ≫ E6) {t t' : e₁ ⟶ d₀} (θ : t ≅ t') :
    whiskerLeftIso Z θ ≪≫ (whiskerRightIso op t' ≪≫ α_ C5 E6 t') =
      (whiskerRightIso op t ≪≫ α_ C5 E6 t) ≪≫ whiskerLeftIso C5 (whiskerLeftIso E6 θ) := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right]

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option maxHeartbeats 4000000 in
/-- **The A half of the opening square**: the slot cells commute with the opening of the slot. -/
theorem xrs_t1_A (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ xrs_t1_openB d M N P = g1eRAOp46A d M N P ≪≫ xrs_openCmp d M N P := by
  unfold gamma1SlotRXi xrs_t1_openB g1eRAOp46A xrs_openCmp xrs_openCmp1 xrs_openCmp2
  simp only [Iso.trans_assoc, xra_wL_trans]
  rw [xrs_t1_ex₂, xrs_t1_ex₁_assoc]
  try simp only [Iso.trans_assoc, xra_wL_trans]

end TwoDualizableData
end Cattrace
