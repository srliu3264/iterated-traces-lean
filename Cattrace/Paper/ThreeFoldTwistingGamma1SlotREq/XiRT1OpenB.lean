import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1OpenDefsB

/-! # XiRT1OpenB — the B half of the opening square: the B opening is the opening in place followed by `xrs_t1_Bend` (G3, 2026-10-30)

`xrs_t1_B : g1eRBOp16A ≪≫ g1eRBOp16B = xrs_t1_openB ≪≫ xrs_t1_Bend`. By its definition (XiRT1OpenDefsB) `xrs_t1_Bend` is the cells of
`g1eRBOp16A` and `g1eRBOp16B` preceded by the inverse of `xrs_t1_openB`'s opening cell at the same factor, under the same nine left
whiskerings, so the reading is the whisker algebra: `whiskerLeftIso` and `whiskerRightIso` distribute over `≪≫` and commute with `symm`
(`xra_wL_trans`, `whiskerLeftIso_trans_assoc`, `xra_wL_symm`, `xra_wR_symm`), and `e ≪≫ e.symm ≪≫ x = x`. The closed-slot form
`xrs_t1_Bend_eq_closed` is the reading downstream matchings use: the B end of `xrs_openXi` is `(opening in place)⁻¹ ≪≫ Op16A ≪≫ Op16B`. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
set_option maxHeartbeats 1000000

/-- `xrs_t1_Bend` through the closed slot: the opening in place undone, then the B bridge's two opening cells. -/
theorem xrs_t1_Bend_eq_closed (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xrs_t1_Bend d M N P = (xrs_t1_openB d M N P).symm ≪≫ g1eRBOp16A d M N P ≪≫ g1eRBOp16B d M N P := by
  unfold xrs_t1_Bend xrs_t1_openB g1eRBOp16A g1eRBOp16B
  simp only [Iso.trans_assoc, xra_wL_symm, xra_wR_symm, Iso.trans_symm, whiskerLeftIso_trans_assoc, xra_wL_trans]

/-- **The B half of the opening square**: the B opening (`slotConj`, `conjSlotOpen`, `lowerTriangleOpen` under `U_{A*}`) is the opening of
the slot in place followed by the opened conjugation `xrs_t1_Bend`. -/
theorem xrs_t1_B (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRBOp16A d M N P ≪≫ g1eRBOp16B d M N P = xrs_t1_openB d M N P ≪≫ xrs_t1_Bend d M N P := by
  rw [xrs_t1_Bend_eq_closed, Iso.self_symm_id_assoc]

end TwoDualizableData
end Cattrace
