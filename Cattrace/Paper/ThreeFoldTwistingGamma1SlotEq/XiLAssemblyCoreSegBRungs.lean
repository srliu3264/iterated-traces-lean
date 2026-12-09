import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBZ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLFactors
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells5

/-! # `XiLAssemblyCoreSegBRungs`: the pass squares of the SEG-B ladder and the end squares against `(xlc_c7ToEnd …)⁻¹`

G2 hand (hand-off from the G3 left holder), 2026-10-31; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBRungs` (prefix `xlc_`; no `sorry`). Part of the proof of `xlc_segB`
(`XiLAssemblyCoreSegB`), the ladder of SEG-A (`XiLAssemblyCoreSegAShapes`, `…SegBShapes`) between the right-order chain of 37 passes in the
ungrouped frame (`XiLAssemblyCoreSegBReorder`) and the frozen right side: the regroupings `ρ_k` (`…SegBZ`), the pass squares (here), the three
block squares (`…SegBBlocks`), glued by `xlc_glue`/`xlc_glue10`/`xlc_glue2x2`/`xlc_glueEnd1` (`…SegBLadder`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- square 1 (E*_8 past Ed; shape Q at depth 6): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C1 d M N P ≪≫ xlc_segB_rho1 d M N P = xlc_segB_rho0 d M N P ≪≫ xlc_segL_F1 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ10Z _ _))))))

set_option maxHeartbeats 4000000 in
/-- square 2 (E*_8 past Ca; shape Q at depth 6): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C44 d M N P ≪≫ xlc_segB_rho2 d M N P = xlc_segB_rho1 d M N P ≪≫ xlc_segL_F2 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ10Z _ _))))))

set_option maxHeartbeats 4000000 in
/-- square 3 (E*_8 past E6; shape Q at depth 6): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C55 d M N P ≪≫ xlc_segB_rho3 d M N P = xlc_segB_rho2 d M N P ≪≫ xlc_segL_F3 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ10Z _ _))))))

set_option maxHeartbeats 4000000 in
/-- square 14 (E*_8 past N; shape P at depth 5): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C163 d M N P ≪≫ xlc_segB_rho14 d M N P = xlc_segB_rho13 d M N P ≪≫ xlc_segL_F5 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))

set_option maxHeartbeats 4000000 in
/-- square 15 (E*_8 past M; shape P at depth 4): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C173 d M N P ≪≫ xlc_segB_rho15 d M N P = xlc_segB_rho14 d M N P ≪≫ xlc_segL_F6 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))

set_option maxHeartbeats 4000000 in
/-- square 16 (E*_8 past C5; shape P at depth 3): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C183 d M N P ≪≫ xlc_segB_rho16 d M N P = xlc_segB_rho15 d M N P ≪≫ xlc_segL_F7 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))

set_option maxHeartbeats 4000000 in
/-- square 17 (E*_8 past Eb; shape P at depth 2): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C193 d M N P ≪≫ xlc_segB_rho17 d M N P = xlc_segB_rho16 d M N P ≪≫ xlc_segL_F8 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))

set_option maxHeartbeats 4000000 in
/-- square 18 (E*_8 past C1; shape P at depth 1): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C203 d M N P ≪≫ xlc_segB_rho18 d M N P = xlc_segB_rho17 d M N P ≪≫ xlc_segL_F9 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_passBefore _ _)

set_option maxHeartbeats 4000000 in
/-- square 19 (P past C7; shape Q at depth 7): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C218 d M N P ≪≫ xlc_segB_rho19 d M N P = xlc_segB_rho18 d M N P ≪≫ xlc_segL_F10 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ10Z _ _)))))))

set_option maxHeartbeats 4000000 in
/-- square 20 (P past Ed; shape Q at depth 7): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C219 d M N P ≪≫ xlc_segB_rho20 d M N P = xlc_segB_rho19 d M N P ≪≫ xlc_segL_F11 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ10Z _ _)))))))

set_option maxHeartbeats 4000000 in
/-- square 21 (P past Ca; shape Q at depth 7): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C221 d M N P ≪≫ xlc_segB_rho21 d M N P = xlc_segB_rho20 d M N P ≪≫ xlc_segL_F12 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ10Z _ _)))))))

set_option maxHeartbeats 4000000 in
/-- square 22 (P past E6; shape Q at depth 7): the chain's pass and the carry's factor are the same cell up to the regrouping -/
theorem xlc_segB_sq22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C230 d M N P ≪≫ xlc_segB_rho22 d M N P = xlc_segB_rho21 d M N P ≪≫ xlc_segL_F13 d M N P (xL_B1W0 d) := by
  exact xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_shQ10Z _ _)))))))

set_option maxHeartbeats 4000000 in
/-- **The end square**: the chain's three passes of `C7` back past `Ed`, `Ca`, `E6` (cells 35–37, depths 20, 19, 18) and the frozen end
regrouping `xlc_regroup39` equal the regrouping of word 34 (pure `xlc_reg10` at depth 8) then `(xlc_c7ToEnd …)⁻¹` (`xlc_end5`: shape Q three times
and the cancellation of the nested inverse passes). -/
theorem xlc_segB_endSq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C345 d M N P ≪≫ xlc_sB_C343 d M N P ≪≫ xlc_sB_C346 d M N P ≪≫ xlc_regroup39 d M N P =
      xlc_segB_rho34 d M N P ≪≫ (xlc_c7ToEnd d M N P (xcLS1_W39braid d).eval).symm := by
  have h : xlc_sB_C345 d M N P ≪≫ xlc_sB_C343 d M N P ≪≫ xlc_sB_C346 d M N P ≪≫ xlc_regroup39 d M N P ≪≫
      xlc_c7ToEnd d M N P (xcLS1_W39braid d).eval = xlc_segB_rho34 d M N P := by
    unfold xlc_c7ToEnd xlc_regroup39 xlc_segB_rho34 xlc_sB_C345 xlc_sB_C343 xlc_sB_C346
    exact xlc_wl_eq5 _ (xlc_wl_eq5 _ (xlc_wl_eq5 _ (xlc_wl_eq5 _ (xlc_wl_eq5 _ (xlc_wl_eq5 _ (xlc_wl_eq5 _ (xlc_wl_eq5 _ (xlc_end5 _ _ _ (by simp only [Iso.trans_symm, Iso.symm_symm_eq, xra_wR_symm, Iso.trans_assoc]) (by simp only [Iso.trans_symm, Iso.symm_symm_eq, xra_wR_symm, Iso.trans_assoc]) (by simp only [Iso.trans_symm, Iso.symm_symm_eq, xra_wR_symm, Iso.trans_assoc])))))))))
  exact xlc_end_of h


end

end TwoDualizableData

end Cattrace
