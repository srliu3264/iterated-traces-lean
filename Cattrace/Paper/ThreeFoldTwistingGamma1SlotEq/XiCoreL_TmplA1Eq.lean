import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA1_4
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Align8
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1EqAssembly
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1EqLhs

/-! # `XiCoreL_TmplA1Eq`: the slot's landed Compare A1 cell is the hole-template chain at the slot's filling

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 02:57Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA1Eq`).
One `sorry` (`xL_tmplA1_eq`); helpers `xL_tmplA1_eq_`. Profile: rebr (bookkeeping; HEAVY: G4's cell is a >1 MB term).

`g1sCmpA1 d : (g1sCmpAWord0 d).eval ≅ (g1sCmpAWord16 d).eval` (Paper/ThreeFoldTwistingGamma1Slot/CompareA1.lean, G4's generated monolith of
the rules A1–A16) equals `xL_tmplA1 d A` (XiCoreL_TmplA1_4) between the `rebr`s that change the bracketing of the end words (the
same positioned braidings).

## Route
The word-typed uniform form of `g1sCmpA1 d` (a8b00's `beta_parse`; `lean/.sandbox/G3/rightA/xiL/cores/slotA1_uniform.txt`) normalized by
the nb_beta simp set (NbBetaNorm's list) is a `rebrConj` chain with the same 16 atoms as `xL_tmplA1 d A` (after `Word.fill A`); the stations
and contexts differ by bracketing only: `rebrConj_ctx`, `rebr_eq_cell`, `rebrConj_trans_symm_self`. Not by `rfl`; factor by factor at the hom
level (`ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]`), as the nb_beta slice takers did. Expect long
compiles; split the proof into part lemmas (≤ 4 factors each) if one exceeds 40 s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **The landed cell is the template chain at the slot's filling** (between the bracketing `rebr`s). -/
theorem xL_tmplA1_eq (d : TwoDualizableData A) :
    (rebr (g1sCmpAWord0 d) (Word.fill A (xL_A1W0 d)) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) ≪≫ xL_tmplA1 d A ≪≫
        (rebr (Word.fill A (xL_A1W16 d)) (g1sCmpAWord16 d) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) =
      g1sCmpA1 d := by
  rw [xL_tmplA1_eq_lhs, xL_tmplA1_eq_g_eq]
  conv_rhs => enter [1]; rw [xL_A1al_1]
  conv_rhs => enter [2, 1]; rw [xL_A1al_2]
  conv_rhs => enter [2, 2, 1]; rw [xL_A1al_3]
  conv_rhs => enter [2, 2, 2, 1]; rw [xL_A1al_4]
  conv_rhs => enter [2, 2, 2, 2, 1]; rw [xL_A1al_5]
  conv_rhs => enter [2, 2, 2, 2, 2, 1]; rw [xL_A1al_6]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_7]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_8]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_9]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_10]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_11]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_12]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_13]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_14]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_A1al_15]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]; rw [xL_A1al_16]
  unfold xL_tmplA1_eq_P1 xL_tmplA1_eq_P2 xL_tmplA1_eq_P3 xL_tmplA1_eq_P4
  simp only [rebrConj, Iso.trans_assoc, rebr_trans, xL_tmplB1_eq_g_rebr_trans_assoc]
  rfl

end

end TwoDualizableData

end Cattrace
