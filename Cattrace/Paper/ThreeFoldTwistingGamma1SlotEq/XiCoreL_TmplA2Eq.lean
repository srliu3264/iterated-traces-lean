import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA2_4
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2EqAligned
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2EqPlainL
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2EqPlainQ1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2EqPlainQ2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2EqPlainQ3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2EqPlainQ4

/-! # `XiCoreL_TmplA2Eq`: the slot's landed Compare A2 cell is the hole-template chain at the slot's filling

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 02:57Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplA2Eq`).
One `sorry` (`xL_tmplA2_eq`); helpers `xL_tmplA2_eq_`. Profile: rebr (bookkeeping; HEAVY: G4's cell is a >1 MB term).

`g1sCmpA2 d : (g1sCmpAWord16 d).eval ≅ (g1sCmpAWord32 d).eval` (Paper/ThreeFoldTwistingGamma1Slot/CompareA2.lean, G4's generated monolith of
the rules A17–A32) equals `xL_tmplA2 d A` (XiCoreL_TmplA2_4) between the `rebr`s that change the bracketing of the end words (the
same positioned braidings).

## Route
The word-typed uniform form of `g1sCmpA2 d` (a8b00's `beta_parse`; `lean/.sandbox/G3/rightA/xiL/cores/slotA2_uniform.txt`) normalized by
the nb_beta simp set (NbBetaNorm's list) is a `rebrConj` chain with the same 16 atoms as `xL_tmplA2 d A` (after `Word.fill A`); the stations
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
theorem xL_tmplA2_eq (d : TwoDualizableData A) :
    (rebr (g1sCmpAWord16 d) (Word.fill A (xL_A2W0 d)) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) ≪≫ xL_tmplA2 d A ≪≫
        (rebr (Word.fill A (xL_A2W16 d)) (g1sCmpAWord32 d) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) =
      g1sCmpA2 d := by
  show ((rebr (g1sCmpAWord16 d) (Word.fill A (xL_A2W0 d)) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) ≪≫ xL_tmplA2 d A ≪≫ (rebr (Word.fill A (xL_A2W16 d)) (g1sCmpAWord32 d) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) : (g1sCmpAWord16 d).eval ≅ (g1sCmpAWord32 d).eval) = g1sCmpA2 d
  rw [xL_tmplA2_eq_aligned, xL_tmplA2_eq_lhsP, xL_tmplA2_eq_q1, xL_tmplA2_eq_q2, xL_tmplA2_eq_q3, xL_tmplA2_eq_q4]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

end

end TwoDualizableData

end Cattrace
