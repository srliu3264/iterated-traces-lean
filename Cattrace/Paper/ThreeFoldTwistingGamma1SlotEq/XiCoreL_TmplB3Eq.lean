import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB3_4
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3EqAssembly
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align8
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align9
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align10
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align11
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align12
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align13
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align14
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align15
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Align16
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3EqAssoc1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3EqAssoc2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3EqAssoc3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3EqAssoc4

/-! # `XiCoreL_TmplB3Eq`: the slot's landed Compare B3 cell is the hole-template chain at the slot's filling

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 02:57Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB3Eq`).
One `sorry` (`xL_tmplB3_eq`); helpers `xL_tmplB3_eq_`. Profile: rebr (bookkeeping; HEAVY: G4's cell is a >1 MB term).

`g1sCmpB3 d : (g1sCmpBWord32 d).eval ≅ (g1sCmpBWord48 d).eval` (Paper/ThreeFoldTwistingGamma1Slot/CompareB3.lean, G4's generated monolith of
the rules B33–B48) equals `xL_tmplB3 d A` (XiCoreL_TmplB3_4) between the `rebr`s that change the bracketing of the end words (the
same positioned braidings).

## Route
The word-typed uniform form of `g1sCmpB3 d` (a8b00's `beta_parse`; `lean/.sandbox/G3/rightA/xiL/cores/slotB3_uniform.txt`) normalized by
the nb_beta simp set (NbBetaNorm's list) is a `rebrConj` chain with the same 16 atoms as `xL_tmplB3 d A` (after `Word.fill A`); the stations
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
/-- `xL_tmplB3` is its four parts re-associated with a continuation, in the template's own types (adec's A3 device). -/
private theorem xL_tmplB3_eq_h_top (d : TwoDualizableData A) {Z : _} (R : (Word.fill A (xL_B3W16 d)).eval ≅ Z) :
    xL_tmplB3 d A ≪≫ R = xL_tmplB3_1 d A ≪≫ (xL_tmplB3_2 d A ≪≫ (xL_tmplB3_3 d A ≪≫ (xL_tmplB3_4 d A ≪≫ R))) := by
  unfold xL_tmplB3
  simp only [Iso.trans_assoc]

set_option maxHeartbeats 4000000 in
/-- **The landed cell is the template chain at the slot's filling** (between the bracketing `rebr`s). -/
theorem xL_tmplB3_eq (d : TwoDualizableData A) :
    (rebr (g1sCmpBWord32 d) (Word.fill A (xL_B3W0 d)) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) ≪≫ xL_tmplB3 d A ≪≫
        (rebr (Word.fill A (xL_B3W16 d)) (g1sCmpBWord48 d) (by simp only [Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) =
      g1sCmpB3 d := by
  rw [xL_tmplB3_eq_g_eq]
  conv_rhs => enter [1]; rw [xL_B3al_1]
  conv_rhs => enter [2, 1]; rw [xL_B3al_2]
  conv_rhs => enter [2, 2, 1]; rw [xL_B3al_3]
  conv_rhs => enter [2, 2, 2, 1]; rw [xL_B3al_4]
  conv_rhs => enter [2, 2, 2, 2, 1]; rw [xL_B3al_5]
  conv_rhs => enter [2, 2, 2, 2, 2, 1]; rw [xL_B3al_6]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_7]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_8]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_9]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_10]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_11]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_12]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_13]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_14]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]; rw [xL_B3al_15]
  conv_rhs => enter [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]; rw [xL_B3al_16]
  refine (congrArg (Iso.trans _) (xL_tmplB3_eq_h_top d _)).trans ?_
  refine (congrArg (Iso.trans _) (xL_tmplB3_eq_h_assoc_1 d _)).trans ?_
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xL_tmplB3_eq_h_assoc_2 d _)))))).trans ?_
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xL_tmplB3_eq_h_assoc_3 d _)))))))))).trans ?_
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xL_tmplB3_eq_h_assoc_4 d _)))))))))))))).trans ?_
  refine (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (gs428 d)
      (Word.comp (gs902 d) (Word.comp (gs428 d) (Word.comp (Word.comp (Word.comp (gs406 d) (gs407 d)) (gs411 d)) (Word.comp (Word.comp (gs495 d) (Word.comp
      (gs504 d) (gs497 d))) (Word.comp (gs950 d) (Word.comp (gs738 d) (Word.comp (gs321 d) (gs774 d))))))))))))) _ _ _ _ _ ?_).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d)
      (Word.comp (gs428 d) (Word.comp (gs902 d) (Word.comp (gs428 d) (Word.comp (gs510 d) (Word.comp (gs464 d) (Word.comp (gs950 d) (Word.comp (gs738 d)
      (Word.comp (gs321 d) (gs774 d))))))))))))) _ _ _ _ _ ?_)).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d)
      (Word.comp (gs404 d) (Word.comp (gs428 d) (Word.comp (gs902 d) (Word.comp (Word.comp (gs522 d) (Word.comp (Word.comp (gs418 d) (gs523 d)) (gs417 d)))
      (gs963 d)))))))) _ _ _ _ _ ?_))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d))
      (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (gs428 d) (Word.comp (gs968 d) (Word.comp (gs428 d) (gs963 d)))))))) _ _ _ _ _ ?_)))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74
      d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs522 d) (Word.comp (Word.comp (gs418 d) (gs523 d)) (gs417 d)))
      (Word.comp (gs902 d) (Word.comp (gs428 d) (gs963 d)))))))) _ _ _ _ _ ?_))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp
      (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs513 d) (Word.comp (gs514 d) (gs515
      d))) (Word.comp (gs428 d) (Word.comp (gs902 d) (Word.comp (gs428 d) (Word.comp (Word.comp (Word.comp (gs406 d) (gs407 d)) (gs411 d)) (Word.comp (gs464 d)
      (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (gs947 d) (gs948 d))) (gs949 d)) (gs977 d)) (Word.comp (gs321 d) (gs774
      d))))))))))))) _ _ _ _ _ ?_)))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _)
      (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs513 d)
      (Word.comp (gs514 d) (gs515 d))) (Word.comp (gs428 d) (Word.comp (gs902 d) (Word.comp (gs428 d) (Word.comp (Word.comp (Word.comp (gs406 d) (gs407 d))
      (gs411 d)) (Word.comp (Word.comp (gs456 d) (Word.comp (Word.comp (gs458 d) (gs354 d)) (gs352 d))) (Word.comp (gs338 d) (Word.comp (gs321 d) (gs774
      d))))))))))))) _ _ _ _ _ ?_))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp
      (Word.comp (gs513 d) (Word.comp (gs514 d) (gs515 d))) (Word.comp (gs428 d) (Word.comp (gs902 d) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom
      A) (gs685 d)) (gs686 d)) (gs695 d)) (Word.comp (gs368 d) (Word.comp (gs450 d) (Word.comp (gs338 d) (Word.comp (gs321 d) (gs774 d))))))))))))) _ _ _ _ _
      ?_)))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp
      (gs404 d) (Word.comp (Word.comp (gs513 d) (Word.comp (gs514 d) (gs515 d))) (Word.comp (gs428 d) (Word.comp (gs902 d) (Word.comp (gs985 d) (Word.comp
      (gs450 d) (Word.comp (gs338 d) (Word.comp (gs321 d) (gs774 d)))))))))))) _ _ _ _ _ ?_))))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp
      (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs513 d) (Word.comp (gs514 d) (gs515 d))) (Word.comp (gs428 d) (Word.comp (gs902 d) (Word.comp
      (Word.comp (Word.comp (gs406 d) (gs407 d)) (gs411 d)) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (gs991 d)) (gs992 d)) (gs994 d))
      (Word.comp (gs450 d) (Word.comp (gs338 d) (Word.comp (gs321 d) (gs774 d))))))))))))) _ _ _ _ _ ?_)))))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75
      d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs513 d) (Word.comp (gs514 d) (gs515 d))) (Word.comp (gs428 d) (Word.comp
      (gs910 d) (Word.comp (gs368 d) (gs1006 d))))))))) _ _ _ _ _ ?_))))))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp
      (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs513 d) (Word.comp (gs514 d) (gs515 d)))
      (Word.comp (gs428 d) (Word.comp (Word.comp (Word.comp (gs406 d) (gs407 d)) (gs411 d)) (Word.comp (gs391 d) (Word.comp (gs368 d) (Word.comp (Word.comp
      (Word.comp (gs1000 d) (gs1001 d)) (gs1005 d)) (Word.comp (gs450 d) (Word.comp (gs338 d) (Word.comp (gs1011 d) (Word.comp (gs756 d) (Word.comp (gs765 d)
      (gs768 d)))))))))))))))) _ _ _ _ _ ?_)))))))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift (b' :=
      (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs513 d) (Word.comp (gs514
      d) (gs515 d))) (Word.comp (gs428 d) (Word.comp (Word.comp (Word.comp (gs406 d) (gs407 d)) (gs411 d)) (Word.comp (gs391 d) (Word.comp (gs368 d) (Word.comp
      (Word.comp (Word.comp (gs1000 d) (gs1001 d)) (gs1005 d)) (Word.comp (gs450 d) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp
      (gs335 d) (gs336 d))) (gs337 d)) (gs1015 d)) (Word.comp (gs321 d) (Word.comp (gs756 d) (Word.comp (gs765 d) (gs768 d)))))))))))))))) _ _ _ _ _
      ?_))))))))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans
      _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d) (Word.comp (Word.comp (gs513
      d) (Word.comp (gs514 d) (gs515 d))) (Word.comp (gs428 d) (Word.comp (Word.comp (Word.comp (gs406 d) (gs407 d)) (gs411 d)) (Word.comp (gs391 d) (Word.comp
      (gs368 d) (Word.comp (Word.comp (gs1020 d) (gs1025 d)) (gs1017 d))))))))))) _ _ _ _ _ ?_)))))))))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans
      _) (congrArg (Iso.trans _) (xLal_shift (b' := (Word.comp (Word.comp (Word.comp (gs74 d) (gs75 d)) (gs80 d)) (Word.comp (gs103 d) (Word.comp (gs404 d)
      (Word.comp (Word.comp (gs513 d) (Word.comp (gs514 d) (gs515 d))) (Word.comp (gs428 d) (Word.comp (Word.comp (Word.comp (gs406 d) (gs407 d)) (gs411 d))
      (Word.comp (gs391 d) (Word.comp (gs368 d) (Word.comp (Word.comp (gs1020 d) (Word.comp (gs1028 d) (Word.comp (gs1022 d) (gs1024 d)))) (Word.comp (gs338 d)
      (Word.comp (gs321 d) (Word.comp (gs756 d) (Word.comp (gs765 d) (gs768 d))))))))))))))) _ _ _ _ _ ?_))))))))))))))).trans ?_
  rotate_left
  refine (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg
      (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans
      _) (congrArg (Iso.trans _) (congrArg (Iso.trans _) (xLal_shift_last _ _ _ _ _)))))))))))))))).trans ?_
  rfl

end

end TwoDualizableData

end Cattrace
