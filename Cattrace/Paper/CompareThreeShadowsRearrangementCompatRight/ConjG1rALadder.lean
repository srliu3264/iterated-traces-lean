import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASq2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASq3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASq4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASq5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASq6

/-!
# `ConjG1rALadder`: the ladder of `rcR_conjG1rA` (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

The 46 squares (ConjG1rASq1–6) composed: the closed route `g1rA d M N P (pentRZ0 d)` is cast-conjugate to the replay `rcR_g1rAOp d M N P`
(63 steps). The conjugation `rcR_conjG1rA` follows with the two end openings (`rcR_cj_to_conj`); no named sorry is used — in particular
neither `slotPast_four` nor `slotTopInsert_four`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option maxHeartbeats 1000000 in
/-- The closed route at the content is cast-conjugate to its replay on the opened words: the 46 squares composed. -/
theorem rcR_cjA_chain (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rA d M N P (pentRZ0 d)).hom (rcR_g1rAOp d M N P).hom := by
  have h := CastConj.comp (rcR_cjA_sq1 d M N P) (CastConj.comp (rcR_cjA_sq2 d M N P) (CastConj.comp (rcR_cjA_sq3 d M N
    P) (CastConj.comp (rcR_cjA_sq4 d M N P) (CastConj.comp (rcR_cjA_sq5 d M N P) (CastConj.comp (rcR_cjA_sq6 d M N P)
    (CastConj.comp (rcR_cjA_sq7 d M N P) (CastConj.comp (rcR_cjA_sq8 d M N P) (CastConj.comp (rcR_cjA_sq9 d M N P)
    (CastConj.comp (rcR_cjA_sq10 d M N P) (CastConj.comp (rcR_cjA_sq11 d M N P) (CastConj.comp (rcR_cjA_sq12 d M N P)
    (CastConj.comp (rcR_cjA_sq13 d M N P) (CastConj.comp (rcR_cjA_sq14 d M N P) (CastConj.comp (rcR_cjA_sq15 d M N P)
    (CastConj.comp (rcR_cjA_sq16 d M N P) (CastConj.comp (rcR_cjA_sq17 d M N P) (CastConj.comp (rcR_cjA_sq18 d M N P)
    (CastConj.comp (rcR_cjA_sq19 d M N P) (CastConj.comp (rcR_cjA_sq20 d M N P) (CastConj.comp (rcR_cjA_sq21 d M N P)
    (CastConj.comp (rcR_cjA_sq22 d M N P) (CastConj.comp (rcR_cjA_sq23 d M N P) (CastConj.comp (rcR_cjA_sq24 d M N P)
    (CastConj.comp (rcR_cjA_sq25 d M N P) (CastConj.comp (rcR_cjA_sq26 d M N P) (CastConj.comp (rcR_cjA_sq27 d M N P)
    (CastConj.comp (rcR_cjA_sq28 d M N P) (CastConj.comp (rcR_cjA_sq29 d M N P) (CastConj.comp (rcR_cjA_sq30 d M N P)
    (CastConj.comp (rcR_cjA_sq31 d M N P) (CastConj.comp (rcR_cjA_sq32 d M N P) (CastConj.comp (rcR_cjA_sq33 d M N P)
    (CastConj.comp (rcR_cjA_sq34 d M N P) (CastConj.comp (rcR_cjA_sq35 d M N P) (CastConj.comp (rcR_cjA_sq36 d M N P)
    (CastConj.comp (rcR_cjA_sq37 d M N P) (CastConj.comp (rcR_cjA_sq38 d M N P) (CastConj.comp (rcR_cjA_sq39 d M N P)
    (CastConj.comp (rcR_cjA_sq40 d M N P) (CastConj.comp (rcR_cjA_sq41 d M N P) (CastConj.comp (rcR_cjA_sq42 d M N P)
    (CastConj.comp (rcR_cjA_sq43 d M N P) (CastConj.comp (rcR_cjA_sq44 d M N P) (CastConj.comp (rcR_cjA_sq45 d M N P)
    (rcR_cjA_sq46 d M N P)))))))))))))))))))))))))))))))))))))))))))))
  unfold g1rA rcR_g1rAOp
  simp only [Iso.trans_hom]
  exact CastConj.of_eq h (by simp only [Category.assoc])

end TwoDualizableData

end Cattrace
