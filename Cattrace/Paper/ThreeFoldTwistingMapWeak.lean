import Cattrace.Paper.ThreeFoldTwistingMap.Stages
import Cattrace.Paper.ThreeFoldTwistingGamma1Weak
import Cattrace.Paper.ThreeFoldTwistingGamma2Weak

/-!
# `def_3_fold_twisting_map_weak`: the 3-fold twisting map `τ_weak : ⟨⟨(M ⊙ N) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`, every cell genuine

The WEAK TWIN of `Cattrace.Paper.ThreeFoldTwistingMap` (`def_3_fold_twisting_map`): Campbell–Ponto, Figure fig:symmetric_shadow
("The 3-fold twisting map", `iterated_traces.tex` l. 1282, PDF Figure 7.1; introduced at l. 1270), over `[SymmetricMonoidalBicategoryWeak B]`
(Definitions 6.3 and 6.10 in the fully weak sense, Stay's, as the paper recalls them), for a 2-dualizable `A` with its chosen data
`d : TwoDualizableData A` and `M N P : A ⟶ A`. The composite of the five 2-cells of the figure, B9 → C1 → C2 → C4 → C5 ← Y6, in order:

* (1) `twistStage1 : ⟨⟨(M ⊙ N) ⊙ P⟩ ≅ C1`, (3) `twistStage3 : C2 ⟶ C4` and (5) `twistStage5 : C5 ≅ ⟨P ⊙ (N ⊙ M)⟩⟩` CARRY OVER BY NAME
  from the re-bound `section Stages` of `Paper.ThreeFoldTwistingMap` (G1's LATER in-place set, `coord/changes/later_inplace_set.md` §3,
  row 11): the interchange, `δ_A = △_A ; △*_A`, the two cancellations `P_C` (`pairCancel`) and the inverse insertions are written in the
  structure's own cells (tensorator, unit constraint, associator and unitor data of `⊗`, the unitors of `B`), with no quasistrict axiom
  forcing any of them to be an identity — every one is a genuine cell here;
* (2) `gamma1_weak : C1 ≅ C2` (`def_3_fold_twisting_gamma1_weak`, `Paper.ThreeFoldTwistingGamma1Weak`) and (4) `gamma2_weak : C4 ≅ C5`
  (`def_3_fold_twisting_gamma2_weak`, `Paper.ThreeFoldTwistingGamma2Weak`): the two rearrangements `γ` of the figure, which the paper fixes
  by source and target only, taken from their weak twins — the quasistrict letter sequences with every hidden cast `rebr` an explicit
  genuine `E3Cell` (`def_e3_bookkeeping_cell`) and `Ξ`, `Ξ'` from `lem_3_fold_braid_compat_weak`.

EVERY structure cell is genuine: no cast, no quasistrict field, nothing unproved (`#print axioms`: `propext`, `Classical.choice`,
`Quot.sound`). The seam: `twistStage3` is typed on the library's `twistC2`, `twistC4` (the weak `section Words` of the two Gamma heads)
and the twins on `twistC2_weak`, `twistC4_weak`; each pair consists of two `abbrev`s of ONE term (`gamma1S4Word0 d M N P`,
`gamma2S1Word0 d M N P`), so the composite elaborates as written, with no coercion, ascription or cast. In a quasistrict `B`,
`τ_weak = τ` as 2-cells (`E3Cell.toCell_eval` and `Cell.eval_unique` at each replaced cast) — a LATER theorem, not stated here; the
quasistrict targets are untouched. The quasistrict tail of `Paper.ThreeFoldTwistingMap` (`gamma1`, `gamma2`, `threeFoldTwistingMap`, and
the Gamma heads' cast kit in its import closure) comes in by name with the stages and is not used.

Hand-written by SHEAF G4 hand P9 on 2026-11-14T20:13:18Z (piece P9 of hand D1's design, `dag/nodes/def_3_fold_twisting_map_weak.json`): the
quasistrict `threeFoldTwistingMap` (`Paper/ThreeFoldTwistingMap.lean`, md5 30c172d6, l. 123-126) with `_weak` on the two `γ`'s and the
weak binder. Inputs: `Paper/ThreeFoldTwistingGamma1Weak.lean` (hand P7, md5 32d18f34), `Paper/ThreeFoldTwistingGamma2Weak.lean`
(hand P8, md5 2eff4595), the re-bound `Paper/ThreeFoldTwistingMap.lean` (G1's LATER set, landed 2026-11-14 19:49Z, md5 30c172d6).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The 3-fold twisting map `τ_weak = τ_{M,N,P} : ⟨⟨(M ⊙ N) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` over the weak data: the composite of the five stages of
Figure 7.1 in order, (1) `twistStage1`, (2) `γ₁_weak`, (3) `twistStage3`, (4) `γ₂_weak`, (5) `twistStage5`, the two rearrangements the
weak twins `gamma1_weak`, `gamma2_weak`, every structure cell genuine. It is a 2-cell, not an isomorphism (`P_C` is the counit of the
dual pair `C ⊣ C*`). The middle objects `twistC2_weak`/`twistC2` and `twistC4_weak`/`twistC4` are the same terms under two `abbrev`
names, so the composite is written exactly as the quasistrict `threeFoldTwistingMap`, with `_weak` on the two `γ`'s. -/
noncomputable def threeFoldTwistingMap_weak : d.csh.obj ((M ≫ N) ≫ P) ⟶ d.esh.obj (P ≫ (N ≫ M)) :=
  (twistStage1 d M N P).hom ≫ (gamma1_weak d M N P).hom ≫ twistStage3 d M N P ≫ (gamma2_weak d M N P).hom ≫
    (twistStage5 d M N P).hom

end TwoDualizableData

end Cattrace
