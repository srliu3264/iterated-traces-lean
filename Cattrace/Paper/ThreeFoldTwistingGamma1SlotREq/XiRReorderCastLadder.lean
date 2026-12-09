import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegmentsDefs
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCast
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastD2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-! # XiRReorderCastLadder — the seven-segment ladder is a cast (cast route for `xrs_reorderW`; G2, 2026-10-30)

The slot side's segments `xrs_sE3 … xrs_sAB` (XiRSegE3/E2/E1/D2/D1/C/AB) are `rebrConj` chains at the atoms: `xtg_X_nf` (XiRTenEq_E3/E1/D2/D1,
atoms `xtg_X_rc<i>` of XiRTenG_X_*), `xrs_E2_nfW` (XiRSegE2), `xrs_A_nf`, `xrs_B_nf` (XiRSegAB), `xrs_C_nf` (XiRSegC). Under R0 every atom is a cast,
hence every segment and the ladder. Generated (scripts/gen.py) from the definitions; the constructors closed and the lemma used for each are
exactly those of `XiRReorderCastChain`'s header (`rebrConj`/`ctxIso`/`tlW`/`trW`/`wlIso`/`wrIso` → XiRebrConjCast v2; `hexRVar₁W`/`hexSVar₁W`/`nuW`
→ XiRebrConjCast v2; `icW`/`icW'` → XiRebrConjCastIc; `ybW`/`ybW'` → XiRebrConjCastD2; `rebr` → `rebr_isCast`; `.symm`, `≪≫` → `IsCastIso.symm/trans`).
Main result: `isCast_xrs_ladderW (d) : IsCastIso (xrs_sE3 d ≪≫ xrs_sE2 d ≪≫ xrs_sE1 d ≪≫ xrs_sD2 d ≪≫ xrs_sD1 d ≪≫ xrs_sC d ≪≫ xrs_sAB d)`. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

theorem isCast_xtg_E3_rc1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (isCast_hexSVar₁W _ _ _) _) _) _ _

theorem isCast_xtg_E3_rc2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc2
  exact isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _

theorem isCast_xtg_E3_rc3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc3
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexRVar₁W _ _ _)) _)) _) _ _

theorem isCast_xtg_E3_rc4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc4
  exact isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _

theorem isCast_xtg_E3_rc5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc5
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexRVar₁W _ _ _)) _)) _) _ _

theorem isCast_xtg_E3_rc6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc6
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_E3_rc7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc7
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (IsCastIso.symm (isCast_hexRVar₁W _ _ _)) _) _) _ _

theorem isCast_xtg_E3_rc8 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc8
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_E3_rc9 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc9
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_E3_rc10 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc10
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (IsCastIso.symm (isCast_hexRVar₁W _ _ _)) _) _) _ _

theorem isCast_xtg_E3_rc11 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc11
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _) _) _ _

theorem isCast_xtg_E3_rc12 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_rc12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_rc12
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexRVar₁W _ _ _)) _)) _) _ _

theorem isCast_xtg_E3_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E3_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E3_nf
  exact IsCastIso.trans (isCast_xtg_E3_rc1 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc2 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc3 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc4 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc5 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc6 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc7 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc8 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc9 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc10 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E3_rc11 _ _ _ _ _ _ _ _ _ _) (isCast_xtg_E3_rc12 _ _ _ _ _ _ _ _ _ _)))))))))))

theorem isCast_xtg_E1_rc1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_rc1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _

theorem isCast_xtg_E1_rc2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_rc2
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _

theorem isCast_xtg_E1_rc3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_rc3
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _

theorem isCast_xtg_E1_rc4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_rc4
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xtg_E1_rc5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_rc5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_rc5
  exact isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _

theorem isCast_xtg_E1_rc6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_rc6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_rc6
  exact isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _

theorem isCast_xtg_E1_rc7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_rc7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_rc7
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexRVar₁W _ _ _)) _)) _) _ _

theorem isCast_xtg_E1_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_E1_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_E1_nf
  exact IsCastIso.trans (isCast_xtg_E1_rc1 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E1_rc2 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E1_rc3 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E1_rc4 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E1_rc5 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_E1_rc6 _ _ _ _ _ _ _ _ _ _) (isCast_xtg_E1_rc7 _ _ _ _ _ _ _ _ _ _))))))

theorem isCast_xtg_D2_rc1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_rc1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xtg_D2_rc2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_rc2
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xtg_D2_rc3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_rc3
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_ybW' _ _ _) _)) _) _ _

theorem isCast_xtg_D2_rc4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_rc4
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _

theorem isCast_xtg_D2_rc5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_rc5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_rc5
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_D2_rc6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_rc6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_rc6
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_D2_rc7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_rc7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_rc7
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_nuW _ _) _)) _) _ _

theorem isCast_xtg_D2_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D2_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D2_nf
  exact IsCastIso.trans (isCast_xtg_D2_rc1 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D2_rc2 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D2_rc3 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D2_rc4 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D2_rc5 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D2_rc6 _ _ _ _ _ _ _ _ _ _) (isCast_xtg_D2_rc7 _ _ _ _ _ _ _ _ _ _))))))

theorem isCast_xtg_D1_rc1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_hexRVar₁W _ _ _)) _) _ _

theorem isCast_xtg_D1_rc2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc2
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)) _) _ _

theorem isCast_xtg_D1_rc3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc3
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _

theorem isCast_xtg_D1_rc4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc4
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_D1_rc5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc5
  exact isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _

theorem isCast_xtg_D1_rc6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc6
  exact isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _

theorem isCast_xtg_D1_rc7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc7
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_D1_rc8 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_rc8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_rc8
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xtg_D1_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xtg_D1_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xtg_D1_nf
  exact IsCastIso.trans (isCast_xtg_D1_rc1 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D1_rc2 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D1_rc3 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D1_rc4 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D1_rc5 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D1_rc6 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xtg_D1_rc7 _ _ _ _ _ _ _ _ _ _) (isCast_xtg_D1_rc8 _ _ _ _ _ _ _ _ _ _)))))))

theorem isCast_xrs_E2_nfW (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : IsCastIso (xrs_E2_nfW X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_E2_nfW
  exact IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_hexSVar₁W _ _ _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_hexRVar₁W _ _ _))) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _))) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _) (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _)))))))))

theorem isCast_xrs_E2_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : IsCastIso (xrs_E2_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_E2_nf
  exact isCast_xrs_E2_nfW _ _ _ _ _ _ _ _ _ _

theorem isCast_xrs_A_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : IsCastIso (xrs_A_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_A_nf
  exact IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_ybW _ _ _)) _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _) (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_nuW _ _) _)) _) _ _)))))

theorem isCast_xrs_B_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : IsCastIso (xrs_B_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_B_nf
  exact IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _) (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_nuW _ _) _)) _) _ _)

theorem isCast_xrs_C_nf (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : IsCastIso (xrs_C_nf X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_C_nf
  exact IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _) (IsCastIso.trans (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _) (isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_nuW _ _) _)) _) _ _)))

theorem isCast_xrs_sE3 (d : TwoDualizableData A) : IsCastIso (xrs_sE3 d) := by
  unfold xrs_sE3
  exact IsCastIso.symm (isCast_xtg_E3_nf _ _ _ _ _ _ _ _ _ _)

theorem isCast_xrs_sE2 (d : TwoDualizableData A) : IsCastIso (xrs_sE2 d) := by
  unfold xrs_sE2
  exact isCast_xrs_E2_nf _ _ _ _ _ _ _ _ _ _

theorem isCast_xrs_sE1 (d : TwoDualizableData A) : IsCastIso (xrs_sE1 d) := by
  unfold xrs_sE1
  exact IsCastIso.symm (isCast_xtg_E1_nf _ _ _ _ _ _ _ _ _ _)

theorem isCast_xrs_sD2 (d : TwoDualizableData A) : IsCastIso (xrs_sD2 d) := by
  unfold xrs_sD2
  exact IsCastIso.symm (isCast_xtg_D2_nf _ _ _ _ _ _ _ _ _ _)

theorem isCast_xrs_sD1 (d : TwoDualizableData A) : IsCastIso (xrs_sD1 d) := by
  unfold xrs_sD1
  exact IsCastIso.symm (isCast_xtg_D1_nf _ _ _ _ _ _ _ _ _ _)

theorem isCast_xrs_sC (d : TwoDualizableData A) : IsCastIso (xrs_sC d) := by
  unfold xrs_sC
  exact IsCastIso.symm (isCast_xrs_C_nf _ _ _ _ _ _ _ _ _ _)

theorem isCast_xrs_sAB (d : TwoDualizableData A) : IsCastIso (xrs_sAB d) := by
  unfold xrs_sAB
  exact IsCastIso.symm (IsCastIso.trans (isCast_xrs_A_nf _ _ _ _ _ _ _ _ _ _) (isCast_xrs_B_nf _ _ _ _ _ _ _ _ _ _))

theorem isCast_xrs_ladderW (d : TwoDualizableData A) :
    IsCastIso (xrs_sE3 d ≪≫ xrs_sE2 d ≪≫ xrs_sE1 d ≪≫ xrs_sD2 d ≪≫ xrs_sD1 d ≪≫ xrs_sC d ≪≫ xrs_sAB d) :=
  (isCast_xrs_sE3 d).trans ((isCast_xrs_sE2 d).trans ((isCast_xrs_sE1 d).trans ((isCast_xrs_sD2 d).trans
    ((isCast_xrs_sD1 d).trans ((isCast_xrs_sC d).trans (isCast_xrs_sAB d))))))

end TwoDualizableData
end Cattrace
