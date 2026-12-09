import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASrcRows

/-! # `XiLAssemblyCoreSegASrc`: SEG-A, the source passage — the block square, proved modulo the two rows landing elsewhere

Module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASrc`. `xlc_segA_srcBlockP_of` is the LEFT HOLDER's proof of the source
square (G3, 2026-10-30, `segA/SegA_blocks_draft8.lean`, md5 9df340bc: `IsCastIso.ext` of the two sides from the rows of `XiLAssemblyCoreSegASrcRows`;
packaged here verbatim with its regrouping rows by the G3 worker for the source square, 23:25Z). Its conclusion is the statement of
`xlc_segA_srcBlock` (`XiLAssemblyCoreSegABlocks`) and its three hypotheses are the two rows that land elsewhere: `rebr_isCast` (G4's
`ThreeFoldBraidCompat/EvalIsCast`) at the two `rebr`s of `xlc_segA_Z0` and `xlc_segA_Zmid`, and `Word.transport_isCast` (G2's `TransportCast`,
Phase B) at the one-hole transport of `xlc_srcThrough` — until it lands, the named `sorry` `xlcs_transport_isCast_srcIns` of
`XiLAssemblyCoreSegAStubs`. The theorem `xlc_segA_srcBlock` itself is closed in Blocks' re-land (the statement must not be stated a second time:
`tools/import_prune_check.py` rule 5), by
`xlc_segA_srcBlockP_of d M N P (rebr_isCast _ _ _) (rebr_isCast _ _ _) (xlcs_transport_isCast_srcIns d)`
(Blocks importing this module, Stubs and EvalIsCast). No `sorry` here. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
noncomputable section

theorem xlc_isCast_regZ {x₀ x₁ x₂ x₃ x₄ y : B} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₄ : x₂ ⟶ x₃} {b₃ : x₃ ⟶ x₄} {blk : x₀ ⟶ x₄}
    {Z : b₁ ≫ (b₂ ≫ (b₄ ≫ b₃)) ≅ blk} (hZ : IsCastIso Z) (R : x₄ ⟶ y) : IsCastIso (xlc_regZ Z R) :=
  IsCastIso.trans (IsCastIso.trans (IsCastIso.whiskerLeftIso _ (IsCastIso.trans (IsCastIso.whiskerLeftIso _ (IsCastIso.associator _ _ _).symm)
    (IsCastIso.associator _ _ _).symm)) (IsCastIso.associator _ _ _).symm) (IsCastIso.whiskerRightIso hZ _)

theorem xlc_isCast_gamma1SlotPiJ_eq (d : TwoDualizableData A) : IsCastIso (gamma1SlotPiJ_eq d) := by
  unfold gamma1SlotPiJ_eq; exact IsCastIso.refl _

/-- the regrouping on word 3 is a cast once `rebr` is (`rebr_isCast`, EvalIsCast, pending) -/
theorem xlc_isCast_rho3_of (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hr0 : IsCastIso (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d))) : IsCastIso (xlc_segA_rho3 d M N P) := by
  unfold xlc_segA_rho3 xlc_segA_Z0
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_regZ (IsCastIso.trans (xlc_isCast_gamma1SlotPiJ_eq d) hr0) _))))))
theorem xlc_isCast_rho7_of (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hrm : IsCastIso (rebr (gamma1PiJWord d) (xlc_WA d)
      ((show (gamma1PiJWord d).braids = (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).braids from rfl).trans (xlc_brJA d)))) :
    IsCastIso (xlc_segA_rho7 d M N P) := by
  unfold xlc_segA_rho7 xlc_segA_Zmid
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_regZ hrm _)))))))

set_option maxHeartbeats 4000000 in
/-- **The source square, modulo the two rows landing elsewhere** (`rebr_isCast`: EvalIsCast; `Word.transport_isCast`: TransportCast): both sides are
casts between the same 1-cells, `IsCastIso.ext`. -/
theorem xlc_segA_srcBlockP_of (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hr0 : IsCastIso (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d)))
    (hrm : IsCastIso (rebr (gamma1PiJWord d) (xlc_WA d)
      ((show (gamma1PiJWord d).braids = (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).braids from rfl).trans (xlc_brJA d))))
    (ht : IsCastIso (Word.transport (xL_srcIns d) (xL_A1W0 d))) :
    g1eACarry35Step4 d M N P ≪≫ g1eACarry35Step5 d M N P ≪≫ g1eACarry35Step6 d M N P ≪≫ g1eACarry35Step7 d M N P ≪≫ xlc_segA_rho7 d M N P =
      xlc_segA_rho3 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (xlc_srcThrough d (xL_A1W0 d)) _ ≪≫ α_ _ _ _)))))) :=
  IsCastIso.ext
    (IsCastIso.trans (xlc_isCast_step4 d M N P) (IsCastIso.trans (xlc_isCast_step5 d M N P) (IsCastIso.trans (xlc_isCast_step6 d M N P)
      (IsCastIso.trans (xlc_isCast_step7 d M N P) (xlc_isCast_rho7_of d M N P hrm)))))
    (IsCastIso.trans (xlc_isCast_rho3_of d M N P hr0) (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj (xlc_isCast_srcThrough_of d _ ht)))))))))

end
end TwoDualizableData
end Cattrace
