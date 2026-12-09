import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABoxRows

/-! # `XiLAssemblyCoreSegABox`: SEG-A, the box passage and the end — the block square, proved

G3 worker (K5B_T35) for the SEG-A hand (left holder of `gamma1Slot_xi`), 2026-10-30; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABox`. `xlc_segA_boxBlockP_of` is the statement of `xlc_segA_boxBlock`
(`XiLAssemblyCoreSegABlocks`) under the three transport hypotheses in the exact forms of the shared `XiLAssemblyCoreSegAStubs`; Blocks imports
this module and closes its `sorry` by `xlc_segA_boxBlockP_of d M N P (xlcs_transport_isCast_boxIns d P) (xlcs_transport_isCast_jaux19 d P)
(xlcs_transport_isCast_jaux20 d P)`. Proved by `IsCastIso.ext` from the rows of `XiLAssemblyCoreSegABoxRows`: both sides are casts between
the same two 1-cells. The statement is the landed Blocks' text (its right side opens with the left holder's regrouping
`xlc_segA_rho16 = whiskerLeftIso⁷ (xlc_regZ (xlc_segA_Zmid d) _)`, `XiLAssemblyCoreSegAZ`, through `XiLAssemblyCoreSegASrcRows`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **SEG-A, the box passage and the end** (the statement of `xlc_segA_boxBlock` under the three transport hypotheses `hB`, `h19`, `h20`,
the shared stubs' forms), PROVED: both sides are casts between the same 1-cells (`xlcb_isCast_step38–41`, `xlcb_isCast_sigmaA`,
`xlcb_isCast_segJ`; `xlcb_isCast_regZ` with `xlcb_isCast_Zmid` for `xlc_segA_rho16`, `xlcb_isCast_boxThrough`), so they are equal by `IsCastIso.ext`. -/
theorem xlc_segA_boxBlockP_of (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hB : IsCastIso (Word.transport (xla_boxIns d P) (xL_A1W0 d))) (h19 : IsCastIso (gamma1JAux19 d P)) (h20 : IsCastIso (gamma1JAux20 d P)) :
    gamma1JStep38 d M N P ≪≫ gamma1JStep39 d M N P ≪≫ gamma1JStep40 d M N P ≪≫ gamma1JStep41 d M N P ≪≫
        (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm ≪≫ xlc_segJ d M N P =
      xlc_segA_rho16 d M N P ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (xlc_boxThrough d P (xL_A1W0 d)) _ ≪≫ α_ _ _ _))))))) := by
  have h38 := xlcb_isCast_step38 d M N P
  have h39 := xlcb_isCast_step39 d M N P h19
  have h40 := xlcb_isCast_step40 d M N P
  have h41 := xlcb_isCast_step41 d M N P h20
  have hσ := xlcb_isCast_sigmaA d M N P
  have hJ := xlcb_isCast_segJ d M N P
  have hR : IsCastIso (xlc_segA_rho16 d M N P) := by
    unfold xlc_segA_rho16
    exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlcb_isCast_regZ (xlcb_isCast_Zmid d) _)))))))
  have hBT := xlcb_isCast_boxThrough d P hB
  exact IsCastIso.ext (h38.trans (h39.trans (h40.trans (h41.trans (hσ.symm.trans hJ)))))
    (hR.trans
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj hBT)))))))))

end

end TwoDualizableData
end Cattrace
