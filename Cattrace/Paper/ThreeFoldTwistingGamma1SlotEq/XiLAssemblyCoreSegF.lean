import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyTenChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoresZ

/-! # `XiLAssemblyCoreSegF`: SEG-F, part 1 — γ₁'s chain is the left's five segments

G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegF`; prefix `xlc_`.
`xlc_gammaChain_eq : xra_gammaChain = xlc_chain` (= `xlc_segJ ≪≫ xlc_segLift ≪≫ xlc_segIC ≪≫ xlc_segS1 ≪≫ xlc_segC2`): by `xla_tenChain_eq`
(γ₁'s chain is the frame iso of `xla_tenIso = rebr ≪≫ (xL_tenPi)⁻¹ ≪≫ rebr`), `xla_coresZ` (`(xL_tenPi)⁻¹ = (xL_coresSlot)⁻¹ ≪≫ xcLS1_cell`),
`xra_frameIso_trans`, `Iso.trans_symm`, `rebr_symm`, the adjacent `rebr` pairs composing (`xla_tenChain_rebr_trans_assoc`, TenChain), and the textual word identities
`xL_tpEnd = xcLE3_Wend`, `xcLA_W0 = xcLS1_WPi` (`rfl`). Axioms: standard + the leaves of the two glue lemmas (the TenEq statements, `xL_tenZ`,
`xcLD2_core`, BK, `Cell.eval_unique`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

theorem xlc_tpEnd_eq (d : TwoDualizableData A) : xL_tpEnd (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) = xcLE3_Wend (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) := rfl

theorem xlc_WPi_eq (d : TwoDualizableData A) : xcLA_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) = xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A) := rfl

/-- **SEG-F, part 1: γ₁'s chain is the left's five segments.** -/
theorem xlc_gammaChain_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gammaChain d M N P = xlc_chain d M N P := by
  rw [xla_tenChain_eq]
  unfold xlc_chain xlc_segJ xlc_segLift xlc_segIC xlc_segS1 xlc_segC2 xla_tenIso
  rw [xla_coresZ]
  simp only [xra_frameIso_trans, Iso.trans_symm, Iso.trans_assoc, rebr_symm, xla_tenChain_rebr_trans_assoc, rebr_refl, Iso.refl_trans,
    Iso.symm_self_id_assoc]

end

end TwoDualizableData

end Cattrace
