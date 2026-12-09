import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssembly
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPi
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqA
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqB
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqC
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE3

/-! # `XiLAssemblyTenChain`: γ₁'s chain in the frame is the left's ten chain (glue of `XiCoreL_TenEqA … E3`)

PROOF-ONLY RE-LAND (G3 left holder, 2026-10-30): statement byte-identical; proof = `xra_gammaChain_eq`, the eight `xL_tenEq<P>` under `tenStrandBraidCompat = tenStrandBraidCompatInv.symm`, `Iso.trans_symm`, `rebr_symm`, the adjacent `rebr` pairs cancelling (`xla_tenChain_rebr_trans_assoc`, `rebr_refl`).
FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:46Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyTenChain`); one `sorry` (`xla_tenChain_eq`);
helpers `xla_tenIso*`. Profile: glue — `rw` of the eight landed statements `xL_tenEqA … xL_tenEqE3` (XiCoreL_TenEq*) into `xra_gammaChain`
(XiRAssembly: the eight station isos `xra_frameIso (tenStrandBraidCompat<P> …).symm`), `Iso.trans_symm`, the inner `rebr` pairs cancelling
(`rebr_trans`, `rebr_symm`, `rebr_refl`), `xra_frameIso_trans`/`_symm`. Part of the F7 assembly skeleton `XiLAssembly` (CORES_L.md §3.4.F7). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

theorem xla_tenIso_br1 (d : TwoDualizableData A) :
    (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).braids = (xL_tpEnd (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [tenWordJ, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xla_tenIso_br2 (d : TwoDualizableData A) :
    (xcLA_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A).braids := by
  simp only [tenWordC2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- γ₁'s `Ξ = (Ξ⁻¹)⁻¹ : Π_J → Π'` as the left's Word chain: `rebr ≪≫ (xL_tenPi atoms)⁻¹ ≪≫ rebr` (the eight `XiCoreL_TenEq`s composed, their
inner `rebr`s cancelling). -/
def xla_tenIso (d : TwoDualizableData A) : (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval :=
  (rebr (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (xL_tpEnd (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xla_tenIso_br1 d) : _ ≅ _) ≪≫ (xL_tenPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).symm ≪≫
    (rebr (xcLA_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (xla_tenIso_br2 d) : _ ≅ _)

/-- `rebr w₁ w₂ ≪≫ (rebr w₂ w₃ ≪≫ η) = rebr w₁ w₃ ≪≫ η`: `rebr_trans` under a right-nested composite (the shape `simp only [Iso.trans_assoc]` leaves). -/
theorem xla_tenChain_rebr_trans_assoc {s t : Obj B} (w₁ w₂ w₃ : Word s t) (h₁₂ : w₁.braids = w₂.braids) (h₂₃ : w₂.braids = w₃.braids)
    {X : s.eval ⟶ t.eval} (η : w₃.eval ≅ X) :
    (rebr w₁ w₂ h₁₂ : _ ≅ _) ≪≫ ((rebr w₂ w₃ h₂₃ : _ ≅ _) ≪≫ η) = (rebr w₁ w₃ (h₁₂.trans h₂₃) : _ ≅ _) ≪≫ η := by
  rw [← Iso.trans_assoc, rebr_trans]

/-- **γ₁'s `Ξ` is the left's ten chain**: `tenStrandBraidCompat` at the atoms, typed at the Words, is `xla_tenIso` (the eight `xL_tenEq<P>`
composed and inverted; the inner `rebr` pairs cancel). -/
theorem xla_tenChain_compat_eq (d : TwoDualizableData A) :
    (tenStrandBraidCompat A d.dual A d.dual A d.dual A d.dual d.dual A :
        (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval) =
      xla_tenIso d := by
  simp only [tenStrandBraidCompat, tenStrandBraidCompatInv, xL_tenEqA, xL_tenEqB, xL_tenEqC, xL_tenEqD1, xL_tenEqD2, xL_tenEqE1,
    xL_tenEqE2, xL_tenEqE3, xla_tenIso, xL_tenPi, Iso.trans_symm, Iso.trans_assoc, rebr_symm, xla_tenChain_rebr_trans_assoc, rebr_refl,
    Iso.refl_trans]

/-- **γ₁'s chain is the left's ten chain** (glue of `xL_tenEqA … E3`): the eight station isos `xra_gE3 ≪≫ … ≪≫ xra_gA` are the frame iso of
`xla_tenIso`. Proof: `xra_gammaChain_eq`, `tenStrandBraidCompat = tenStrandBraidCompatInv.symm`, the eight `xL_tenEq<P>` rewritten into the
eight parts, `Iso.trans_symm`, the inner `rebr` pairs `rebr_trans`/`rebr_symm`/`rebr_refl`, `xra_frameIso` congruence. -/
theorem xla_tenChain_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xra_gammaChain d M N P = xra_frameIso d M N P (xla_tenIso d) := by
  rw [xra_gammaChain_eq, xla_tenChain_compat_eq]

end

end TwoDualizableData

end Cattrace
