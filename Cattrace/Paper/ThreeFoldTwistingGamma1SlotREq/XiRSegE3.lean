import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenEq_E3

/-! # XiRSegE3 — segment E3 of the right Ξ assembly at the Word level, γ₁-literal (ruling (α))

G3 worker a0426, 2026-10-27 (STATIONS_PLAN.md §1/§6). Part E3 of `tenStrandBraidCompatInv` (rows ~165–218: beta2's splits (the (1 2) pair against 5 6 7 8, 9 10); the slot side's C4 content (xcR4_inst_bundle, the carries A22–28) lives in step (1) (ruling (α); C4 = not a carry, a3502)). Under ruling (α) the slot
side has no braid-level cell of its own between the stations `tenWordJ` and `tenWordAfterE2`, so the slot segment is the γ₁ part itself
written as its `rebrConj` chain: `xrs_sE3 d := (xtg_E3_nf (atoms)).symm` (XiRTenEq_E3: `xtg_E3_eq_nf` identifies the landed part with the
chain, in landable pieces), and the segment identity `xrs_E3` is that identification. Frame level in XiRSegments: `xra_sE3 := xra_frameIso d M N P (xrs_sE3 d)`,
`xra_segE3 : xra_gE3 = xra_sE3`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot side of segment E3: the γ₁ part's `rebrConj` chain at the strands' letters, read from `tenWordJ` to `tenWordAfterE2`. -/
def xrs_sE3 (d : TwoDualizableData A) :
    (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ (tenWordAfterE2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval :=
  (xtg_E3_nf (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).symm

/-- The segment identity of E3 at the Word level: the γ₁ part (in the chain's direction) is the slot segment. -/
theorem xrs_E3 (d : TwoDualizableData A) :
    (tenStrandBraidCompatE3 A d.dual A d.dual A d.dual A d.dual d.dual A).symm = xrs_sE3 d := by
  unfold xrs_sE3
  rw [xtg_E3_eq_nf]
  rfl

end

end TwoDualizableData

end Cattrace
