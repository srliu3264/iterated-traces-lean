import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenEq_D1

/-! # XiRSegD1 — segment D1 of the right Ξ assembly at the Word level, γ₁-literal (ruling (α))

G3 worker a0426, 2026-10-27 (STATIONS_PLAN.md §1/§6). Part D1 of `tenStrandBraidCompatInv` (rows 51–85: the merges into s5 (HR(4,8;10) r51) and s8 (HR((2 3),8;10) r54, HS(1,9;8) r57) and the interchanges r61–81; the slot side's K2/K3 cells (xcK2_slidePair, xcK3_around8) live in step (1) with the slides (ruling (α))). Under ruling (α) the slot
side has no braid-level cell of its own between the stations `tenWordAfterD1` and `tenWordAfterC`, so the slot segment is the γ₁ part itself
written as its `rebrConj` chain: `xrs_sD1 d := (xtg_D1_nf (atoms)).symm` (XiRTenEq_D1: `xtg_D1_eq_nf` identifies the landed part with the
chain, in landable pieces), and the segment identity `xrs_D1` is that identification. Frame level in XiRSegments: `xra_sD1 := xra_frameIso d M N P (xrs_sD1 d)`,
`xra_segD1 : xra_gD1 = xra_sD1`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot side of segment D1: the γ₁ part's `rebrConj` chain at the strands' letters, read from `tenWordAfterD1` to `tenWordAfterC`. -/
def xrs_sD1 (d : TwoDualizableData A) :
    (tenWordAfterD1 A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ (tenWordAfterC A d.dual A d.dual A d.dual A d.dual d.dual A).eval :=
  (xtg_D1_nf (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).symm

/-- The segment identity of D1 at the Word level: the γ₁ part (in the chain's direction) is the slot segment. -/
theorem xrs_D1 (d : TwoDualizableData A) :
    (tenStrandBraidCompatD1 A d.dual A d.dual A d.dual A d.dual d.dual A).symm = xrs_sD1 d := by
  unfold xrs_sD1
  rw [xtg_D1_eq_nf]
  rfl

end

end TwoDualizableData

end Cattrace
