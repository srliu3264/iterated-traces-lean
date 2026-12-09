import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenEq_D2

/-! # XiRSegD2 — segment D2 of the right Ξ assembly at the Word level, γ₁-literal (ruling (α))

G3 worker a0426, 2026-10-27 (STATIONS_PLAN.md §1/§6). Part D2 of `tenStrandBraidCompatInv` (rows 86–114: the hexagons HS r86/r89, YB r93, HS r97, IC r102/r107 and D7 = ν(8,9) r112; the slot side's K3 cells (xcK3_around8/4, Step50) live in step (1) (ruling (α))). Under ruling (α) the slot
side has no braid-level cell of its own between the stations `tenWordAfterD2` and `tenWordAfterD1`, so the slot segment is the γ₁ part itself
written as its `rebrConj` chain: `xrs_sD2 d := (xtg_D2_nf (atoms)).symm` (XiRTenEq_D2: `xtg_D2_eq_nf` identifies the landed part with the
chain, in landable pieces), and the segment identity `xrs_D2` is that identification. Frame level in XiRSegments: `xra_sD2 := xra_frameIso d M N P (xrs_sD2 d)`,
`xra_segD2 : xra_gD2 = xra_sD2`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot side of segment D2: the γ₁ part's `rebrConj` chain at the strands' letters, read from `tenWordAfterD2` to `tenWordAfterD1`. -/
def xrs_sD2 (d : TwoDualizableData A) :
    (tenWordAfterD2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ (tenWordAfterD1 A d.dual A d.dual A d.dual A d.dual d.dual A).eval :=
  (xtg_D2_nf (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).symm

/-- The segment identity of D2 at the Word level: the γ₁ part (in the chain's direction) is the slot segment. -/
theorem xrs_D2 (d : TwoDualizableData A) :
    (tenStrandBraidCompatD2 A d.dual A d.dual A d.dual A d.dual d.dual A).symm = xrs_sD2 d := by
  unfold xrs_sD2
  rw [xtg_D2_eq_nf]
  rfl

end

end TwoDualizableData

end Cattrace
