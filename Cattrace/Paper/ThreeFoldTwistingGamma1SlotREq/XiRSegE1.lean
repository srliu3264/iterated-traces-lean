import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRTenEq_E1

/-! # XiRSegE1 — segment E1 of the right Ξ assembly at the Word level, γ₁-literal PLACEHOLDER (lead's option (a), 07:48Z)

G3 worker a0426, 2026-10-27 (STATIONS_PLAN.md §1/§6). Part E1 of `tenStrandBraidCompatInv` (rows 115–142 of xi_ten_table.txt) between the
stations `tenWordAfterE1` and `tenWordAfterD2`; the γ₁ rows (a3502, 07:56Z): HS(2;(3 4);8) r115, HS(2;(3 4);9) r118, HS(2;3;10) r121, the merge
HS⁻¹(3,4;(5 6 7)) r126, the interchanges icW'⁻¹ ⟦2▷7⟧/⟦(3 4)▷8⟧ r129 and ⟦(1 2)▷(5 6)⟧/⟦(3 4)▷8⟧ r134, the merge HR⁻¹((3 4);(5 6 7),8) r139, with
rebr/nb_assocW bookkeeping — seven groups `xtg_E1_grp1…7` in `xtg_E1_nf`. Unlike C/D1/D2/E3, the slot side DOES have braid-level cells of its own in this segment: NA's XCELL
cells A12 (the block NU of s8a·s8b) and A42 (IC) and the lifted Compare-1A1 / Compare-1B1⁻¹ pieces, interleaved with the γ₁ rows in the slot order
of a3502's `xrs_slotChainFrame` (SEGMENTS_FORMS §5): they replace the splitting order of r115–126/139 and come from the step-(1) pasting
(`xrs_frame_transport`). Lead's decision (a) of 07:56Z: until that pasting exists, `xrs_sE1` is the γ₁ part LITERALLY (a0426's `xtg_E1_nf`, XiRTenEq_E1)
and `xrs_E1` the identification — a proved placeholder: when the slot order arrives, the def body of `xrs_sE1` is re-stated (the slot chain) and
`xrs_E1` re-proved by the rebrConj identities (nu_braidNat_rebrConj for the block NU, icW_natural_*_rebrConj, rebrConj_exchange on disjoint supports);
the statement text of `xrs_E1` and the frame lines in XiRSegments (`xra_sE1 := xra_frameIso d M N P (xrs_sE1 d)`, `xra_segE1 : xra_gE1 = xra_sE1`)
do not change. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot side of segment E1: the γ₁ part's `rebrConj` chain at the strands' letters, read from `tenWordAfterE1` to `tenWordAfterD2`. -/
def xrs_sE1 (d : TwoDualizableData A) :
    (tenWordAfterE1 A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ (tenWordAfterD2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval :=
  (xtg_E1_nf (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).symm

/-- The segment identity of E1 at the Word level: the γ₁ part (in the chain's direction) is the slot segment. -/
theorem xrs_E1 (d : TwoDualizableData A) :
    (tenStrandBraidCompatE1 A d.dual A d.dual A d.dual A d.dual d.dual A).symm = xrs_sE1 d := by
  unfold xrs_sE1
  rw [xtg_E1_eq_nf]
  rfl

end

end TwoDualizableData

end Cattrace
