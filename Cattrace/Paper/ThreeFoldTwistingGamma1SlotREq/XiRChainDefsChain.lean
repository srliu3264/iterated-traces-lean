import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsXJ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsC1B
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsTailBlk

/-! # XiRChainDefsChain — the slot-order chain assembled (CHAINS_PLAN.md §1, final form; G3 a0426, 2026-10-27)

`xrs_slotChainW = XJ · rebr · C1A q · rebr · C1B q · rebr · TAIL` with `q = xrs_tqI d` = s8b · beta4 · beta2 · beta3 (a8b00's word, XiRChainDefsTailWords/Blk), the
stations of the blocks linked by `rebr` (equal braids, different bracketing), and `xrs_slotChainFrame := xra_frameIso (xrs_slotChainW)` — the F0
definition the pieces `xrs_frame_transport` (F1) and `xrs_reorder` (F2) are stated about. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
set_option linter.unusedSimpArgs false

/-- Block XJ's end station is block C1A's start station up to bracketing. -/
noncomputable def xrs_rebr_xj_c1A (d : TwoDualizableData A) : (xrs_xjW1 d).eval ≅ (xrs_c1W0 d (xrs_tqI d)).eval :=
  rebr (xrs_xjW1 d) (xrs_c1W0 d (xrs_tqI d)) (by simp only [tenWordJ, tenWordC2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

/-- Block C1B's end station is the tail's start station up to bracketing (a8b00's `xrs_tWI0_braids_c1bW18`). -/
noncomputable def xrs_rebr_c1B_tail (d : TwoDualizableData A) : (xrs_c1bW18 d (xrs_tqI d)).eval ≅ (xrs_tWI0 d).eval :=
  rebr (xrs_c1bW18 d (xrs_tqI d)) (xrs_tWI0 d) (xrs_tWI0_braids_c1bW18 d)

/-- The tail's end station is `tenWordC2` up to bracketing (a8b00's `xrs_tW48_braids_tenWordC2`). -/
noncomputable def xrs_rebr_tail_c2 (d : TwoDualizableData A) : (xrs_tWI48 d).eval ≅ (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval :=
  rebr (xrs_tWI48 d) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (by simp only [tenWordJ, tenWordC2, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

/-- **The slot-order chain** at the Word level, from `tenWordJ` to `tenWordC2`. -/
noncomputable def xrs_slotChainW (d : TwoDualizableData A) :
    (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval :=
  xrs_blkXJ d ≪≫ xrs_rebr_xj_c1A d ≪≫ xrs_blkC1A d (xrs_tqI d) ≪≫ xrs_rebr_c1A_c1B d (xrs_tqI d) ≪≫ xrs_blkC1B d (xrs_tqI d) ≪≫
    xrs_rebr_c1B_tail d ≪≫ xrs_blkTail d ≪≫ xrs_rebr_tail_c2 d

/-- **The slot-order chain in the frame**: the slot side of `xra_chains_eq`'s two pieces. -/
noncomputable def xrs_slotChainFrame (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_slotChainW d)

end TwoDualizableData
end Cattrace
