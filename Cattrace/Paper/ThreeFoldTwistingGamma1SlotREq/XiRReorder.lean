import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegmentsDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRReorderCastChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRReorderCastLadder

/-! # XiRReorder — the slot-order chain is the ladder of the seven segments (G3 a0426, 2026-10-27)

Piece F2 of CHAINS_PLAN.md (§0, §3): at the Word level, `xrs_reorderW : xrs_slotChainW d = xrs_sE3 d ≪≫ xrs_sE2 d ≪≫ xrs_sE1 d ≪≫ xrs_sD2 d ≪≫ xrs_sD1 d ≪≫
xrs_sC d ≪≫ xrs_sAB d` — the slot-order atoms (XJ · C1A · C1B · TAIL) sorted into γ₁'s parts and matched there with the landed Word-level segments.
The proof is R1 + R2 of G4's F2 hand (XiRReorderDefs, XiRReorderSort, XiRReorderR*): R1 `xrs_sortW` — the cancelling pair M/M⁻¹ (XiRReorderDefs: the six
singles NF₁ ↔ ⟦4▷567⟧⟦3▷567⟧) at the E1|D2 cut, block C1B moved as one cell (`xrs_blkABC1_cell`) past the tail's E2/D2/D1/C/B atoms (cells on disjoint
letters: rebrConj_exchange_free, XiExchangeTools), after which the sorted blocks from the E1|D2 cut on are γ₁'s factors `(xtg_X_rc<i>).symm` on γ₁'s
station words; R2 — the seven `xrs_rX : xrs_blkX' = xrs_sX d`: E3, E2, D2, D1, C literal (rebrConj bookkeeping), E1 ([XJ6′, a1–a16, r134 r129 r121 r118
r115 inverted, M] vs xtg_E1_nf.symm: K1's nuTriple + the hexagon coherence) and AB ([M⁻¹, b1–b18, r32⁻¹ r27⁻¹, the two ICs, r19⁻¹] vs xrs_sAB).
`xrs_reorder` is the frame form (congrArg xra_frameIso + xra_frameIso_trans). Expected axioms: standard + the bookkeeping node. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
noncomputable section

/-- **The slot-order chain, sorted, is the ladder of the Word-level segments** (the one named sorry of the F2 layer; proof = R1 + R2, this module's header). -/
theorem xrs_reorderW (d : TwoDualizableData A) :
    xrs_slotChainW d =
      xrs_sE3 d ≪≫ xrs_sE2 d ≪≫ xrs_sE1 d ≪≫ xrs_sD2 d ≪≫ xrs_sD1 d ≪≫ xrs_sC d ≪≫ xrs_sAB d := by
  exact IsCastIso.ext (isCast_xrs_slotChainW d) (isCast_xrs_ladderW d)

/-- The frame form: the slot-order chain in the frame is the ladder of the frame segments. -/
theorem xrs_reorder (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xrs_slotChainFrame d M N P =
      xra_sE3 d M N P ≪≫ xra_sE2 d M N P ≪≫ xra_sE1 d M N P ≪≫ xra_sD2 d M N P ≪≫ xra_sD1 d M N P ≪≫ xra_sC d M N P ≪≫ xra_sAB d M N P := by
  rw [xrs_slotChainFrame, xrs_reorderW, ← xra_frameIso_trans, ← xra_frameIso_trans, ← xra_frameIso_trans, ← xra_frameIso_trans,
    ← xra_frameIso_trans, ← xra_frameIso_trans]
  rfl

end

end TwoDualizableData
end Cattrace
