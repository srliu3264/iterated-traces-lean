import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegmentsDefs

/-! # XiRChainsOfPieces — the core identity from the two pieces of the frame plan, for ANY slot-order chain (G3 a0426, 2026-10-27)

CHAINS_PLAN.md §0: `xra_chains_eq : xra_gammaChain = xrs_slotChain₀` follows by Iso algebra from `xrs_frame_transport`
(`xra_bA ≪≫ F = gamma1SlotRXi Z₁' ≪≫ xra_bB`) and `xrs_reorder` (`F = xra_sE3 ≪≫ … ≪≫ xra_sAB`) for the slot-order chain `F = xrs_slotChainFrame`
— and the argument does not depend on what `F` is. Stated here for an arbitrary frame iso `F` between the two end stations, proved from
`xra_gammaChain`'s definition and the seven frame identities `xra_segX` (XiRSegments v3, all proved), so that XiRSegments v4 can take
`xra_chains_eq := xrs_chains_of_pieces _ xrs_frame_transport xrs_reorder` once XiRChainDefsTail fixes `F`. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The two frame chains are equal, given the two pieces for a slot-order chain `F`.** -/
theorem xrs_chains_of_pieces (d : TwoDualizableData A) (M N P : A ⟶ A)
    (F : xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A))
    (hT : xra_bA d M N P ≪≫ F = gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ xra_bB d M N P)
    (hR : F = xra_sE3 d M N P ≪≫ xra_sE2 d M N P ≪≫ xra_sE1 d M N P ≪≫ xra_sD2 d M N P ≪≫ xra_sD1 d M N P ≪≫ xra_sC d M N P ≪≫
      xra_sAB d M N P) :
    xra_gammaChain d M N P = xrs_slotChain₀ d M N P := by
  have hF : F = xrs_slotChain₀ d M N P := by
    rw [xrs_slotChain₀, ← hT, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  rw [← hF, hR, xra_gammaChain, xra_segAB, xra_segC, xra_segD1, xra_segD2, xra_segE1, xra_segE2, xra_segE3]

end TwoDualizableData
end Cattrace
