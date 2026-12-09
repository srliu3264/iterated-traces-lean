import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegmentsDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainsOfPieces
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRReorder

/-! # XiRSegments — the right Ξ core as an equality of two frame chains (v4: `xra_chains_eq` proved from the two pieces; G3 a0426, 2026-10-27)

v4 of the segment layer. The definitions and the seven frame identities are in XiRSegmentsDefs (byte-identical to v3); `xra_chains_eq`, the core
identity in the shape XiRAssembly consumes, is proved here by `xrs_chains_of_pieces` (XiRChainsOfPieces) from the two pieces of CHAINS_PLAN.md:
`xrs_frame_transport` (XiRFrameTransport, step (1): the slot program carried through the bridges IS the slot-order chain `xrs_slotChainFrame`) and
`xrs_reorder` (XiRReorder: the slot-order chain sorted is the ladder of the seven segments). The slot-order chain is XiRChainDefsChain's
`xrs_slotChainW` = XJ · C1A q · C1B q · TAIL (XiRChainDefsXJ, XiRChainDefsC1/C1B, a8b00's XiRChainDefsTail*). The layer's named sorries are now the two
pieces, each the `rw` assembly of landed squares (F1_SPEC.md) resp. of G4's XiRReorder* modules. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The two frame chains are equal** — the right Ξ core as the station ladder (proved in v4 from the two pieces; the plan is CHAINS_PLAN.md,
STATIONS_PLAN.md §1/§6 and SEGMENTS_FORMS.md §5): `xrs_slotChain₀ = xrs_slotChainFrame` (a3502's step (1), the xrc_ squares
cell by cell), `xrs_slotChainFrame = xra_sE3 ≪≫ xra_sE2 ≪≫ xra_sE1 ≪≫ xra_sD2 ≪≫ xra_sD1 ≪≫ xra_sC ≪≫ xra_sAB` (the reordering by
`rebrConj_exchange` at the station words `xiRWordA tenWordAfterX`), and the seven segment identities `xra_gX = xra_sX` with the cores at their
instances (xcK1_triple + xcK1b_slot, xcK2_slidePair + K2b*, xcK3_around8/4 + K3b*, xcK4_sinkHalves + K4b*, XiCoreK5b + K5bLink + K5bOpen,
xcR4_inst_bundle, the rebrConj bookkeeping of K5a and the hexagons) — then `rw` through the ladder. Expected axioms: standard + the
bookkeeping node. -/
theorem xra_chains_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xra_gammaChain d M N P = xrs_slotChain₀ d M N P := by
  exact xrs_chains_of_pieces d M N P (xrs_slotChainFrame d M N P) (xrs_frame_transport d M N P) (xrs_reorder d M N P)

end

end TwoDualizableData

end Cattrace
