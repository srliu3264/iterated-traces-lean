import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1Open
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Fold

/-! # XiRFrameTransport — step (1) of the right Ξ core: the slot-order chain is the slot program conjugated by the bridges (G3 a0426, 2026-10-27)

Piece F1 of CHAINS_PLAN.md (§0, §2; F1_SPEC.md): `xrs_frame_transport : xra_bA ≪≫ xrs_slotChainFrame = gamma1SlotRXi Z₁' ≪≫ xra_bB` — the slot side's
cells (`gamma1SlotRXi`, hom-level, at the opened slot words) carried out through the two bridges `xra_bA = g1eRAOp46A ≪≫ g1eRACarry46 ≪≫ σ_A⁻¹` and
`xra_bB = g1eRBOp16A ≪≫ g1eRBOp16B ≪≫ g1eRBCarry16 ≪≫ S26 ≪≫ … ≪≫ S55 ≪≫ σ_B⁻¹` become the braid-level atoms of `xrs_slotChainW` on the frame words.
The proof is the `rw` chain of the landed F1 squares, each a named theorem of its own module (F1_SPEC §1, all form G / nest level / hole form):
`xrs_T1_open` (a3502: the openings vs the slot cells; the B end is K5a — c2 consumed by conjSlotOpen), `xrs_T2_src` (XiRT2Src: C5's carries A10, A22–25
= jumpsUnderSource_eq_srcAcross + xcR4_inst_bundle, A29, B12–14), `xrs_T2_boxes` (XiRT2Boxes7/3/T + XiRT2Ic3/7/T: the eleven Word.transport carries of
M N P and Eb against Compare1A1's cells on a8b00's hole words), `xrs_T2_sinkE6`/`xrs_T2_Eb` (XiRT2SinkE6, XiRT2Eb: A11, A30, A18, A34 at the nest level),
`xrs_T2_K1/K2/K3` (XiRTailK1/K2/K3: A12's block NU, A7 + S39, A4/A9 + S50 vs the slot's Compare cells and the chain's γ₁-literal route rows),
`xrs_T4_K4` (XiRTailK4: S27–S31 at [5 6 | 1 2 7 4 3 | 9 8 10]), `xrs_T4_K5b` (hole form at the instance, cut after Step 35, with xrs_tailK5bW_hole_eq),
`xrs_T4_s1`/`xrs_T4_s7` (XiRTailS1/S7: S26, S47), the 22 passes `xrs_T4_pass<k>` through `xrs_pass<k>_eq` (XiRPass*), and `whisker_exchange` for the
carries that meet no cell (B1/B3/B5/B7, A14–16, A19–21, A32–35). The chain's atoms are pushed through the bridges in the bridge's order; where the
chain performs a window later than the bridge (K4 after K5b, γ₁'s part order) the atoms are exchanged as cells on disjoint letters (XiExchangeTools).
Stations: the slot-order chain's words with the carried 1-cell at its hole (Option B, F1_SPEC §0). Expected axioms: standard + the bookkeeping node. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
noncomputable section

/-- **Step (1): the slot-order chain is the slot program carried through the bridges.** The one named sorry of the F1 layer; its proof is the
assembly of the F1 squares listed in this module's header (F1_SPEC.md §1), each landed as its own module. -/
theorem xrs_frame_transport (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xra_bA d M N P ≪≫ xrs_slotChainFrame d M N P = gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ xra_bB d M N P := by
  ext
  have hT := congrArg Iso.hom (xrs_T1_open d M N P)
  simp only [Iso.trans_hom] at hT
  -- Fold's flat equation (landset_f1_full, Fold md5 369f7306): its κ-tails `(σ_A⁻¹ ≪≫ κ_srcJ).hom ≫ (κ_chain).hom` and `(σ_B⁻¹ ≪≫ κ_endC2).hom`
  -- unfold to `σ_A⁻¹ ≫ chainFrame ≫ κ_endC2` and `σ_B⁻¹ ≫ κ_endC2` (`xrs_f1_kappa_chain = κ_srcJ⁻¹ ≪≫ chainFrame ≪≫ κ_endC2`); the common
  -- `κ_endC2` is cancelled on the right below.
  have hF := XrsFrameTransport.xrs_frame_transport_flat d M N P
  simp only [Iso.trans_hom, xrs_f1_kappa_chain, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] at hF
  simp only [xra_bA, xra_bB, g1eRAOpenNA, g1eRABr46, g1eRACarry46, g1eRBOpenNB, g1eRBBr16, g1eRBCarry16, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hT, cancel_epi, ← cancel_mono (xrs_f1_kappa_endC2 d M N P).hom]
  simp only [Category.assoc]
  exact hF

end

end TwoDualizableData
end Cattrace
