import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXi
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBReorder
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBRungs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBBlocks
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBLadder

/-! # `XiLAssemblyCoreSegB`: SEG-B — the B opening's carries 1–39 with the two bridges are the transport-form carry at `xL_B1W0`

STATEMENT MODULE (G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegB`;
prefix `xlc_`; one `sorry`, `xlc_segB`; helper `xlc_brAZ39`). Part of `xla_core` v2 (XiLAssembly): the B side of the left Ξ core between the tail
opening and the sink's carries (`xcLS1_tail`, which starts at `xcLS1_Word39b`).

## Statement
`Step1 ≪≫ … ≪≫ Step39 ≪≫ xcLS1_bridge1 ≪≫ xcLS1_bridge2 = xlc_openT_B ≪≫ xlc_whiskT (rebr PiPrime_slot (xL_B1W0 at A)) ≪≫ xlc_carryT (xL_B1W0 d)
≪≫ xlc_segIC ≪≫ frameIso (rebr xcLAZ_W0 xcLS1_W39braid) ≪≫ (xlc_c7ToEnd _)⁻¹ ≪≫ xlc_regroup39⁻¹`, as isos `g1eBOpen39 ≅ xcLS1_Word39b`.
Left: G4's carry moves 1–39 of `g1eBCarry39` (`E8, C7, P` past `Ed, Ca` (1–6), `E6` past `s8` (7), `E8` past `s8, E6, s7` (8–10), across `s6`
(11), past `s5` (12), across `s4, s3, s2, G2b, G2a` (13–17), past `G1, N, M, C5, Eb, C1` (18–23), `C7` past `s8, E6` (24, 25), `P` past `s8, E6,
C7, s7` (26–29), across `s6` (30), past `s5` (31), across `s4 … G2a` (32–36), past `G1` (37), `G2a, G2b` past `G1` (38, 39 = `xla_icEq`)) and the
two bridge moves of `XiCoreL_S1Id.Defs` (`s8` past `E6`, `s8` past `C7`: word 39 → `xcLS1_Word39b`, the frame-Z letters contiguous, the sink first in
the tail). Right: the ten braid factors regrouped and identified with the slot's word (`xlc_openT_B`), the `rebr` to `xL_B1W0` at `A`
(`xla_slotA_br2`), the carry in TRANSPORT form at `xL_B1W0` (`xlc_carryT`: `E8`/`P` through Π'^Z as `(Word.transport _ (xL_B1W0 d))⁻¹`, the event
passes as G4's bricks — with `C7` never moved), then in γ₁'s frame: `G1` from first to third (`xlc_segIC` = `rebr xlc_WB xL_rW0 ≪≫ xL_reorderIC`),
the bookkeeping to G4's bracketing of the lifted letters (`rebr xcLAZ_W0 xcLS1_W39braid`), `C7` from the end of the tail to before `E6`
(`xlc_c7ToEnd⁻¹`: the three `sinkBottomPast` passes), and the ten factors un-grouped (`xlc_regroup39⁻¹`).

## Proof (complete, natural language)
Commute every move of `C7` and the move of `E6` past `s8` on the left to the end: moves 2, 5 (`C7` past `Ed`, `Ca`), 7 (`E6` past `s8`), 24, 25
(`C7` past `s8`, `E6`), 28 (`P` past `C7`) and the two bridges are cells on factors disjoint from the `E8`/`P` carries and from the braid letters
they do not touch, so `xla_evSq` (`whisker_exchange`) moves them past the carries (XiLAssemblyEvSq's inventory); at the end they compose, with
`C7` past `Ed, Ca` and `s8` back past `E6, C7`, to `C7` moved before `E6` in the ten-strand frame = `(xlc_c7ToEnd _)⁻¹` (the three
`sinkBottomPast` passes, `sinkBottomPast_comp`), the `E6`-past-`s8` moves cancelling (`E6` past `s8` then `s8` past `E6`). What remains of the
left is `E8`'s carry (1, 4, 8–23) and `P`'s (3, 6, 26, 27, 29–37) through the braid block and the events, then the interchanges 38, 39:
as in SEG-A, the EV passes are G4's own cells (identical on the right), and the passages across `s6, s4, s3, s2, G2b, G2a` (bricks
`g1eBSrcWAcross*`, `g1eBSrcZAcross*` = `srcAcrossWR`/`srcAcrossWBare`, and the box forms) compose to `(Word.transport (xL_srcIns d) (xL_B1W0 d))⁻¹`
resp. `(Word.transport (xla_boxIns d P) (xL_B1W0 d))⁻¹` conjugated by the conversions (`Word.transport`'s `comp` clause, HoleFree for the letters
without the hole, `srcNest` for the re-nesting); the interchanges 38, 39 are `xla_icEq` = `rebr ≪≫ xla_ic3 ≪≫ rebr` whiskered, i.e. `xlc_segIC`
(`xL_reorderIC` is the same two `icW'` factors) up to the bracketing `rebr`s, which compose with `rebr PiPrime_slot (xL_B1W0 at A)`'s lift and
`rebr xcLAZ_W0 xcLS1_W39braid` (`rebr_trans`, `rebr_eq_cell`). Under G4's plan of record (Route E) the transports are casts (QS.2) and the passes
Σ's: the emitter mode produces this identity. Axioms expected: standard + the bookkeeping node. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

theorem xlc_brAZ39 (d : TwoDualizableData A) :
    (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids = (xcLS1_W39braid d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option maxHeartbeats 4000000 in
/-- **SEG-B**: the B opening's carries 1–39 with the two bridge moves are the transport-form carry at `xL_B1W0`, `G1` to third, `C7` before `E6`. -/
theorem xlc_segB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry39Step1 d M N P ≪≫ g1eBCarry39Step2 d M N P ≪≫ g1eBCarry39Step3 d M N P ≪≫ g1eBCarry39Step4 d M N P ≪≫ g1eBCarry39Step5 d M N P ≪≫ g1eBCarry39Step6 d M N P ≪≫ g1eBCarry39Step7 d M N P ≪≫ g1eBCarry39Step8 d M N P ≪≫ g1eBCarry39Step9 d M N P ≪≫ g1eBCarry39Step10 d M N P ≪≫ g1eBCarry39Step11 d M N P ≪≫ g1eBCarry39Step12 d M N P ≪≫ g1eBCarry39Step13 d M N P ≪≫ g1eBCarry39Step14 d M N P ≪≫ g1eBCarry39Step15 d M N P ≪≫ g1eBCarry39Step16 d M N P ≪≫ g1eBCarry39Step17 d M N P ≪≫ g1eBCarry39Step18 d M N P ≪≫ g1eBCarry39Step19 d M N P ≪≫ g1eBCarry39Step20 d M N P ≪≫ g1eBCarry39Step21 d M N P ≪≫ g1eBCarry39Step22 d M N P ≪≫ g1eBCarry39Step23 d M N P ≪≫ g1eBCarry39Step24 d M N P ≪≫ g1eBCarry39Step25 d M N P ≪≫ g1eBCarry39Step26 d M N P ≪≫ g1eBCarry39Step27 d M N P ≪≫ g1eBCarry39Step28 d M N P ≪≫ g1eBCarry39Step29 d M N P ≪≫ g1eBCarry39Step30 d M N P ≪≫ g1eBCarry39Step31 d M N P ≪≫ g1eBCarry39Step32 d M N P ≪≫ g1eBCarry39Step33 d M N P ≪≫ g1eBCarry39Step34 d M N P ≪≫ g1eBCarry39Step35 d M N P ≪≫ g1eBCarry39Step36 d M N P ≪≫ g1eBCarry39Step37 d M N P ≪≫ g1eBCarry39Step38 d M N P ≪≫ g1eBCarry39Step39 d M N P ≪≫ xcLS1_bridge1 d M N P ≪≫ xcLS1_bridge2 d M N P =
      xlc_openT_B d M N P ≪≫
        xlc_whiskT d M N P (rebr (gamma1SlotPiPrimeWord d) (Word.fill A (xL_B1W0 d)) (xla_slotA_br2 d).symm : _ ≅ _) ≪≫
        xlc_carryT d M N P (xL_B1W0 d) ≪≫ xlc_segIC d M N P ≪≫
        xra_frameIso d M N P (rebr (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W39braid d) (xlc_brAZ39 d) : _ ≅ _) ≪≫
        (xlc_c7ToEnd d M N P (xcLS1_W39braid d).eval).symm ≪≫ (xlc_regroup39 d M N P).symm := by
  rw [xlc_sB_left_eq_ungrouped, xlc_carryT_eq_factors]
  exact xlc_segB_ladder (xlc_openT_B d M N P) _ (xlc_segB_rho0_eq d M N P) (xlc_segB_sq1 d M N P) (xlc_segB_sq2 d M N P) (xlc_segB_sq3 d M N P) (xlc_segB_srcBlock d M N P) (xlc_segB_sq14 d M N P) (xlc_segB_sq15 d M N P) (xlc_segB_sq16 d M N P) (xlc_segB_sq17 d M N P) (xlc_segB_sq18 d M N P) (xlc_segB_sq19 d M N P) (xlc_segB_sq20 d M N P) (xlc_segB_sq21 d M N P) (xlc_segB_sq22 d M N P) (xlc_segB_boxBlock d M N P) (xlc_segB_icBlock d M N P) (xlc_segB_endSq d M N P)

end

end TwoDualizableData

end Cattrace
