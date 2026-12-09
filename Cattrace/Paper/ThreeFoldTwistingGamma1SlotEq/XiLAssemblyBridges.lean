import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideA
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.SideB

/-! # XiLAssemblyBridges — the two left openings factored through γ₁'s frame (the bridges of the F7 skeleton `XiLAssembly`)

Definitions module (no sorry) — the bridges `xla_bA`, `xla_bB` and their factorizations `xla_openNA_factor`, `xla_openNB_factor` (proved), split out of the head of the F7 skeleton at the lead's order (05:30Z); the head `XiLAssembly` imports this. Statement file v1 — the HEAD of six modules (G3 left holder of `gamma1Slot_xi`, a1c63/af404, 2026-10-27 04:39Z; prefix `xla_`; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssembly`). The target `gamma1Slot_xi` stays stated in `…SlotEq.XiL`; XiL's proof-only
replacement imports this module and proves it by `xla_gamma1Slot_xi_of_core d M N P (xla_core d M N P)` (`xla_gamma1Slot_xi_of_core` is PROVED
below). The glue lemmas and the box ladder are one-sorry modules of their own: `XiLAssemblyTenChain` (`xla_tenChain_eq`), `XiLAssemblyCoresZ`
(`xla_coresZ`), `XiLAssemblySlotXi` (`xla_slotXi_eq`, `xla_slotA`), `XiLAssemblySlotLadder` (`xla_slotLadder`), `XiLAssemblyBoxLadder` (`xla_boxLadder`,
`xla_boxIns`); this head holds the bridges, the reduction and `xla_core` (its one sorry), and imports only XiSigma, SideA, SideB. The plan is CORES_L.md §3.4 F7 (`lean/.sandbox/G3/rightA/xiL/cores/`); the frame is a3502's `XiSigma` (`xiRWordA/B`, `xiRSigmaA/B`,
`xiRCore`) and a0426's `XiRAssembly` — γ₁'s frame is COMMON to the two sides (`gamma1Xi` is γ₁'s), so `xra_gammaChain`, `xra_gammaChain_eq`
(proved) and `xra_gammaXi_frame` (a0426's v2) are reused as they are.

## Shape
1. The two LEFT openings factor through γ₁'s frame: `g1eAOpenNA = xla_bA ≪≫ σ_A`, `g1eBOpenNB = xla_bB ≪≫ σ_B` (`xla_openNA_factor`,
   `xla_openNB_factor`, proved; the bridges `xla_bA`, `xla_bB` are definitions).
2. γ₁'s chain in the frame is `xra_gammaChain` = the frame iso of `tenStrandBraidCompat` (`xra_gammaChain_eq`, proved) = `xiRCore` (`xra_gammaXi_frame`);
   by the eight `XiCoreL_TenEq`s it is the frame iso of `xla_tenIso d = rebr ≪≫ (xL_tenPi atoms)⁻¹ ≪≫ rebr` (`xla_tenChain_eq`, sorry: glue);
   by `XiCoreL_TenZ` and the eight cores, `(xL_tenPi atoms)⁻¹ = (xL_coresSlot atoms)⁻¹ ≪≫ xcLS1_cell atoms` (`xla_coresZ`, sorry: glue);
   by `XiCoreL_Reorder`, `xL_coresSlot` is the slot's lifted `Ξ^Z` `xL_slotLift` between the refinement bridges and the two interchanges of `G1`.
3. The slot's cell: `slotBraidCompat d = rebr ≪≫ xla_slotA d ≪≫ rebr` with `xla_slotA d` the seven hole-template chains at the filling `A`
   (`xla_slotXi_eq`, sorry: glue of the seven `XiCoreL_Tmpl<P>Eq`).
4. The ladders: the seven landed `xL_ladder<P>` compose to `xla_slotLadder : IsModif (transport srcIns (xL_A1W0 d)) (transport srcIns (xL_B1W0 d))
   (xL_slotLift d).hom (xla_slotA d).hom` (sorry: `IsModif.vpaste`, `IsModif.symm` for the B parts) — E*_8's source carried through the slot's
   `Ξ^Z` turns the cell at `A` into the cell at `Zb`; the SAME for the box `P` on the strand `e8A`: `xla_boxLadder` (sorry: the box 1-cell
   `xla_boxIns d P = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P) : Zb ⟶ Zb`, the generic-`f` forms of the ladders — a65b's `xL_ladderB1_p1 … p4` are generic in the
   carried 1-cell; the other six provers' blocks likewise or by the same route).
5. The core identity `xla_core : xla_bA ≪≫ xiRCore = gamma1SlotXi Z₁ ≪≫ xla_bB` — the ONE sorry of the assembly proper: the two openings'
   carries against the ladders, S1Id and the event-level squares (F6); its docstring lists the segments and the F6 inventory.
6. `gamma1Slot_xi` from `xla_core` by `xla_xi_of_core` and the two factorizations (proved).

## F6 — the event-level inventory fixed by this skeleton (CORES_L.md §3.4 F6)
Both openings open the fused tail `ZPC2 = Z₁ ≫ (P ⊗ₘ 𝟙) ≫ C*_2` into `E*_8, C*_7, P, C*_2` and carry `E*_8`, `P` to the front; the `C*_7`
moves are the B side's only. With the braid words in their frames the two carry programs are:
* A (`g1eACarry35`, 16 moves, then `gamma1JStep38 … 41`): `E8` past `Ed, Ca, E6` (EV), past `β3` (EV), across `β4` (SRCT), past `β2` (EV), across
  `β1` (SRCT), past `N, M, C5, Eb, C1` (EV); `P` past `C7, Ed, Ca, E6` (EV); then `P` past `β3`, across `β4` (BOX), past `β2`, across `β1` (BOX).
* B (`g1eBOp39A ≪≫ g1eBOp39B ≪≫ g1eBCarry39`, 52 moves, then `gamma1S4Step51 … 55`): `E8` past `Ed, Ca` (1, 4), `C7` past `Ed, Ca` (2, 5),
  `P` past `Ed, Ca` (3, 6), `E6` past `s8` (7), `E8` past `s8, E6, s7` (8–10), across `s6` (11, SRCT W), past `s5` (12), across `s4, s3, s2, G2b,
  G2a` (13–17, SRCT), past `G1, N, M, C5, Eb, C1` (18–23); `C7` past `s8, E6` (24, 25); `P` past `s8, E6, C7, s7` (26–29), across `s6` (30,
  BOX), past `s5` (31), across `s4, s3, s2, G2b, G2a` (32–36, BOX), past `G1` (37); `G2a, G2b` past `G1` (38, 39 = `xL_reorderIC` in G4's
  `blockInterchange` form); `C7`'s carries 40–52 and `S4` 51, 52 (= `xcLS1_cell` whiskered: `XiCoreL_S1Id`, a652); `E6, Ca, Ed` past `C7` (53–55).
The squares `xla_core` needs beyond the ladders (SRCT/BOX rungs = `Word.transport` of the letters, EV rungs inside the braid word) and S1Id:
* (F6.1) the tail opening: `g1eATailOpen35` and `g1eBOp39A ≪≫ g1eBOp39B` are the same cell on the same tail factor (`ZPC2` opened), under the
  different braid words — one lemma `xla_tailOpen_eq`-type (the cells are G4's `upperTriangleOpen`/`slotEventsUnnest` on the tail; `whisker_exchange`).
* (F6.2) the event passes `E8` past `{Ed, Ca, E6}` and `{N, M, C5, Eb, C1}`, `P` past `{Ed, Ca, E6, C7}`, `C7` past `{Ed, Ca, E6}` — the same
  `sinkBottomPast`/`srcBottomPast`/`blockInterchange` cells on both sides, commuting with the braid-word cells between them: `whisker_exchange`
  (disjoint supports), ≈ 8 lemmas `xla_evSq_*`.
* (F6.3) `E8` past `s8, s7, s5, G1` and `P` past `s8, s7, s5, G1` (letters without the carried strand) are the EV rungs of the ladders — nothing new.
* (F6.4) `C7` past `s8` (24) and `E6` past `s8` (7), `E6, Ca, Ed` past `C7` (53–55): the sink/events moved to the tail — `whisker_exchange`.
* (F6.5) `IC₃₈, IC₃₉`: `g1eBCarry39Step38 ≪≫ Step39` = the whiskered `rebr ≪≫ xL_reorderIC atoms ≪≫ rebr` (`xla_icEq`, the TmplEq method on two
  factors).
Expected axioms of the assembled `gamma1Slot_xi`: standard + the bookkeeping node (`rebr`, `rebr_transport`, `rebr_subst`) + the unit leaves
of S1Id's Transport/unit pieces (`syllepsis_unit_left`, `braidNat_lunit`, `braidNat_lunitFirst`, `braidUnitInvZeta_tensor`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ## The bridges: the two left openings factored through γ₁'s frame -/

/-- The left engine bridge of side A: `g1eAOpenNA` with `σ_A` removed. -/
def xla_bA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotNA d M N P (gamma1SlotZ1 d) ≅ xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  g1eAOpenNA d M N P ≪≫ (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm

theorem xla_openNA_factor (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eAOpenNA d M N P = xla_bA d M N P ≪≫ xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl := by
  simp only [xla_bA, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- The left engine bridge of side B: `g1eBOpenNB` with `σ_B` removed. -/
def xla_bB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1SlotNB d M N P (gamma1SlotZ1 d) ≅ xiRWordB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  g1eBOpenNB d M N P ≪≫ (xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm

theorem xla_openNB_factor (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBOpenNB d M N P = xla_bB d M N P ≪≫ xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl := by
  simp only [xla_bB, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end

end TwoDualizableData

end Cattrace
