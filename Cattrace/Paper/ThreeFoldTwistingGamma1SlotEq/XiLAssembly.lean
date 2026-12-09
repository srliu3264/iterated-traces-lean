import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreChainR

/-! # XiLAssembly — the skeleton of the proof of `gamma1Slot_xi` (the LEFT Ξ middle)

PROOF-ONLY RE-LAND (v2, G3 left holder, 2026-10-30): the statement of `xla_core` is byte-identical; its proof is now the `rw` chain of the segment
identities, `(xlc_core_left …).trans (xlc_core_right …).symm` (XiLAssemblyCoreChain, XiLAssemblyCoreChainR): both bridges are brought to the normal form
`gamma1SlotXi Z₁ ≪≫ Op39A ≪≫ Op39B ≪≫ xlc_openT_B ≪≫ xlc_whiskT (rebr …) ≪≫ xlc_KB ≪≫ xlc_segIC ≪≫ xlc_segS1 ≪≫ xlc_segC2` — the left by
`xra_gammaXi_frame`, SEG-F (`xlc_gammaChain_eq`), SEG-A, SEG-L, `xla_slotXi_eq`, T1, `xla_tailOpen_sq`; the right by `xcLS1_tail`, SEG-B, T2, T3, T5, T4,
`xcLS1_chainEq`. The open parts are now the named sorries `xlc_segA`, `xlc_segB`, `xlc_segL` (XiLAssemblyCoreSegA/B/L) and `xlc_whiskerOf_eq`,
`xlc_s4Tail_eq`, `xlc_sigmaB_symm_eq` (XiLAssemblyCoreSegT), with the earlier leaves (TenEq, TenZ, D2, the Reorder parts, S1Id's Tail/Transport parts).
CORRECTION to the text below: there is no module `XiCoreL_S1Id` (the S1Id core `xcLS1_id` was never landed); the s1 identity used is `xcLS1_tail`
(XiCoreL_S1Id_Tail) together with `xcLS1_chainEq` (XiCoreL_S1ChainEq).

Statement file v1 — the HEAD of six modules (G3 left holder of `gamma1Slot_xi`, a1c63/af404, 2026-10-27 04:39Z; prefix `xla_`; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssembly`). The target `gamma1Slot_xi` stays stated in `…SlotEq.XiL`; XiL's proof-only
replacement imports this module and proves it by `xla_gamma1Slot_xi_of_core d M N P (xla_core d M N P)` (`xla_gamma1Slot_xi_of_core` is PROVED
below). The glue lemmas and the box ladder are one-sorry modules of their own: `XiLAssemblyTenChain` (`xla_tenChain_eq`), `XiLAssemblyCoresZ`
(`xla_coresZ`), `XiLAssemblySlotXi` (`xla_slotXi_eq`, `xla_slotA`), `XiLAssemblySlotLadder` (`xla_slotLadder`), `XiLAssemblyBoxLadder` (`xla_boxLadder`,
`xla_boxIns`); the bridges `xla_bA`, `xla_bB` and their factorizations are `XiLAssemblyBridges` (imported); this head holds the reduction `xla_xi_of_core`, `xla_gamma1Slot_xi_of_core` and `xla_core` (its one sorry). The plan is CORES_L.md §3.4 F7 (`lean/.sandbox/G3/rightA/xiL/cores/`); the frame is a3502's `XiSigma` (`xiRWordA/B`, `xiRSigmaA/B`,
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

/-- **The left Ξ-square from its residual core** (a3502's `xiRXi_of_core`, the left's types): with the bridges `bA : NA(Z₁) ≅ xiRWordA wA`,
`bB : NB(Z₁) ≅ xiRWordB wB`, the square `openNA ; Ξ = Ξ^Z ; openNB` follows from the residual `bA ; xiRCore = Ξ^Z ; bB` by `Iso` algebra. -/
theorem xla_xi_of_core (d : TwoDualizableData A) (M N P : A ⟶ A)
    (wA wB : Word (tenObjSource A d.dual A d.dual A d.dual A d.dual d.dual A) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A))
    (hA : wA.braids = (gamma1PiJWord d).braids) (hB : wB.braids = (gamma1PiPrimeWord d).braids)
    (bA : gamma1SlotNA d M N P (gamma1SlotZ1 d) ≅ xiRWordA d M N P wA)
    (bB : gamma1SlotNB d M N P (gamma1SlotZ1 d) ≅ xiRWordB d M N P wB)
    (hcore : bA ≪≫ xiRCore d M N P wA wB hA hB = gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ bB) :
    (bA ≪≫ xiRSigmaA d M N P wA hA) ≪≫ gamma1Xi d M N P =
      gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ (bB ≪≫ xiRSigmaB d M N P wB hB) := by
  have h := congrArg Iso.hom hcore
  simp only [xiRCore, Iso.trans_hom, Iso.symm_hom] at h
  ext
  simp only [Iso.trans_hom, Category.assoc]
  rw [← cancel_mono (xiRSigmaB d M N P wB hB).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact h

/-! ## The core identity -/

/-- **The core of the left Ξ-square** (the one sorry of the assembly proper): the two bridges and γ₁'s chain against the slot's `Ξ^Z`.
By `xra_gammaXi_frame` the left side is `xla_bA ≪≫ xra_gammaChain`, by `xla_tenChain_eq` and `xla_coresZ` it is `xla_bA` followed by the frame iso
of `rebr ≪≫ (xL_coresSlot atoms)⁻¹ ≪≫ xcLS1_cell atoms ≪≫ rebr`, and by `XiCoreL_Reorder` (`xL_reorder`) `(xL_coresSlot atoms)⁻¹` is the slot's
lifted `Ξ^Z` `xL_slotLift d` whiskered by `xL_rIn/rOut` between the refinement bridges and `(xL_reorderIC atoms)⁻¹`. The right side is `gamma1SlotXi Z₁`
(= `slotBraidCompat` whiskered in the slot's frame = `rebr ≪≫ xla_slotA ≪≫ rebr` whiskered, `xla_slotXi_eq`) followed by `g1eBOpenNB ≪≫ σ_B⁻¹`.
Then, segment by segment (the F6 inventory of the module docstring):
1. the two tail openings agree (F6.1); the carries of `E*_8` to the front are, on both sides, `(Word.transport (xL_srcIns d) W)⁻¹` for the braid word `W`
   (`Π_J^Z` on A, `Π'^Z` on B: moves 4–7 / 8–17, the SRCT bricks = `Word.transport` of the letters, EV elsewhere) with the event passes (F6.2);
   `xla_slotLadder` turns `[slot rules at A, then E8 carried through Π'^Z]` into `[E8 carried through Π_J^Z, then xL_slotLift at Zb]`;
2. the carries of `P` (A: 13–16, Jumps 38–41; B: 26–37) likewise with `xla_boxLadder` (F6.2 for the event passes);
3. `IC₃₈, IC₃₉` (F6.5) are `xL_reorderIC`; `xL_reorder` (Reorder) identifies `xL_slotLift⁻¹` whiskered with `xL_reorderIC ≪≫ xL_coresSlot` between the
   refinement bridges — so the slot side now reads `… ≪≫ frame iso of (rebr ≪≫ (xL_coresSlot)⁻¹ ≪≫ …)`;
4. the `C*_7` carries 40–52 with `S4` 51, 52 are `xcLS1_cell` whiskered (`xcLS1_id`, XiCoreL_S1Id, with its Tail and Transport), after the `C*_7`
   event passes 2, 5, 24, 25 (F6.2, F6.4) are commuted to the tail; `S4` 53–55 (F6.4) move `C*_7` to the end of the events;
5. the outer `rebr`s (`gamma1SlotPiJ_eq`, `gamma1SlotPiPrime_eq`, `gamma1PiJ_eq`, `gamma1PiPrime_eq`, the refinement bridges) compose and cancel
   (`rebr_eq_cell`, `rebr_subst` for the hole-fill ↔ ten-strand words), `Iso` algebra to the statement's shape.
v2 states the intermediate frames (the slot frame with `E8`, `P`, `C7` at their positions) and the segment isos as definitions once F6's lemmas
are frozen; then this theorem is the `rw` chain of the segment identities. Expected axioms: standard + the bookkeeping node + the unit leaves. -/
theorem xla_core (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xla_bA d M N P ≪≫ xiRCore d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl rfl =
      gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ xla_bB d M N P := by
  exact (xlc_core_left d M N P).trans (xlc_core_right d M N P).symm

/-- **`gamma1Slot_xi` from the core** (proved): the target of `…SlotEq.XiL`, by the two factorizations and `xla_xi_of_core`. -/
theorem xla_gamma1Slot_xi_of_core (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hcore : xla_bA d M N P ≪≫ xiRCore d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl rfl =
      gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ xla_bB d M N P) :
    g1eAOpenNA d M N P ≪≫ gamma1Xi d M N P = gamma1SlotXi d M N P (gamma1SlotZ1 d) ≪≫ g1eBOpenNB d M N P := by
  rw [xla_openNA_factor, xla_openNB_factor]
  exact xla_xi_of_core d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl rfl (xla_bA d M N P) (xla_bB d M N P) hcore

end

end TwoDualizableData

end Cattrace
