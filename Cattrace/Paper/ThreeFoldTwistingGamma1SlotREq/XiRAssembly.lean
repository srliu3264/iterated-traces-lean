import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyGamma
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegments

/-! # XiRAssembly — the skeleton of the proof of `gamma1SlotR_xi` (the right Ξ middle)

Statement file v1 (G3 worker a0426, 2026-10-27; prefix `xra_`; v1b, 04:30Z: `xra_gammaXi_frame` proved, the frame moved to XiRAssemblyFrame, the γ₁
chain to XiRAssemblyChain, the bridges to XiRAssemblyBridges, the re-typing helpers to XiRAssemblyGamma1/1b/1c/2/3/4/4b and XiRAssemblyGamma, each small). The target `gamma1SlotR_xi` stays stated in `…SlotREq.XiR` (one statement
of one fact); XiR's proof-only replacement imports this module and proves it in two lines from `xra_core` (`XiR_proof_stmt.lean`):
`rw [xra_openNA_factor, xra_openNB_factor]; exact xiRXi_of_core d M N P (tenWordJ …) (tenWordC2 …) rfl rfl (xra_bA …) (xra_bB …) (xra_core …)`. The plan is `lean/.sandbox/G3/xiR/cores/RIGHT_ASSEMBLY.md` §0–§4
(a3502's route, XiR's docstring); the frame is a3502's `XiSigma` (`xiRWordA`, `xiRSigmaA/B`, `xiRCore`, `xiRXi_of_core`).

## Shape
1. The two openings factor through the engine's ten-strand frame: `g1eRAOpenNA = xra_bA ≪≫ σ_A`, `g1eRBOpenNB = xra_bB ≪≫ σ_B`
   (`xra_openNA_factor`, `xra_openNB_factor`, XiRAssemblyBridges; the bridges `xra_bA`, `xra_bB` are definitions, no sorry).
2. The γ₁ chain in the frame: `xiRCore tenWordJ tenWordC2 = σ_A ≪≫ gamma1Xi ≪≫ σ_B⁻¹` is the frame iso of `tenStrandBraidCompat`
   (`xra_gammaXi_frame`, proved), and that is the chain of the eight station isos `xra_gE3 ≪≫ xra_gE2 ≪≫ xra_gE1 ≪≫
   xra_gD2 ≪≫ xra_gD1 ≪≫ xra_gC ≪≫ xra_gB ≪≫ xra_gA` between the stations `xiRWordA tenWordJ, tenWordAfterE2, …, tenWordAfterA, tenWordC2`
   (`xra_gammaChain_eq`, proved, XiRAssemblyChain): the parts E3⁻¹ … A⁻¹ of `tenStrandBraidCompatInv.symm`.
3. The core identity `xra_core : xra_bA ≪≫ xiRCore = gamma1SlotRXi Z₁' ≪≫ xra_bB` — the one named sorry — is the station ladder of
   RIGHT_ASSEMBLY §3: both sides as chains through the K-stations (a3502: `xiRWordA` of the ten-strand words = the slot's Compare words after
   `rebr_subst σ`, σ = A ⊗ A* for the bundle (3 4); a8b00's station tables), equal station by station by the cores at their instances with
   the link halves as the outer `rebr`s. Its docstring lists the segments and the frozen names.
4. `gamma1SlotR_xi` (in XiR) from `xra_core` by `xiRXi_of_core` and the two factorizations.

## The typing lesson (why `xra_frameOf`, `xra_ev`, `xra_retype` exist — they now live in XiRAssemblyFrame)
`xiRWordA d M N P w` composes `w.eval : (tenObjSource …).eval ⟶ (tenObjTarget …).eval` with factors typed on the explicit tensors
`A ⊗ (d.dual ⊗ …)`. The two agree only by unfolding `Obj.eval` (semireducible), so the two `≫` at the braid slot are ill-typed at reducible
transparency, and every `simp`/`rw` whose congruence passes through that slot silently fails (`whiskerLeftIso_hom`, `Iso.trans_hom`,
`xra_wL_trans` all make "no progress" there — probe XraProbe4, the a8adc lesson of XiCoreR4). The remedy used here: the explicit-typed frame
`xra_frameOf d M N P f` (all objects explicit), the braid factor as the DEF `xra_ev d w : xra_tenSrc d ⟶ xra_tenTgt d` (its declared type is
explicit, so nothing unfolds), isos re-typed once by the structure copy `xra_retype`, all algebra done on `xra_frameIso'`
(explicit types) and transferred to the `xiRWordA`-typed statements by `exact` / `show` (the two frames are `rfl`-equal:
`xra_frameOf_ev`). Terms taken from landed modules (`gamma1Xi`, `xiRSigmaA/B`) carry the mixed typing inside; identities about their
insides are proved by first re-typing the whole term (`rfl`) into the explicit world, never by `simp` on the original. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section
/-- **The γ₁ side of the core is the γ₁ chain.** `xiRCore tenWordJ tenWordC2 = σ_A ≪≫ gamma1Xi ≪≫ σ_B⁻¹` where
`σ_A = wL⁸ (wR (rebr tenWordJ PiJ) ≪≫ R4⁻¹)`, `gamma1Xi = wL⁸ (R4 ≪≫ wR (gamma1PiJ_eq ≪≫ tenStrandBraidCompat ≪≫ gamma1PiPrime_eq⁻¹) ≪≫ R11⁻¹)`,
`σ_B = wL⁸ (wR (rebr tenWordC2 PiPrime) ≪≫ R11⁻¹)` (R4, R11 the regroupings of the 4 / 11 crossing factors) and `gamma1PiJ_eq = rebr PiJ tenWordJ`,
`gamma1PiPrime_eq = rebr PiPrime tenWordC2`: `xra_wL_trans`/`xra_wR_trans` merge the whiskerings, `Iso.symm_self_id_assoc` cancels R4⁻¹ ≪≫ R4,
then `rebr_trans`/`rebr_symm`/`rebr_refl` on the braid factor (`xra_sigma_frame'`). It cannot be run on the landed terms directly (the typing
lesson of the header): `gamma1Xi`, `xiRSigmaA`, `xiRSigmaB` are first re-typed by `rfl` into `xra_gammaXi'`, `xra_sigmaA'`, `xra_sigmaB'` whose
braid factors are the explicit crossing composites `xra_cJ`, `xra_cC2` (the left sides of `gamma1PiJ_eq` / `gamma1PiPrime_eq`).
Axioms: standard + the bookkeeping node (through `rebr_trans`/`rebr_symm`). -/
theorem xra_gammaXi_frame (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRCore d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A)
        rfl rfl =
      xra_gammaChain d M N P := by
  rw [xra_gammaChain_eq]
  unfold xiRCore
  rw [← Iso.trans_assoc, xra_sigma_frame, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-! ## The core identity: the station ladder -/

/-- **The core of the right Ξ-square** (v1's one sorry; since v1c proved from `xra_chains_eq`, the one named sorry of XiRSegments): the two bridges
and the γ₁ chain against the slot program's `Ξ'^Z`.
By `xra_gammaXi_frame` the left side is `xra_bA ≪≫ xra_gE3 ≪≫ … ≪≫ xra_gA`. Both sides are chains through the K-stations of
RIGHT_ASSEMBLY §3 — `xiRWordA` of the ten-strand station words (the slot's Compare words after `rebr_subst σ`, σ = A ⊗ A* for the bundle
(3 4); a8b00's `xi_cmp1/2_table.txt`): start `NA(Z₁')`, then after K1 (one ⟦(3 4) ▷ 8⟧ on both sides), after K2 (s5), after K3 (G1, s8),
after K4 and the K5b∪K4' union (s2, s3, s4, s6), the rebr tail, end `xiRWordA tenWordC2` — and are equal station by station:
* step (1), the (a)-layer — a3502's shape (05:30Z; SEGMENTS_FORMS §5): `xrs_frame_transport : xra_bA ≪≫ xrs_slotChainFrame = gamma1SlotRXi Z₁' ≪≫ xra_bB`,
  where `xrs_slotChainFrame` is the DEFINITION of the slot side's cells as one rebrConj chain on the frame words in slot order (NA's XCELL cells
  A12/A31/A42 and C4's block at their frame letters, Compare1A1, 1B1⁻¹, 1B2⁻¹, 2A1, 2B1⁻¹ lifted `X₁ ◁ X₂ ◁ ·`, NB's Steps 26–55). The bridges
  `xra_bA`, `xra_bB` contain NO `braidNat` and no `xaBox` form: every beta1 carry (the boxes M N P at A13/17/37/39/41, A40 across beta4, every event
  across beta1) is `Word.transport f w` on ONE hole-template word (G4's `g1eRACarry46*Aux*`: beta1 with its nesting letters, whiskered by T = (9 10),
  the hole ⋆ at the carried strand; RIGHT_ASSEMBLY §1, XiRightCarries2's table). The (a)-squares are the landed `xrc_` theorems of XiRightCarries
  1/2/3/43/47/4T/5 (`IsModif.symm_iso_eq` form), each whiskered into the full word by `IsModif.whiskerLeft/whiskerRight` and the nest lifts
  `xrc_A10/A11_hexR_nest`: `xrc_A10_hexR/_T/_cross` (C5 across s8a), `xrc_A11_hexR/_T/_cross`, `xrc_A30_hexR` (E6 across s8a / jEb), `xrc_A29_sbp(_hexS)`,
  `xrc_B12/B13/B14_sbp(_hexR)` (SBP), `xrc_trT_hexS/hexR`, `xrc_tr10…18_hexS`, `xrc_trU12/14/16_hexS`, `xrc_box7_hexS` (the transports vs beta1's HS),
  `xrc_cw<k>_{3,7,T}_hexS/hexR` (vs the HR pieces); cells no carry touches by `whisker_exchange`; the sinks' firings by `xcK2b_fireExchange`,
  `xcK3b_C7_exchange`, `xcK4b_fireExchangeIso`, `xcK4b_rightPass`, `xcK5bO_blockComm`; the sink slides (K4 = `xcK4_sinkHalves`, K5b∪K4' =
  `xcK5b_union` + XiCoreK5bLink's squares, K2/K3's Steps 39/50) enter HERE, not between stations (ruling (α), STATIONS_PLAN §6); the openings
  `g1eRAOp46A` vs `g1eRBOp16A/B` commuted with the slot cells by `lowerTriangleOpen_natural` (Modif);
* K1: `xcK1_triple` (XiCoreK1) at `g1eRACarry46Word11/12` vs `g1rCmp1A1` through `xcK1b_slot` (xcK1b_slot_stmt, pending; a9fa's `xcK1b_cmp1A1_nf` landed in XiCoreK1bNF,
  a36fb's reorder pending) with `xcK1b_openHR8` (XiCoreK1bOpen);
* K2: `xcK2_slidePair P₁ Z y₁ y₂ d.ev` (XiCoreK2) with the links `xcK2b_U7_eq`, `xcK2b_S39_eq`, `xcK2b_tlComp₁₂_nest`, `xcK2b_fireExchange`
  (XiCoreK2bOpen), `xcK2bA_lowerPass/lowerCell` (XiCoreK2bAlign) and the slot half `xcK2b_slot` (XiCoreK2bSlot) — K2B_ASSEMBLY.md §4;
* K3: `xcK3_around8`, `xcK3_around4` (XiCoreK3) with `xcK3b_U9/U4_collapsed`, `xcK3b_S50_eq`, `xcK3b_C7_exchange` (XiCoreK3bOpen) and the
  slot half `xcK3b_slot_a/b` (XiCoreK3bSlot, landed) — K3B_ASSEMBLY.md §4;
* K4 and the K5b∪K4' union: `xcK4_sinkHalves` (XiCoreK4, a547f, landed, 0 sorry) with `xcK4b_S27/S30/S31_eq`,
  `xcK4b_S31_core`, `xcK4b_cancel_tail` (XiCoreK4bOpen) and `xcK4b_slot_B` (XiCoreK4bSlot, landed); the union core `xcK5b_union` (XiCoreK5b, a7c52 — its named sorry, sliced into
  XiCoreK5bS1–S5 by a7c52/a8adc) with
  the readings `xcK5bO_S28_eq … xcK5bO_S43_eq`, the merge stations `xcK5bO_mergeS4W`, `xcK5bO_mergeS6W` and `xcK5bO_blockComm` (XiCoreK5bOpen)
  — K4B_ASSEMBLY.md §4, K5B_ASSEMBLY.md §4;
* C4: `xcR4_inst_bundle` (XiCoreR4, proved; `xcR4_jumps₄T_eq_bundle` of XiCoreR4Bundle landed) against part E3 (`xra_gE3`);
* the rebr tail: K5a (the matched ν_{3,4}, K5_NOTE.md), the (3 4)-vs-(5 6 7) hexagons, beta4, beta2 — `hexR3_rebrConj`, `shuffle22_pair`,
  `ybBlock12/21`, `icW_natural_left_rebrConj` (XiNormalForm); where the slot has no cell the segment is the γ₁ part LITERALLY — a0426's normal
  forms `xtg_X_nf` (XiRTenF/G/Eq_X, per-factor rfl + per-group simp + congrArg₂ glue) and the proved segments XiRSegC/D1/D2/E3 (`xrs_sX := (xtg_X_nf atoms).symm`);
* closing: `rebr_subst σ` and `rebr_transport` for the slot's eight-strand words and the hole, the outer rebrs `gamma1SlotRPiA1/B1/A2/B2_eq`
  (`rebr_eq_cell`), `Iso` algebra.
v1c/XiRSegments: the stations are `xiRWordA` of a8b00's ten-strand words `tenWordJ, tenWordAfterE2, …, tenWordAfterA, tenWordC2`; the segment
isos are the definitions `xra_sAB, xra_sC, xra_sD1, xra_sD2, xra_sE1, xra_sE2, xra_sE3` (`xra_segX : xra_gX = xra_sX` proved from `xrs_X`; E1 a
γ₁-literal placeholder until the step-(1) pasting exists, E2 a7c52's block through `xrs_E2`), and this
theorem is `xrs_core_of_chains` applied to `xra_chains_eq : xra_bA ≪≫ xra_gammaChain = gamma1SlotRXi Z₁' ≪≫ xra_bB` — the one named sorry, to be
`rw [xrs_frame_transport, xrs_reorder]` with the segment identities. Expected axioms: standard + the bookkeeping node. -/
theorem xra_core (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xra_bA d M N P ≪≫
        xiRCore d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A)
          rfl rfl =
      gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ xra_bB d M N P := by
  rw [xra_gammaXi_frame]
  exact xrs_core_of_chains d M N P (xra_chains_eq d M N P)

end

end TwoDualizableData

end Cattrace
