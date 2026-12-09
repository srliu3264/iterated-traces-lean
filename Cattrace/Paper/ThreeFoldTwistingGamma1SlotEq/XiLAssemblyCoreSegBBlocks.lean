import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBZ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLFactors
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBBlocksOf

/-! # `XiLAssemblyCoreSegBBlocks`: the three block squares of SEG-B (cast computations: the block-squares hand's `XiLAssemblyCoreSegBBlocksOf`/`…Rows`)

G2 hand (hand-off from the G3 left holder), 2026-10-31; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBBlocks` (prefix `xlc_`). Part of the proof of `xlc_segB`
(`XiLAssemblyCoreSegB`): the frozen left side is the chain of path 0 of the reordering (`XiLAssemblyCoreSegBReorder`: `xlc_sB_left_eq_ungrouped`),
whose right-order chain of 37 passes in the ungrouped frame is compared with the frozen right side by the ladder of SEG-A
(`XiLAssemblyCoreSegAShapes`, `…SegBShapes`): the regroupings `ρ_k` of the ten braid letters into one block, the pass squares, the three block
squares (`…SegBBlocks`), glued by `xlc_glue`/`xlc_glue10`/`xlc_glue2x2`/`xlc_glueEnd`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **SEG-B, the source passage** (PROVED: `xlc_segB_srcBlock_of` of `XiLAssemblyCoreSegBBlocksOf` with the transport cast `xlcB_transport_isCast_srcIns` of `XiLAssemblyCoreSegBRows`; part of `lem_gamma1_slot_xi` — the left Ξ core, module CoreSegB; source: G4's bridge of
word 39, `BridgeB39`/`BricksB` (the carries of `E*_8` through the ten braid letters, steps 4–13 of the reordered chain = G4's
`g1eBCarry39Step4–13` up to the reordering), and the transport form of the carry, `XiLAssemblyCoreCarry` (`xlc_srcThrough`), named
`xlc_segL_F4 d M N P w = whiskerLeftIso⁶ ((α_ …).symm ≪≫ whiskerRightIso (xlc_srcThrough d w) _ ≪≫ α_ …)` in `XiLAssemblyCoreSegLFactors`).
STATEMENT: the ten cells carrying `E*_8` through the braid block of the chain's word 3 (`xlc_sB_W50`) — past `s8` … `s2` (`tlComp₂₂ A (srcBottomPast
d.evDual E)` for the letters `E` whose first strand is not crossed, the `Word.transport`/`srcAcross` bookkeeping cells `xlc_sB_aux_k` for the letters
crossing the first strand; depths 15 down to 6) — then the regrouping of the carried block (`xlc_regZ10 (xlc_segB_Zmid d)`, depth 7) equal the
regrouping of the start block (`xlc_regZ10 (xlc_segB_Z0 d)`, depth 6) then the carry's fourth factor (`E*_8` through the block as one transport
`(Word.transport (xL_srcIns d) (xL_B1W0 d))⁻¹` between the two insertion-form conversions).
PROOF (the quasistrict fields, R0; exactly SEG-A's `xlc_segA_srcBlockP_of`, `XiLAssemblyCoreSegASrc`). Both sides are isomorphisms between the
same two 1-cells and both are CASTS, hence equal by `IsCastIso.ext`. Casts compose, whisker and conjugate by `α_` (`IsCastIso.trans/.whiskerLeftIso/
.whiskerRightIso/.associator/.symm`), so it is enough to list the atoms. LEFT: (a) the passes `tlComp₂₂ A (srcBottomPast d.evDual E)` with `E` a
letter of the coherence word: `isCast_tensorLeftComp`, `isCast_tlWhisk`, and `srcBottomPast S E` = `lunitInvNaturality`, `blockInterchange S E`
(the interchanger with the WORD in the second argument: `isCast_blockInterchange_eval_snd`/`isCast_interchanger_eval_snd`, XiRebrConjCastIc2, and
the letter rows `isCast_blockInterchange_braid_snd/_id_snd/_eqToHom_snd`), `tensorIdLeft`, `assocNat` under `≪⊗≫` (`IsCastIso.bicategoricalIsoComp`,
`IsCastIso.coherence_*`); (b) the bookkeeping cells `xlc_sB_aux_k` (`XiLAssemblyCoreSegBAux`): `Word.transport` of one letter at the inserted
source (`Word.transport_isCast`, TransportCast) between `srcNest`/`srcNestInv` tensorator casts; (c) the regroupings: `α_` (`xlc_isCast_regZ`
generalized to ten letters: `IsCastIso.whiskerLeftIso`/`.associator` nine times), `gamma1SlotPiPrime_eq d` (`Iso.refl`-like: unfold, `IsCastIso.refl`),
`rebr` (`rebr_isCast`, EvalIsCast) for `xlc_segB_Z0` and `xlc_segB_Zmid`. RIGHT: `xlc_segL_F4 … = whiskerLeftIso⁶ (xlc_isCast_conj (xlc_srcThrough …))`
with `xlc_srcThrough d w = wl _ (xlc_srcConvT d).symm ≪≫ α⁻¹ ≪≫ wr (Word.transport (xL_srcIns d) w).symm _ ≪≫ α ≪≫ wr (xlc_srcConvS d).symm _ ≪≫ α`:
(d) `IsCastIso (Word.transport (xL_srcIns d) (xL_B1W0 d))` (the B instance of `xlcs_transport_isCast_srcIns`, `Word.transport_isCast`); (e) the
conversions `xlc_srcConvT/S` (rows `IsCastIso.tensor_map₂_prod`, `isCast_mapId`, `isCast_tensorRightComp`, `isCast_assocNat`, `xqs_isCast_lunitInvTensor`,
`isCast_tensorLeftComp₃`, `isCast_tlComp₁₂`-type, `isCast_assocUnit`, `isCast_assocInvNat`, `xqs_isCast_runitInvOfTensor`), i.e. SEG-A's
`xlc_isCast_srcThrough_of d _ ht`. -/
theorem xlc_segB_srcBlock (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C63 d M N P ≪≫ xlc_sB_C73 d M N P ≪≫ xlc_sB_C83 d M N P ≪≫ xlc_sB_C93 d M N P ≪≫ xlc_sB_C103 d M N P ≪≫ xlc_sB_C113 d M N P ≪≫ xlc_sB_C123 d M N P ≪≫ xlc_sB_C133 d M N P ≪≫ xlc_sB_C143 d M N P ≪≫ xlc_sB_C153 d M N P ≪≫ xlc_segB_rho13 d M N P =
      xlc_segB_rho3 d M N P ≪≫ xlc_segL_F4 d M N P (xL_B1W0 d) :=
  xlc_segB_srcBlock_of (d := d) (M := M) (N := N) (P := P) (xlcB_transport_isCast_srcIns (d := d))

set_option maxHeartbeats 4000000 in
/-- **SEG-B, the box passage** (PROVED: `xlc_segB_boxBlock_of` with `xlcB_transport_isCast_boxIns`; part of `lem_gamma1_slot_xi` — the left Ξ core, module CoreSegB; source: G4's bridge of word 39
(the carries of `P` through the ten braid letters, steps 23–32 of the reordered chain) and the transport form `xlc_boxThrough` (`XiLAssemblyCoreCarry`),
named `xlc_segL_F14 d M N P w = whiskerLeftIso⁷ ((α_ …).symm ≪≫ whiskerRightIso (xlc_boxThrough d P w) _ ≪≫ α_ …)` in `XiLAssemblyCoreSegLFactors`).
STATEMENT: the ten cells carrying `P` through the carried block of the chain's word 22 (`xlc_sB_W140`) — `tlComp₂₂ A (tlComp₂₂ d.dual
(blockInterchange P E))` for the letters `E` not crossing the box's strand, the bookkeeping cells `xlc_sB_aux_k` (`Word.transport` of the box across
the letters crossing it); depths 16 down to 7 — then the regrouping of the carried block at position 8 (`xlc_regZ10 (xlc_segB_Zmid d)`) equal its
regrouping at position 7 then the carry's last factor (`P` through the block as one transport `(Word.transport (xla_boxIns d P) (xL_B1W0 d))⁻¹`
between the two box conversions).
PROOF (R0; exactly SEG-A's `xlc_segA_boxBlockP_of`, `XiLAssemblyCoreSegABox`): `IsCastIso.ext`. LEFT atoms: (a) `blockInterchange P E` with `E` a
letter of the coherence word (the second-argument word interchanger rows `isCast_blockInterchange_eval_snd`, letter rows
`isCast_blockInterchange_braid_snd` etc.) under `tlComp₂₂ A (tlComp₂₂ d.dual ·)` (`isCast_tensorLeftComp`, `isCast_tlWhisk`); (b) the bookkeeping
transports of `P` across the crossing letters (`Word.transport`-shaped: `isCast_braidNat_braid_*`, `assocNat`), under `tlComp₂₂`; (c) the two
regroupings `xlc_regZ10 (xlc_segB_Zmid d)`: `α_` and `rebr` (`rebr_isCast`). RIGHT: `xlc_boxThrough d P w = α ≪≫ wl _ (α ≪≫ wl _ (xlc_boxConvT d P).symm
≪≫ α⁻¹ ≪≫ wr (Word.transport (xla_boxIns d P) w).symm _ ≪≫ α) ≪≫ α⁻¹ ≪≫ wr (xlc_boxConvS d P).symm _ ≪≫ α`: (d) `IsCastIso (Word.transport (xla_boxIns d P)
(xL_B1W0 d))` (the B instance of `xlcs_transport_isCast_boxIns`); (e) the box conversions (`xlcb_isCast_boxConvT/S`, SEG-A's `XiLAssemblyCoreSegABoxRows`),
i.e. SEG-A's `xlcb_isCast_boxThrough d P hT` under `whiskerLeftIso⁷` and `xlc_isCast_conj`. -/
theorem xlc_segB_boxBlock (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C234 d M N P ≪≫ xlc_sB_C244 d M N P ≪≫ xlc_sB_C254 d M N P ≪≫ xlc_sB_C264 d M N P ≪≫ xlc_sB_C274 d M N P ≪≫ xlc_sB_C284 d M N P ≪≫ xlc_sB_C294 d M N P ≪≫ xlc_sB_C304 d M N P ≪≫ xlc_sB_C314 d M N P ≪≫ xlc_sB_C324 d M N P ≪≫ xlc_segB_rho32 d M N P =
      xlc_segB_rho22 d M N P ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d) :=
  xlc_segB_boxBlock_of (d := d) (M := M) (N := N) (P := P) (xlcB_transport_isCast_boxIns (d := d) (P := P))

set_option maxHeartbeats 4000000 in
/-- **SEG-B, the `G1` reordering and the end identification** (PROVED: `xlc_segB_icBlock_of` of `XiLAssemblyCoreSegBBlocksOf` with its two transport-cast rows `xlcB_isCast_sBaux8/9`; part of `lem_gamma1_slot_xi` — the left Ξ core, module CoreSegB;
source: the two bridge moves of `XiCoreL_S1Id` (`xcLS1_bridge1/2`: `G1` past `G2a`, past `G2b`, as the chain's cells 33–34), `xlc_segIC` (`CoreDefs`:
`xra_frameIso (rebr xlc_WB xL_rW0 (xL_reorder_brB d) ≪≫ xL_reorderIC …)`, G3's `XiCoreL_Cores`) and the frozen right side's
`xra_frameIso (rebr xcLAZ_W0 xcLS1_W39braid _)`, its braids proof inlined here since the frozen module's `xlc_brAZ39` cannot be imported by a helper of its own re-land; the two `rebr`s are the same term by proof irrelevance). STATEMENT: the two passes of `G1` inside the carried block at position 8 (depths 8, 9)
followed by the regrouping of the final block (`xlc_reg10` at depth 8: its composite is `(xcLS1_W39braid d).eval` definitionally, the block of
`xiRWordA … (xcLS1_W39braid d)`) equal the regrouping of the carried block (`xlc_regZ10 (xlc_segB_Zmid d)`, depth 8) then `xlc_segIC` then the `rebr`
frame cell.
PROOF (R0): `IsCastIso.ext`. LEFT: (a) the two `G1` passes are interchangers of the braid letter `G1` with `G2a`, `G2b` (`isCast_blockInterchange_eval
/_snd`, or the braid-naturality rows `isCast_braidNat_*`, QS.2) under `tlComp₂₂`; (b) `xlc_reg10`: associators. RIGHT: (c) `xlc_regZ10 (xlc_segB_Zmid d)`:
associators and `rebr` (`rebr_isCast`); (d) `xlc_segIC` = `xra_frameIso' (xra_retype (rebr … ≪≫ xL_reorderIC …))`: `rebr_isCast`, and `xL_reorderIC` (G3's
`G1`-to-third core: a composite of `rebr`s and letter interchangers, `xlcb_isCast_*` rows of SEG-A's `XiLAssemblyCoreSegABoxRows` style:
`xlcb_isCast_frameIso`, `xlcb_isCast_retype`); (e) the frame `rebr` (`xlcb_isCast_frameIso (rebr_isCast …)`). WEAK-SETTING ALTERNATIVE: `rebr_trans`/
`rebr_eq_cell` for the `rebr`s, and the two passes against `xL_reorderIC`'s own two letter moves. -/
theorem xlc_segB_icBlock (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xlc_sB_C334 d M N P ≪≫ xlc_sB_C344 d M N P ≪≫ xlc_segB_rho34 d M N P =
      xlc_segB_rho32 d M N P ≪≫ xlc_segIC d M N P ≪≫
        xra_frameIso d M N P (rebr (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W39braid d)
          (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) :=
  xlc_segB_icBlock_of d M N P (xlcB_isCast_sBaux8 d M N P) (xlcB_isCast_sBaux9 d M N P)

end

end TwoDualizableData

end Cattrace
