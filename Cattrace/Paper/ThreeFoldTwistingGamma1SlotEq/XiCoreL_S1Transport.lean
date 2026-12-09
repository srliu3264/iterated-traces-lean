import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Defs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmFinal

/-! # `XiCoreL_S1Transport`: moves 40–45 are the transport of the sink along the carried segment (statement)

STATEMENT MODULE (G2 worker a652, 2026-10-27 05:45Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport`; one `sorry`,
`xcLS1_transport`; helpers `xcLS1_t`; part of `lem_gamma1_slot_xi`). Piece (T) of the Tail of the s1 identity (`XiCoreL_S1Id_Tail`): G4's carry
moves 40–45 of `g1eBCarry39` — the sink `C*_7 = d.coevDual : A ⊗ A* ⟶ I` carried back from after `s7^Z` (word 39, factor 18, at the top of
the ten-strand stacking) across `s7, s6^Z, s5, s4^Z, s3^Z, s2^Z` to right after `G1` (word 45, factor 12, under `U_A ⊗ (U_A* ⊗ −)`) — equal
the transport `Word.transport d.coevDual (xcLS1_HWZ d)` of the hole-word station `xcLS1_HWZ` (the segment `s2^Z s3^Z s4^Z s5 s6^Z s7` with
the pair as the hole) read BACKWARDS, between the bridges of `XiCoreL_S1Transport.Defs`, whiskered in the word by `xcLS1_tSegOf₃₉`.

## What it says
`Step40 ≪≫ … ≪≫ Step45 = xcLS1_tSegOf₃₉ d M N P (xcLS1_tCell d)` in `g1eBCarry39Word39 ≅ g1eBCarry39Word45`. The left side is G4's: move
40 `C7` past `s7` and 42 past `s5` (`sinkBottomPast`, interchanges with letters not containing the pair), 41 and 44 the W-bricks
`g1eBSinkWAcross*` (`sinkAcrossW`, the sink carried back across `s6^Z`, `s3^Z` inside their W-bundles), 43 and 45 the Z-bricks
`g1eBSinkZAcross1/2` (`sinkAcrossZ`, across `s4^Z`, `s2^Z`). The right side reads, segment-wise: `(tW39.eval ≫ sinkAtF F X)` → (`rebr`,
G4's bracketing to the hole-word's) → `(HWZ(A⊗A*).eval ≫ t.hom F) ≫ ε_t` → (`(transport HWZ)⁻¹`) → `(s.hom F ≫ HWZ(I).eval) ≫ ε_t` →
(`(eraseNat HWZ)⁻¹`) → `s.hom F ≫ ε_s ≫ HWZe.eval` → (sink's form, `rebr`) → `(U ⊗ (U ⊗ sinkAtF F Y)) ≫ tW45.eval`.

## Proof (natural language, complete)
1. Strip the whiskers: both sides are `whiskerLeftIso^11` of a cell on the tail `f₁₂ ≫ (… ≫ (f₁₈ ≫ TAIL))`; each `Step` is
   `whiskerLeftIso^k ((α_).symm ≪≫ brick ▷ _ ≪≫ α_)` at its depth, so the composite of the six Steps regrouped by `xcLS1_tReg₆`/`₇` is the
   pasting of the six bricks on the segment (associator coherence, `whisker_exchange`); it remains to show that this pasting equals
   `xcLS1_tCell d` on `SEG39 ≅ SEG45`.
2. Unfold the right side letter by letter: `Word.transport d.coevDual (xcLS1_HWZ d)` is, by its `comp`/`whiskerL`/`whiskerR` equations, the
   pasting of the six letter squares `braidNat (s_k.hom F) (t_k.hom F)` (the braid of each letter at the sink, the hole among the strands of
   a bundle) with the `assocNat`/`assocInvNat` squares of the letters' associators, all whiskered by `whiskerNatLeft/Right` and the
   tensorator (`(tensorFun B).mapComp`, `ρ ≪≫ λ⁻¹` on the idle strands); `Word.eraseNat (xcLS1_HWZ d)` is likewise the pasting of the
   letters' unit-removal squares: `braidNat` at `ε` (= `lunit` at the unit strand's position, `Word.braidENat`/`glueLNat`) and the
   `assocNat` squares at `ε`. Hole-free letters (`s5`, `s7`) have idle transport squares (`Word.transport_id`, `unitSwapIso`,
   `Obj.homIdIso`) and idle erase squares.
3. Match brick by brick (the brick cores, landed): moves 40/42, `sinkBottomPast F s_k` under whiskers `= compNat slotKappaInv (compNat
   (blockInterchange F G) (lunitNat G))` (`sinkBottomPast_eq_compNat`) — the interchange is the tensorator part of the idle transport
   square and `lunitNat G` the idle erase square, `slotKappaInv` the unit constraints of the bridges. Moves 43/45, `sinkAcrossZ`: core
   `braidNat (sinkAtF F Z) (𝟙 W)` (`sinkAcrossZF_eq_core`, `rfl`; ends `sinkAcrossZ1F`, `sinkAcrossZ7F = tlComp₂₂ …`); `braidNat_comp` splits
   it along `sinkAtF F Z = a• ≫ (F ⊗ U_Z) ≫ L_Z` into the `a•`-square (`assocInvNat` at identities: the bracketing bridge, absorbed by the
   `rebr`s through `rebr_transport`), the `(F ⊗ U_Z)`-square (the transport letter `braidNat (s_k.hom F) (t_k.hom F)` up to
   `tensorIdLeft/Right`, `braidNat_natural` at `mapId`) and the `L_Z`-square `braidNat (lunit Z) (𝟙 W)` (the erase square of the fired
   letter, `Word.braidENat` with the unit strand first in its bundle — the SAME cell, by definition of `Word.eraseNat`; no unit leaf).
   Moves 41/44, `sinkAcrossW`: core `braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W)` (`sinkAcrossWg_eq_core`), split the same way, the `L_W`-square
   `braidNat (𝟙 Z) (lunit W)` being the erase square with the unit strand second.
4. The ends: `sinkAcrossZ1F`/`sinkAcrossZ7F`/`tlComp₂₂` and the bridges `xcLS1_tSinkT`, `xcLS1_tSinkS`, `xcLS1_tAInMerge` match by the
   unit constraints (`Obj.homIdIso`, `id_tensorHom_id`, `tensorLeftComp`); the `rebr`s commute with the transport (`rebr_transport`) and
   with the unit removal (`rebr_eraseNat`, the analogue to be stated with the bookkeeping node) to the two ends, where they cancel against
   G4's bracketing (`rebr_eq_cell`, `Cell.eval_unique`).
Proof practice: keep the letters abstract (`IsModif`/`compNat` level, one private helper per letter, `IsModif.trans'`, `IsModif.compNat_left/
right`, `IsModif.conj_eq`), never unfold G4's cells under the eleven whiskers (aed0's readiness note, `lean/.sandbox/G2/G3handoff/xiL/
transport_pre/READINESS.md`).

## Footprint (expected)
Standard axioms plus `sorryAx` through the bookkeeping node only (`rebr`, `threeFoldBraid_quasistrictBookkeeping`, `rebr_transport`,
`rebr_eraseNat`). No unit leaf (`braidNat_lunit`, `braidNat_lunitFirst`, `braidUnitInvZeta_tensor`, `syllepsis_unit_left` are consumed by (F)
only), no brick lemma of `XiCoreL_S1Id_Bricks*` (the cores `sinkAcrossZF_eq_core`, `sinkAcrossWg_eq_core`, `sinkBottomPast_eq_compNat` are
landed without `sorry`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The transport (T)**: G4's carry moves 40–45 (the sink `C*_7` carried back from after `s7^Z` to right after `G1`) are the transport
`Word.transport d.coevDual (xcLS1_HWZ d)` read backwards, between the bridges of `XiCoreL_S1Transport.Defs` (`xcLS1_tCell`), whiskered in
the word (`xcLS1_tSegOf₃₉`). Proof and footprint in the module docstring (brick cores + `braidNat_comp` letter by letter; bookkeeping only). -/
theorem xcLS1_transport (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry39Step40 d M N P ≪≫ g1eBCarry39Step41 d M N P ≪≫ g1eBCarry39Step42 d M N P ≪≫ g1eBCarry39Step43 d M N P ≪≫
        g1eBCarry39Step44 d M N P ≪≫ g1eBCarry39Step45 d M N P =
      xcLS1_tSegOf₃₉ d M N P (xcLS1_tCell d) := by
  rw [xcLS1_t_lhs_eq, xcLS1_tStair_eq_cell]

end

end TwoDualizableData

end Cattrace

