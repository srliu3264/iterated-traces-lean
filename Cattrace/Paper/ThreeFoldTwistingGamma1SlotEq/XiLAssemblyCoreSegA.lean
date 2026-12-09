import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreCarry
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblySlotXi
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABlocks
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASquares1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASquares2

/-! # `XiLAssemblyCoreSegA`: SEG-A — the A opening's carry is the transport-form carry at `xL_A1W0`

STATEMENT MODULE (G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegA`;
prefix `xlc_`; PROOF-ONLY RE-LAND 2026-10-30: `xlc_segA` is proved (no `sorry` here) as the ladder of the twelve regrouping-naturality squares
(`XiLAssemblyCoreSegASquares1/2`, shapes `XiLAssemblyCoreSegAShapes`, regroupings `XiLAssemblyCoreSegAZ`) over the two block squares of
`XiLAssemblyCoreSegABlocks` (`xlc_segA_srcBlock`, `xlc_segA_boxBlock`: cast computations). Part of `xla_core` v2 (XiLAssembly): the A side of the left Ξ core between the tail opening and γ₁'s frame.

## Statement
`g1eACarry35 ≪≫ gamma1JStep38 ≪≫ … ≪≫ gamma1JStep41 ≪≫ σ_A⁻¹ ≪≫ xlc_segJ = xlc_openT_A ≪≫ xlc_whiskT (rebr PiJ_slot (xL_A1W0 at A)) ≪≫ xlc_carryT (xL_A1W0 d)`,
as isos `g1eAOpen35 ≅ xiRWordA xlc_WA` (= `xra_frameOf (xlc_lift (xL_A1W0 d))` definitionally). Left: G4's carry program (16 moves: `E8` past `Ed, Ca, E6`,
`β3`, across `β4`, past `β2`, across `β1`, past `N, M, C5, Eb, C1`; `P` past `C7, Ed, Ca, E6`), γ₁'s Jumps 38–41 (`P` past `β3`, across `β4`, past `β2`,
across `β1`), the regrouping σ_A⁻¹ of `gamma1JWord41` into γ₁'s frame at `tenWordJ` (`xiRSigmaA`), and the bookkeeping `rebr tenWordJ xlc_WA`
(`xlc_segJ`). Right: the four `β` factors regrouped and identified with the slot's word (`xlc_openT_A`), the bookkeeping `rebr` to the hole word
`xL_A1W0` at `A` (`xla_slotA_br1`), then the carry in TRANSPORT form (`xlc_carryT`, XiLAssemblyCoreCarry): the same event passes as G4's
(their bricks, `srcBottomPast`/`blockInterchange`/`sinkBottomPast` under `tlComp₂₂`), and the passages through the braid block as the hole-word
transports `(Word.transport (xL_srcIns d) (xL_A1W0 d))⁻¹`, `(Word.transport (xla_boxIns d P) (xL_A1W0 d))⁻¹` between the insertion-form conversions
(XiLAssemblyCoreConv).

## Proof (as formalized)
Both sides are the SAME twenty engine moves: on the left G4's single steps on the 17-event word (the braid block = four crossings), on the right the
twelve event passes of `xlc_carryT` at the depth of the frame with the block as ONE factor and the two block passages as one cell each (segA_input.py
checks this brick by brick). So the identity is a ladder of squares `L_k ≪≫ ρ_k = ρ_{k-1} ≪≫ R_k` with `ρ_k` the regrouping of the four crossings
into one factor (`xlc_regZ`: three inverse associators and the identification `xlc_segA_Z0` / `xlc_segA_Zmid` of the block), glued by `xlc_glue`:
the twelve event passes are shape Q (after the block) / shape P (before it) squares — bicategory naturality, `xlc_shQ`/`xlc_shP` under `xlc_wl_sq`
(`xlc_segA_sq1 … sq16`); the two block passages are `xlc_segA_srcBlock` and `xlc_segA_boxBlock`.
## The block squares (complete, natural language; their formal statements and cast proofs are in XiLAssemblyCoreSegABlocks)
Both sides are composites of the same event passes (EV: steps 1–3, 8–16 of `g1eACarry35`, literally the same cells at the same positions, since
the braid block is one factor on the right and four on the left: `whiskerLeftIso` of a regrouped composite, `xla_tailOpen_natA`-type naturality
of the three associators in the tail cell), so the identity reduces to the braid block: (i) `E8` across `β4`, `β1` (steps 5, 7; G3's bricks
`g1eASrcAcross5`, `g1eASrcAcross7` = `srcAcrossRest`) and past `β3`, `β2` (steps 4, 6; `srcBottomPast`) compose to
`(Word.transport (xL_srcIns d) (xL_A1W0 d))⁻¹` conjugated by `xlc_srcConvT`/`xlc_srcConvS`: `Word.transport` of a `comp` is the pasting of the
letters' transports (`Word.transport`'s `comp` clause, `xcLS1_t_transport_comp`), of a letter without the hole it is the EV cell (`xcLS1_t_*_eq_rebr`,
HoleFree), of `β4^Z`/`β1^Z` it is `braidNat`/`assocNat` at the source — the brick `srcAcrossRest` is this transport with the pair re-nested
(`srcNest`, the conversions); the bracketing of the lifted letters (G4's right-nested ten strands vs the hole word at `Zb`) is `rebr` on the lifted
word, absorbed by `xlc_segJ`'s `rebr tenWordJ xlc_WA` together with σ_A⁻¹'s `rebr gamma1PiJWord tenWordJ` and `gamma1PiJ_eq` (`rebr_trans`,
`rebr_eq_cell`). (ii) Jumps 38–41 (`P` across `β4`, `β1` by `Word.transport`-shaped bookkeeping cells, past `β3`, `β2` by `blockInterchange`) compose to
`(Word.transport (xla_boxIns d P) (xL_A1W0 d))⁻¹` conjugated by `xlc_boxConvT`/`xlc_boxConvS` likewise. Under G4's plan of record (Route E) the
transports are casts (QS.2) and the passes Σ's: the emitter mode produces this identity. Axioms expected: standard + the bookkeeping node. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **SEG-A**: the A opening's carries (`g1eACarry35`, Jumps 38–41) into γ₁'s frame are the transport-form carry at `xL_A1W0`. -/
theorem xlc_segA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eACarry35 d M N P ≪≫ gamma1JStep38 d M N P ≪≫ gamma1JStep39 d M N P ≪≫ gamma1JStep40 d M N P ≪≫ gamma1JStep41 d M N P ≪≫
        (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm ≪≫ xlc_segJ d M N P =
      xlc_openT_A d M N P ≪≫
        xlc_whiskT d M N P (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : _ ≅ _) ≪≫
        xlc_carryT d M N P (xL_A1W0 d) := by
  unfold g1eACarry35 xlc_carryT
  -- the whole ladder in one step: the start identification, the twelve pass squares (XiLAssemblyCoreSegASquares1/2) and the two block squares
  -- (XiLAssemblyCoreSegABlocks), glued by the abstract `xlc_ladder` (XiLAssemblyCoreSegAShapes)
  exact xlc_ladder (xlc_openT_A d M N P) (xlc_whiskT d M N P (rebr (gamma1SlotPiJWord d) (Word.fill A (xL_A1W0 d)) (xla_slotA_br1 d) : _ ≅ _))
    (xlc_segA_rho0_eq d M N P) (xlc_segA_sq1 d M N P) (xlc_segA_sq2 d M N P) (xlc_segA_sq3 d M N P) (xlc_segA_srcBlock d M N P)
    (xlc_segA_sq8 d M N P) (xlc_segA_sq9 d M N P) (xlc_segA_sq10 d M N P) (xlc_segA_sq11 d M N P) (xlc_segA_sq12 d M N P)
    (xlc_segA_sq13 d M N P) (xlc_segA_sq14 d M N P) (xlc_segA_sq15 d M N P) (xlc_segA_sq16 d M N P) (xlc_segA_boxBlock d M N P)

end

end TwoDualizableData
end Cattrace
