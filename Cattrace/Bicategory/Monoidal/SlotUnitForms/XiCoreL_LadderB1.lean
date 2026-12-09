import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB1_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCarryTrYb
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB1Helpers

/-! # `XiCoreL_LadderB1`: the transport ladder of the slot's Compare B1 chain along `E*_8`'s source (step (1) of the left Ξ)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 02:46Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB1`).
One `sorry` (`xL_ladderB1`); helpers `xL_ladderB1_`. Profile: (a)-layer instances + EV (the squares are landed; the ladder pastes them).

## What it says
`xL_srcIns d : A ⟶ A ⊗ (d.dual ⊗ A)` is `E*_8`'s source inserted after the strand `ccA = A` (`runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)`, Jump's
`srcTop`; the 1-cell on the hole of the carries `g1eBSrcWAcross*`/`g1eBSrcZAcross*`). For every hole-word `w` of the slot's Compare B1 chain,
`Word.transport (xL_srcIns d) w : (s.hom f) ≫ (w.fill (A ⊗ (d.dual ⊗ A))).eval ≅ (w.fill A).eval ≫ (t.hom f)` is the source carried backwards
across the word (frame Z letters before, the slot's letters after). The statement: the slot's chain at the slot's filling and at the lifted
filling are the two sides of one modification square along these transports:
`IsModif (Word.transport f (xL_B1W0 d)) (Word.transport f (xL_B1W16 d)) (xL_tmplB1 d (A ⊗ (d.dual ⊗ A))).hom (xL_tmplB1 d A).hom`
(`IsModif n m θ₁ θ₀ : x ◁ θ₁ ≫ m.hom = n.hom ≫ θ₀ ▷ e` — CORES_L.md §3.4, F2).

## Route
`IsModif.vpaste` (BrickSlideHex) over the sixteen factors, each `rebrConj A C (ctxIso pre η post) h₁ h₂`: the `rebr`s by `rebr_transport`
(ThreeFoldBraidCompat.Words l.447), the atom in context by the landed (a)-layer square of its kind at the hole — `xaTr_hexS` (B2, B3, B4 on
`s2^Z, s3^Z, s4^Z`: letters containing the hole), `xaSrcW_hexR` / `xaTr_hexR` (B1 on `G2a^Z`: the hole in the split bundle), the EV square
(disjoint supports) for B5–B7, B9–B12 (letters without the hole) and for the interchanges B13–B16 (`icW'` with `G1` against letters with/
without the hole; `transport_braid_block`-type for the braiding, `whisker_exchange`), `xaTr_syl`/`xaTr_yb` not needed here (no syllepsis or
exchange in B1–B16). `Word.transport` of a composite word is the pasting of the transports of its factors by definition
(`Word.transport f (comp g h)`), so the ladder is the vertical pasting of the sixteen squares. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `E*_8`'s source inserted after the strand `ccA`: the 1-cell on the hole of the left carries. -/
abbrev xL_srcIns (d : TwoDualizableData A) : A ⟶ A ⊗ (d.dual ⊗ A) := runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)

/-- **The transport ladder of Compare B1**: the slot's chain commutes with the carry of `E*_8`'s source. -/
theorem xL_ladderB1 (d : TwoDualizableData A) :
    IsModif (Word.transport (xL_srcIns d) (xL_B1W0 d)) (Word.transport (xL_srcIns d) (xL_B1W16 d))
      (xL_tmplB1 d (A ⊗ (d.dual ⊗ A))).hom (xL_tmplB1 d A).hom := by
  unfold xL_tmplB1
  simp only [Iso.trans_hom]
  exact IsModif.trans' (xL_ladderB1_p1 d (xL_srcIns d)) (IsModif.trans' (xL_ladderB1_p2 d (xL_srcIns d))
    (IsModif.trans' (xL_ladderB1_p3 d (xL_srcIns d)) (xL_ladderB1_p4 d (xL_srcIns d))))

end

end TwoDualizableData

end Cattrace
