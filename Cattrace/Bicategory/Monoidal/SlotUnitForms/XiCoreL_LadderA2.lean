import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplA2_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCarryTrYb
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA2Helpers

/-! # `XiCoreL_LadderA2`: the transport ladder of the slot's Compare A2 chain along `E*_8`'s source (step (1) of the left Ξ)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 02:57Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderA2`).
One `sorry` (`xL_ladderA2`); helpers `xL_ladderA2_`. Profile: (a)-layer instances + EV (the squares are landed; the ladder pastes them).

## What it says
`xL_srcInsA2 d : A ⟶ A ⊗ (d.dual ⊗ A)` is `E*_8`'s source inserted after the strand `ccA = A` (`runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)`, Jump's
`srcTop`; the 1-cell on the hole of the carries `g1eBSrcWAcross*`/`g1eBSrcZAcross*`, `g1eASrcAcross*`). For every hole-word `w` of the chain,
`Word.transport (xL_srcInsA2 d) w : (s.hom f) ≫ (w.fill (A ⊗ (d.dual ⊗ A))).eval ≅ (w.fill A).eval ≫ (t.hom f)` is the source carried
backwards across the word (frame-Z letters before, the slot's letters after). The statement: the slot's chain at the slot's filling and at the
lifted filling are the two sides of one modification square along these transports (`IsModif n m θ₁ θ₀ : x ◁ θ₁ ≫ m.hom = n.hom ≫ θ₀ ▷ e`;
CORES_L.md §3.4, F2).

## Route
`IsModif.vpaste` (BrickSlideHex) over the 16 factors, each `rebrConj A C (ctxIso pre η post) h₁ h₂`: the `rebr`s by `rebr_transport`
(ThreeFoldBraidCompat.Words l.447), the atom in context by the landed (a)-layer square of its kind at the hole — EV squares only (`⟦x▷5⟧` letters interchanged with letters not containing the hole) —, the EV
square (disjoint supports; `whisker_exchange`, `transport_braid_block`-type for a braiding not containing the hole) where the letter does not
contain the hole. `Word.transport` of a composite word is the pasting of the transports of its factors by definition (`Word.transport f (comp g h)`),
so the ladder is the vertical pasting of the 16 squares. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `E*_8`'s source inserted after the strand `ccA`: the 1-cell on the hole of the left carries. -/
abbrev xL_srcInsA2 (d : TwoDualizableData A) : A ⟶ A ⊗ (d.dual ⊗ A) := runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)

/-- **The transport ladder of Compare A2**: the slot's chain commutes with the carry of `E*_8`'s source. -/
theorem xL_ladderA2 (d : TwoDualizableData A) :
    IsModif (Word.transport (xL_srcInsA2 d) (xL_A2W0 d)) (Word.transport (xL_srcInsA2 d) (xL_A2W16 d))
      (xL_tmplA2 d (A ⊗ (d.dual ⊗ A))).hom (xL_tmplA2 d A).hom := by
  unfold xL_tmplA2
  simp only [Iso.trans_hom]
  exact IsModif.trans' (xL_ladderA2_p1 d (xL_srcInsA2 d)) (IsModif.trans' (xL_ladderA2_p2 d (xL_srcInsA2 d))
    (IsModif.trans' (xL_ladderA2_p3 d (xL_srcInsA2 d)) (xL_ladderA2_p4 d (xL_srcInsA2 d))))

end

end TwoDualizableData

end Cattrace
