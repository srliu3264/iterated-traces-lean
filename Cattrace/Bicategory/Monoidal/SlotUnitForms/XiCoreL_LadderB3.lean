import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB3_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCarryTrYb
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3.Block4

/-! # `XiCoreL_LadderB3`: the transport ladder of the slot's Compare B3 chain along `E*_8`'s source (step (1) of the left Ξ)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 02:57Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB3`).
One `sorry` (`xL_ladderB3`); helpers `xL_ladderB3_`. Profile: (a)-layer instances + EV (the squares are landed; the ladder pastes them).

## What it says
`xL_srcInsB3 d : A ⟶ A ⊗ (d.dual ⊗ A)` is `E*_8`'s source inserted after the strand `ccA = A` (`runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)`, Jump's
`srcTop`; the 1-cell on the hole of the carries `g1eBSrcWAcross*`/`g1eBSrcZAcross*`, `g1eASrcAcross*`). For every hole-word `w` of the chain,
`Word.transport (xL_srcInsB3 d) w : (s.hom f) ≫ (w.fill (A ⊗ (d.dual ⊗ A))).eval ≅ (w.fill A).eval ≫ (t.hom f)` is the source carried
backwards across the word (frame-Z letters before, the slot's letters after). The statement: the slot's chain at the slot's filling and at the
lifted filling are the two sides of one modification square along these transports (`IsModif n m θ₁ θ₀ : x ◁ θ₁ ≫ m.hom = n.hom ≫ θ₀ ▷ e`;
CORES_L.md §3.4, F2).

## Route
`IsModif.vpaste` (BrickSlideHex) over the 16 factors, each `rebrConj A C (ctxIso pre η post) h₁ h₂`: the `rebr`s by `rebr_transport`
(ThreeFoldBraidCompat.Words l.447), the atom in context by the landed (a)-layer square of its kind at the hole — EV squares for the interchanges whose letters do not contain the hole, `xaTr_*`-free: the only letters with the hole here are the passive `⟦x▷5⟧` run (interchanged past `⟦4▷10⟧`, `⟦2▷9⟧`, …: EV) —, the EV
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
abbrev xL_srcInsB3 (d : TwoDualizableData A) : A ⟶ A ⊗ (d.dual ⊗ A) := runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)

/-- **The transport ladder of Compare B3**: the slot's chain commutes with the carry of `E*_8`'s source. -/
theorem xL_ladderB3 (d : TwoDualizableData A) :
    IsModif (Word.transport (xL_srcInsB3 d) (xL_B3W0 d)) (Word.transport (xL_srcInsB3 d) (xL_B3W16 d))
      (xL_tmplB3 d (A ⊗ (d.dual ⊗ A))).hom (xL_tmplB3 d A).hom := by
  unfold xL_tmplB3
  exact (xL_ladderB2_trans
      (xL_ladderB3_block1 d (xL_srcInsB3 d))
      (xL_ladderB2_trans
      (xL_ladderB3_block2 d (xL_srcInsB3 d))
      (xL_ladderB2_trans
      (xL_ladderB3_block3 d (xL_srcInsB3 d))
      (xL_ladderB3_block4 d (xL_srcInsB3 d)))))

end

end TwoDualizableData

end Cattrace
