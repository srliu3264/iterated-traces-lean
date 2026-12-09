import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1H_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCarryTrYb
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1Ladder_P1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1Ladder_P2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1Ladder_P3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1Ladder_P4

/-! # `XiCoreL_S1Ladder`: the transport ladder of the s1-extraction along the sink `C*_7` (openNB's carries 40–46 as one modification square)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 03:35Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1Ladder`).
One `sorry` (`xcLS1_ladder`); helpers `xcLS1_ladder_`. Profile: (a)-layer instances + the three sink bricks + EV (the squares are landed or
frozen; the ladder pastes them). For a652 (G2), who chose this organization of stage B of `XiCoreL_S1Id` (lead, 03:30Z).

## What it says
The sink `C*_7 = d.coevDual : A ⊗ d.dual ⟶ 𝟙` is the 1-cell on the hole `u` of the hole-words of `XiCoreL_S1HWords`. For a hole-word `w`,
`Word.transport d.coevDual w : (s.hom d.coevDual) ≫ (w.fill 𝟙).eval ≅ (w.fill (A ⊗ d.dual)).eval ≫ (t.hom d.coevDual)` is the sink carried
BACKWARDS across the word: on the left the sink first and then the FIRED letters (the pair killed), on the right the frame-Z letters (the pair
as one strand) and then the sink. The statement: the s1-extraction chain `xcLS1_cellH` at the two fillings is one modification square along
these transports (`IsModif n m θ₁ θ₀ : x ◁ θ₁ ≫ m.hom = n.hom ≫ θ₀ ▷ e`, ComponentModification): `θ₀ = (xcLS1_cellH d (A ⊗ d.dual)).hom` is the
frame-Z chain (what `xcLS1_chainLHS` says, the pair as one strand), `θ₁ = (xcLS1_cellH d 𝟙).hom` the fired chain (degenerate unit letters).
Read as an identity: `(frame-Z chain) ▷ sink = (sink carried back across s2^Z … s7)⁻¹ ≫ sink ◁ (fired chain) ≫ (sink carried back across
s1 s2 … s7)` — the left transport is openNB's moves 40–45 (`g1eBCarry39Step40 … 45`: EV past `s7`, `s5`; the sink bricks across `s6^Z`,
`s4^Z`, `s3^Z`, `s2^Z`), the right transport read forwards is the slide 46 (`s1` produced: `braidNat (𝟙 (c5A ⊗ c5A*)) d.coevDual` with the
braid-unit cell) followed by the EV moves 47–52 (`s2 … s7` past `C7`), and the fired chain is pure unit bookkeeping (`BricksUnit`) — up to
the bridges between G4's 1-cells and the hole-words' fills (the pair/bundle bracketing, `sinkAtF` vs `Obj.hom`, `id_tensorHom_id`), which
a652 states with the Tail.

## Route
`IsModif.vpaste` (BrickSlideHex) over the fourteen factors `rebrConj A C (ctxIso pre η post) h₁ h₂` of `xcLS1_cellH`: the `rebr`s by
`rebr_transport` (ThreeFoldBraidCompat.Words l.447); the atom in context (`IsModif.compNat_left/right`, as in `xaTr_*`): for the letters
containing the hole, the three brick lemmas as `IsModif` squares — `xcLS1_id_sinkAcrossW_split` for the `hexRVar₁W Z u 7` splits (factors 1,
6: `braidNat (𝟙 Z) (d.coevDual ⊗ₘ 𝟙 A)` against the split), `xcLS1_id_sinkAcrossZ_split` for the `hexSVar₁W u Y Z` splits (factors 3, 8),
`xaTr_hexS`-type for `hexSVar₁W Z₁ Z₂ u` (factors 2, 7: the hole in the third argument: `braidNat (𝟙 (Z₁ ⊗ Z₂)) d.coevDual` split by
`braidNat_split`), the merge (factor 13) likewise inverted, `xaTr_syl` for `nuW u X` (factors 5, 9: `d.coevDual` on the cancelled pair's first
strand), the EV square (disjoint supports) for the interchanges whose letters do not contain the hole, `xaTr_icW`/`icW` naturality for those
that do (factors 4, 10–12, 14: `⟦u▷9⟧`, `⟦1▷u⟧`, `s1` moving past hole-free letters); `Word.transport` of a composite is the pasting of its
factors' transports by definition.

## Footprint (axioms and inputs beyond the standard three)
The bookkeeping node (through `rebr`/`rebr_transport`), `syllepsis_unit_left` (through `xcR_nuSlidePair`, if used for the ν factors), and the
coherence-input leaves of the unit side of the brick lemmas: `braidNat_lunit` (BraidingNatLunit), `braidUnitInvZeta_tensor` (BraidingUnitTensor) and the
accepted blocked leaf `braidNat_lunitFirst` (`braidNat (lunit Z) (𝟙 W)`, node `lem_braiding_naturality_lunit_first`, library `BraidingNatLunitFirst`, stated
by G2's a652) — the fired side of the Z-brick against the degenerate `hexSVar₁ 𝟙 Z W`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The transport ladder of the s1-extraction along the sink `C*_7`**: the chain at the frame-Z filling `A ⊗ d.dual` and at the fired
filling `𝟙` are the two sides of one modification square along `Word.transport d.coevDual`. -/
theorem xcLS1_ladder (d : TwoDualizableData A) :
    IsModif (Word.transport d.coevDual (xcLS1_HWZ d)) (Word.transport d.coevDual (xcLS1_HWPi d))
      (xcLS1_cellH d (unitObj B)).hom (xcLS1_cellH d (A ⊗ d.dual)).hom := by
  exact IsModif.trans' (xcLS1_ladder_piece1 d)
    (IsModif.trans' (xcLS1_ladder_piece2 d) (IsModif.trans' (xcLS1_ladder_piece3 d) (xcLS1_ladder_piece4 d)))

end

end TwoDualizableData

end Cattrace
