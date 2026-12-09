import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1Open
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts4
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Chains
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-! # `XiRF1CastsOpen`: `xrs_openXi` is a cast (phase 0 of F1's direct route, the whole cast of the RIGHT side's head)

G3 worker T1OPEN for the F1 assembler, 2026-10-31 (module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsOpen`; prefix `xrs_`;
SCOPE_F1_DIRECT.md §3 phase 0, §5 module 3). `xrs_openXi = xrs_openCmp1 ≪≫ xrs_openCmp2 ≪≫ xrs_t1_Bend` (XiRT1Open): the two Compare cells of the
slot's crossing words `Π₁`, `Π₂` (`slotBraidCompatR1/R2`, SlotR: `rebr`s around the generated normal-form cells `g1rCmp1A1`, `g1rCmp1B1/B2`,
`g1rCmp2A1`, `g1rCmp2B1` — interchangers `blockInterchange (Word.eval u) (Word.eval v)` of coherence words, Yang–Baxter `braidNat (braid _ _) _`
(QS.3), the syllepsis on the pairs crossing twice (the σ block), hexagon splits and merges, the bookkeeping `rebr`s), under the Π factors'
`gamma1SlotRPi*_eq` (`Iso.refl`) and the whiskerings; and the B end `xrs_t1_Bend` (`slotConj (gamma1SlotRZ1 d)`, `conjSlotOpen`, `slotBoxLower`,
`lowerTriangleOpen` under `tlComp₁₂`/`tlComp₃₁` and `≪⊗≫`). Under the quasistrict fields every atom is a cast; the kit's closure
(`NecklaceCasts.Tactic.kit_closure`, with the local strict and Gray-monoid instances) closes each piece by `unfold` and the landed rows
`isCast_slotBraidCompatR1/R2` (G3's `CompareThreeShadowsRearrangementCompatRight/XiLeafChainCasts4`, found by the kit's name convention),
`isCast_slotConj`, `isCast_conjSlotOpen`, `isCast_slotBoxLower`, `isCast_lowerTriangleOpen`, `rebr_isCast` (EvalIsCast). Two-hole check (SCOPE §4.3 risk 2, hour 1): the Compare cells and the
B end contain no event 1-cell and no `Word.transport` — every interchanger has a coherence word or a braid letter on one side. -/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

universe w v u

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] Cattrace.MonoidalBicategory.strict Cattrace.MonoidalBicategory.isGrayMonoid

set_option maxHeartbeats 4000000 in
/-- Compare 1 on the opened word: `slotBraidCompatR1` between the `Iso.refl`s `gamma1SlotRPiA1_eq`, `gamma1SlotRPiB1_eq`, under whiskers and `α_`. -/
theorem isCast_xrs_openCmp1 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_openCmp1 d M N P) := by
  unfold xrs_openCmp1 gamma1SlotRPiA1_eq gamma1SlotRPiB1_eq
  kit_closure

set_option maxHeartbeats 4000000 in
/-- Compare 2 on the opened word. -/
theorem isCast_xrs_openCmp2 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_openCmp2 d M N P) := by
  unfold xrs_openCmp2 gamma1SlotRPiA2_eq gamma1SlotRPiB2_eq
  kit_closure

set_option maxHeartbeats 4000000 in
/-- The B end `xrs_t1_Bend` (XiRT1OpenDefsB) is a cast: `slotConj`, `conjSlotOpen`, `slotBoxLower`, `lowerTriangleOpen` under the `tlComp`s. -/
theorem isCast_xrs_t1_Bend (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_t1_Bend d M N P) := by
  unfold xrs_t1_Bend
  kit_closure

/-- **`xrs_openXi` is a cast** (the whole cast at the head of F1's RIGHT side): `xrs_openCmp1 ≪≫ xrs_openCmp2 ≪≫ xrs_t1_Bend`. -/
theorem xrs_isCast_openXi (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_openXi d M N P) := by
  unfold xrs_openXi xrs_openCmp
  exact IsCastIso.trans (IsCastIso.trans (isCast_xrs_openCmp1 d M N P) (isCast_xrs_openCmp2 d M N P)) (isCast_xrs_t1_Bend d M N P)

/-! ## Export: the 1-cell equality and the rewrite rule of `xrs_openXi` -/

/-- The 1-cell equation of `xrs_openXi`: the opened A word is the opened B word. -/
theorem xrs_eq_openXi (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eRAOpen46 d M N P = g1eRBOpen16 d M N P := by
  obtain ⟨p, _⟩ := xrs_isCast_openXi d M N P; exact p

/-- `xrs_openXi`'s `hom` is the cast of its 1-cell equation. -/
theorem xrs_hom_eqToHom_openXi (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xrs_openXi d M N P).hom = eqToHom (xrs_eq_openXi d M N P) :=
  IsCast.eq_of (xrs_isCast_openXi d M N P) _

end TwoDualizableData
end Cattrace
