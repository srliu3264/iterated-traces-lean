import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Defs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Assembly

/-! # `XiCoreL_S1UnitSide`: moves 46–52 are the transport of the sink along the fired stations (statement)

STATEMENT MODULE (G2 worker a652, 2026-10-27 05:45Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide`; one `sorry`,
`xcLS1_unitSide`; helpers `xcLS1_u`; part of `lem_gamma1_slot_xi`). Piece (U) of the Tail of the s1 identity (`XiCoreL_S1Id_Tail`): G4's carry
moves 46–52 of `g1eBCarry39` — move 46 the slide `slideUnder₂T d.coevDual A A* T` of the sink under the bundle `(c5A c5A*) = (1 2)` creating
`s1 = ⟦(1 2)▷u⟧`, moves 47–52 the sink carried forward past `s2 … s7` (`sinkBottomPast`, interchanges with the letters under the idle pair)
to the top of the stacking after `s7` (`gamma1S4Word50`, factor 19) — equal the transport `Word.transport d.coevDual (xcLS1_HWPi d)` of the
station `xcLS1_HWPi = s1 (u ◁ s2) … (u ◁ s7)` read FORWARDS, between the bridges of `XiCoreL_S1Transport.Defs`, whiskered by `xcLS1_tSegOf₄₅`.
(`gamma1S4Step51/52`, `s8` past `E6` and `C7`, are the Tail's own bridges `xcLS1_bridge1/2` and stay outside (T), (U).)

## What it says
`Step46 ≪≫ … ≪≫ Step52 = xcLS1_tSegOf₄₅ d M N P (xcLS1_uCell d)` in `g1eBCarry39Word45 ≅ gamma1S4Word50`. The right side reads, segment-wise:
`(U ⊗ (U ⊗ sinkAtF F Y)) ≫ tW45.eval` → (sink's form, `rebr` to the erased station `HWPie`) → `s.hom F ≫ ε_s ≫ HWPie.eval` →
(`eraseNat HWPi`) → `(s.hom F ≫ HWPi(I).eval) ≫ ε_t` → (`transport HWPi`) → `(HWPi(A⊗A*).eval ≫ t.hom F) ≫ ε_t` → (`xcLS1_tSinkT`, `rebr` to
G4's bracketing) → `tW50.eval ≫ sinkAtF F X`.

## Proof (natural language, complete)
1. Strip the whiskers as in (T) (`xcLS1_tReg₇`, each `Step` at its depth); it remains to match the pasting of the seven bricks on the
   segment with `xcLS1_uCell d`.
2. The only letter containing the hole is `s1 = braid (X₁ ⊗ X₂) u`: its transport letter is `braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) F` and its erase square
   `Word.braidENat` with the lone hole second, i.e. the `braidUnitZetaIso` square `(F ⊗ ε) ≫ R ≅ braid … ≫ ((ε ⊗ F) ≫ L)` (`sinkSlideDown`'s
   shape). Move 46, `slideUnder₂T F A A* T`, is bookkeeping around `sinkSlideDownT F (A ⊗ A*) T` (core `braidNat (𝟙 (A ⊗ A*)) F` and
   `braidUnitZetaIso`): `braidNat_natural` at `(tensorFun B).mapId` (`tensorIdLeft/Right`) carries `braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) F` to
   `braidNat (𝟙 (X₁ ⊗ X₂)) F` (as in `xcLS1_id_slideUnder_merge`), and the `assocInv`/`assoc` letters around `s1` are `assocNat` squares at
   identities.
3. The letters `u ◁ s_k` (`k = 2 … 7`): `Word.transport` of `whiskerL (atom none) w` is the tensorator-conjugated product of `ρ ≪≫ λ⁻¹` on
   `F` with the idle transport of `w` (its `whiskerL` equation), i.e. the interchange `blockInterchange F w.eval` up to the unit constraints;
   `Word.eraseNat` of it is the `lunitNat w.eval` square (`Word.glueLNat`, the hole as the whisker). G4's moves 47–52 are `sinkBottomPast F
   s_k` under whiskers `= compNat slotKappaInv (compNat (blockInterchange F G) (lunitNat G))` (`sinkBottomPast_eq_compNat`) — the same
   three pieces.
4. The ends and the `rebr`s as in (T) (`xcLS1_tSinkS/T`, `xcLS1_tAInMerge`, `rebr_transport`, `rebr_eraseNat`, `rebr_eq_cell`).

## Footprint (expected)
Standard axioms plus `sorryAx` through the bookkeeping node only (`rebr`, `threeFoldBraid_quasistrictBookkeeping`, `rebr_transport`,
`rebr_eraseNat`). No unit leaf, no brick lemma (`sinkBottomPast_eq_compNat`, `sinkSlideDownT`, `braidNat_natural` are landed without `sorry`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **The unit side (U)**: G4's carry moves 46–52 (the slide creating `s1`, the sink carried forward past `s2 … s7`) are the transport
`Word.transport d.coevDual (xcLS1_HWPi d)` read forwards, between the bridges of `XiCoreL_S1Transport.Defs` (`xcLS1_uCell`), whiskered in
the word (`xcLS1_tSegOf₄₅`). Proof and footprint in the module docstring (`sinkSlideDownT`, `sinkBottomPast_eq_compNat` letter by letter;
bookkeeping only). -/
theorem xcLS1_unitSide (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry39Step46 d M N P ≪≫ g1eBCarry39Step47 d M N P ≪≫ g1eBCarry39Step48 d M N P ≪≫ g1eBCarry39Step49 d M N P ≪≫
        g1eBCarry39Step50 d M N P ≪≫ g1eBCarry39Step51 d M N P ≪≫ g1eBCarry39Step52 d M N P =
      xcLS1_tSegOf₄₅ d M N P (xcLS1_uCell d) := by
  rw [xcLS1_u_lhs_eq, xcLS1_u_stair_eq_cell]

end

end TwoDualizableData

end Cattrace

