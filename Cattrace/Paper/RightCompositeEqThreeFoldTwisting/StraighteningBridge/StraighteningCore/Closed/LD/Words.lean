import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R28
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.E

/-!
# The two end words of the right ladder, frozen by text (W2 worker; RL_ANSWERS Q1)

`rcl1AWord4` is the lifted start word `liftR(W₀') = Ey, E8, Eb, Ca, N, Cc, Ed, P, cyc, C2, M, b, E6` (the hand's start word `openFrameR (𝟙 X)`,
slot-free, with the pair `(Eb, Ca)` inserted right before `N` and `(Cc, Ed)` right after it, both on `N`'s strand `eyA`); `rcl1AWord4_eq` spells it
out as the flat right-associated word so that the right erase+sort stage can start from it by text (the pattern of the left's `lcj1CWord6_eq_lcrS0`).
`rcl28BWord4` is the lifted end word, the hand's E'-phase end word `hsREWord4` and the generated side's `gamma2SlotRS2Word0 d.TStar`
(`hsREWord4_eq_gamma2SlotRS2Word0`, `HandStage/E`).
-/
universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The ladder's start word, spelled out: `Ey, E8, Eb, Ca, N, Cc, Ed, P, cyc, C2, M, b, E6` (strands `eyA* eyA e8A* pA`; `Eb = d.evDual` inserted above
`eyA`, `Ca = d.coevDual` on `(eyA, ebA*)`, `N` on the continued strand, `Cc = d.coev` below it, `Ed = d.ev`). The bridge to `rcrS0` (the block
`Eb, Ca, N, Cc, Ed` past `E8`; `cyc` against `bp`) is the erase+sort stage's. -/
theorem rcl1AWord4_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcl1AWord4 d M N P =
      d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev := rfl

/-- The ladder's end word is the hand's E'-phase end word (so, by `hsREWord4_eq_gamma2SlotRS2Word0`, the generated side's `gamma2SlotRS2Word0 d.TStar`). -/
theorem rcl28BWord4_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28BWord4 d M N P = hsREWord4 d M N P := rfl

end

end TwoDualizableData

end Cattrace
