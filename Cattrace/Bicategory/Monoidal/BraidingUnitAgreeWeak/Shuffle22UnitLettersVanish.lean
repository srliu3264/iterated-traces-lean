import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersTgtS
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopAHatULU
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopAHatLUU
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopBHat
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopAHatInvULU
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopBHatMirror
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualConstituents

/-!
# The four unit letters of (H) vanish at the canonical trivialisations — region B3c, the end of the evaluation

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`. NL's `braidUnitAgreeW_iff_unitLetters` (`UnitResidualClosing`) reduces the parent's
claim (W) to the vanishing of the sum of the four unit letters
`tr4R n̂_{R,tgt} − tr4R n̂_{R,src} − tr4Y₂ n̂_{S,tgt} + tr4Y₂ n̂_{S,src}` at `β`, `b₂aTriv β`, `b₂'āTriv β`, `braidTensorUnitBothTriv β`, BU's `σ₁L`,
`σ₂L`. The letters decompose into stock loops (`nRTgt_eq`, `nSTgt_eq`, `nRSrc_eq`, `nSSrc_at`), of which `bHatLU β (b₂aTriv β)`, `bHatUL β (b₂'āTriv β)`
vanish by NL (`UnitResidualConstituents`), `aHatULU` by (U3) (`Shuffle22LoopAHatULU`), `aHatLUU σ₁L` by (U1)+(U3) (`Shuffle22LoopAHatLUU`),
`bHatLU₂` by the pseudonaturality of the braiding (`Shuffle22LoopBHat`), `aHatInvULU` by the a•-form of (U3) at `(I,I,I)` (hand DC,
`Shuffle22LoopAHatInvULU`), `bHatU₂L` at the canonical trivialisations by the a•-mirror of `Shuffle22LoopBHat` (NL, `Shuffle22LoopBHatMirror`).

**This is the UNCONDITIONAL form** (re-landed 2026-11-18 once the last two loops were in): `unitLetters_sum_eq_zero` is the statement fixed with the lead on
2026-11-18 03:31Z, which NL's Assembly applies (`braidUnitZeta_agree_weak_of_unitLetters β (unitLetters_sum_eq_zero β)`). The conditional theorem
`unitLetters_sum_eq_zero_of` (the first landing's record that the claim reduces to exactly the two loops `aHatInvULU`, `bHatU₂L`) is kept, and the
unconditional one is its instance at `aHatInvULU_eq_zero` and `bHatU₂L_at β`.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`. Parent-clean (NL's closure walker).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **The four unit letters vanish, given the two loops `aHatInvULU` and `bHatU₂L`** (the conditional form, the first landing's record; `h₁` is
`aHatInvULU_eq_zero` of `Shuffle22LoopAHatInvULU`, `h₂` is `bHatU₂L_at β` of `Shuffle22LoopBHatMirror`): the sum of NL's `braidUnitAgreeW_iff_unitLetters`
is `0`. -/
theorem unitLetters_sum_eq_zero_of (β : braid I I ≅ 𝟙 (I ⊗ I))
    (h₁ : (aHatInvULU : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I)))) = 0)
    (h₂ : bHatU₂L (b₂aTriv β) (braidTensorUnitBothTriv β) = 0) :
    tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
      tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) = 0 := by
  rw [nRTgt_eq, nSTgt_eq, nRSrc_eq, nSSrc_at, bHatLU_b₂aTriv β, bHatUL_b₂'āTriv β, aHatULU_eq_zero, aHatLUU_σ₁L_eq_zero,
    bHatLU₂_at β, h₁, h₂]
  unfold tr4R tr4Y₂
  simp only [AutId.refl_eq_zero, autTransport_zero, add_zero, sub_self]

/-- **The four unit letters of (H) vanish at the canonical trivialisations** — the statement fixed with the lead on 2026-11-18 03:31Z, applied by NL's
Assembly (`braidUnitZeta_agree_weak_of_unitLetters β (unitLetters_sum_eq_zero β)`): all five stock loops are `0` (`aHatULU_eq_zero`, `aHatLUU_σ₁L_eq_zero`,
`bHatLU₂_at`, `aHatInvULU_eq_zero`, `bHatU₂L_at`) and NL's `bHatLU_b₂aTriv`, `bHatUL_b₂'āTriv` kill the two remaining braiding letters. -/
theorem unitLetters_sum_eq_zero (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
      tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) = 0 :=
  unitLetters_sum_eq_zero_of β aHatInvULU_eq_zero (bHatU₂L_at β)

end Cattrace.BraidedMonoidalBicategory.Shuffle22
