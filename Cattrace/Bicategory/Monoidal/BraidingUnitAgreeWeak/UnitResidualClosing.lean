import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualConstituents
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualHolonomy
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersSrc
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersTgtR
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersTgtS

/-!
# C2, step (e): the closing of (W) — `m = 0` at the canonical trivialisations, and (W) as the four unit letters of `H_W`

DAG node `lem_braiding_unit_agree_weak_unit_residual` (G3, hand NL). At BL's canonical trivialisations `b₂aTriv β`, `b₂'āTriv β`
(`Shuffle22HWAt`) the four letter facts of `UnitResidualHolonomy.mStock_eq_refl` hold (`rHatBInv_eq_refl`, `lHatBInv_eq_refl`,
`bHatRU_eq_bHatLU` with `bHatLU_b₂aTriv`, `bHatUL_b₂'āTriv`), so `mStock β (b₂aTriv β) (b₂'āTriv β) = 0` (`mStock_canonical`). With
`braidUnitAgreeW_iff_M_canonical` and BL's `H_W_at_junctions` (the four junction classes already `0`), (W) is equivalent to the vanishing of the
four unit letters of the hexagon modifications at the unit 1-cells: `braidUnitAgreeW_iff_unitLetters`. The closing theorems take that vanishing
as the hypothesis `hn` until BL's evaluation lands (`braidUnitAgreeW_of_unitLetters`, `braidUnitZeta_agree_weak_of_unitLetters` through
`Bridge.braidUnitZeta_agree_weak_of_W`); every proof is complete. With BL's decompositions of the letters (`nRTgt_eq`, `nRSrc_eq`, `nSSrc_at`)
`nSTgt_eq`) and `bHatLU_b₂aTriv`, `bHatUL_b₂'āTriv` killing the four `bHatLU`/`bHatUL` transports of `n̂_{R,tgt}`, `n̂_{S,tgt}`, (W) is the vanishing of
BL's five remaining loops at `I⁴`: the unit-coherence loops `aHatULU`, `aHatLUU σ₁L`, `aHatInvULU` and the braiding letter classes `bHatLU₂`, `bHatU₂L`
(`braidUnitAgreeW_iff_loops`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory LetterStock Shuffle22

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- **`m = 0` at the canonical trivialisations.** -/
theorem mStock_canonical : mStock β (b₂aTriv β) (b₂'āTriv β) = Iso.refl _ :=
  mStock_eq_refl β (b₂aTriv β) (b₂'āTriv β) (by rw [bHatRU_eq_bHatLU, bHatLU_b₂aTriv]) (rHatBInv_eq_refl β)
    (bHatUL_b₂'āTriv β) (lHatBInv_eq_refl β)

open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ the four unit letters of `H_W` vanish**: `braidUnitAgreeW B ↔ tr4R (n̂_{R,tgt}) − tr4R (n̂_{R,src}) − tr4Y₂ (n̂_{S,tgt}) + tr4Y₂ (n̂_{S,src}) = 0`
at BL's pinned data (`H_W_at_junctions`, `mStock_canonical`). -/
theorem braidUnitAgreeW_iff_unitLetters :
    braidUnitAgreeW B ↔
      tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
        tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) = 0 := by
  rw [braidUnitAgreeW_iff_M_canonical β, H_W_at_junctions β, mStock_canonical β, AutId.refl_eq_zero, sub_zero]

open scoped Cattrace.Bicategory.AutId in
/-- **(W) from the vanishing of the four unit letters.** -/
theorem braidUnitAgreeW_of_unitLetters
    (hn : tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
        tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) = 0) :
    braidUnitAgreeW B :=
  (braidUnitAgreeW_iff_unitLetters β).mpr hn

open scoped Cattrace.Bicategory.AutId in
/-- **The parent's claim from the vanishing of the four unit letters**: `u_I ≫ υ_I = (b ◁ υ_I⁻¹) ≫ ζ_I` (`Bridge.braidUnitZeta_agree_weak_of_W`). -/
theorem braidUnitZeta_agree_weak_of_unitLetters
    (hn : tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
        tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) = 0) :
    braidUnitU (unitObj B) ≫ unitorsAgree = braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B) :=
  braidUnitZeta_agree_weak_of_W (braidUnitAgreeW_of_unitLetters β hn)


open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ BL's five remaining loops vanish**: after `nRTgt_eq`, `nSTgt_eq`, `nRSrc_eq`, `nSSrc_at` and `bHatLU β (b₂aTriv β) = 0`,
`bHatUL β (b₂'āTriv β) = 0`:
`braidUnitAgreeW B ↔ tr4R â_{(U,L_I,U)} − tr4R (â_{(L_I,U,U)} + tr_{a₁}(b̂_{(L_I,U⊗U)})) − tr4Y₂ â•_{(U,L_I,U)} + tr4Y₂ (tr_{a•₃}(b̂_{(U⊗U,L_I)})) = 0`. -/
theorem braidUnitAgreeW_iff_loops :
    braidUnitAgreeW B ↔
      tr4R aHatULU -
        tr4R (aHatLUU σ₁L + autTransport (assocUnit (I ⊗ I) I I).symm (bHatLU₂ (b₂'āTriv β) (braidTensorUnitBothTriv β))) -
        tr4Y₂ aHatInvULU +
        tr4Y₂ (autTransport (assocCounit I I (I ⊗ I)) (bHatU₂L (b₂aTriv β) (braidTensorUnitBothTriv β))) = 0 := by
  rw [braidUnitAgreeW_iff_unitLetters β, nRTgt_eq, nSTgt_eq, nRSrc_eq, nSSrc_at, bHatLU_b₂aTriv β, bHatUL_b₂'āTriv β]
  simp only [AutId.refl_eq_zero, autTransport_zero, zero_add, add_zero]

end Cattrace.BraidedMonoidalBicategory
