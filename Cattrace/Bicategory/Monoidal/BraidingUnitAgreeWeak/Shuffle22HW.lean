import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22Canonical
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22Identify
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.ContextIsosI4

/-!
# `H_W`: (H) in `A_W = Aut(𝟙 ((I⊗I)⊗I))`, in the form (M) consumes — region B3c, the output for C2

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, after step 5 (NL's binding form, the lead 23:55Z/00:04Z/00:06Z).
From `hexR_III_eq_hexS_dressed_class` (`Shuffle22Dressed`): the four transports of `r̂`, `ŝ` are moved to the canonical
`T_W = a₂ ⊙ L_{(I⊗I)⊗I}` (`Shuffle22Canonical`) by `autTransport_comp` and `autTransport_eq_of_iso` with BU's I⁴ context isos
(`ContextIsosI4`: `κ₀`, `κR2`, `κR3 β`, `κR14 b₂'ā`, rows K0, K2, K3, K14 of `CONTEXT_ISOS_I4_SPEC.md`), then everything is brought
down to `A_W` along `TWinv` (BU's `tr4X₀`, `LetterStock`; `autTransport_TWinv_TW`):

* **`H_W : r̂ + r̂ − trA ŝ − trA ŝ = tr4X₀(jR12) − tr4X₀(jR3) + tr4X₀(jQ) − tr4X₀(jP) + tr4R(r̂₂) − tr4Y₂(ŝ₂)`**, with
  `r̂ = rHatOf β b₂'ā`, `ŝ = sHatOf β b₂a`, `trA` NL's transport along `a` (`BraidPseudonatAtUnitMain`), and BU's `tr4X₀`, `tr4R`
  (along `R⁻¹_{(I⊗I)⊗I}`), `tr4Y₂` (along `L⁻¹_{(I⊗I)⊗I} ⊙ (U⊗a)`) of `LetterStock`;
* with the identifications of `Shuffle22Identify` at BU's `σ₁L`, `σ₂L` (rows S1, S2) and the rows K4, K5 (`κ₄`, `κ₅`), the two copies
  of `r̂`, `trA ŝ` on the right cancel one copy each on the left — no division by 2 — and
  **`H_W_identified : r̂ − trA ŝ = J_W + tr4R(n̂_{R,tgt} − n̂_{R,src}) − tr4Y₂(n̂_{S,tgt} − n̂_{S,src})`**: the content of (H) for (M) is the
  junction glue and the four `(L_I,U,U)`-naturality letters.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))

/-! ### The remaining pinned units (named, objects written out; the counits are `Shuffle22Dressed`'s and BU's) -/

/-- Unit of `R_{I⊗(I⊗I)}`. -/
def ηRI2 : 𝟙 (I ⊗ (I ⊗ I)) ≅ runitInv (I ⊗ (I ⊗ I)) ≫ runit (I ⊗ (I ⊗ I)) :=
  (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (I ⊗ (I ⊗ I))).symm
/-- Unit of `L_{I⊗(I⊗I)}`. -/
def ηLI2 : 𝟙 (I ⊗ (I ⊗ I)) ≅ lunitInv (I ⊗ (I ⊗ I)) ≫ lunit (I ⊗ (I ⊗ I)) :=
  (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (I ⊗ (I ⊗ I))).symm
/-- Unit of `R_{(I⊗I)⊗I}` (BU's `runitInvIIICounit` reversed). -/
def ηRI3 : 𝟙 ((I ⊗ I) ⊗ I) ≅ runitInv ((I ⊗ I) ⊗ I) ≫ runit ((I ⊗ I) ⊗ I) := runitInvIIICounit.symm
/-- Unit of `a•⊗U` (the inverse data of `whiskerRightEquivCounit (assocCounit I I I) I`). -/
def ηāU : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ (assoc I I I ⊗ₘ 𝟙 I) ≫ (assocInv I I I ⊗ₘ 𝟙 I) :=
  whiskerRightEquivUnit (assocUnit I I I) I

/-! ### The context isos derived from BU's rows -/

/-- From K0: `TWinv ⊙ (a•⊗U) ≅ R⁻¹_{(I⊗I)⊗I}` (the base change of `r̂₂`'s transport). -/
def κ₀' : TWinv ≫ (assocInv I I I ⊗ₘ 𝟙 I) ≅ runitInv ((I ⊗ I) ⊗ I) :=
  whiskerLeftIso TWinv
      ((ρ_ _).symm ≪≫ whiskerLeftIso (assocInv I I I ⊗ₘ 𝟙 I) runitInvIIIUnit ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso κ₀ (runitInv ((I ⊗ I) ⊗ I))) ≪≫
    (α_ TWinv TW (runitInv ((I ⊗ I) ⊗ I))).symm ≪≫ whiskerRightIso εTWinv (runitInv ((I ⊗ I) ⊗ I)) ≪≫ λ_ _

/-- `TWinv ⊙ (a₂ ⊙ (U⊗a)) ≅ L⁻¹_{(I⊗I)⊗I} ⊙ (U⊗a)` (the counit of `a₂`; the base change of `ŝ₂`'s transport). -/
def κY2 :
    TWinv ≫ (assoc I (I ⊗ I) I ≫ (𝟙 I ⊗ₘ assoc I I I)) ≅ lunitInv ((I ⊗ I) ⊗ I) ≫ (𝟙 I ⊗ₘ assoc I I I) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv ((I ⊗ I) ⊗ I))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (assocCounit I (I ⊗ I) I) (𝟙 I ⊗ₘ assoc I I I) ≪≫ λ_ _)

/-- From K4: `R⁻¹_{(I⊗I)⊗I} ⊙ ((L⊗U)⊗U) ≅ 𝟙`. -/
def κ₄' : runitInv ((I ⊗ I) ⊗ I) ≫ LUU ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  whiskerLeftIso (runitInv ((I ⊗ I) ⊗ I)) κ₄ ≪≫ runitInvIIICounit

/-- From K5 and `lunitNat a`: `(L⁻¹_{(I⊗I)⊗I} ⊙ (U⊗a)) ⊙ (U⊗(U⊗L)) ≅ a`. -/
def κ₅' : (lunitInv ((I ⊗ I) ⊗ I) ≫ (𝟙 I ⊗ₘ assoc I I I)) ≫ UUL ≅ assoc I I I :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv ((I ⊗ I) ⊗ I))
      (whiskerLeftIso (𝟙 I ⊗ₘ assoc I I I) κ₅ ≪≫ lunitNat (assoc I I I)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso lunitInvIIICounit (assoc I I I) ≪≫ λ_ _

/-! ### `H_W` -/

/-- **(H) in `A_W`, canonical transports:** `r̂ + r̂ − trA ŝ − trA ŝ = tr4X₀(J) + tr4R(r̂₂) − tr4Y₂(ŝ₂)` (BU's context isos K0 (`κ₀`),
K2 (`κR2`), K3 (`κR3 β`), K14 (`κR14 b₂'ā`) of `ContextIsosI4`). -/
theorem H_W (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (b₂a : Lb₂ B ≅ La B) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₁' W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ W₁' ≫ wW₁ B) (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    rHatOf β b₂'ā + rHatOf β b₂'ā - trA (sHatOf β b₂a) - trA (sHatOf β b₂a) =
      tr4X₀ (jR12 β ε₂) - tr4X₀ (jR3 β ε₁) + tr4X₀ (jQ b₂'ā ε₂) - tr4X₀ (jP b₂a ε₁) +
        tr4R (rHat₂ b₂a bb) - tr4Y₂ (sHat₂ b₂'ā bb) := by
  have h := hexR_III_eq_hexS_dressed_class β bb b₂a b₂'ā ε₁ η₁ ε₂
  rw [autTransport_TW, ← autTransport_comp εP₁₄ εRI3,
    autTransport_eq_of_iso (compCounit εP₁₄ εRI3) εTW (compUnit ηP₁₄ ηRI3) (κR14 b₂'ā),
    ← autTransport_comp εP₃ εLI2,
    autTransport_eq_of_iso (compCounit εP₃ εLI2) (compCounit εTW (assocUnit I I I).symm) (compUnit ηP₃ ηLI2) (κR3 β),
    autTransport_eq_of_iso εRI2 (compCounit εTW (assocUnit I I I).symm) ηRI2 κR2,
    autTransport_comp εTW (assocUnit I I I).symm] at h
  have h' := congrArg (autTransport εTWinv) h
  simp only [autTransport_sub, autTransport_add, autTransport_TWinv_TW] at h'
  rw [← autTransport_comp εTWinv (whiskerRightEquivCounit (assocCounit I I I) I),
    autTransport_eq_of_iso (compCounit εTWinv (whiskerRightEquivCounit (assocCounit I I I) I)) runitInvIIICounit
      (compUnit ηTWinv ηāU) κ₀',
    ← autTransport_comp εTWinv (compCounit εC2 εUa),
    autTransport_eq_of_iso (compCounit εTWinv (compCounit εC2 εUa)) baseY₂Counit (compUnit ηTWinv (compUnit ηC2 ηUa)) κY2]
    at h'
  exact h'

/-- **(H) identified, in `A_W`:** `r̂ − trA ŝ = J_W + tr4R(n̂_{R,tgt} − n̂_{R,src}) − tr4Y₂(n̂_{S,tgt} − n̂_{S,src})`, with the junction glue
`J_W = tr4X₀(jR12 − jR3 + jQ − jP)` (BU's rows K0, K2, K3, K14, K4 (`κ₄`), K5 (`κ₅`), S1 (`σ₁L`), S2 (`σ₂L`) of `ContextIsosI4`). -/
theorem H_W_identified (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (b₂a : Lb₂ B ≅ La B) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₁' W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ W₁' ≫ wW₁ B) (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    rHatOf β b₂'ā - trA (sHatOf β b₂a) =
      tr4X₀ (jR12 β ε₂) - tr4X₀ (jR3 β ε₁) + tr4X₀ (jQ b₂'ā ε₂) - tr4X₀ (jP b₂a ε₁) +
        tr4R (nRTgt β b₂a σ₁L) - tr4R (nRSrc b₂'ā bb σ₁L) - tr4Y₂ (nSTgt β b₂'ā σ₂L) + tr4Y₂ (nSSrc b₂a bb σ₂L) := by
  have h := H_W β bb b₂a b₂'ā ε₁ η₁ ε₂
  rw [identify_rHat₂ β b₂a b₂'ā bb σ₁L, identify_sHat₂ β b₂a b₂'ā bb σ₂L] at h
  unfold tr4R tr4Y₂ at h ⊢
  simp only [autTransport_add, autTransport_neg] at h
  rw [← autTransport_comp runitInvIIICounit εLUU,
    autTransport_eq_self_of_iso_id (compCounit runitInvIIICounit εLUU) (compUnit runitInvIIIUnit ηLUU) κ₄',
    ← autTransport_comp baseY₂Counit εUUL,
    autTransport_eq_of_iso (compCounit baseY₂Counit εUUL) (assocUnit I I I).symm (compUnit baseY₂Unit ηUUL) κ₅'] at h
  unfold rHatOf sHatOf trA at h ⊢
  rw [← sub_eq_zero] at h
  rw [← sub_eq_zero]
  convert h using 1
  abel

end Cattrace.BraidedMonoidalBicategory.Shuffle22
