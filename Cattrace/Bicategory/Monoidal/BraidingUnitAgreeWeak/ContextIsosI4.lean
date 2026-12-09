import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.LetterStock
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22Refs
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexFacesL

/-!
# Context isomorphisms at the unit, the I⁴ level: canonicalising (H) down to `A_W`

G3 hand BU, 2026-11-18 (the lead's item of 00:04Z; BL's spec `lean/.sandbox/G3/braiding_unit_B123_BL/CONTEXT_ISOS_I4_SPEC.md`, md5 79291cfd).
Eight isomorphisms of 1-cells (as `ContextIsos` §2: no inverse data, no 2-cell equation, no class), consumed through `autTransport_eq_of_iso`
by BL's `H_W` and `Shuffle22Identify`. Names as in the spec: `κ₀`, `κR2`, `κR3 β`, `κR14 b₂'ā`, `σ₁L`, `σ₂L`, and (lead 00:20Z) `κ₄`, `κ₅`;
helpers `pathR3Triv`, `assocPentShift`, `pathR14Triv`, `unitTensorLunitMate`.

Canonical representatives out of `X₀ = (I⊗(I⊗I))⊗I` (the object of `H_class`; lead 00:04Z): `X₀ ⟶ (I⊗I)⊗I`: `T_W := a₂ ⊙ L_{(I⊗I)⊗I}`;
`X₀ ⟶ I⊗(I⊗I)`: `T_W ⊙ a`; `X₀ ⟶ ((I⊗I)⊗I)⊗I`: `a• ⊗ U`; `X₀ ⟶ I⊗(I⊗(I⊗I))`: `a₂ ⊙ (U ⊗ a)`; `X₀ ⟶ I⊗((I⊗I)⊗I)`: `a₂`. Their inverses are
`LetterStock`'s I⁴ → `A_W` bases (`baseX₀Counit` = BL's `εTWinv` sides, `tr4X₀`, `tr4R`, `tr4Y₂`, `tr4H`).

This module is separate from `ContextIsos` because it needs `LetterStock.refLU` and BL's `Shuffle22.εV₁`, whose modules import
`ContextIsos` (through `Main`). Imports: `LetterStock`, `Shuffle22Refs`, `Shuffle22HexFacesL`; never the parent `BraidingUnitAgreeWeak`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-- **K0. `κ₀ : (a• ⊗ U) ⊙ R_{(I⊗I)⊗I} ≅ a₂ ⊙ L_{(I⊗I)⊗I} = T_W`** — the one new unit-coherence context iso (BL's route): `ρ_{I⊗I,I}`
(`rightTwoUnitor (I⊗I) I : R_{(I⊗I)⊗I} ≅ a_{I⊗I,I,I} ⊙ (U₂ ⊗ R_I)`), `U₂ ⊗ υ⁻¹`, `μ_{I⊗I,I}⁻¹` (back to `R_{I⊗I} ⊗ U`), `Ω_I ⊗ U` opened by the
tensorator (`tensorRightIso₁₂ omegaI I : R_{I⊗I} ⊗ U ≅ (a ⊗ U) ⊙ (L_{I⊗I} ⊗ U)`), the counit of `a ⊗ U` against the leading `a• ⊗ U`, then
`λ_{I⊗I,I}` (`leftTwoUnitor (I⊗I) I : L_{I⊗I} ⊗ U ≅ a₂ ⊙ L_{(I⊗I)⊗I}`). -/
def κ₀ : (assocInv I I I ⊗ₘ 𝟙 I) ≫ runit ((I ⊗ I) ⊗ I) ≅ assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I) :=
  whiskerLeftIso (assocInv I I I ⊗ₘ 𝟙 I)
      (rightTwoUnitor (I ⊗ I) I ≪≫ whiskerLeftIso (assoc (I ⊗ I) I I) (tensorLeftIso₁₁ (I ⊗ I) unitorsAgreeIso.symm) ≪≫
        (middleTwoUnitor (I ⊗ I) I).symm ≪≫ tensorRightIso₁₂ (omegaI (B := B)) I) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit I I I) I) (lunit (I ⊗ I) ⊗ₘ 𝟙 I) ≪≫ λ_ _ ≪≫
    leftTwoUnitor (I ⊗ I) I

/-- **K2 (face R2, `Shuffle22Dressed.εRI2`): `R_{I⊗(I⊗I)} ≅ T_W ⊙ a`**: `ε^a` inserted, `runitNat a•` reversed
(`(a• ⊗ U) ⊙ R_{(I⊗I)⊗I} ≅ R_{I⊗(I⊗I)} ⊙ a•`), then `κ₀ ▷ a`. -/
def κR2 : runit (I ⊗ (I ⊗ I)) ≅ (assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I)) ≫ assoc I I I :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (runit (I ⊗ (I ⊗ I))) (assocCounit I I I).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (runitNat (assocInv I I I)).symm (assoc I I I) ≪≫ whiskerRightIso κ₀ (assoc I I I)

/-- The head of R3's path trivialised: `P₃ = ((U⊗b)⊗U) ⊙ (a•⊗U) ⊙ ((b⊗U)⊗U) ⊙ a₁ ⊙ a₃ ≅ a₂ ⊙ (U ⊗ a)` by BL's `trivUbU β`, `trivbUU β`,
the pentagonator reversed (`a₁ ⊙ a₃ ≅ (a⊗U) ⊙ a₂ ⊙ (U⊗a)`) and the counit of `a ⊗ U` against `a• ⊗ U`. -/
def pathR3Triv (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    ((𝟙 I ⊗ₘ braid I I) ⊗ₘ 𝟙 I) ≫ (assocInv I I I ⊗ₘ 𝟙 I) ≫ ((braid I I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ assoc (I ⊗ I) I I ≫ assoc I I (I ⊗ I) ≅
      assoc I (I ⊗ I) I ≫ (𝟙 I ⊗ₘ assoc I I I) :=
  whiskerRightIso (Shuffle22.trivUbU β) _ ≪≫ λ_ _ ≪≫
    whiskerLeftIso (assocInv I I I ⊗ₘ 𝟙 I) (whiskerRightIso (Shuffle22.trivbUU β) _ ≪≫ λ_ _) ≪≫
    whiskerLeftIso (assocInv I I I ⊗ₘ 𝟙 I) (pentagonator I I I I).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit I I I) I) _ ≪≫ λ_ _

/-- **K3 (face R3, `Shuffle22HexFaceR3.εP₃` with `Shuffle22Dressed.εLI2`): `P₃ ⊙ L_{I⊗(I⊗I)} ≅ T_W ⊙ a`**: `pathR3Triv β ▷ L`, then
`lunitNat a : (U ⊗ a) ⊙ L_{I⊗(I⊗I)} ≅ L_{(I⊗I)⊗I} ⊙ a`. The head `P₃` is right-nested exactly as in `εP₃`. -/
def κR3 (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    (((𝟙 I ⊗ₘ braid I I) ⊗ₘ 𝟙 I) ≫ (assocInv I I I ⊗ₘ 𝟙 I) ≫ ((braid I I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ assoc (I ⊗ I) I I ≫ assoc I I (I ⊗ I)) ≫
        lunit (I ⊗ (I ⊗ I)) ≅
      (assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I)) ≫ assoc I I I :=
  whiskerRightIso (pathR3Triv β) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc I (I ⊗ I) I) (lunitNat (assoc I I I)) ≪≫ (α_ _ _ _).symm

/-- `a₂ ⊙ (U ⊗ a) ≅ (a• ⊗ U) ⊙ (a₁ ⊙ a₃)`: the counit of `a ⊗ U` inserted, then the pentagonator. -/
def assocPentShift : assoc I (I ⊗ I) I ≫ (𝟙 I ⊗ₘ assoc I I I) ≅ (assocInv I I I ⊗ₘ 𝟙 I) ≫ (assoc (I ⊗ I) I I ≫ assoc I I (I ⊗ I)) :=
  (λ_ _).symm ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit I I I) I).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv I I I ⊗ₘ 𝟙 I) (pentagonator I I I I)

/-- The head of R14's path trivialised: `P₁₄ = a₂ ⊙ (U⊗a) ⊙ (U⊗b₂') ⊙ (U⊗a) ⊙ a•₃ ⊙ a•₁ ≅ a• ⊗ U` by `b₂'ā` under `U ⊗ −`, the counit of
`U ⊗ a`, `assocPentShift`, and BL's `εV₁ : (a₁ ⊙ a₃) ⊙ (a•₃ ⊙ a•₁) ≅ 𝟙` (`Shuffle22HexFacesL`). -/
def pathR14Triv (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    assoc I (I ⊗ I) I ≫ (𝟙 I ⊗ₘ assoc I I I) ≫ (𝟙 I ⊗ₘ braid I (I ⊗ I)) ≫ (𝟙 I ⊗ₘ assoc I I I) ≫ assocInv I I (I ⊗ I) ≫
        assocInv (I ⊗ I) I I ≅
      assocInv I I I ⊗ₘ 𝟙 I :=
  whiskerLeftIso (assoc I (I ⊗ I) I) (whiskerLeftIso (𝟙 I ⊗ₘ assoc I I I) (whiskerRightIso (tensorLeftIso₁₁ I b₂'ā) _)) ≪≫
    whiskerLeftIso (assoc I (I ⊗ I) I) ((α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerLeftEquivCounit I (assocUnit I I I).symm) _ ≪≫ λ_ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso assocPentShift _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv I I I ⊗ₘ 𝟙 I) (Shuffle22.εV₁ (B := B)) ≪≫ ρ_ _

/-- **K14 (face R14, `Shuffle22HexFaceR13R14.εP₁₄` with `Shuffle22Dressed.εRI3`): `P₁₄ ⊙ R_{(I⊗I)⊗I} ≅ T_W`**: `pathR14Triv b₂'ā ▷ R`, then `κ₀`. -/
def κR14 (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    (assoc I (I ⊗ I) I ≫ (𝟙 I ⊗ₘ assoc I I I) ≫ (𝟙 I ⊗ₘ braid I (I ⊗ I)) ≫ (𝟙 I ⊗ₘ assoc I I I) ≫ assocInv I I (I ⊗ I) ≫
        assocInv (I ⊗ I) I I) ≫ runit ((I ⊗ I) ⊗ I) ≅
      assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I) :=
  whiskerRightIso (pathR14Triv b₂'ā) _ ≪≫ κ₀

/-- `U₂ ⊗ L_I ≅ a•₁ ⊙ (R_{I⊗I} ⊗ U)` (the mate form of `μ_{I⊗I,I}`), used by `σ₂L`. -/
def unitTensorLunitMate : (𝟙 (I ⊗ I) ⊗ₘ lunit I) ≅ assocInv (I ⊗ I) I I ≫ (runit (I ⊗ I) ⊗ₘ 𝟙 I) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit (I ⊗ I) I I).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv (I ⊗ I) I I) (middleTwoUnitor (I ⊗ I) I).symm

/-- **S1 (B1 (i) at the stock; BL's `Shuffle22Identify`): `((L_I ⊗ U) ⊗ U) ⊙ a ≅ (a₁ ⊙ a₃) ⊙ (U ⊗ (U ⊗ L_I))`**: `refLU ⊗ U`
(`L_I ⊗ U ≅ R_{I⊗I}`), `μ_{I⊗I,I}` (`R_{I⊗I} ⊗ U ≅ a₁ ⊙ (U₂ ⊗ L_I)`), `tensorIdLeft`, then the naturality of `a` at `(U, U, L_I)`. -/
def σ₁L : ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ assoc I I I ≅ (assoc (I ⊗ I) I I ≫ assoc I I (I ⊗ I)) ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I)) :=
  whiskerRightIso (tensorRightIso₁₁ LetterStock.refLU I ≪≫ middleTwoUnitor (I ⊗ I) I) (assoc I I I) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assoc (I ⊗ I) I I)
      (whiskerRightIso (tensorIdLeft I I (lunit I)).symm (assoc I I I) ≪≫ assocNat (𝟙 I) (𝟙 I) (lunit I)) ≪≫
    (α_ _ _ _).symm

/-- **S2 (the mirror of S1): `(U ⊗ (U ⊗ L_I)) ⊙ a• ≅ (a•₃ ⊙ a•₁) ⊙ ((L_I ⊗ U) ⊗ U)`**: the naturality of `a•` at `(U, U, L_I)`, `tensorIdLeft`,
`unitTensorLunitMate`, then `(refLU ⊗ U)⁻¹`. -/
def σ₂L : (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I)) ≫ assocInv I I I ≅ (assocInv I I (I ⊗ I) ≫ assocInv (I ⊗ I) I I) ≫ ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) :=
  assocInvNat (𝟙 I) (𝟙 I) (lunit I) ≪≫
    whiskerLeftIso (assocInv I I (I ⊗ I)) (tensorIdLeft I I (lunit I) ≪≫ unitTensorLunitMate ≪≫
      whiskerLeftIso (assocInv (I ⊗ I) I I) (tensorRightIso₁₁ LetterStock.refLU I).symm) ≪≫
    (α_ _ _ _).symm

/-- **K4: `(L_I ⊗ U) ⊗ U ≅ R_{(I⊗I)⊗I}`** (both `((I⊗I)⊗I)⊗I ⟶ (I⊗I)⊗I`; brings `autTransport εLUU r̂` down through `tr4R`): `refLU ⊗ U`
(`L_I ⊗ U ≅ R_{I⊗I}`), `μ_{I⊗I,I}` (`R_{I⊗I} ⊗ U ≅ a₁ ⊙ (U₂ ⊗ L_I)`), `U₂ ⊗ υ`, then `ρ_{I⊗I,I}⁻¹` (`a₁ ⊙ (U₂ ⊗ R_I) ≅ R_{(I⊗I)⊗I}`). -/
def κ₄ : (lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I ≅ runit ((I ⊗ I) ⊗ I) :=
  tensorRightIso₁₁ LetterStock.refLU I ≪≫ middleTwoUnitor (I ⊗ I) I ≪≫
    whiskerLeftIso (assoc (I ⊗ I) I I) (tensorLeftIso₁₁ (I ⊗ I) unitorsAgreeIso) ≪≫ (rightTwoUnitor (I ⊗ I) I).symm

/-- **K5: `U ⊗ (U ⊗ L_I) ≅ L_{I⊗(I⊗I)}`** (both `I⊗(I⊗(I⊗I)) ⟶ I⊗(I⊗I)`; brings `autTransport εUUL (trA ŝ)` down through `tr4Y₂`): `U ⊗ θ₁`
(`unitorsAgreeStep₁ : U ⊗ L_I ≅ L_{I⊗I}`), then `θ₁` at `X = I ⊗ I` (`lunitRightCancel (I ⊗ I) : U ⊗ L_{I⊗I} ≅ L_{I⊗(I⊗I)}`,
`SyllepsisUnitLeftWeakBricks`). -/
def κ₅ : 𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I) ≅ lunit (I ⊗ (I ⊗ I)) :=
  tensorLeftIso₁₁ I unitorsAgreeStep₁ ≪≫ lunitRightCancel (I ⊗ I)

end Cattrace.BraidedMonoidalBicategory
