import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22Dressed
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.LetterStock

/-!
# The canonical base `T_W : X₀ ⟶ (I⊗I)⊗I` of the `I⁴` level — region B3c, towards `H_W`

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, after step 5. `H_class` and `hexR_III_eq_hexS_dressed_class` live in
`Aut(𝟙 X₀)`, `X₀ = (I⊗(I⊗I))⊗I`; the consumer (M) (hand NL, `BraidPseudonatAtUnitMain`) lives in `A_W = Aut(𝟙 ((I⊗I)⊗I))`. The
canonical 1-cell between the two (PLAN §12.8.2, LetterStock's bases): **`T_W := a₂ ⊙ L_{(I⊗I)⊗I} : X₀ ⟶ (I⊗I)⊗I`**, whose inverse
`TWinv := L⁻¹_{(I⊗I)⊗I} ⊙ a•₂` is BU's base of `X₀`. The (co)units are BU's pinned ones (`LetterStock`, cited, never restated), under
the role names of `T_W`: `εTW := baseX₀Unit.symm : TW ≫ TWinv ≅ 𝟙 X₀`, `ηTW := baseX₀Counit.symm`, `εTWinv := twInvTW : TWinv ≫ TW ≅ 𝟙`
(BU's `tr4X₀ = autTransport baseX₀Counit`), `ηTWinv := baseX₀Unit`; with the two laws that bring a class down: `autTransport_TW` (the
path of R13, `a₂` then `L`, IS `T_W`: `autTransport_comp` and `autTransport_eq_of_iso` along `Iso.refl`) and `autTransport_TWinv_TW`
(transporting along `T_W` and back is the identity: `autTransport_eq_self_of_iso_id`).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory.LetterStock

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- Unit of `L_{(I⊗I)⊗I}`: `𝟙 ((I⊗I)⊗I) ≅ L⁻¹ ⊙ L` (the inverse data of `εLI3`; BU's `lunitInvIIICounit` reversed). -/
def ηLI3 : 𝟙 ((I ⊗ I) ⊗ I) ≅ lunitInv ((I ⊗ I) ⊗ I) ≫ lunit ((I ⊗ I) ⊗ I) := lunitInvIIICounit.symm

/-- **The canonical 1-cell `T_W = a₂ ⊙ L_{(I⊗I)⊗I} : X₀ ⟶ (I⊗I)⊗I`.** -/
abbrev TW : (I ⊗ (I ⊗ I)) ⊗ I ⟶ (I ⊗ I) ⊗ I := assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I)

/-- Its inverse `TWinv = L⁻¹_{(I⊗I)⊗I} ⊙ a•₂ : (I⊗I)⊗I ⟶ X₀` (BU's base of `X₀`). -/
abbrev TWinv : (I ⊗ I) ⊗ I ⟶ (I ⊗ (I ⊗ I)) ⊗ I := lunitInv ((I ⊗ I) ⊗ I) ≫ assocInv I (I ⊗ I) I

/-- Counit of `T_W`: `TW ≫ TWinv ≅ 𝟙 X₀` (BU's `baseX₀Unit`, reversed). -/
def εTW : TW ≫ TWinv ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) := baseX₀Unit.symm

/-- Unit of `T_W`: `𝟙 ((I⊗I)⊗I) ≅ TWinv ≫ TW` (BU's `baseX₀Counit`, reversed). -/
def ηTW : 𝟙 ((I ⊗ I) ⊗ I) ≅ TWinv ≫ TW := baseX₀Counit.symm

/-- The iso `TWinv ⊙ TW ≅ 𝟙 ((I⊗I)⊗I)`, the counit of `TWinv` (BU's `twInvTW = baseX₀Counit`; `tr4X₀ = autTransport εTWinv`). -/
def εTWinv : TWinv ≫ TW ≅ 𝟙 ((I ⊗ I) ⊗ I) := twInvTW

/-- The unit of `TWinv`: `𝟙 X₀ ≅ TW ≫ TWinv` (BU's `baseX₀Unit`). -/
def ηTWinv : 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ≅ TW ≫ TWinv := baseX₀Unit

/-- **The path of R13 is `T_W`:** transporting along `L_{(I⊗I)⊗I}` and then along `a₂` is transporting along `T_W`. -/
theorem autTransport_TW (u : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I)) :
    autTransport εC2 (autTransport εLI3 u) = autTransport εTW u := by
  rw [← autTransport_comp εC2 εLI3 u]
  exact autTransport_eq_of_iso (compCounit εC2 εLI3) εTW (compUnit ηC2 ηLI3) (Iso.refl _) u

/-- **Down and back:** transporting along `T_W` into `Aut(𝟙 X₀)` and then along `TWinv` into `A_W` is the identity
(`TWinv ⊙ TW ≅ 𝟙`, `autTransport_eq_self_of_iso_id`). -/
theorem autTransport_TWinv_TW (u : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I)) :
    autTransport εTWinv (autTransport εTW u) = u := by
  rw [← autTransport_comp εTWinv εTW u]
  exact autTransport_eq_self_of_iso_id (compCounit εTWinv εTW) (compUnit ηTWinv ηTW) εTWinv u

end Cattrace.BraidedMonoidalBicategory.Shuffle22
