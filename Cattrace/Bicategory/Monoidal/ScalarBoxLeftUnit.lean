import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The unit of the left unitor at a 1-cell: its modification axiom, solved

One theorem (proved by SHEAF G4 hand N3C, 2026-12-02). `L_X` is the left unitor (`lunit X`), `L•_X` its adjoint inverse (`lunitInv X`),
`η^L_X = lUnit X : 1 ≅ L_X ⊙ L•_X` the unit of the adjoint equivalence at `X`, and `U_I` the identity 1-cell of the unit 0-cell.

* `lUnit_whiskerRight_lunitInvNaturality f`, for a 1-cell `f : X ⟶ Y` — an equation of 2-cells `1 ⊙ (U_I ⊗ f) ⟹ L_X ⊙ (f ⊙ L•_Y)`: the unit
  `η^L_X` whiskered by `U_I ⊗ f`, followed by the inverse of `lunitInvNaturality f` (the pseudonaturality of `L•` at `f`) behind `L_X`,
  equals the unit `η^L_Y` behind `U_I ⊗ f`, followed by `lunitNat f` (the pseudonaturality of `L` at `f`) in front of `L•_Y`; the
  associators and unitors between them are written out.

It is the modification axiom of the unit of `L ⊣ L•` at `f` — the landed `lunitUnit_isModif`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`) —, solved for the passage of `η^L_X` past `U_I ⊗ f`: the axiom is rewritten as an equation for `η^L_X ▷ (U_I ⊗ f)` and the inverse
`lunitInvNaturality f` is cancelled by `simp`. It is the left twin of `rUnit_whiskerRight_runitInvNaturality`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`), and is used by `boxOfLunitInv_scalarBoxLNat_hom`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.BoxSquare`) and by a later module of this family.

**The class.** Typed over and binding `MonoidalBicategoryWeak`; no braiding occurs.

**The cells used.** `lUnit` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `lunit`, `lunitInv` and `lunitNat`
(`Cattrace.Bicategory.Monoidal.Struct`); `lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The modification axiom of the unit of `L` at `f`, solved for the passage of `η^L_X` past `U_I ⊗ f`. -/
theorem lUnit_whiskerRight_lunitInvNaturality {X Y : B} (f : X ⟶ Y) :
    (lUnit X).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫ lunit X ◁ (lunitInvNaturality f).inv =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 (unitObj B) ⊗ₘ f) ◁ (lUnit Y).hom ≫ (α_ _ _ _).inv ≫
        (lunitNat f).hom ▷ lunitInv Y ≫ (α_ _ _ _).hom := by
  have h : (𝟙 (unitObj B) ⊗ₘ f) ◁ (lUnit Y).hom ≫ (α_ _ _ _).inv ≫ (lunitNat f).hom ▷ lunitInv Y ≫ (α_ _ _ _).hom ≫
        lunit X ◁ (lunitInvNaturality f).hom ≫ (α_ _ _ _).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (lUnit X).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) := lunitUnit_isModif f
  have h' : (lUnit X).hom ▷ (𝟙 (unitObj B) ⊗ₘ f) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 (unitObj B) ⊗ₘ f) ◁ (lUnit Y).hom ≫ (α_ _ _ _).inv ≫
        (lunitNat f).hom ▷ lunitInv Y ≫ (α_ _ _ _).hom ≫ lunit X ◁ (lunitInvNaturality f).hom ≫
        (α_ _ _ _).inv := by
    rw [h]; simp
  rw [h']
  simp

end Cattrace.MonoidalBicategory
