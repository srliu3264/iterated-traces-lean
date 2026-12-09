import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (GLUE-R): the cell `Cattrace.ZigzagBraided.zbHexR` is `hexRVar₁` under the zigzag of the associator equivalence

Two theorems, proved, no `sorry` (proved by SHEAF G4 hand SX, 2026-12-02). (GLUE-R) is the proposition `SXGlueR Y X Z` of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`, numbered N1 there: `Cattrace.ZigzagBraided.zbHexR Y X Z`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) equals `hexRVar₁ Y X Z` (`Cattrace.Bicategory.Monoidal.Weak.Braided`)
whiskered by the associator `a_{Y,X,Z}`, followed by the unit of the associator equivalence inverted, which removes `a ⊙ a•`.

* `sx_glue` (any bicategory): for 1-cells `a`, `a′` with isomorphisms `η : 𝟙 ≅ a ⊙ a′`, `ε : a′ ⊙ a ≅ 𝟙` satisfying the zigzag identity
  `tri : (a ◁ ε⁻¹) ; α⁻¹ ; (η⁻¹ ▷ a) = ρ ; λ⁻¹`, a unit `η₁ : 𝟙 ≅ e ⊙ e′` and an isomorphism `θ : a ⊙ b ⊙ e ≅ g₁ ⊙ g₂ ⊙ g₃`: the variation of
  `θ` along its last factor alone, `varSrcLast η₁ (α ≪≫ θ)`, is its variation along the first and the last factor,
  `varSrcLast η₁ (varSrcFirst ε θ)`, whiskered by `a`, followed by `η⁻¹` (`varSrcFirst`, `varSrcLast` are the landed variations of
  an isomorphism along an adjoint equivalence at its first and at its last factor).
* `sxGlueR (Y X Z : B) : SXGlueR Y X Z`.

**The class.** `sx_glue` binds a bicategory, nothing else. `sxGlueR` binds `SymmetricMonoidalBicategoryWeak`, the class over which the
proposition is typed.

**Proof.** `sx_glue`: both sides unfolded, one use of the interchange law (`whisker_exchange`, Mathlib) — the inserted `a′ ⊙ a` passes
`θ` — then the zigzag `tri`, between re-bracketings by the tactic `bicategory`. `sxGlueR` is `sx_glue` at `assocUnit Y X Z`,
`assocCounit Y X Z` with the landed zigzag `assocCounit_inv_assocUnit_inv_right Y X Z`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`), at `assocUnit X Z Y` and at the hexagon `hexR Y X Z`
(`Cattrace.Bicategory.Monoidal.Weak.Braided`).

**Source.** No document states it; the proposition is typed in `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`.

**The consumer.** `sxCore` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Core`) takes `sxGlueR A A' A`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **Two variations against one, in any bicategory.** For `η : 1 ≅ a ⊙ a′`, `ε : a′ ⊙ a ≅ 1` with the zigzag
`(a ◁ ε⁻¹) ; α⁻¹ ; (η⁻¹ ▷ a) = r ; l⁻¹`, a unit `η₁ : 1 ≅ e ⊙ e′` and `θ : a ⊙ b ⊙ e ≅ g₁ ⊙ g₂ ⊙ g₃`: the variation of `θ` along `e` alone
is the variation along `a` (`varSrcFirst ε`) and along `e` (`varSrcLast η₁`), whiskered by `a`, followed by the removal of `a ⊙ a′`
(`η⁻¹`). The inserted `a′ ⊙ a` passes `θ` by the interchange law and meets `η⁻¹` in the zigzag. -/
theorem sx_glue {C : Type u} [Bicategory.{w, v} C] {P Q S T U₁ U₂ : C} {a : P ⟶ Q} {a' : Q ⟶ P}
    (η : 𝟙 P ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 Q)
    (tri : a ◁ ε.inv ≫ (α_ a a' a).inv ≫ η.inv ▷ a = (ρ_ a).hom ≫ (λ_ a).inv)
    {b : Q ⟶ S} {e : S ⟶ T} {e' : T ⟶ S} (η₁ : 𝟙 S ≅ e ≫ e') {g₁ : P ⟶ U₁} {g₂ : U₁ ⟶ U₂} {g₃ : U₂ ⟶ T}
    (θ : a ≫ b ≫ e ≅ g₁ ≫ g₂ ≫ g₃) :
    varSrcLast η₁ (α_ a b e ≪≫ θ) =
      whiskerLeftIso a (varSrcLast η₁ (varSrcFirst ε θ) ≪⊗≫ Iso.refl (a' ≫ g₁ ≫ g₂ ≫ g₃ ≫ e')) ≪⊗≫
        whiskerRightIso η.symm (g₁ ≫ g₂ ≫ g₃ ≫ e') ≪⊗≫ Iso.refl ((g₁ ≫ g₂ ≫ g₃) ≫ e') := by
  ext
  simp only [varSrcLast, varSrcFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
  symm
  calc _ = 𝟙 _ ⊗≫ (a ≫ b) ◁ η₁.hom ⊗≫ a ◁ (ε.inv ▷ ((b ≫ e) ≫ e')) ⊗≫
          ((a ≫ a') ◁ (θ.hom ▷ e') ≫ η.inv ▷ ((g₁ ≫ g₂ ≫ g₃) ≫ e')) ⊗≫ 𝟙 _ := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ b) ◁ η₁.hom ⊗≫ a ◁ (ε.inv ▷ ((b ≫ e) ≫ e')) ⊗≫
          (η.inv ▷ ((a ≫ b ≫ e) ≫ e') ≫ 𝟙 P ◁ (θ.hom ▷ e')) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ≫ b) ◁ η₁.hom ⊗≫
          (a ◁ ε.inv ≫ (α_ a a' a).inv ≫ η.inv ▷ a) ▷ ((b ≫ e) ≫ e') ⊗≫ θ.hom ▷ e' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tri]
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(GLUE-R)** (N1, proved): the cell `Cattrace.ZigzagBraided.zbHexR Y X Z` is the library's `hexRVar₁ Y X Z` whiskered by `a_{Y,X,Z}`,
the pair `a ⊙ a•` removed by the unit of `a` inverted — `sx_glue` at the adjoint equivalence of the associator
(`assocCounit_inv_assocUnit_inv_right Y X Z`) and the hexagon `R_{Y,X,Z}`. -/
theorem sxGlueR (Y X Z : B) : SXGlueR Y X Z :=
  sx_glue (assocUnit Y X Z) (assocCounit Y X Z) (assocCounit_inv_assocUnit_inv_right Y X Z) (assocUnit X Z Y)
    (hexR Y X Z)

end TwoDualizableData

end Cattrace
