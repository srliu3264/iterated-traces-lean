import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a

/-!
# Region 6f₁a: six-letter tensorators (generic bricks for the canonical reductions)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.B'). The canonical moves of the reductions
`cyclicShiftReduce₀`, `cyclicShiftReduce₅` act on six consecutive letters under a whisker `X ⊗ −` or `− ⊗ X` (the two Yang–Baxter words of
`breenFramedIsoMirror`): the move's cell is passed through the whisker by these six-letter twins of `tensorLeftIso₃₃`/`tensorRightIso₃₃`.
Binder `[BraidedMonoidalBicategoryStructWeak B]`; built from `tensorLeftComp`, `tensorLeftComp₃` (and the right twins); no axiom.
Mirror: generic.
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The tensorator for six 1-cells whiskered on the left by `X`: `(X ⊗ s₁) ⊙ … ⊙ (X ⊗ s₆) ≅ X ⊗ (s₁ ⊙ … ⊙ s₆)`. -/
def tensorLeftComp₆ (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆) :
    (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆) ≅ 𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) :=
  whiskerLeftIso (𝟙 X ⊗ₘ s₁) (whiskerLeftIso (𝟙 X ⊗ₘ s₂) (whiskerLeftIso (𝟙 X ⊗ₘ s₃) (tensorLeftComp₃ X s₄ s₅ s₆))) ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ s₁) (whiskerLeftIso (𝟙 X ⊗ₘ s₂) (tensorLeftComp X s₃ (s₄ ≫ s₅ ≫ s₆))) ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ s₁) (tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆)) ≪≫
    tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆)

/-- The tensorator for six 1-cells whiskered on the right by `V`: `(s₁ ⊗ V) ⊙ … ⊙ (s₆ ⊗ V) ≅ (s₁ ⊙ … ⊙ s₆) ⊗ V`. -/
def tensorRightComp₆ {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃) (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (s₆ : Y₅ ⟶ Y₆) (V : B) :
    (s₁ ⊗ₘ 𝟙 V) ≫ (s₂ ⊗ₘ 𝟙 V) ≫ (s₃ ⊗ₘ 𝟙 V) ≫ (s₄ ⊗ₘ 𝟙 V) ≫ (s₅ ⊗ₘ 𝟙 V) ≫ (s₆ ⊗ₘ 𝟙 V) ≅ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) ⊗ₘ 𝟙 V :=
  whiskerLeftIso (s₁ ⊗ₘ 𝟙 V) (whiskerLeftIso (s₂ ⊗ₘ 𝟙 V) (whiskerLeftIso (s₃ ⊗ₘ 𝟙 V) (tensorRightComp₃ s₄ s₅ s₆ V))) ≪≫
    whiskerLeftIso (s₁ ⊗ₘ 𝟙 V) (whiskerLeftIso (s₂ ⊗ₘ 𝟙 V) (tensorRightComp s₃ (s₄ ≫ s₅ ≫ s₆) V)) ≪≫
    whiskerLeftIso (s₁ ⊗ₘ 𝟙 V) (tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅ ≫ s₆) V) ≪≫
    tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆) V

/-- A 2-isomorphism `e` between two six-letter words, whiskered on the left by `X`, letter by letter (`tensorLeftIso₃₃` for six letters). -/
def tensorLeftIso₆₆ (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) ≫ (𝟙 X ⊗ₘ s₆) ≅
      (𝟙 X ⊗ₘ t₁) ≫ (𝟙 X ⊗ₘ t₂) ≫ (𝟙 X ⊗ₘ t₃) ≫ (𝟙 X ⊗ₘ t₄) ≫ (𝟙 X ⊗ₘ t₅) ≫ (𝟙 X ⊗ₘ t₆) :=
  tensorLeftComp₆ X s₁ s₂ s₃ s₄ s₅ s₆ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e) ≪≫
    (tensorLeftComp₆ X t₁ t₂ t₃ t₄ t₅ t₆).symm

/-- A 2-isomorphism `e` between two six-letter words, whiskered on the right by `V`, letter by letter (`tensorRightIso₃₃` for six letters). -/
def tensorRightIso₆₆ {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) (V : B) :
    (s₁ ⊗ₘ 𝟙 V) ≫ (s₂ ⊗ₘ 𝟙 V) ≫ (s₃ ⊗ₘ 𝟙 V) ≫ (s₄ ⊗ₘ 𝟙 V) ≫ (s₅ ⊗ₘ 𝟙 V) ≫ (s₆ ⊗ₘ 𝟙 V) ≅
      (t₁ ⊗ₘ 𝟙 V) ≫ (t₂ ⊗ₘ 𝟙 V) ≫ (t₃ ⊗ₘ 𝟙 V) ≫ (t₄ ⊗ₘ 𝟙 V) ≫ (t₅ ⊗ₘ 𝟙 V) ≫ (t₆ ⊗ₘ 𝟙 V) :=
  tensorRightComp₆ s₁ s₂ s₃ s₄ s₅ s₆ V ≪≫ (tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 V))) ≪≫
    (tensorRightComp₆ t₁ t₂ t₃ t₄ t₅ t₆ V).symm

end BraidedMonoidalBicategory
end Cattrace
