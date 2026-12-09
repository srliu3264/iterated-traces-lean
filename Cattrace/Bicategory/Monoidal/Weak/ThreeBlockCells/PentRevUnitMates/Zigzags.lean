import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.VerticalMate

/-!
# A cell solved along an equivalence, read behind the unit (generic; part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for `unit_XIZW_assocInv_form`, `unit_XYIW_assocInv_form`. Plain bicategory. For an adjoint equivalence
`e ⊣ e'` (unit `η`, counit `ε`, left triangle `tri`):

* (the same for the variation (V2) `varTgtFirst ε θ` is the LANDED `unit_whiskerLeft_varTgtFirst_cancel`,
  `Weak/ThreeBlockCells/PentVarTensorRightAssocNatSwap` l.41 — cited by the instances, not restated here);
* `unit_vmate`: behind `η`, the vertical mate `vmate ε η' n : e' ≫ t ≅ s ≫ y'` of a square `n : e ≫ s ≅ t ≫ y` is `n⁻¹` with the unit `η'` of
  `y ⊣ y'` in front;
* `unit_cell_whiskerRight`, `unit_cell_precomp`: such a reading survives a 1-cell whiskered behind, and a 2-cell composed in front;
* `unit_comp_two`: two such cells in a row behind the unit `compUnit₂ η₁ η₃` of a composite `a₁ ≫ a₃` are the two readings pasted (one
  interchange).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- Behind the unit of `e`, the vertical mate of a square `n` is `n⁻¹` opened by the unit of `y`. -/
theorem unit_vmate {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ηe : 𝟙 P ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 P')
    (tri : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y')
    {s : P' ⟶ R} {t : P ⟶ S} (n : e ≫ s ≅ t ≫ y) :
    ηe.hom ▷ t ≫ (α_ e e' t).hom ≫ e ◁ (vmate ε η n).hom =
      (λ_ t).hom ≫ (ρ_ t).inv ≫ t ◁ η.hom ≫ (α_ t y y').inv ≫ n.inv ▷ y' ≫ (α_ e s y').hom := by
  calc _ = 𝟙 _ ⊗≫ (ηe.hom ▷ (t ≫ 𝟙 S) ≫ (e ≫ e') ◁ (t ◁ η.hom)) ⊗≫ (e ≫ e') ◁ n.inv ▷ y' ⊗≫ e ◁ ε.hom ▷ (s ≫ y') ⊗≫ 𝟙 _ := by
        rw [vmate_hom]
        simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ t ◁ η.hom ⊗≫ (ηe.hom ▷ ((t ≫ y) ≫ y') ≫ (e ≫ e') ◁ (n.inv ▷ y')) ⊗≫ e ◁ ε.hom ▷ (s ≫ y') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ t ◁ η.hom ⊗≫ n.inv ▷ y' ⊗≫ (ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) ▷ (s ≫ y') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [tri]; bicategory

/-- Two cells in a row behind the unit of a composite of two equivalences. -/
theorem unit_comp_two {A M A' P : C} {a₁ : A ⟶ M} {a₁' : M ⟶ A} {a₃ : M ⟶ A'} {a₃' : A' ⟶ M} (η₁ : 𝟙 A ≅ a₁ ≫ a₁')
    (η₃ : 𝟙 M ≅ a₃ ≫ a₃') {r : A ⟶ P} {s₁ : M ⟶ P} {T : A' ⟶ P} (nu : a₁' ≫ r ⟶ s₁) (mu : a₃' ≫ s₁ ⟶ T)
    {N : 𝟙 A ≫ r ⟶ a₁ ≫ s₁} {Mc : 𝟙 M ≫ s₁ ⟶ a₃ ≫ T}
    (hν : η₁.hom ▷ r ≫ (α_ a₁ a₁' r).hom ≫ a₁ ◁ nu = N) (hμ : η₃.hom ▷ s₁ ≫ (α_ a₃ a₃' s₁).hom ≫ a₃ ◁ mu = Mc) :
    (compUnit₂ η₁ η₃).hom ▷ r ≫ (α_ (a₁ ≫ a₃) (a₃' ≫ a₁') r).hom ≫
        (a₁ ≫ a₃) ◁ ((α_ a₃' a₁' r).hom ≫ a₃' ◁ nu ≫ mu) =
      N ≫ a₁ ◁ ((λ_ s₁).inv ≫ Mc) ≫ (α_ a₁ a₃ T).inv := by
  subst hν hμ
  calc _ = 𝟙 _ ⊗≫ η₁.hom ▷ r ⊗≫ a₁ ◁ (η₃.hom ▷ (a₁' ≫ r) ≫ (a₃ ≫ a₃') ◁ nu) ⊗≫ a₁ ◁ a₃ ◁ mu ⊗≫ 𝟙 _ := by
        simp only [compUnit₂, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ η₁.hom ▷ r ⊗≫ a₁ ◁ (𝟙 M ◁ nu ≫ η₃.hom ▷ s₁) ⊗≫ a₁ ◁ a₃ ◁ mu ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by
        simp only [Bicategory.whiskerLeft_comp]
        bicategory

/-- A cell read behind the unit stays so when a 1-cell `c` is whiskered behind it. -/
theorem unit_cell_whiskerRight {X Y W P : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F : X ⟶ W} {G' : Y ⟶ W}
    {m : e' ≫ F ⟶ G'} {θ : F ⟶ e ≫ G'} (h : η.hom ▷ F ≫ (α_ e e' F).hom ≫ e ◁ m = (λ_ F).hom ≫ θ) (c : W ⟶ P) :
    η.hom ▷ (F ≫ c) ≫ (α_ e e' (F ≫ c)).hom ≫ e ◁ ((α_ e' F c).inv ≫ m ▷ c) =
      (λ_ (F ≫ c)).hom ≫ θ ▷ c ≫ (α_ e G' c).hom := by
  calc _ = 𝟙 _ ⊗≫ (η.hom ▷ F ≫ (α_ e e' F).hom ≫ e ◁ m) ▷ c ⊗≫ 𝟙 _ := by
        simp only [Bicategory.whiskerLeft_comp]
        bicategory
    _ = _ := by rw [h]; bicategory

/-- A cell read behind the unit, precomposed under `e'` by a 2-cell `φ`: the reading is precomposed by `φ`. -/
theorem unit_cell_precomp {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F₀ F : X ⟶ W} {G' : Y ⟶ W}
    {m : e' ≫ F ⟶ G'} {θ : F ⟶ e ≫ G'} (h : η.hom ▷ F ≫ (α_ e e' F).hom ≫ e ◁ m = (λ_ F).hom ≫ θ) (φ : F₀ ⟶ F) :
    η.hom ▷ F₀ ≫ (α_ e e' F₀).hom ≫ e ◁ (e' ◁ φ ≫ m) = (λ_ F₀).hom ≫ φ ≫ θ := by
  calc _ = 𝟙 _ ⊗≫ (η.hom ▷ F₀ ≫ (e ≫ e') ◁ φ) ⊗≫ e ◁ m ⊗≫ 𝟙 _ := by
        simp only [Bicategory.whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 X ◁ φ ≫ η.hom ▷ F) ⊗≫ e ◁ m ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ φ ⊗≫ (η.hom ▷ F ≫ (α_ e e' F).hom ≫ e ◁ m) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

end Cattrace.MonoidalBicategory
