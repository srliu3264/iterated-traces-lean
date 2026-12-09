import Cattrace.Bicategory.Monoidal.TriangleAdjunction

/-!
# `lem_adjunction_transport`: generic lemmas on adjunctions in a bicategory

Small generic facts about Mathlib's `Bicategory.Adjunction` that the dual-triangle bridges use to compare adjunctions built from the same
elementary dual pairs in different ways (`Cattrace.Paper.DualTriangleEvents.*`):

* `Adjunction.ext'`: two adjunctions between the same 1-cells with the same unit and counit are equal; `Adjunction.ext_of_counit`: the counit
  alone determines the adjunction (the unit is recovered by the zigzag argument, two interchanges and the two triangle identities);
* `mapAdjunction_comp_counit`, `mapAdjunction_comp_unit`: a pseudofunctor `F` on the counit and unit of a composite adjunction
  `adj₁.comp adj₂`, against the composite of the carried adjunctions `(F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂)`, conjugated by
  `F.mapComp` (the pseudofunctor axioms `map₂_whisker_left`, `map₂_whisker_right`, `map₂_associator`, `map₂_left_unitor`, `map₂_right_unitor`,
  as in Mathlib's `Pseudofunctor.leftZigzag_map`);
* in a monoidal bicategory: the units and counits of the elementary adjoint equivalences `a ⊣ a•`, `a• ⊣ a`, `L ⊣ L•`, `L• ⊣ L`, `R ⊣ R•`,
  `R• ⊣ R` of `TriangleAdjunction` are the component cells (`rfl`), and the carried adjunctions `(tensorRight W).mapAdjunction`,
  `(tensorLeft W).mapAdjunction` have their unit and counit written on the tensor 1-cells (`tensorRightComp`, `tensorLeftComp`, the unit
  constraint of `⊗`), including the counit of a carried composite (`tensorRight_mapAdjunction_comp_counit`).

No `sorry`.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two adjunctions between the same 1-cells with the same unit and the same counit are equal. -/
theorem Adjunction.ext' {a b : B} {f : a ⟶ b} {g : b ⟶ a} {adj adj' : f ⊣ g} (hu : adj.unit = adj'.unit) (hc : adj.counit = adj'.counit) :
    adj = adj' := by
  cases adj; cases adj'; cases hu; cases hc; rfl

/-- An adjunction is determined by its two 1-cells and its counit: the unit of either is `η ⊗≫ f ◁ (g ◁ η' ⊗≫ ε ▷ g)` (the right triangle
identity of the other), which the interchange law turns into `η' ⊗≫ (η ▷ f ⊗≫ f ◁ ε) ▷ g` (the left triangle identity of the first). -/
theorem Adjunction.ext_of_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a} {adj adj' : f ⊣ g} (hc : adj.counit = adj'.counit) : adj = adj' := by
  apply Adjunction.ext' _ hc
  calc adj.unit = adj.unit ⊗≫ f ◁ (g ◁ adj'.unit ⊗≫ adj'.counit ▷ g) ⊗≫ 𝟙 _ := by
        rw [← rightZigzag, adj'.right_triangle]; bicategory
    _ = adj.unit ⊗≫ f ◁ (g ◁ adj'.unit ⊗≫ adj.counit ▷ g) ⊗≫ 𝟙 _ := by rw [hc]
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (f ≫ g) ◁ adj'.unit) ⊗≫ (f ◁ adj.counit) ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ adj'.unit ≫ adj.unit ▷ (f ≫ g)) ⊗≫ (f ◁ adj.counit) ▷ g ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = adj'.unit ⊗≫ (adj.unit ▷ f ⊗≫ f ◁ adj.counit) ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = adj'.unit := by rw [← leftZigzag, adj.left_triangle]; bicategory

variable {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C)
variable {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂)

/-- A pseudofunctor on the counit of a composite adjunction, against the composite of the carried adjunctions. -/
theorem mapAdjunction_comp_counit :
    (F.mapAdjunction (adj₁.comp adj₂)).counit =
      (F.mapComp g₂ g₁).hom ▷ F.map (f₁ ≫ f₂) ≫ (F.map g₂ ≫ F.map g₁) ◁ (F.mapComp f₁ f₂).hom ≫
        ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂)).counit := by
  simp [Bicategory.Adjunction.compCounit, bicategoricalComp, F.map₂_iso_inv]

/-- A pseudofunctor on the unit of a composite adjunction, against the composite of the carried adjunctions. -/
theorem mapAdjunction_comp_unit :
    (F.mapAdjunction (adj₁.comp adj₂)).unit =
      ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂)).unit ≫
        (F.map f₁ ≫ F.map f₂) ◁ (F.mapComp g₂ g₁).inv ≫ (F.mapComp f₁ f₂).inv ▷ F.map (g₂ ≫ g₁) := by
  simp [Bicategory.Adjunction.compUnit, bicategoricalComp, F.map₂_iso_inv]

/-- The counit of a left-nested three-fold composite of adjunctions, written out. -/
theorem compCounit_three' {e : B} {f₃ : c ⟶ e} {g₃ : e ⟶ c} (adj₃ : f₃ ⊣ g₃) :
    ((adj₁.comp adj₂).comp adj₃).counit =
      𝟙 _ ⊗≫ g₃ ◁ ((𝟙 ((g₂ ≫ g₁) ≫ (f₁ ≫ f₂)) ⊗≫ g₂ ◁ adj₁.counit ▷ f₂ ⊗≫ adj₂.counit) ▷ f₃) ⊗≫ adj₃.counit := by
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit]
  bicategory

/-- The unit of a right-nested three-fold composite of adjunctions, written out. -/
theorem compUnit_three' {e : B} {f₃ : c ⟶ e} {g₃ : e ⟶ c} (adj₃ : f₃ ⊣ g₃) :
    (adj₁.comp (adj₂.comp adj₃)).unit =
      adj₁.unit ⊗≫ f₁ ◁ ((adj₂.unit ⊗≫ f₂ ◁ adj₃.unit ▷ g₂ ⊗≫ 𝟙 ((f₂ ≫ f₃) ≫ (g₃ ≫ g₂))) ▷ g₁) ⊗≫ 𝟙 _ := by
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit]
  bicategory

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The counit of `a ⊣ a•` is `c_a`. -/
theorem assocAdj_counit (X Y Z : B) : (assocAdj X Y Z).counit = (assocCounit X Y Z).hom := rfl

/-- The unit of `a ⊣ a•` is `u_a`. -/
theorem assocAdj_unit (X Y Z : B) : (assocAdj X Y Z).unit = (assocUnit X Y Z).hom := rfl

/-- The unit of `a• ⊣ a` is `c_a⁻¹`. -/
theorem assocInvAdj_unit (X Y Z : B) : (assocInvAdj X Y Z).unit = (assocCounit X Y Z).inv := rfl

/-- The counit of `a• ⊣ a` is `u_a⁻¹`. -/
theorem assocInvAdj_counit (X Y Z : B) : (assocInvAdj X Y Z).counit = (assocUnit X Y Z).inv := rfl

/-- The unit of `L ⊣ L•` is `u_L`. -/
theorem lunitAdj_unit (X : B) : (lunitAdj X).unit = (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).hom := rfl

/-- The counit of `L ⊣ L•` is `c_L`. -/
theorem lunitAdj_counit (X : B) : (lunitAdj X).counit = (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X).hom := rfl

/-- The unit of `L• ⊣ L` is `c_L⁻¹`. -/
theorem lunitInvAdj_unit (X : B) : (lunitInvAdj X).unit = (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X).inv := rfl

/-- The counit of `L• ⊣ L` is `u_L⁻¹`. -/
theorem lunitInvAdj_counit (X : B) : (lunitInvAdj X).counit = (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).inv := rfl

/-- The unit of `R ⊣ R•` is `u_R`. -/
theorem runitAdj_unit (X : B) : (runitAdj X).unit = (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).hom := rfl

/-- The counit of `R ⊣ R•` is `c_R`. -/
theorem runitAdj_counit (X : B) : (runitAdj X).counit = (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X).hom := rfl

/-- The unit of `R• ⊣ R` is `c_R⁻¹`. -/
theorem runitInvAdj_unit (X : B) : (runitInvAdj X).unit = (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X).inv := rfl

/-- The counit of `R• ⊣ R` is `u_R⁻¹`. -/
theorem runitInvAdj_counit (X : B) : (runitInvAdj X).counit = (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).inv := rfl

variable (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g)

/-- The counit of an adjunction carried by `− ⊗ W`, on the tensor 1-cells: the tensorator, `ε ⊗ U_W`, the unit constraint. -/
theorem tensorRight_mapAdjunction_counit :
    ((tensorRight W).mapAdjunction adj).counit =
      (tensorRightComp g f W).hom ≫ (tensorFun B).map₂ (adj.counit ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorFun B).mapId (Y, W)).hom := by
  rw [Pseudofunctor.mapAdjunction_counit, tensorRight_mapComp_inv_eq, tensorRight_mapId]
  rfl

/-- The unit of an adjunction carried by `− ⊗ W`, on the tensor 1-cells. -/
theorem tensorRight_mapAdjunction_unit :
    ((tensorRight W).mapAdjunction adj).unit =
      ((tensorFun B).mapId (X, W)).inv ≫ (tensorFun B).map₂ (adj.unit ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp f g W).inv := by
  rw [Pseudofunctor.mapAdjunction_unit, tensorRight_mapId]
  rfl

/-- The counit of an adjunction carried by `W ⊗ −`, on the tensor 1-cells. -/
theorem tensorLeft_mapAdjunction_counit :
    ((tensorLeft W).mapAdjunction adj).counit =
      (tensorLeftComp W g f).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ adj.counit) ≫ ((tensorFun B).mapId (W, Y)).hom := by
  rw [Pseudofunctor.mapAdjunction_counit, tensorLeft_mapId, tensorLeft_mapComp_inv_eq]
  rfl

/-- `− ⊗ W` on the counit of a composite adjunction, everything on the tensor 1-cells. -/
theorem tensorRight_mapAdjunction_comp_counit {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    ((tensorRight W).mapAdjunction (adj₁.comp adj₂)).counit =
      (tensorRightComp g₂ g₁ W).inv ▷ ((f₁ ≫ f₂) ⊗ₘ 𝟙 W) ≫ ((g₂ ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W)) ◁ (tensorRightComp f₁ f₂ W).inv ≫
        (𝟙 (((g₂ ⊗ₘ 𝟙 W) ≫ (g₁ ⊗ₘ 𝟙 W)) ≫ ((f₁ ⊗ₘ 𝟙 W) ≫ (f₂ ⊗ₘ 𝟙 W))) ⊗≫
          (g₂ ⊗ₘ 𝟙 W) ◁ ((tensorRightComp g₁ f₁ W).hom ≫ (tensorFun B).map₂ (adj₁.counit ×ₘ 𝟙 (𝟙 W)) ≫
            ((tensorFun B).mapId (b, W)).hom) ▷ (f₂ ⊗ₘ 𝟙 W) ⊗≫
          ((tensorRightComp g₂ f₂ W).hom ≫ (tensorFun B).map₂ (adj₂.counit ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorFun B).mapId (c, W)).hom)) := by
  rw [mapAdjunction_comp_counit, Bicategory.Adjunction.comp_counit]
  unfold Bicategory.Adjunction.compCounit
  rw [tensorRight_mapAdjunction_counit, tensorRight_mapAdjunction_counit]
  rfl

end MonoidalBicategory

end Cattrace
