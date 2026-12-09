import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots

/-!
# `X ⊗ (a chain)` letter by letter: the step lemmas of `tensorLeftIso₁₁`, `tensorRightIso₁₁`

Generic module of brick TΞ (`lem_three_block_xi_lower_normal_form`; G3 hand TT for G2, 2026-12-02). The functoriality bridges of the brick
(`xiSrcFrameR_eq`, `xiTgtFrameL_eq`, `xiTgtFrameR_eq`, `xiFrontHalf₁_eq`, `xiBackHalf₁_eq`) and the rule (c) of the chain engine all say:
`tensorLeftIso₁₁ X θ` (Stay's "`X θ`"), for a 2-isomorphism `θ` that is a chain of whiskered cells, is the chain of the cells
`X ⊗ −` letter by letter, between tensorators. No lemma states that for a chain of arbitrary length; what is generic is one lemma per KIND
of step, in ISO form (the statements of the brick are isomorphisms):

* (F1) composition, inverse, identity: `tensorLeftIso₁₁_trans`, `_symm`, `_refl`;
* (F2) a whiskering: `tensorLeftIso₁₁_whiskerLeftIso`, `_whiskerRightIso` — the cell between two tensorators `tensorLeftComp`;
* (F3) the associator and the unitors of the bicategory: `tensorLeftIso₁₁_associator`, `_leftUnitor`, `_rightUnitor` — re-bracketings of
  tensorators and the unit constraint `tensor.mapId`;
* (F4) the whiskered unit and counit of an adjoint equivalence: `whiskerLeftEquivUnit_eq_tensorLeftIso₁₁`,
  `whiskerLeftEquivCounit_eq_tensorLeftIso₁₁` (their definitions, with `tensorLeftIso₁₁` folded);

and the same for the right slot (`tensorRightIso₁₁`, `tensorRightComp`, `whiskerRightEquivUnit`, `whiskerRightEquivCounit`).

Sources (cited, not restated): the HOM forms over `[MonoidalBicategoryStruct B]` — `tensorLeft_map₂_whiskerLeft_weak`,
`tensorLeft_map₂_whiskerRight_weak`, `tensorRight_map₂_whiskerLeft_weak`, `tensorRight_map₂_whiskerRight_weak` (`TensorSlotLift`),
`tensorLeft_map₂_associator` (`TensorSlotPastingLeft`), `tensorRight_map₂_associator` (`TensorSlotPasting`), `tensorLeft_map₂_leftUnitor`,
`tensorLeft_map₂_rightUnitor`, `tensorRight_map₂_leftUnitor`, `tensorRight_map₂_rightUnitor_inv` (`TensorMapUnitorSlots`). The landed
`tensorRightIso₁₁_trans` (`SlotUnitForms`) is over the quasistrict class `[SymmetricMonoidalBicategory B]`; its twin here,
`tensorRightIso₁₁_trans_weak`, is over the class of the definition of `tensorRightIso₁₁`. The two-letter forms `tensorLeftIso₂₂_whiskerLeftIso`,
`_whiskerRightIso` (`Weak.SyllepsisCounitFormsWhisker`) are the composites of (F2) with the tensorators of `tensorLeftIso₂₂`.

Light by design: no chain engine, no head action; the module imports only what states the tensorators and their hom forms.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section LeftSlot

variable (X : B)

/-- (F1) `X ⊗ −` of an identity 2-cell. -/
theorem tensorLeftIso₁₁_refl {Y Z : B} (s : Y ⟶ Z) : tensorLeftIso₁₁ X (Iso.refl s) = Iso.refl (𝟙 X ⊗ₘ s) := by
  ext
  simp only [tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact (tensorFun B).map₂_id (𝟙 X ×ₘ s)

/-- (F1) `X ⊗ −` of an inverse. -/
theorem tensorLeftIso₁₁_symm {Y Z : B} {s t : Y ⟶ Z} (e : s ≅ t) : tensorLeftIso₁₁ X e.symm = (tensorLeftIso₁₁ X e).symm :=
  rfl

/-- (F1) `X ⊗ −` is functorial in the 2-isomorphism. -/
theorem tensorLeftIso₁₁_trans {Y Z : B} {s t u : Y ⟶ Z} (e₁ : s ≅ t) (e₂ : t ≅ u) :
    tensorLeftIso₁₁ X (e₁ ≪≫ e₂) = tensorLeftIso₁₁ X e₁ ≪≫ tensorLeftIso₁₁ X e₂ := by
  ext
  simp only [tensorLeftIso₁₁, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  rw [show (𝟙 (𝟙 X) ×ₘ e₁.hom) ≫ (𝟙 (𝟙 X) ×ₘ e₂.hom) = 𝟙 (𝟙 X) ×ₘ (e₁.hom ≫ e₂.hom) from
    Prod.hom_ext (Category.comp_id _) rfl]

/-- (F2) `X ⊗ (f ◁ e)` is `(X ⊗ f) ◁ (X ⊗ e)` between the tensorators. -/
theorem tensorLeftIso₁₁_whiskerLeftIso {Y Z W : B} (f : Y ⟶ Z) {s t : Z ⟶ W} (e : s ≅ t) :
    tensorLeftIso₁₁ X (whiskerLeftIso f e) =
      (tensorLeftComp X f s).symm ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ f) (tensorLeftIso₁₁ X e) ≪≫ tensorLeftComp X f t := by
  ext
  simp only [tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  exact tensorLeft_map₂_whiskerLeft_weak X f e.hom

/-- (F2) `X ⊗ (e ▷ g)` is `(X ⊗ e) ▷ (X ⊗ g)` between the tensorators. -/
theorem tensorLeftIso₁₁_whiskerRightIso {Y Z W : B} {s t : Y ⟶ Z} (e : s ≅ t) (g : Z ⟶ W) :
    tensorLeftIso₁₁ X (whiskerRightIso e g) =
      (tensorLeftComp X s g).symm ≪≫ whiskerRightIso (tensorLeftIso₁₁ X e) (𝟙 X ⊗ₘ g) ≪≫ tensorLeftComp X t g := by
  ext
  simp only [tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  exact tensorLeft_map₂_whiskerRight_weak X e.hom g

/-- (F3) `X ⊗ α_{f,g,h}`: the tensorators of the two bracketings around the associator of the whiskered letters. -/
theorem tensorLeftIso₁₁_associator {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    tensorLeftIso₁₁ X (α_ f g h) =
      (tensorLeftComp X (f ≫ g) h).symm ≪≫ whiskerRightIso (tensorLeftComp X f g).symm (𝟙 X ⊗ₘ h) ≪≫
        α_ (𝟙 X ⊗ₘ f) (𝟙 X ⊗ₘ g) (𝟙 X ⊗ₘ h) ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ f) (tensorLeftComp X g h) ≪≫
        tensorLeftComp X f (g ≫ h) := by
  ext
  simp only [tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  exact tensorLeft_map₂_associator X f g h

/-- (F3) `X ⊗ λ_f`: the tensorator, the unit constraint of `⊗`, the left unitor of the whiskered letter. -/
theorem tensorLeftIso₁₁_leftUnitor {A A' : B} (f : A ⟶ A') :
    tensorLeftIso₁₁ X (λ_ f) =
      (tensorLeftComp X (𝟙 A) f).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (X, A)) (𝟙 X ⊗ₘ f) ≪≫ λ_ (𝟙 X ⊗ₘ f) := by
  ext
  simp only [tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  exact tensorLeft_map₂_leftUnitor X f

/-- (F3) `X ⊗ ρ_f`: the tensorator, the unit constraint of `⊗`, the right unitor of the whiskered letter. -/
theorem tensorLeftIso₁₁_rightUnitor {A A' : B} (f : A ⟶ A') :
    tensorLeftIso₁₁ X (ρ_ f) =
      (tensorLeftComp X f (𝟙 A')).symm ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ f) ((tensorFun B).mapId (X, A')) ≪≫ ρ_ (𝟙 X ⊗ₘ f) := by
  ext
  simp only [tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  exact tensorLeft_map₂_rightUnitor X f

/-- (F4) The whiskered unit `X ⊗ η`, letter by letter, is `X ⊗ η` between the unit constraint and the tensorator (its definition). -/
theorem whiskerLeftEquivUnit_eq_tensorLeftIso₁₁ {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    whiskerLeftEquivUnit X η =
      ((tensorFun B).mapId (X, Y)).symm ≪≫ tensorLeftIso₁₁ X η ≪≫ (tensorLeftComp X s s').symm :=
  rfl

/-- (F4) The whiskered counit `X ⊗ ε`, letter by letter, is `X ⊗ ε` between the tensorator and the unit constraint (its definition). -/
theorem whiskerLeftEquivCounit_eq_tensorLeftIso₁₁ {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerLeftEquivCounit X ε = tensorLeftComp X s' s ≪≫ tensorLeftIso₁₁ X ε ≪≫ (tensorFun B).mapId (X, Z) :=
  rfl

end LeftSlot

section RightSlot

variable (W : B)

/-- (F1) `− ⊗ W` of an identity 2-cell. -/
theorem tensorRightIso₁₁_refl {X Y : B} (s : X ⟶ Y) : tensorRightIso₁₁ (Iso.refl s) W = Iso.refl (s ⊗ₘ 𝟙 W) := by
  ext
  simp only [tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact (tensorFun B).map₂_id (s ×ₘ 𝟙 W)

/-- (F1) `− ⊗ W` of an inverse. -/
theorem tensorRightIso₁₁_symm {X Y : B} {s t : X ⟶ Y} (e : s ≅ t) : tensorRightIso₁₁ e.symm W = (tensorRightIso₁₁ e W).symm :=
  rfl

/-- (F1) `− ⊗ W` is functorial in the 2-isomorphism (the twin over the weak class of the landed `tensorRightIso₁₁_trans`). -/
theorem tensorRightIso₁₁_trans_weak {X Y : B} {s t u : X ⟶ Y} (e₁ : s ≅ t) (e₂ : t ≅ u) :
    tensorRightIso₁₁ (e₁ ≪≫ e₂) W = tensorRightIso₁₁ e₁ W ≪≫ tensorRightIso₁₁ e₂ W := by
  ext
  simp only [tensorRightIso₁₁, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  rw [show (e₁.hom ×ₘ 𝟙 (𝟙 W)) ≫ (e₂.hom ×ₘ 𝟙 (𝟙 W)) = (e₁.hom ≫ e₂.hom) ×ₘ 𝟙 (𝟙 W) from
    Prod.hom_ext rfl (Category.comp_id _)]

/-- (F2) `(f ◁ e) ⊗ W` is `(f ⊗ W) ◁ (e ⊗ W)` between the tensorators. -/
theorem tensorRightIso₁₁_whiskerLeftIso {Y Z V : B} (f : Y ⟶ Z) {s t : Z ⟶ V} (e : s ≅ t) :
    tensorRightIso₁₁ (whiskerLeftIso f e) W =
      (tensorRightComp f s W).symm ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 W) (tensorRightIso₁₁ e W) ≪≫ tensorRightComp f t W := by
  ext
  simp only [tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  exact tensorRight_map₂_whiskerLeft_weak f e.hom W

/-- (F2) `(e ▷ g) ⊗ W` is `(e ⊗ W) ▷ (g ⊗ W)` between the tensorators. -/
theorem tensorRightIso₁₁_whiskerRightIso {Y Z V : B} {s t : Y ⟶ Z} (e : s ≅ t) (g : Z ⟶ V) :
    tensorRightIso₁₁ (whiskerRightIso e g) W =
      (tensorRightComp s g W).symm ≪≫ whiskerRightIso (tensorRightIso₁₁ e W) (g ⊗ₘ 𝟙 W) ≪≫ tensorRightComp t g W := by
  ext
  simp only [tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  exact tensorRight_map₂_whiskerRight_weak e.hom g W

/-- (F3) `α_{f,g,h} ⊗ W`: the tensorators of the two bracketings around the associator of the whiskered letters. -/
theorem tensorRightIso₁₁_associator {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    tensorRightIso₁₁ (α_ f g h) W =
      (tensorRightComp (f ≫ g) h W).symm ≪≫ whiskerRightIso (tensorRightComp f g W).symm (h ⊗ₘ 𝟙 W) ≪≫
        α_ (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) (h ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 W) (tensorRightComp g h W) ≪≫
        tensorRightComp f (g ≫ h) W := by
  ext
  simp only [tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  exact tensorRight_map₂_associator f g h W

/-- (F3) `λ_f ⊗ W`: the tensorator, the unit constraint of `⊗`, the left unitor of the whiskered letter. -/
theorem tensorRightIso₁₁_leftUnitor {A A' : B} (f : A ⟶ A') :
    tensorRightIso₁₁ (λ_ f) W =
      (tensorRightComp (𝟙 A) f W).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (A, W)) (f ⊗ₘ 𝟙 W) ≪≫ λ_ (f ⊗ₘ 𝟙 W) := by
  ext
  simp only [tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  exact tensorRight_map₂_leftUnitor f W

/-- (F3) `ρ_f ⊗ W`: the tensorator, the unit constraint of `⊗`, the right unitor of the whiskered letter (read on the inverses). -/
theorem tensorRightIso₁₁_rightUnitor {A A' : B} (f : A ⟶ A') :
    tensorRightIso₁₁ (ρ_ f) W =
      (tensorRightComp f (𝟙 A') W).symm ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 W) ((tensorFun B).mapId (A', W)) ≪≫ ρ_ (f ⊗ₘ 𝟙 W) := by
  apply Iso.ext_inv
  simp only [tensorRightIso₁₁, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeftIso_inv,
    Category.assoc]
  exact tensorRight_map₂_rightUnitor_inv f W

/-- (F4) The whiskered unit `η ⊗ W`, letter by letter, is `η ⊗ W` between the unit constraint and the tensorator (its definition). -/
theorem whiskerRightEquivUnit_eq_tensorRightIso₁₁ {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    whiskerRightEquivUnit η W =
      ((tensorFun B).mapId (Y, W)).symm ≪≫ tensorRightIso₁₁ η W ≪≫ (tensorRightComp s s' W).symm :=
  rfl

/-- (F4) The whiskered counit `ε ⊗ W`, letter by letter, is `ε ⊗ W` between the tensorator and the unit constraint (its definition). -/
theorem whiskerRightEquivCounit_eq_tensorRightIso₁₁ {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerRightEquivCounit ε W = tensorRightComp s' s W ≪≫ tensorRightIso₁₁ ε W ≪≫ (tensorFun B).mapId (Z, W) :=
  rfl

end RightSlot

end BraidedMonoidalBicategory

end Cattrace
