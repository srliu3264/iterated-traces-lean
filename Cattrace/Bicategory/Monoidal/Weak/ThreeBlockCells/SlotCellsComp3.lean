import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural

/-!
# S2 toolkit: `tensorIdCompLeft` at a composite block (first argument), `k16Gen` natural in its block

`tensorIdCompLeft f (g₁ ⊙ g₂) h` (the tensorator absorbing `U_X ⊗ (g₁ ⊙ g₂)` into the block `f ⊗ h`) is the absorption at `g₂` under
`U_X ⊗ g₁` followed by the absorption at `g₁`, the block split in front by `tensorLeftComp X g₁ g₂`, up to `f ⊗ a⁻¹_{g₁,g₂,h}`
(`tensorIdCompLeft_comp_left`, with its inverse forms); the twin of `tensorIdCompLeft_comp` (composite in the LAST argument).
`k16Gen X Y E`, the naturality of `a` at `(U_X, U_Y, E)` with `U_X ⊗ U_Y` normalised, is natural in `E` (`k16Gen_natural`, from
`assocNat_natural₃_weak` and `tensorIdLeft_natural_weak`). `map₂_fst_id_comp`: `⊗` on 2-cells with identity first component is a
functor in the second. Needed by the evaluation link's rewrite (b) (`EVAL_LINK_PLAN.md` §5c/§5d: the P-evaluation as a function of
its slot). Pure `⊗`-pseudofunctor coherence; binder `MonoidalBicategoryWeak`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `⊗` on 2-cells with identity first component is a functor in the second: `𝟙 f ⊗ (a ≫ b) = (𝟙 f ⊗ a) ≫ (𝟙 f ⊗ b)`. -/
theorem map₂_fst_id_comp {X X' Y Y' : B} (f : X ⟶ X') {g₀ g₁ g₂ : Y ⟶ Y'} (a : g₀ ⟶ g₁) (b : g₁ ⟶ g₂) :
    (tensorFun B).map₂ (𝟙 f ×ₘ (a ≫ b)) =
      ((tensorFun B).map₂ (𝟙 f ×ₘ a) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ b) :
        (tensorFun B).map (f ×ₘ g₀) ⟶ (tensorFun B).map (f ×ₘ g₂)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `⊗` on 2-cells with identity second component is a functor in the first: `(a ≫ b) ⊗ 𝟙 g = (a ⊗ 𝟙 g) ≫ (b ⊗ 𝟙 g)`. -/
theorem map₂_snd_id_comp {X X' Y Y' : B} {f₀ f₁ f₂ : X ⟶ X'} (a : f₀ ⟶ f₁) (b : f₁ ⟶ f₂) (g : Y ⟶ Y') :
    (tensorFun B).map₂ ((a ≫ b) ×ₘ 𝟙 g) =
      ((tensorFun B).map₂ (a ×ₘ 𝟙 g) ≫ (tensorFun B).map₂ (b ×ₘ 𝟙 g) :
        (tensorFun B).map (f₀ ×ₘ g) ⟶ (tensorFun B).map (f₂ ×ₘ g)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- S2 for `tensorIdCompLeft` at a composite block in the FIRST argument:
`tensorIdCompLeft f (g₁ ⊙ g₂) h = (χ⁻¹_{g₁,g₂} ▷ (f ⊗ h)) ; α ; ((U_X ⊗ g₁) ◁ tensorIdCompLeft f g₂ h) ; tensorIdCompLeft f g₁ (g₂ ⊙ h) ; (𝟙 f ⊗ a⁻¹)`,
`χ = tensorLeftComp X`. -/
theorem tensorIdCompLeft_comp_left {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompLeft f (g₁ ≫ g₂) h).hom =
      (tensorLeftComp X g₁ g₂).inv ▷ (f ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ g₁) ◁ (tensorIdCompLeft f g₂ h).hom ≫
        (tensorIdCompLeft f g₁ (g₂ ≫ h)).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ (α_ g₁ g₂ h).inv) := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [tensorIdCompLeft, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  have hh := (tensorFun B).mapComp_assoc_left_inv (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂) (f ×ₘ h)
  have h' : (α_ _ _ _).hom ≫ (tensorFun B).map (𝟙 X ×ₘ g₁) ◁ ((tensorFun B).mapComp (𝟙 X ×ₘ g₂) (f ×ₘ h)).inv ≫
      ((tensorFun B).mapComp (𝟙 X ×ₘ g₁) ((𝟙 X ×ₘ g₂) ≫ (f ×ₘ h))).inv =
      (((tensorFun B).mapComp (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂)).inv ▷ (tensorFun B).map (f ×ₘ h) ≫
        ((tensorFun B).mapComp ((𝟙 X ×ₘ g₁) ≫ (𝟙 X ×ₘ g₂)) (f ×ₘ h)).inv) ≫
        (tensorFun B).map₂ (α_ (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂) (f ×ₘ h)).hom := by
    rw [hh]
    simp only [Category.assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id]
  rw [reassoc_of% h']
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by first | simp | bicategory) (by first | simp | bicategory)

/-- `tensorIdCompLeft_comp_left` as an equation of isomorphisms. -/
theorem tensorIdCompLeft_comp_left_iso {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    tensorIdCompLeft f (g₁ ≫ g₂) h =
      (whiskerRightIso (tensorLeftComp X g₁ g₂) (f ⊗ₘ h)).symm ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ g₁) (tensorIdCompLeft f g₂ h) ≪≫ tensorIdCompLeft f g₁ (g₂ ≫ h) ≪≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (α_ g₁ g₂ h))).symm := by
  ext
  rw [tensorIdCompLeft_comp_left]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, Category.assoc]

/-- Inverse form: `(tensorIdCompLeft f (g₁ ⊙ g₂) h)⁻¹ = (𝟙 f ⊗ a) ; (tensorIdCompLeft f g₁ (g₂ ⊙ h))⁻¹ ; ((U_X ⊗ g₁) ◁ (tensorIdCompLeft f g₂ h)⁻¹) ; α⁻¹ ; (χ_{g₁,g₂} ▷ (f ⊗ h))`. -/
theorem tensorIdCompLeft_comp_left_inv {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompLeft f (g₁ ≫ g₂) h).inv =
      (tensorFun B).map₂ (𝟙 f ×ₘ (α_ g₁ g₂ h).hom) ≫ (tensorIdCompLeft f g₁ (g₂ ≫ h)).inv ≫
        (𝟙 X ⊗ₘ g₁) ◁ (tensorIdCompLeft f g₂ h).inv ≫ (α_ _ _ _).inv ≫ (tensorLeftComp X g₁ g₂).hom ▷ (f ⊗ₘ h) := by
  rw [tensorIdCompLeft_comp_left_iso]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]

/-- The inverse form read forwards from the split: `(tensorIdCompLeft f g₁ (g₂ ⊙ h))⁻¹ ; ((U_X ⊗ g₁) ◁ (tensorIdCompLeft f g₂ h)⁻¹) ; α⁻¹ ;
(χ_{g₁,g₂} ▷ (f ⊗ h)) = (𝟙 f ⊗ a⁻¹) ; (tensorIdCompLeft f (g₁ ⊙ g₂) h)⁻¹`. -/
theorem tensorIdCompLeft_inv_comp_left' {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompLeft f g₁ (g₂ ≫ h)).inv ≫ (𝟙 X ⊗ₘ g₁) ◁ (tensorIdCompLeft f g₂ h).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp X g₁ g₂).hom ▷ (f ⊗ₘ h) =
      (tensorFun B).map₂ (𝟙 f ×ₘ (α_ g₁ g₂ h).inv) ≫ (tensorIdCompLeft f (g₁ ≫ g₂) h).inv := by
  rw [tensorIdCompLeft_comp_left_inv]
  slice_rhs 1 2 => rw [← map₂_fst_id_comp, Iso.inv_hom_id]
  rw [show (𝟙 f ×ₘ 𝟙 (g₁ ≫ g₂ ≫ h) : (f, g₁ ≫ g₂ ≫ h) ⟶ (f, g₁ ≫ g₂ ≫ h)) = 𝟙 (f, g₁ ≫ g₂ ≫ h) from rfl,
    PrelaxFunctor.map₂_id, Category.id_comp]
  simp only [Category.assoc]

/-- The inverse form with the split cancelled: `(tensorIdCompLeft f (g₁ ⊙ g₂) h)⁻¹ ; (χ⁻¹_{g₁,g₂} ▷ (f ⊗ h)) = (𝟙 f ⊗ a) ;
(tensorIdCompLeft f g₁ (g₂ ⊙ h))⁻¹ ; ((U_X ⊗ g₁) ◁ (tensorIdCompLeft f g₂ h)⁻¹) ; α⁻¹`. -/
theorem tensorIdCompLeft_inv_comp_left'' {X X' Y Y₁ Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') (h : Y' ⟶ Y'') :
    (tensorIdCompLeft f (g₁ ≫ g₂) h).inv ≫ (tensorLeftComp X g₁ g₂).inv ▷ (f ⊗ₘ h) =
      (tensorFun B).map₂ (𝟙 f ×ₘ (α_ g₁ g₂ h).hom) ≫ (tensorIdCompLeft f g₁ (g₂ ≫ h)).inv ≫
        (𝟙 X ⊗ₘ g₁) ◁ (tensorIdCompLeft f g₂ h).inv ≫ (α_ _ _ _).inv := by
  rw [tensorIdCompLeft_comp_left_inv]
  simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]

/-- `k16Gen X Y E` is natural in `E`: `(a ◁ (U_X ⊗ (U_Y ⊗ ψ))) ; k16Gen X Y E' = k16Gen X Y E ; ((U_{X⊗Y} ⊗ ψ) ▷ a)`. -/
theorem k16Gen_natural (X Y : B) {V V' : B} {E E' : V ⟶ V'} (ψ : E ⟶ E') :
    assoc X Y V ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ ψ)) ≫ (k16Gen X Y E').hom =
      (k16Gen X Y E).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ ψ) ▷ assoc X Y V' := by
  have e1 := assocNat_natural₃_weak (𝟙 X) (𝟙 Y) ψ
  have e2 := tensorIdLeft_natural_weak X Y ψ
  have e1' : assoc X Y V ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ ψ)) ≫
      (assocNat (𝟙 X) (𝟙 Y) E').inv =
      (assocNat (𝟙 X) (𝟙 Y) E).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X ⊗ₘ 𝟙 Y) ×ₘ ψ) ▷ assoc X Y V' := by
    rw [Iso.comp_inv_eq, Category.assoc, e1, Iso.inv_hom_id_assoc]
  simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← Category.assoc, e1', Category.assoc, ← comp_whiskerRight, e2, comp_whiskerRight, Category.assoc]

end Cattrace.MonoidalBicategory
