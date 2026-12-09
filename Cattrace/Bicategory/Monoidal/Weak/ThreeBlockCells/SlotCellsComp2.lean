import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp

/-!
# S2 toolkit: the unit-block merge at a composite block (second argument)

`unitBlockMerge f (g₁ ⊙ g₂)` is the merge at `g₂` under `U_X ⊗ g₁` followed by `tensorIdCompLeft f g₁ g₂` (the tensorator absorbing
`U_X ⊗ g₁` into the block), the block split in front by `tensorLeftComp X g₁ g₂`. The twin of G4 hand SB's `unitBlockMerge_comp_left`
(composite in the FIRST argument) and of G2 hand su's `blockUnitMerge_comp_right`; needed by the evaluation link's rewrite (b)
(`EVAL_LINK_PLAN.md` §5c: the P-evaluation's k19 at the composite slot `(U_{P'} ⊗ bcS) ⊙ E'_P`). Pure `⊗`-pseudofunctor coherence
(`map₂_whisker_right`, `map₂_whisker_left`, `mapComp_assoc_left_inv`). Binder `MonoidalBicategoryWeak`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2 for the unit-block merge at a composite block in the SECOND argument:
`unitBlockMerge f (g₁ ⊙ g₂) = (χ⁻¹_{g₁,g₂} ▷ (f ⊗ U_{Y'})) ; α ; ((U_X ⊗ g₁) ◁ unitBlockMerge f g₂) ; tensorIdCompLeft f g₁ g₂`, `χ = tensorLeftComp X`. -/
theorem unitBlockMerge_comp_right {X X' Y Y₁ Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    (unitBlockMerge f (g₁ ≫ g₂)).hom =
      (tensorLeftComp X g₁ g₂).inv ▷ (f ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ g₁) ◁ (unitBlockMerge f g₂).hom ≫ (tensorIdCompLeft f g₁ g₂).hom := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [unitBlockMerge, tensorIdCompLeft, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  have h := (tensorFun B).mapComp_assoc_left_inv (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂) (f ×ₘ 𝟙 Y')
  have h' : (α_ _ _ _).hom ≫ (tensorFun B).map (𝟙 X ×ₘ g₁) ◁ ((tensorFun B).mapComp (𝟙 X ×ₘ g₂) (f ×ₘ 𝟙 Y')).inv ≫
      ((tensorFun B).mapComp (𝟙 X ×ₘ g₁) ((𝟙 X ×ₘ g₂) ≫ (f ×ₘ 𝟙 Y'))).inv =
      (((tensorFun B).mapComp (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂)).inv ▷ (tensorFun B).map (f ×ₘ 𝟙 Y') ≫
        ((tensorFun B).mapComp ((𝟙 X ×ₘ g₁) ≫ (𝟙 X ×ₘ g₂)) (f ×ₘ 𝟙 Y')).inv) ≫
        (tensorFun B).map₂ (α_ (𝟙 X ×ₘ g₁) (𝟙 X ×ₘ g₂) (f ×ₘ 𝟙 Y')).hom := by
    rw [h]
    simp only [Category.assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id]
  rw [reassoc_of% h']
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- S2 for `k16Gen` at a composite in its last slot, inverse form: `k16Gen X Y (f ⊙ g)⁻¹` is the split `tensorLeftComp (X ⊗ Y) f g⁻¹`, `k16Gen X Y g⁻¹`
under `U_{X⊗Y} ⊗ f`, `k16Gen X Y f⁻¹`, and the merges `tensorLeftComp X`, `U_X ⊗ tensorLeftComp Y` behind `a` (from `assocNat_id_id_comp` and
`tensorIdLeft_comp_tensorLeftComp_inv`). -/
theorem k16Gen_comp_inv (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (k16Gen X Y (f ≫ g)).inv =
      (tensorLeftComp (X ⊗ Y) f g).inv ▷ assoc X Y Z₂ ≫ (α_ _ _ _).hom ≫
        (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (k16Gen X Y g).inv ≫ (α_ _ _ _).inv ≫ (k16Gen X Y f).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ assoc X Y Z₀ ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom)) := by
  have key := tensorIdLeft_comp_tensorLeftComp_inv X Y f g
  have ex := whisker_exchange (tensorIdLeft X Y f).inv ((tensorIdLeft X Y g).inv ▷ assoc X Y Z₂ ≫ (assocNat (𝟙 X) (𝟙 Y) g).hom)
  calc _ = ((tensorIdLeft X Y (f ≫ g)).inv ≫ ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).inv) ≫ (tensorLeftComp X (𝟙 Y) (𝟙 Y)).inv) ×ₘ 𝟙 (f ≫ g)) ≫ ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).hom)) ▷ assoc X Y Z₂ ≫ (α_ _ _ _).hom ≫
          ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (assocNat (𝟙 X) (𝟙 Y) g).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X) (𝟙 Y) f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ assoc X Y Z₀ ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom)) := by
        simp only [k16Gen, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
        rw [assocNat_id_id_comp]
        simp only [comp_whiskerRight, Category.assoc]
    _ = ((tensorLeftComp (X ⊗ Y) f g).inv ≫ (tensorIdLeft X Y f).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ g) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (tensorIdLeft X Y g).inv) ▷ assoc X Y Z₂ ≫ (α_ _ _ _).hom ≫
          ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (assocNat (𝟙 X) (𝟙 Y) g).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 X) (𝟙 Y) f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ assoc X Y Z₀ ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom)) := by
        rw [← Category.assoc, key]
        simp only [Category.assoc]
    _ = (tensorLeftComp (X ⊗ Y) f g).inv ▷ assoc X Y Z₂ ≫ (α_ _ _ _).hom ≫
          ((tensorIdLeft X Y f).inv ▷ ((𝟙 (X ⊗ Y) ⊗ₘ g) ≫ assoc X Y Z₂) ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ ((tensorIdLeft X Y g).inv ▷ assoc X Y Z₂ ≫ (assocNat (𝟙 X) (𝟙 Y) g).hom)) ≫
          (α_ _ _ _).inv ≫ (assocNat (𝟙 X) (𝟙 Y) f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ assoc X Y Z₀ ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom)) := by
        bicategory
    _ = (tensorLeftComp (X ⊗ Y) f g).inv ▷ assoc X Y Z₂ ≫ (α_ _ _ _).hom ≫
          ((𝟙 (X ⊗ Y) ⊗ₘ f) ◁ ((tensorIdLeft X Y g).inv ▷ assoc X Y Z₂ ≫ (assocNat (𝟙 X) (𝟙 Y) g).hom) ≫ (tensorIdLeft X Y f).inv ▷ (assoc X Y Z₁ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)))) ≫
          (α_ _ _ _).inv ≫ (assocNat (𝟙 X) (𝟙 Y) f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ assoc X Y Z₀ ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom)) := by
        rw [ex]
    _ = _ := by
        simp only [k16Gen, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
        bicategory

/-- `k16Gen_comp_inv` as an equation of isomorphisms. -/
theorem k16Gen_comp_iso (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    k16Gen X Y (f ≫ g) =
      whiskerLeftIso (assoc X Y Z₀)
          ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorLeftComp Y f g))).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (k16Gen X Y f) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 (X ⊗ Y) ⊗ₘ f) (k16Gen X Y g) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftComp (X ⊗ Y) f g) (assoc X Y Z₂) := by
  refine Iso.ext ((Iso.inv_eq_inv (k16Gen X Y (f ≫ g)) _).mp ?_)
  rw [k16Gen_comp_inv]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_symm_eq, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- S2 for `k16Gen` at a composite in its last slot, hom form. -/
theorem k16Gen_comp (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (k16Gen X Y (f ≫ g)).hom =
      assoc X Y Z₀ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).inv) ≫ (tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).inv) ≫
        (α_ _ _ _).inv ≫ (k16Gen X Y f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (k16Gen X Y g).hom ≫ (α_ _ _ _).inv ≫ (tensorLeftComp (X ⊗ Y) f g).hom ▷ assoc X Y Z₂ := by
  rw [k16Gen_comp_iso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_inv, Iso.refl_inv, Category.assoc]

end Cattrace.MonoidalBicategory
