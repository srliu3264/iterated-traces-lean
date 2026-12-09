import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# S2° toolkit (upper): `tensorIdRight` at a composite box, the block-unit merge at a composite block (first argument), `k6Gen` at a composite and natural in its block

Section 1 (`[MonoidalBicategoryStruct B]`): the mirror of `TensorIdLeftComp` — `tensorIdRight s X Y : s ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y) ≅ s ⊗ₘ 𝟙 (X ⊗ Y)` at a composite box
`f ≫ g`, read through the constraint `χ⁻¹_{(f, U_Y⊗U_X),(g, U_Y⊗U_X)} ; ⊗.map₂ (𝟙 ×ₘ (tensorRightComp U_Y U_Y X ; ⊗.map₂ (λ_{U_Y}, 𝟙)))` with which the slot-1 brick
`assocInvNat_comp_id_id` (`AssocInvSlotCompFirst`) ends, is the pasting of `tensorIdRight g Y X` and `tensorIdRight f Y X` with the tensorator
`tensorRightComp f g (Y ⊗ X)` (`tensorIdRight_comp_tensorRightComp`, an equation of `Iso`s; `_hom`, `_inv` its components); its content is the unit square
`tensorLeftComp_id_id_mapId Y X` of `TensorIdLeftComp`, which is its own mirror (symmetric in the two factors) and is cited, not re-proved.
Section 2 (`[MonoidalBicategoryWeak B]`): the mirrors of `SlotCellsComp2` (`unitBlockMerge_comp_right`, `k16Gen_comp_inv`, `k16Gen_comp_iso`, `k16Gen_comp`) and of `SlotCellsComp3`'s
`k16Gen_natural` (G2 hand rightB), declaration by declaration under the dictionary (tensor factors reversed, `a ↔ a•`, `unitBlockMerge f g ↦ blockUnitMerge g f`,
`tensorLeftComp X a b ↦ tensorRightComp a b X`, `tensorIdCompLeft ↦ tensorIdCompRight`, `k16Gen X Y E ↦ k6Gen E Y X`, `tensorIdLeft X Y s ↦ tensorIdRight s Y X`,
`assocNat_id_id_comp ↦ assocInvNat_comp_id_id`, `tensorIdLeft_comp_tensorLeftComp_inv ↦ tensorIdRight_comp_tensorRightComp_inv`, `assocNat_natural₃_weak f g ψ ↦
assocInvNat_natural₁ ψ g f`, `tensorIdLeft_natural_weak X Y η ↦ tensorIdRight_natural η Y X`), binders KEPT as the lower's (su's `k16GenLeft` precedent), so every
dictionary entry is the plain rename. `blockUnitMerge (g₁ ⊙ g₂) f` is the merge at `g₂` beside `g₁ ⊗ U_X` followed by `tensorIdCompRight f g₁ g₂`, the block split
in front by `tensorRightComp g₁ g₂ X` — the tensorIdCompRight form, beside the landed interchange form `blockUnitMerge_comp_left` (`BlockUnitMergeCompLeft`, hb).
`k6Gen E Y X`, the naturality of `a•` at `(E, U_Y, U_X)` with `U_Y ⊗ U_X` normalised, at a composite `f ⊙ g` in its block (`k6Gen_comp`, with `_inv`/`_iso`
forms) and natural in `E` (`k6Gen_natural`). Needed by the upper evaluation link (`EvalLinkEvalSlotMirror`: `evalSlotMirror_natural`, `evalSlotMirror_comp`).
Pure `⊗`-pseudofunctor coherence; binder `MonoidalBicategoryWeak`. Registry: `lean/.sandbox/G2/residue_design/BRICKS.md`. G1 hand ED (text protocol for G2), 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **`tensorIdRight` at a composite box** (mirror of `tensorIdLeft_comp_tensorLeftComp`, `TensorIdLeftComp.lean` l. 46; binders as the lower's).
The constraint `unitComp°` (with which `assocInvNat_comp_id_id` ends: `χ⁻¹_{(f, U_Y⊗U_X),(g, U_Y⊗U_X)}`, then `tensorRightComp U_Y U_Y X ; ⊗.map₂ (λ_{U_Y}, 𝟙)`
in the second slot) followed by `tensorIdRight (f ≫ g) Y X` is `tensorIdRight g Y X` under `f ⊗ (U_Y ⊗ U_X)`, then `tensorIdRight f Y X` over
`g ⊗ U_{Y⊗X}`, then the tensorator `tensorRightComp f g (Y ⊗ X)`. By the naturality of the tensorator of `⊗` in either slot and the unit square
`tensorLeftComp_id_id_mapId Y X`, componentwise (`Prod.ext`). -/
theorem tensorIdRight_comp_tensorRightComp (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 X))).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ g)) (tensorRightComp (𝟙 Y) (𝟙 Y) X ≪≫ (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Y)) (Iso.refl (𝟙 X))))) ≪≫ tensorIdRight (f ≫ g) Y X =
      whiskerLeftIso (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (tensorIdRight g Y X) ≪≫ whiskerRightIso (tensorIdRight f Y X) (g ⊗ₘ 𝟙 (Y ⊗ X)) ≪≫ tensorRightComp f g (Y ⊗ X) := by
  ext
  simp only [tensorIdRight, tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, (tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext (by simp) ?_
  first
    | exact tensorLeftComp_id_id_mapId Y X
    | simpa using tensorLeftComp_id_id_mapId Y X

/-- The `hom` component of `tensorIdRight_comp_tensorRightComp`, in the form the slot-1 brick produces (mirror of `tensorIdLeft_comp_tensorLeftComp_hom`, l. 66). -/
theorem tensorIdRight_comp_tensorRightComp_hom (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 X))).inv ≫ (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorRightComp (𝟙 Y) (𝟙 Y) X).hom ≫ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 (𝟙 X)))) ≫ (tensorIdRight (f ≫ g) Y X).hom =
      (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (tensorIdRight g Y X).hom ≫ (tensorIdRight f Y X).hom ▷ (g ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (tensorRightComp f g (Y ⊗ X)).hom := by
  have h := congrArg Iso.hom (tensorIdRight_comp_tensorRightComp X Y f g)
  simpa only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] using h

/-- The `inv` component of `tensorIdRight_comp_tensorRightComp` (mirror of `tensorIdLeft_comp_tensorLeftComp_inv`, l. 81): `tensorIdRight (f ≫ g) Y X⁻¹`
followed by the inverse constraint (`⊗.map₂ (𝟙, (λ⁻¹_{U_Y}, 𝟙))`, `tensorRightComp⁻¹` in the second slot, then `χ_{(f,U_Y⊗U_X),(g,U_Y⊗U_X)}`) is the tensorator
`tensorRightComp f g (Y ⊗ X)` inverted, then `tensorIdRight f Y X⁻¹` over `g ⊗ U_{Y⊗X}`, then `tensorIdRight g Y X⁻¹` under `f ⊗ (U_Y ⊗ U_X)`. -/
theorem tensorIdRight_comp_tensorRightComp_inv (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (tensorIdRight (f ≫ g) Y X).inv ≫ (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (𝟙 Y) (𝟙 Y) X).inv)) ≫ ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 X))).hom =
      (tensorRightComp f g (Y ⊗ X)).inv ≫ (tensorIdRight f Y X).inv ▷ (g ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (tensorIdRight g Y X).inv := by
  have h := congrArg Iso.inv (tensorIdRight_comp_tensorRightComp X Y f g)
  simpa only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc] using h

end Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2 for the block-unit merge at a composite block in the FIRST argument, tensorIdCompRight form (mirror of `unitBlockMerge_comp_right`,
`SlotCellsComp2.lean` l. 27): `blockUnitMerge (g₁ ⊙ g₂) f = (χ⁻¹_{g₁,g₂} ▷ (U_{Y'} ⊗ f)) ; α ; ((g₁ ⊗ U_X) ◁ blockUnitMerge g₂ f) ; tensorIdCompRight f g₁ g₂`,
`χ = tensorRightComp − − X`. The landed `blockUnitMerge_comp_left` (`BlockUnitMergeCompLeft`) is the INTERCHANGE form of the same composite. -/
theorem blockUnitMerge_comp_left_tensorIdCompRight {X X' Y Y₁ Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    (blockUnitMerge (g₁ ≫ g₂) f).hom =
      (tensorRightComp g₁ g₂ X).inv ▷ (𝟙 Y' ⊗ₘ f) ≫ (α_ _ _ _).hom ≫ (g₁ ⊗ₘ 𝟙 X) ◁ (blockUnitMerge g₂ f).hom ≫ (tensorIdCompRight f g₁ g₂).hom := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c), (tensorFun B).map₂ η ▷ (tensorFun B).map z = ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z), (tensorFun B).map x ◁ (tensorFun B).map₂ η = ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [blockUnitMerge, tensorIdCompRight, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  have h := (tensorFun B).mapComp_assoc_left_inv (g₁ ×ₘ 𝟙 X) (g₂ ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)
  have h' : (α_ _ _ _).hom ≫ (tensorFun B).map (g₁ ×ₘ 𝟙 X) ◁ ((tensorFun B).mapComp (g₂ ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).inv ≫ ((tensorFun B).mapComp (g₁ ×ₘ 𝟙 X) ((g₂ ×ₘ 𝟙 X) ≫ (𝟙 Y' ×ₘ f))).inv = (((tensorFun B).mapComp (g₁ ×ₘ 𝟙 X) (g₂ ×ₘ 𝟙 X)).inv ▷ (tensorFun B).map (𝟙 Y' ×ₘ f) ≫ ((tensorFun B).mapComp ((g₁ ×ₘ 𝟙 X) ≫ (g₂ ×ₘ 𝟙 X)) (𝟙 Y' ×ₘ f)).inv) ≫ (tensorFun B).map₂ (α_ (g₁ ×ₘ 𝟙 X) (g₂ ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).hom := by
    rw [h]
    simp only [Category.assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id]
  rw [reassoc_of% h']
  simp only [hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- S2 for `k6Gen` at a composite in its block, inverse form (mirror of `k16Gen_comp_inv`, `SlotCellsComp2.lean` l. 61; binders as the lower's):
`k6Gen (f ⊙ g) Y X⁻¹` is the split `tensorRightComp f g (Y ⊗ X)⁻¹`, `k6Gen g Y X⁻¹` beside `f ⊗ U_{Y⊗X}`, `k6Gen f Y X⁻¹`, and the merges
`tensorRightComp − − X`, `tensorRightComp − − Y ⊗ U_X` behind `a•` (from `assocInvNat_comp_id_id` and `tensorIdRight_comp_tensorRightComp_inv`). -/
theorem k6Gen_comp_inv (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (k6Gen (f ≫ g) Y X).inv =
      (tensorRightComp f g (Y ⊗ X)).inv ▷ assocInv Z₂ Y X ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (k6Gen g Y X).inv ≫ (α_ _ _ _).inv ≫ (k6Gen f Y X).inv ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ assocInv Z₀ Y X ◁ ((tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) X).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g Y).hom ×ₘ 𝟙 (𝟙 X))) := by
  have key := tensorIdRight_comp_tensorRightComp_inv X Y f g
  have ex := whisker_exchange (tensorIdRight f Y X).inv ((tensorIdRight g Y X).inv ▷ assocInv Z₂ Y X ≫ (assocInvNat g (𝟙 Y) (𝟙 X)).hom)
  calc _ = ((tensorIdRight (f ≫ g) Y X).inv ≫ ((tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ ((tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (𝟙 Y) (𝟙 Y) X).inv)) ≫ ((tensorFun B).mapComp (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 X))).hom)) ▷ assocInv Z₂ Y X ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat g (𝟙 Y) (𝟙 X)).hom ≫ (α_ _ _ _).inv ≫ (assocInvNat f (𝟙 Y) (𝟙 X)).hom ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ assocInv Z₀ Y X ◁ ((tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) X).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g Y).hom ×ₘ 𝟙 (𝟙 X))) := by
        simp only [k6Gen, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
        rw [assocInvNat_comp_id_id]
        simp only [comp_whiskerRight, Category.assoc]
    _ = ((tensorRightComp f g (Y ⊗ X)).inv ≫ (tensorIdRight f Y X).inv ▷ (g ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (tensorIdRight g Y X).inv) ▷ assocInv Z₂ Y X ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat g (𝟙 Y) (𝟙 X)).hom ≫ (α_ _ _ _).inv ≫ (assocInvNat f (𝟙 Y) (𝟙 X)).hom ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ assocInv Z₀ Y X ◁ ((tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) X).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g Y).hom ×ₘ 𝟙 (𝟙 X))) := by
        rw [← Category.assoc, key]
        simp only [Category.assoc]
    _ = (tensorRightComp f g (Y ⊗ X)).inv ▷ assocInv Z₂ Y X ≫ (α_ _ _ _).hom ≫ ((tensorIdRight f Y X).inv ▷ ((g ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assocInv Z₂ Y X) ≫ (f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ ((tensorIdRight g Y X).inv ▷ assocInv Z₂ Y X ≫ (assocInvNat g (𝟙 Y) (𝟙 X)).hom)) ≫ (α_ _ _ _).inv ≫ (assocInvNat f (𝟙 Y) (𝟙 X)).hom ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ assocInv Z₀ Y X ◁ ((tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) X).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g Y).hom ×ₘ 𝟙 (𝟙 X))) := by
        bicategory
    _ = (tensorRightComp f g (Y ⊗ X)).inv ▷ assocInv Z₂ Y X ≫ (α_ _ _ _).hom ≫ ((f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((tensorIdRight g Y X).inv ▷ assocInv Z₂ Y X ≫ (assocInvNat g (𝟙 Y) (𝟙 X)).hom) ≫ (tensorIdRight f Y X).inv ▷ (assocInv Z₁ Y X ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ≫ (α_ _ _ _).inv ≫ (assocInvNat f (𝟙 Y) (𝟙 X)).hom ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ assocInv Z₀ Y X ◁ ((tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) X).hom ≫ (tensorFun B).map₂ ((tensorRightComp f g Y).hom ×ₘ 𝟙 (𝟙 X))) := by
        rw [ex]
    _ = _ := by
        simp only [k6Gen, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
        bicategory

/-- `k6Gen_comp_inv` as an equation of isomorphisms (mirror of `k16Gen_comp_iso`, l. 89). -/
theorem k6Gen_comp_iso (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    k6Gen (f ≫ g) Y X =
      whiskerLeftIso (assocInv Z₀ Y X) (tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) X ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp f g Y) (Iso.refl (𝟙 X)))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (k6Gen f Y X) ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 (Y ⊗ X)) (k6Gen g Y X) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorRightComp f g (Y ⊗ X)) (assocInv Z₂ Y X) := by
  refine Iso.ext ((Iso.inv_eq_inv (k6Gen (f ≫ g) Y X) _).mp ?_)
  rw [k6Gen_comp_inv]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- S2 for `k6Gen` at a composite in its block, hom form (mirror of `k16Gen_comp`, l. 102). -/
theorem k6Gen_comp (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (k6Gen (f ≫ g) Y X).hom =
      assocInv Z₀ Y X ◁ ((tensorFun B).map₂ ((tensorRightComp f g Y).inv ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 Y) (g ⊗ₘ 𝟙 Y) X).inv) ≫ (α_ _ _ _).inv ≫ (k6Gen f Y X).hom ▷ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (k6Gen g Y X).hom ≫ (α_ _ _ _).inv ≫ (tensorRightComp f g (Y ⊗ X)).hom ▷ assocInv Z₂ Y X := by
  rw [k6Gen_comp_iso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]

/-- PROVED by G2 hand et (EvalGenMirror, set7m, 2026-11-15; hand-over text `for_ED_k6Gen_natural.lean` md5 56a68778), pasted verbatim —
the mirror of `k16Gen_natural` (`SlotCellsComp3.lean` l. 120), binders as the lower's. et's docstring: `k6Gen X Y E` is natural in `E`: `(a ◁ (U_X ⊗ (U_Y ⊗ ψ))) ; k6Gen X Y E' = k6Gen X Y E ; ((U_{X⊗Y} ⊗ ψ) ▷ a)`. -/
theorem k6Gen_natural (X Y : B) {V V' : B} {E E' : V ⟶ V'} (ψ : E ⟶ E') :
    assocInv V Y X ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 X)) ≫ (k6Gen E' Y X).hom =
      (k6Gen E Y X).hom ≫ (tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (Y ⊗ X))) ▷ assocInv V' Y X := by
  have e1 := assocInvNat_natural₁ ψ (𝟙 Y) (𝟙 X)
  have e2 := tensorIdRight_natural ψ Y X
  have e1' : assocInv V Y X ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 X)) ≫
      (assocInvNat E' (𝟙 Y) (𝟙 X)).inv =
      (assocInvNat E (𝟙 Y) (𝟙 X)).inv ≫ (tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 Y ⊗ₘ 𝟙 X)) ▷ assocInv V' Y X := by
    rw [Iso.comp_inv_eq, Category.assoc, e1, Iso.inv_hom_id_assoc]
  simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← Category.assoc, e1', Category.assoc, ← comp_whiskerRight, e2, comp_whiskerRight, Category.assoc]

end Cattrace.MonoidalBicategory
