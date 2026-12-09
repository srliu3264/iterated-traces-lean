import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# S2° toolkit (upper): the unit constraint `tensorIdLeft X Y` at a composite 1-cell

`tensorIdLeft X Y s : (𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s ≅ 𝟙 (X ⊗ Y) ⊗ₘ s` (`Struct`) compares the box `s` under the two unit 1-cells with the
box under the unit of `X ⊗ Y`. At a composite box `f ≫ g`, read through the constraint
`unitComp = χ⁻¹_{(U_X⊗U_Y, f),(U_X⊗U_Y, g)} ; ⊗.map₂ ((tensorLeftComp X U_Y U_Y ; ⊗.map₂ (𝟙, λ_{U_Y})) ×ₘ 𝟙)` with which the
slot-3 bricks `assocInvNat_id_id_comp` (`AssocSlotComp`) and `assocNat_id_id_comp` (`AssocSlotComp2`) end, it is the pasting of
`tensorIdLeft X Y g` and `tensorIdLeft X Y f` with the tensorator `tensorLeftComp (X ⊗ Y) f g` of the slot `U_{X⊗Y} ⊗ (−)`
(`tensorIdLeft_comp_tensorLeftComp`, an equation of `Iso`s; `_hom`, `_inv` its components). Its content is the unit square
`tensorLeftComp_id_id_mapId`: the constraint `(U_X ⊗ U_Y) ⊙ (U_X ⊗ U_Y) ≅ U_X ⊗ U_Y` of `tensorLeftComp` followed by
`ι_{X,Y} : U_X ⊗ U_Y ≅ U_{X⊗Y}` is `ι` on either factor and the unitor of `⊙` — the right-unitor axiom of the pseudofunctor
`tensorLeft X` (Mathlib's `Pseudofunctor.map₂_right_unitor`) with `unitors_equal`. The same fact for the slot of `tensorIdLeft`
written with the constraint `χ_{(U,U),(U,U)} ; ⊗.map₂ (λ⁻¹, λ⁻¹)` is `SinkCarry.tensorIdLeft_trans_tensorLeftComp` of the cast-kit
module `SlotUnitForms/SinkCarry` (binder `[MonoidalBicategory B]`, not imported here); the form here is the one the bricks
produce. Binder `[MonoidalBicategoryStruct B]`; every cell genuine, no cast. Registry: `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The unit square of `⊗` at `(X, Y)`: the constraint `(U_X ⊗ U_Y) ⊙ (U_X ⊗ U_Y) ⟶ U_X ⊗ U_Y` given by the tensorator
`χ⁻¹_{(U_X,U_Y),(U_X,U_Y)}` and `ρ_{U_X} ⊗ ρ_{U_Y}` (the `simp` normal form of `tensorLeftComp X U_Y U_Y ; ⊗.map₂ (𝟙, λ_{U_Y})`,
with `unitors_equal`) is `ι_{X,Y}` whiskered under `U_X ⊗ U_Y` and the right unitor of `⊙`: the right-unitor axiom
`Pseudofunctor.map₂_right_unitor` of `⊗` at `(U_X, U_Y)`. -/
theorem tensorLeftComp_id_id_mapId (X Y : B) :
    ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).inv ≫ (tensorFun B).map₂ ((ρ_ (𝟙 X)).hom ×ₘ (ρ_ (𝟙 Y)).hom) =
      (𝟙 X ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X, Y)).hom ≫ (ρ_ (𝟙 X ⊗ₘ 𝟙 Y)).hom := by
  have h := (tensorFun B).map₂_right_unitor (𝟙 X ×ₘ 𝟙 Y)
  rw [← Iso.inv_comp_eq] at h
  exact h

/-- **`tensorIdLeft` at a composite box.** The constraint `unitComp` (with which `assocInvNat_id_id_comp`, `assocNat_id_id_comp`
end: `χ⁻¹_{(U_X⊗U_Y,f),(U_X⊗U_Y,g)}`, then `tensorLeftComp X U_Y U_Y ; ⊗.map₂ (𝟙, λ_{U_Y})` in the first slot) followed by
`tensorIdLeft X Y (f ≫ g)` is `tensorIdLeft X Y g` under `(U_X ⊗ U_Y) ⊗ f`, then `tensorIdLeft X Y f` over `U_{X⊗Y} ⊗ g`,
then the tensorator `tensorLeftComp (X ⊗ Y) f g`. By the naturality of the tensorator of `⊗` in either slot
(Mathlib's `map₂_whiskerRight_comp_mapComp_inv`, `whiskerLeft_map₂_comp_mapComp_inv`) and the unit square
`tensorLeftComp_id_id_mapId`, componentwise (`Prod.ext`). -/
theorem tensorIdLeft_comp_tensorLeftComp (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).symm ≪≫
        (tensorFun B).map₂Iso
          (Iso.prod (tensorLeftComp X (𝟙 Y) (𝟙 Y) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (λ_ (𝟙 Y))))
            (Iso.refl (f ≫ g))) ≪≫
        tensorIdLeft X Y (f ≫ g) =
      whiskerLeftIso ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) (tensorIdLeft X Y g) ≪≫
        whiskerRightIso (tensorIdLeft X Y f) (𝟙 (X ⊗ Y) ⊗ₘ g) ≪≫ tensorLeftComp (X ⊗ Y) f g := by
  ext
  simp only [tensorIdLeft, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, (tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ (by simp)
  first
    | exact tensorLeftComp_id_id_mapId X Y
    | simpa using tensorLeftComp_id_id_mapId X Y

/-- The `hom` component of `tensorIdLeft_comp_tensorLeftComp`, in the form the slot-3 bricks produce. -/
theorem tensorIdLeft_comp_tensorLeftComp_hom (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).inv ≫
        (tensorFun B).map₂ (((tensorLeftComp X (𝟙 Y) (𝟙 Y)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).hom)) ×ₘ
          𝟙 (f ≫ g)) ≫
        (tensorIdLeft X Y (f ≫ g)).hom =
      ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (tensorIdLeft X Y g).hom ≫ (tensorIdLeft X Y f).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ g) ≫
        (tensorLeftComp (X ⊗ Y) f g).hom := by
  have h := congrArg Iso.hom (tensorIdLeft_comp_tensorLeftComp X Y f g)
  simpa only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] using h

/-- The `inv` component of `tensorIdLeft_comp_tensorLeftComp`: `tensorIdLeft X Y (f ≫ g)⁻¹` followed by the inverse constraint
(`⊗.map₂ (𝟙, λ⁻¹_{U_Y})`, `tensorLeftComp⁻¹` in the first slot, then `χ_{(U_X⊗U_Y,f),(U_X⊗U_Y,g)}`) is the tensorator
`tensorLeftComp (X ⊗ Y) f g` inverted, then `tensorIdLeft X Y f⁻¹` over `U_{X⊗Y} ⊗ g`, then `tensorIdLeft X Y g⁻¹` under
`(U_X ⊗ U_Y) ⊗ f`. -/
theorem tensorIdLeft_comp_tensorLeftComp_inv (X Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (tensorIdLeft X Y (f ≫ g)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).inv) ≫ (tensorLeftComp X (𝟙 Y) (𝟙 Y)).inv) ×ₘ
          𝟙 (f ≫ g)) ≫
        ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).hom =
      (tensorLeftComp (X ⊗ Y) f g).inv ≫ (tensorIdLeft X Y f).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ g) ≫
        ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (tensorIdLeft X Y g).inv := by
  have h := congrArg Iso.inv (tensorIdLeft_comp_tensorLeftComp X Y f g)
  simpa only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc] using h

end Cattrace.MonoidalBicategory
