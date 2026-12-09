import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp

/-!
# S2° toolkit (5): the associator cell at a composite in the THIRD slot, identities in the others

The slot-3 brick for `a` (the upper `k12Mirror dR dS G = (assocNat (𝟙 R') (𝟙 S) (𝟙 S' ⊗ₘ G))⁻¹ ≪≫ …`: after the slot
`𝟙 S' ⊗ₘ G` is split by the 2-cell naturality of `assocNat`, the cell at `(𝟙, 𝟙, f ≫ g)`), the mirror of `assocNat_comp_id_id_hom`
and the `a`-counterpart of `assocInvNat_id_id_comp`. Same method as `AssocSlotComp`: `StrongTrans.naturality_iso_comp_hom` at
`(assocEquiv B).hom` along the unit components `λ_ (𝟙 X)`, `λ_ (𝟙 Y)` → the raw form, then two clean constraint identities.
Generic over `MonoidalBicategoryStruct`. Registered in lean/.sandbox/G2/residue_design/BRICKS.md.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The source constraint of `a` at `(𝟙 X, 𝟙 Y, f) ≫ (𝟙 X, 𝟙 Y, g)` against `(𝟙 X, 𝟙 Y, f ≫ g)`: the identity slot `𝟙 X ⊗ₘ 𝟙 Y` is
split by `λ_ (𝟙 Y)` and `tensorLeftComp X (𝟙 Y) (𝟙 Y)` (the inverse of the merge in `assocSource_constraint_inv_id_id_comp`). -/
theorem assocSource_constraint_id_id_comp {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 (f ≫ g)) ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).hom ×ₘ 𝟙 (f ≫ g)) ≫
          ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).hom =
      (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).inv) ≫ (tensorLeftComp X (𝟙 Y) (𝟙 Y)).inv) ×ₘ 𝟙 (f ≫ g)) ≫
        ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).hom := by
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The target constraint of `a` at `(𝟙 X, 𝟙 Y, f) ≫ (𝟙 X, 𝟙 Y, g)`: `tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)` then
`tensorLeftComp Y f g` inside the slot. -/
theorem assocTarget_constraint_id_id_comp {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ f)) (𝟙 X ×ₘ (𝟙 Y ⊗ₘ g))).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (𝟙 Y ×ₘ g)).inv)) ≫
      (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 (f ≫ g))) =
    (tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom) := by
  simp only [tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `a_{(𝟙 X, 𝟙 Y, f ≫ g)}` as the pasting of `a_{(𝟙 X, 𝟙 Y, f)}`, `a_{(𝟙 X, 𝟙 Y, g)}`, raw constraints. -/
theorem assocNat_id_id_comp_raw {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (assocNat (𝟙 X) (𝟙 Y) (f ≫ g)).hom =
      ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).inv ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ 𝟙 (f ≫ g)) ≫
          (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (𝟙 X ×ₘ 𝟙 Y)).hom ×ₘ 𝟙 (f ≫ g)) ≫
            ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).hom) ▷ assoc X Y Z₂ ≫
        (α_ _ _ _).hom ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (assocNat (𝟙 X) (𝟙 Y) g).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X) (𝟙 Y) f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        assoc X Y Z₀ ◁ ((((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ f)) (𝟙 X ×ₘ (𝟙 Y ⊗ₘ g))).inv ≫
            (tensorFun B).map₂ (𝟙 (𝟙 X ≫ 𝟙 X) ×ₘ ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (𝟙 Y ×ₘ g)).inv)) ≫
          (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 (f ≫ g)))) := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (𝟙 X ×ₘ (𝟙 Y ×ₘ f)) (𝟙 X ×ₘ (𝟙 Y ×ₘ g))
    ((λ_ (𝟙 X)).prod ((λ_ (𝟙 Y)).prod (Iso.refl (f ≫ g))))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 X ×ₘ (𝟙 Y ×ₘ f)) (𝟙 X ×ₘ (𝟙 Y ×ₘ g))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  exact h

/-- S2° for the associator cell at a composite in the THIRD slot, identities in the others (the upper `k12Mirror` at the box `G`
after the slot `𝟙 S' ⊗ₘ G` is split; the `a`-counterpart of `assocInvNat_id_id_comp`): `a_{(𝟙 X, 𝟙 Y, f ≫ g)}` as the pasting of the
cells at `f` and `g` with the identity-slot split (`λ_ (𝟙 Y)`, `tensorLeftComp X (𝟙 Y) (𝟙 Y)`) on the source side and
`tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)`, `tensorLeftComp Y f g` on the target side (`StrongTrans.naturality_comp` of `a` transported along
the unit components; constraints by `assocSource_constraint_id_id_comp`, `assocTarget_constraint_id_id_comp`). -/
theorem assocNat_id_id_comp {X Y Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (assocNat (𝟙 X) (𝟙 Y) (f ≫ g)).hom =
      ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ (𝟙 Y)).inv) ≫ (tensorLeftComp X (𝟙 Y) (𝟙 Y)).inv) ×ₘ 𝟙 (f ≫ g)) ≫
          ((tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ f) ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g)).hom) ▷ assoc X Y Z₂ ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (assocNat (𝟙 X) (𝟙 Y) g).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X) (𝟙 Y) f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫
        assoc X Y Z₀ ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom)) := by
  rw [assocNat_id_id_comp_raw, assocSource_constraint_id_id_comp, assocTarget_constraint_id_id_comp]

end Cattrace.MonoidalBicategory
