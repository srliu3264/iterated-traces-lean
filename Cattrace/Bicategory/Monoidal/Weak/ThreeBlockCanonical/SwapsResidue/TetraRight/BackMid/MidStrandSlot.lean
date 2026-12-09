import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The right tetrahedron T2 of (Σ), region B2: the mid-strand cell under `− ⊗ U_Y` (generic part)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/BackMid/MidStrandSlot` of `tetraRight_back_mid` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

The normal form carries `tetraRightMidStrand` under `− ⊗ U_Y`; on the left side its three cells arrive one by one: `chiSimp` under `− ⊗ U_Y`
(inside `rebracketPostA`), the counit `cancelInner` (inside `rebracketPostB`) and `pentagonCell Z' Z X' Bx` under `− ⊗ U_Y` (the last cells of
`swapsResidueLinkRightMid`), each between its own tensorators. For a pseudofunctor `F`:

* `pseudofunctor_mid_strand`: if `MS = ℓ ◁ χ ; ε' ▷ R ; P ▷ ξ₅` (structural isomorphisms written out, `hMS`), then the image of `MS` between
  the constraints of `F` is the image of `χ` split into its five letters, the image of `ε'` between the constraints, and the image of `P`
  between the constraints, in this order.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Generic

variable {C D : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D]

/-- The image under a pseudofunctor `F` of a cell `MS : ℓ ≫ c ≅ ζ₁ ≫ ζ₂ ≫ ξ₅` composed of `χ : c ≅ ξ₁ ≫ ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅` behind `ℓ`, a counit
`ε' : ℓ ≫ ξ₁ ≅ 𝟙` and `Pc : ξ₂ ≫ ξ₃ ≫ ξ₄ ≅ ζ₁ ≫ ζ₂` in front of `ξ₅` (`hMS`), between the constraints of `F`. -/
theorem pseudofunctor_mid_strand (F : Pseudofunctor C D) {A₀ A₁ A₂ A₃ A₄ A₅ A₆ : C}
    {ℓ : A₀ ⟶ A₁} {c : A₁ ⟶ A₅} {ξ₁ : A₁ ⟶ A₀} {ξ₂ : A₀ ⟶ A₂} {ξ₃ : A₂ ⟶ A₃} {ξ₄ : A₃ ⟶ A₄} {ξ₅ : A₄ ⟶ A₅} {ζ₁ : A₀ ⟶ A₆}
    {ζ₂ : A₆ ⟶ A₄} (χ : c ≅ ξ₁ ≫ ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅) (ε' : ℓ ≫ ξ₁ ≅ 𝟙 A₀) (Pc : ξ₂ ≫ ξ₃ ≫ ξ₄ ≅ ζ₁ ≫ ζ₂)
    (MS : ℓ ≫ c ≅ ζ₁ ≫ ζ₂ ≫ ξ₅)
    (hMS : MS.hom = ℓ ◁ χ.hom ≫ (α_ ℓ ξ₁ (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)).inv ≫ ε'.hom ▷ (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅) ≫
      (λ_ (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)).hom ≫ ξ₂ ◁ (α_ ξ₃ ξ₄ ξ₅).inv ≫ (α_ ξ₂ (ξ₃ ≫ ξ₄) ξ₅).inv ≫ Pc.hom ▷ ξ₅ ≫ (α_ ζ₁ ζ₂ ξ₅).hom) :
    (F.mapComp ℓ c).inv ≫ F.map₂ MS.hom ≫ (F.mapComp ζ₁ (ζ₂ ≫ ξ₅)).hom ≫ F.map ζ₁ ◁ (F.mapComp ζ₂ ξ₅).hom =
      F.map ℓ ◁ F.map₂ χ.hom ≫ F.map ℓ ◁ (F.mapComp ξ₁ (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)).hom ≫ (α_ _ _ _).inv ≫
        ((F.mapComp ℓ ξ₁).inv ≫ F.map₂ ε'.hom ≫ (F.mapId A₀).hom) ▷ F.map (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅) ≫ (λ_ _).hom ≫
        (F.mapComp ξ₂ (ξ₃ ≫ ξ₄ ≫ ξ₅)).hom ≫
        F.map ξ₂ ◁ ((F.mapComp ξ₃ (ξ₄ ≫ ξ₅)).hom ≫ F.map ξ₃ ◁ (F.mapComp ξ₄ ξ₅).hom ≫ (α_ _ _ _).inv ≫
          (F.mapComp ξ₃ ξ₄).inv ▷ F.map ξ₅) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp ξ₂ (ξ₃ ≫ ξ₄)).inv ≫ F.map₂ Pc.hom ≫ (F.mapComp ζ₁ ζ₂).hom) ▷ F.map ξ₅ ≫ (α_ _ _ _).hom := by
  have hA1 := F.mapComp_assoc_right_hom ℓ ξ₁ (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)
  have hA1' : F.map₂ (α_ ℓ ξ₁ (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)).inv ≫ (F.mapComp (ℓ ≫ ξ₁) (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)).hom =
      (F.mapComp ℓ (ξ₁ ≫ ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)).hom ≫ F.map ℓ ◁ (F.mapComp ξ₁ (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅)).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp ℓ ξ₁).inv ▷ F.map (ξ₂ ≫ ξ₃ ≫ ξ₄ ≫ ξ₅) := by
    rw [reassoc_of% hA1, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]
  have hA2 := F.mapComp_assoc_right_hom ξ₂ (ξ₃ ≫ ξ₄) ξ₅
  have hA2' : F.map₂ (α_ ξ₂ (ξ₃ ≫ ξ₄) ξ₅).inv ≫ (F.mapComp (ξ₂ ≫ ξ₃ ≫ ξ₄) ξ₅).hom =
      (F.mapComp ξ₂ ((ξ₃ ≫ ξ₄) ≫ ξ₅)).hom ≫ F.map ξ₂ ◁ (F.mapComp (ξ₃ ≫ ξ₄) ξ₅).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp ξ₂ (ξ₃ ≫ ξ₄)).inv ▷ F.map ξ₅ := by
    rw [reassoc_of% hA2, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]
  have hA3 := F.mapComp_assoc_right_hom ξ₃ ξ₄ ξ₅
  have hA3' : F.map₂ (α_ ξ₃ ξ₄ ξ₅).inv ≫ (F.mapComp (ξ₃ ≫ ξ₄) ξ₅).hom =
      (F.mapComp ξ₃ (ξ₄ ≫ ξ₅)).hom ≫ F.map ξ₃ ◁ (F.mapComp ξ₄ ξ₅).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp ξ₃ ξ₄).inv ▷ F.map ξ₅ := by
    rw [reassoc_of% hA3, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]
  have hA3'' := congrArg (fun t => F.map ξ₂ ◁ t) hA3'
  simp only [Bicategory.whiskerLeft_comp] at hA3''
  have hB := F.mapComp_assoc_left_hom ζ₁ ζ₂ ξ₅
  have hB' : F.map₂ (α_ ζ₁ ζ₂ ξ₅).hom ≫ (F.mapComp ζ₁ (ζ₂ ≫ ξ₅)).hom ≫ F.map ζ₁ ◁ (F.mapComp ζ₂ ξ₅).hom =
      (F.mapComp (ζ₁ ≫ ζ₂) ξ₅).hom ≫ (F.mapComp ζ₁ ζ₂).hom ▷ F.map ξ₅ ≫ (α_ _ _ _).hom := by
    rw [reassoc_of% hB, Iso.inv_hom_id, Category.comp_id]
  rw [hMS]
  simp only [PrelaxFunctor.map₂_comp]
  rw [F.map₂_whisker_left ℓ χ.hom, F.map₂_whisker_right ε'.hom, Pseudofunctor.map₂_left_unitor,
    F.map₂_whisker_left ξ₂ (α_ ξ₃ ξ₄ ξ₅).inv, F.map₂_whisker_right Pc.hom ξ₅]
  simp only [Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hA1', Iso.inv_hom_id_assoc, reassoc_of% hA2', Iso.inv_hom_id_assoc, hB', Iso.inv_hom_id_assoc,
    reassoc_of% hA3'']

end Generic

end Cattrace.MonoidalBicategory
