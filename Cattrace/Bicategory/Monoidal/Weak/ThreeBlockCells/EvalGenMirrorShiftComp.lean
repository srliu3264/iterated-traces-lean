import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# The carrying cell `shiftCellMirror` at a composite `ℓ₁ ⊙ ℓ₂`

For the evaluation link's (I') cut (node `lem_three_block_openings_eval_link_post_structural`, rightB): et's `shiftCellMirror ℓ g` (`EvalGenShift`,
the slot block `a ⊙ (U ⊗ (U ⊗ g)) ⊙ (U ⊗ R)` carried past `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`) is functorial in `ℓ`: at `ℓ₁ ⊙ ℓ₂` it is `shiftCellMirror ℓ₁ g`
then `shiftCellMirror ℓ₂ g` with the tensorator `tensorLeftComp ℓ₁ ℓ₂ A` merging the two boxes behind (`shiftCell_comp_mirror`; statement rightB's,
verbatim). Proof: `shiftCellMirror` unfolded, `R`'s naturality and the interchange at the composite (`runitNat_comp_inv_mirror`,
`blockInterchange_comp_hom_mirror`), the tensorator `tensorLeftComp ℓ₁ ℓ₂ I` and the window `evalWindowMirror Y' Y g` cancelling in the middle, and two
exchanges of disjoint letters. G2 hand cb, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- S2 for the interchange cell at a composite block in the FIRST argument (the lower `k10Mirror` at `G`, the upper `k3Mirror` at `F`):
`blockInterchange (u ⊙ v) G = ((U_X ⊗ G) ◁ χ⁻¹_{u,v}) ; α⁻¹ ; (blockInterchange u G ▷ (v ⊗ U)) ; α ; ((u ⊗ U) ◁ blockInterchange v G) ;
α⁻¹ ; (χ_{u,v} ▷ (U_{X''} ⊗ G))`, `χ = tensorLeftComp`. This is the hom-component (over `MonoidalBicategoryWeak`) of the `Iso`
`Cattrace.MonoidalBicategory.blockInterchange_comp` of `Cattrace.Bicategory.Monoidal.SlotUnitForms` l. 271 (binder `[MonoidalBicategory B]`,
a cast-kit module the weak modules do not import; its proof is cast-free and is the one carried out here), hence the `_hom` suffix
(the maintainer's ruling of 2026-11-14 05:3xZ for the toolkit); the SECOND-argument fact, which has no `Iso`, is
`BlockInterchangeComp.blockInterchange_comp_right`. -/
theorem blockInterchange_comp_hom_mirror {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    (blockInterchange G (u ≫ v)).inv =
      (G ⊗ₘ 𝟙 X) ◁ (tensorLeftComp Y' u v).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange G u).inv ▷ (𝟙 Y' ⊗ₘ v) ≫ (α_ _ _ _).hom ≫
        (𝟙 Y ⊗ₘ u) ◁ (blockInterchange G v).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp Y u v).hom ▷ (G ⊗ₘ 𝟙 X'') := by
  have c1 : ∀ {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c),
      (tensorFun B).map₂ η ▷ (tensorFun B).map z =
        ((tensorFun B).mapComp x z).inv ≫ (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_right]; simp
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [blockInterchange, blockUnitMerge, unitBlockMerge, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [c1, c2, Category.assoc]
  rw [reassoc_of% ((tensorFun B).mapComp_assoc_right_hom (G ×ₘ 𝟙 X) (𝟙 Y' ×ₘ u) (𝟙 Y' ×ₘ v)),
    reassoc_of% ((tensorFun B).mapComp_assoc_left_hom (𝟙 Y ×ₘ u) (G ×ₘ 𝟙 X') (𝟙 Y' ×ₘ v)),
    reassoc_of% ((tensorFun B).mapComp_assoc_right_hom (𝟙 Y ×ₘ u) (𝟙 Y ×ₘ v) (G ×ₘ 𝟙 X''))]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- **`shiftCellMirror` at a composite**: the slot block passes `ℓ₁ ⊙ ℓ₂` by passing `ℓ₁`, then `ℓ₂`, the two boxes `ℓ₁ ⊗ U_A`, `ℓ₂ ⊗ U_A` merged
behind by `tensorLeftComp ℓ₁ ℓ₂ A`. -/
theorem shiftCell_comp_mirror {X' X Y' Y Z' Z A : B} (ℓ₁ : X ⊗ X' ⟶ Y ⊗ Y') (ℓ₂ : Y ⊗ Y' ⟶ Z ⊗ Z') (g : A ⟶ unitObj B) :
    shiftCellMirror (ℓ₁ ≫ ℓ₂) g =
      𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ ℓ₂ ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ shiftCellMirror ℓ₂ g ⊗≫
        (tensorLeftComp A ℓ₁ ℓ₂).hom ▷ (assocInv A Z Z' ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Z') ≫ (lunit Z ⊗ₘ 𝟙 Z')) ⊗≫ 𝟙 _ := by
  have hR := runitNat_comp_inv_mirror ℓ₁ ℓ₂
  have hB := blockInterchange_comp_hom_mirror ℓ₁ ℓ₂ g
  -- the interchange of `ℓ₁` with `g` and `R`'s naturality at `ℓ₂` act on disjoint letters, as do the merge `tensorLeftComp ℓ₁ ℓ₂ A`
  -- and the window at `(Z', Z)`
  have ex1 := whisker_exchange (blockInterchange g ℓ₁).inv (lunitNat ℓ₂).inv
  have ex2 := whisker_exchange (tensorLeftComp A ℓ₁ ℓ₂).hom (evalWindowMirror Z' Z g).hom
  simp only [shiftCellMirror]
  rw [hR, hB]
  calc _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((lunitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          ((g ⊗ₘ 𝟙 (X ⊗ X')) ≫ (𝟙 (unitObj B) ⊗ₘ ℓ₁)) ◁ (lunitNat ℓ₂).inv ⊗≫
          ((g ⊗ₘ 𝟙 (X ⊗ X')) ◁
            ((tensorLeftComp (unitObj B) ℓ₁ ℓ₂).hom ≫ (tensorLeftComp (unitObj B) ℓ₁ ℓ₂).inv)) ▷ lunit (Z ⊗ Z') ⊗≫
          (blockInterchange g ℓ₁).inv ▷ ((𝟙 (unitObj B) ⊗ₘ ℓ₂) ≫ lunit (Z ⊗ Z')) ⊗≫
          ((𝟙 A ⊗ₘ ℓ₁) ◁ (blockInterchange g ℓ₂).inv) ▷ lunit (Z ⊗ Z') ⊗≫
          (tensorLeftComp A ℓ₁ ℓ₂).hom ▷ ((g ⊗ₘ 𝟙 (Z ⊗ Z')) ≫ lunit (Z ⊗ Z')) ⊗≫
          (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂)) ◁ (evalWindowMirror Z' Z g).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((lunitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          (((g ⊗ₘ 𝟙 (X ⊗ X')) ≫ (𝟙 (unitObj B) ⊗ₘ ℓ₁)) ◁ (lunitNat ℓ₂).inv ≫
            (blockInterchange g ℓ₁).inv ▷ ((𝟙 (unitObj B) ⊗ₘ ℓ₂) ≫ lunit (Z ⊗ Z'))) ⊗≫
          ((𝟙 A ⊗ₘ ℓ₁) ◁ (blockInterchange g ℓ₂).inv) ▷ lunit (Z ⊗ Z') ⊗≫
          ((tensorLeftComp A ℓ₁ ℓ₂).hom ▷ ((g ⊗ₘ 𝟙 (Z ⊗ Z')) ≫ lunit (Z ⊗ Z')) ≫
            (𝟙 A ⊗ₘ (ℓ₁ ≫ ℓ₂)) ◁ (evalWindowMirror Z' Z g).hom) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((lunitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          ((blockInterchange g ℓ₁).inv ▷ (lunit (Y ⊗ Y') ≫ ℓ₂) ≫
            ((𝟙 A ⊗ₘ ℓ₁) ≫ (g ⊗ₘ 𝟙 (Y ⊗ Y'))) ◁ (lunitNat ℓ₂).inv) ⊗≫
          ((𝟙 A ⊗ₘ ℓ₁) ◁ (blockInterchange g ℓ₂).inv) ▷ lunit (Z ⊗ Z') ⊗≫
          (((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂)) ◁ (evalWindowMirror Z' Z g).hom ≫
            (tensorLeftComp A ℓ₁ ℓ₂).hom ▷ (assocInv A Z Z' ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Z') ≫ (lunit Z ⊗ₘ 𝟙 Z'))) ⊗≫ 𝟙 _ := by
        rw [ex1, ← ex2]
    _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ (ℓ₁ ≫ ℓ₂) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((lunitNat ℓ₁).inv ▷ ℓ₂) ⊗≫
          (blockInterchange g ℓ₁).inv ▷ (lunit (Y ⊗ Y') ≫ ℓ₂) ⊗≫
          (𝟙 A ⊗ₘ ℓ₁) ◁ (((evalWindowMirror Y' Y g).hom ≫ (evalWindowMirror Y' Y g).inv) ▷ ℓ₂) ⊗≫
          ((𝟙 A ⊗ₘ ℓ₁) ≫ (g ⊗ₘ 𝟙 (Y ⊗ Y'))) ◁ (lunitNat ℓ₂).inv ⊗≫
          ((𝟙 A ⊗ₘ ℓ₁) ◁ (blockInterchange g ℓ₂).inv) ▷ lunit (Z ⊗ Z') ⊗≫
          ((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂)) ◁ (evalWindowMirror Z' Z g).hom ⊗≫
          (tensorLeftComp A ℓ₁ ℓ₂).hom ▷ (assocInv A Z Z' ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Z') ≫ (lunit Z ⊗ₘ 𝟙 Z')) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        bicategory

/-- **`shiftCellMirror` at a triple composite**: `shiftCellMirror ℓ₁ g`, `shiftCellMirror ℓ₂ g`, `shiftCellMirror ℓ₃ g` in turn, the three boxes merged behind by
`tensorLeftComp₃ ℓ₁ ℓ₂ ℓ₃ A` (the shape of the bottom route's three shifts in `EvalLinkAssocIdentity`; `shiftCell_comp_mirror` twice). -/
theorem shiftCell_comp₃_mirror {X' X Y' Y Z' Z T' T A : B} (ℓ₁ : X ⊗ X' ⟶ Y ⊗ Y') (ℓ₂ : Y ⊗ Y' ⟶ Z ⊗ Z') (ℓ₃ : Z ⊗ Z' ⟶ T ⊗ T')
    (g : A ⟶ unitObj B) :
    shiftCellMirror (ℓ₁ ≫ ℓ₂ ≫ ℓ₃) g =
      𝟙 _ ⊗≫ shiftCellMirror ℓ₁ g ▷ (ℓ₂ ≫ ℓ₃) ⊗≫ (𝟙 A ⊗ₘ ℓ₁) ◁ (shiftCellMirror ℓ₂ g ▷ ℓ₃) ⊗≫
        ((𝟙 A ⊗ₘ ℓ₁) ≫ (𝟙 A ⊗ₘ ℓ₂)) ◁ shiftCellMirror ℓ₃ g ⊗≫
        (tensorLeftComp₃ A ℓ₁ ℓ₂ ℓ₃).hom ▷ (assocInv A T T' ≫ ((g ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 T') ≫ (lunit T ⊗ₘ 𝟙 T')) ⊗≫ 𝟙 _ := by
  rw [shiftCell_comp_mirror ℓ₁ (ℓ₂ ≫ ℓ₃), shiftCell_comp_mirror ℓ₂ ℓ₃]
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

end Cattrace.MonoidalBicategory
