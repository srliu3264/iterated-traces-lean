import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The cells of `κ` against an INNER source passenger: the generic facts (no datum)

Two cells and nine theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand PS2, successor of hands PK and PS, 2026-12-02). The
two merges and `passMerge₁₂_inv` are typed over `MonoidalBicategoryStruct`; the other eight theorems are typed over and bound to
`MonoidalBicategoryWeak`. No datum: letters `f`, `g`, `g₁`, `g₂`, `u`, `v` are arbitrary 1-cells.

For the square `KappaPassInnerSrc` of `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.SourceFrame`: the passenger `f` comes from the left and
joins the box `g`, under
the whiskerings that the box letter carries on its way to the left (the words in front of the cells 10 to 13 of `κ`), and under those of
the source letter that gives the passenger up.

* `passMerge₁₀ f g V W : ((f ⊗ U_V) ⊗ U_W) ⊙ ((g ⊗ U_V) ⊗ U_W) ≅ ((f ⊙ g) ⊗ U_V) ⊗ U_W`; `passMerge₁₂ f g A' A W`: the same under
  `((− ⊗ U_{A'}) ⊗ U_A) ⊗ U_W`; `passMerge₁₂_inv`: its inverse, the three tensorators apart.
* `k9Gen_comp_pass`, `k10Gen_comp_pass`, `k11Gen_comp_pass`, `k12Gen_comp_pass`: the composition lemmas of the box-moving cells,
  `k9Gen_comp`, `k10Gen_comp` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells`), `k11Gen_comp`, `k12Gen_comp`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp`), with these merges named.
* `k6Gen_comp_pass`: `k6Gen_comp` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp`; `k6Gen` at a composite first
  factor) with
  the split named.
* `blockUnitMerge_compTensorRightId_free`: the two ways of merging `(f ⊗ U_A) ⊙ (U_{X'} ⊗ g) ⊙ (h ⊗ U_{A'})` into `(f ⊙ h) ⊗ g` agree —
  the statement of `blockUnitMerge_compTensorRightId` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp`) with the target of `g`
  free, by the same
  proof (the pseudofunctoriality of `⊗`).
* `unitBlockMerge_comp_left_interchange`: `unitBlockMerge` at a composite first factor `u ⊙ v`, in the interchange form — from
  `unitBlockMerge_comp_left` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp`) and `unitBlockMerge_hom_eq_interchange_hom`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeCompRight`); `unitBlockMerge_pass_left`: the same at an isomorphism
  `τ : u ⊙ v ≅ w`, with
  `unitBlockMerge_natural_left` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`).

Tensorators and landed lemmas only.

**Source.** No document states it; for the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Defs

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The passenger letter `(f ⊗ U_V) ⊗ U_W` joins the box letter `(g ⊗ U_V) ⊗ U_W` from the left. -/
def passMerge₁₀ {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (V W : B) :
    ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((g ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≅ ((f ≫ g) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W :=
  tensorRightComp (f ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V) W ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp f g V) (Iso.refl (𝟙 W)))

/-- The passenger letter `((f ⊗ U_{A'}) ⊗ U_A) ⊗ U_W` joins the box letter `((g ⊗ U_{A'}) ⊗ U_A) ⊗ U_W` from the left. -/
def passMerge₁₂ {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (A' A W : B) :
    (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≅ (((f ≫ g) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W :=
  tensorRightComp ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) W ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod
        (tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A ≪≫ (tensorFun B).map₂Iso (Iso.prod (tensorRightComp f g A') (Iso.refl (𝟙 A))))
        (Iso.refl (𝟙 W)))

/-- The inverse of `passMerge₁₂`, its three tensorators apart (the form of the landed `k12Gen_comp`). -/
theorem passMerge₁₂_inv {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (A' A W : B) :
    (passMerge₁₂ f g A' A W).inv =
      (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorRightComp f g A').inv ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorFun B).map₂ ((tensorRightComp (f ⊗ₘ 𝟙 A') (g ⊗ₘ 𝟙 A') A).inv ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ((g ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) W).inv := by
  simp only [passMerge₁₂, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext rfl (by simp)

end Defs

section Comp

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `k9Gen` at the box with its passenger: the landed `k9Gen_comp`, the merge named. -/
theorem k9Gen_comp_pass {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k9Gen (g₁ ≫ g₂) W).hom =
      (runit X ⊗ₘ 𝟙 W) ◁ (tensorRightComp g₁ g₂ W).inv ≫ (α_ _ _ _).inv ≫ (k9Gen g₁ W).hom ▷ (g₂ ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((g₁ ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ◁ (k9Gen g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (passMerge₁₀ g₁ g₂ (unitObj B) W).hom ▷ (runit Z ⊗ₘ 𝟙 W) := by
  have h := k9Gen_comp g₁ g₂ W
  simp only [passMerge₁₀, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight]
  exact h

/-- `k10Gen` at the box with its passenger: the landed `k10Gen_comp`, the merges named. -/
theorem k10Gen_comp_pass {V V' : B} (E : V ⟶ V') {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k10Gen E (g₁ ≫ g₂) W).hom =
      ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (passMerge₁₀ g₁ g₂ V' W).inv ≫ (α_ _ _ _).inv ≫
        (k10Gen E g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 V') ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((g₁ ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ◁ (k10Gen E g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (passMerge₁₀ g₁ g₂ V W).hom ▷ ((𝟙 Z ⊗ₘ E) ⊗ₘ 𝟙 W) := by
  have h := k10Gen_comp E g₁ g₂ W
  simp only [passMerge₁₀, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  exact h

/-- `k11Gen` at the box with its passenger: the landed `k11Gen_comp`, the merges named. -/
theorem k11Gen_comp_pass (A' A : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k11Gen A' A (g₁ ≫ g₂) W).hom =
      (assoc X A' A ⊗ₘ 𝟙 W) ◁ (passMerge₁₀ g₁ g₂ (A' ⊗ A) W).inv ≫ (α_ _ _ _).inv ≫
        (k11Gen A' A g₁ W).hom ▷ ((g₂ ⊗ₘ 𝟙 (A' ⊗ A)) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (k11Gen A' A g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (passMerge₁₂ g₁ g₂ A' A W).hom ▷ (assoc Z A' A ⊗ₘ 𝟙 W) := by
  have h := k11Gen_comp A' A g₁ g₂ W
  simp only [passMerge₁₀, passMerge₁₂, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  exact h

/-- `k12Gen` at the box with its passenger: the landed `k12Gen_comp`, the merges named. -/
theorem k12Gen_comp_pass (A' A : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (W : B) :
    (k12Gen A' A (g₁ ≫ g₂) W).hom =
      assocInv (X ⊗ A') A W ◁ (passMerge₁₂ g₁ g₂ A' A W).inv ≫ (α_ _ _ _).inv ≫
        (k12Gen A' A g₁ W).hom ▷ (((g₂ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        ((g₁ ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k12Gen A' A g₂ W).hom ≫ (α_ _ _ _).inv ≫
        (passMerge₁₀ g₁ g₂ A' (A ⊗ W)).hom ▷ assocInv (Z ⊗ A') A W := by
  have h := k12Gen_comp A' A g₁ g₂ W
  rw [passMerge₁₂_inv]
  simp only [passMerge₁₀, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h

/-- `k6Gen` at a composite first factor `f ⊙ g` (the source letter with its passenger): the landed `k6Gen_comp`, the split named. -/
theorem k6Gen_comp_pass {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) (A W : B) :
    (k6Gen (f ≫ g) A W).hom =
      assocInv Z₀ A W ◁ (passMerge₁₀ f g A W).inv ≫ (α_ _ _ _).inv ≫ (k6Gen f A W).hom ▷ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 (A ⊗ W)) ◁ (k6Gen g A W).hom ≫ (α_ _ _ _).inv ≫ (tensorRightComp f g (A ⊗ W)).hom ▷ assocInv Z₂ A W := by
  have h := k6Gen_comp W A f g
  simp only [passMerge₁₀, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  exact h

/-- The two ways of merging `(f ⊗ U_A) ⊙ (U_{X'} ⊗ g) ⊙ (h ⊗ U_{A'})` into `(f ⊙ h) ⊗ g` agree (the pseudofunctoriality of `⊗`).
Generalizes `Cattrace.MonoidalBicategory.blockUnitMerge_compTensorRightId`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp`): the target of `g` is free (there `g : A ⟶ I`); the in-place record
`weak_class_twins_inplace` makes this the landed statement and removes this copy. -/
theorem blockUnitMerge_compTensorRightId_free {X X' T A A' : B} (f : X ⟶ X') (h : X' ⟶ T) (g : A ⟶ A') :
    (α_ _ _ _).inv ≫ (blockUnitMerge f g).hom ▷ (h ⊗ₘ 𝟙 A') ≫ (compTensorRightId g f h).hom =
      (f ⊗ₘ 𝟙 A) ◁ (unitBlockMerge h g).hom ≫ (tensorIdCompRight g f h).hom := by
  simp only [blockUnitMerge, compTensorRightId, unitBlockMerge, tensorIdCompRight, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  erw [Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv_assoc, Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc,
    mapComp_inv_whiskerRight_comp_mapComp_inv_assoc]
  simp only [Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · show (α_ f (𝟙 X') h).inv ≫ (ρ_ f).hom ▷ h ≫ 𝟙 (f ≫ h) = f ◁ (λ_ h).hom ≫ 𝟙 (f ≫ h)
    bicategory
  · show (α_ (𝟙 A) g (𝟙 A')).inv ≫ (λ_ g).hom ▷ 𝟙 A' ≫ (ρ_ g).hom = 𝟙 A ◁ (ρ_ g).hom ≫ (λ_ g).hom
    bicategory

/-- **`unitBlockMerge (u ⊙ v) g` with the first letter `u` crossing `U ⊗ g` by the interchange**: the mirror of the landed
`unitBlockMerge_comp_right_interchange` — from the landed `unitBlockMerge_comp_left`, `unitBlockMerge_hom_eq_interchange_hom` and
`blockUnitMerge_compTensorRightId_free`. -/
theorem unitBlockMerge_comp_left_interchange {X X₁ X' Y Y' : B} (u : X ⟶ X₁) (v : X₁ ⟶ X') (g : Y ⟶ Y') :
    (unitBlockMerge (u ≫ v) g).hom =
      (𝟙 X ⊗ₘ g) ◁ (tensorRightComp u v Y').inv ≫ (α_ _ _ _).inv ≫ (blockInterchange u g).hom ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
        (u ⊗ₘ 𝟙 Y) ◁ (unitBlockMerge v g).hom ≫ (tensorIdCompRight g u v).hom := by
  have hc := unitBlockMerge_comp_left u v g
  have hi := unitBlockMerge_hom_eq_interchange_hom g u
  have hb := blockUnitMerge_compTensorRightId_free u v g
  have hb' : (blockUnitMerge u g).hom ▷ (v ⊗ₘ 𝟙 Y') ≫ (compTensorRightId g u v).hom =
      (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 Y) ◁ (unitBlockMerge v g).hom ≫ (tensorIdCompRight g u v).hom := by
    rw [← hb, Iso.hom_inv_id_assoc]
  rw [hc, hi, comp_whiskerRight, Category.assoc, hb']

/-- **`unitBlockMerge w g` at `τ : u ⊙ v ≅ w`, the passenger letter `u` first**: the hypothesis of `Passenger.passHead_absorb_merge`
(the box `v` merges with the letter `U ⊗ g` before it; the passenger letter crosses that letter by the interchange). -/
theorem unitBlockMerge_pass_left {X X₁ X' Y Y' : B} (u : X ⟶ X₁) (v : X₁ ⟶ X') (g : Y ⟶ Y') {w : X ⟶ X'}
    (τ : u ≫ v ≅ w) :
    (unitBlockMerge w g).hom =
      (𝟙 X ⊗ₘ g) ◁ (tensorRightComp u v Y' ≪≫ (tensorFun B).map₂Iso (Iso.prod τ (Iso.refl (𝟙 Y')))).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange u g).hom ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ 𝟙 Y) ◁ (unitBlockMerge v g).hom ≫
        (tensorIdCompRight g u v ≪≫ (tensorFun B).map₂Iso (Iso.prod τ (Iso.refl g))).hom := by
  have hn := unitBlockMerge_natural_left τ.hom g
  have hc := unitBlockMerge_comp_left_interchange u v g
  simp only [Iso.trans_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% hc, ← hn, ← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id, Category.comp_id,
    ← prod_id, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.id_comp]

end Comp

end Cattrace.MonoidalBicategory
