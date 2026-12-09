import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRight

/-!
# Residue (O), region R3, part 2: the `⊗ U_V` slot opened — pentagonators pulled out as `tensorRightIso₃₂`

Node `lem_three_block_openings_residue_pentagon_normal_forms` (G2 hand lv, 2026-11-17; su's word on the open point of
PentagonNormalFormsRows: chiSimp's pentagonators sit inside `(tensorFun B).map₂ (… ×ₘ 𝟙 (𝟙 Z))` in `rebracketPostA_hom_normal`, R4a needs
them in the form the library states K₅ faces under `− ⊗ Z`, `tensorRightIso₃₂ (pentagonator …) Z`). Rows, letters free:

* `tensorRight_map₂_comp_slot` (the slot `− ⊗ U_V` splits a composite), `tensorRight_map₂_rightUnitor` (the `ρ` slot, hom form; the missing
  twin of `tensorRight_map₂_rightUnitor_inv`), `pentagonator_tensorRight_hom` / `pentagonator_tensorRight_inv` (`π ⊗ U_V` is
  `tensorRightIso₃₂ π V` between the tensorators, by definition of `tensorRightIso₃₂`);
* `pentVar₁TensorRight` / `pentVar₁_tensorRight_hom`, `pentShiftRightTensorRight` / `pentShiftRight_tensorRight_hom` (and, in the part module
  PentagonNormalFormsRows2B, `chiSimp_tensorRight_hom`): the three cells of ShadowThreeBlockRebracket /
  Weak/Basic under `− ⊗ U_V`, pushed through the pseudofunctor `tensorRight V` letter by letter (`tensorRight_map₂_whiskerLeft_weak`,
  `tensorRight_map₂_whiskerRight_weak`, `tensorRight_map₂_associator(_inv)`, the unitor slots), every tensorator pair that meets its inverse
  cancelled, the pentagonators as `tensorRightIso₃₂`; the unit/counit/naturality/tensorator cells stay as `(tensorFun B).map₂ (c ×ₘ 𝟙 (𝟙 V))`
  atoms (su's ruling);
* `cancelInner_eq_whiskerRightEquivCounit`, `cancelInner_hom_outer`: `cancelInner` IS the counit of `a_{x,p,t}` whiskered twice
  (`whiskerLeftEquivCounit`, then `whiskerRightEquivCounit`), definitionally (for F2's instantiation, LA);
* `rebracketPostA_hom_normal_outer`, `rebracketPostB_hom_normal_outer`: the landed rows with the slot opened.

The landed statements of PentagonNormalFormsRows stay as they are. Source: Campbell–Ponto, Figure 6.14, line 1111.

**How to push a cell through `− ⊗ U_V` (for the R4/R4° hands).** State the slot in the ascribed form
`(tensorFun B).map₂ (c ×ₘ 𝟙 (𝟙 V) : S ×ₘ 𝟙 V ⟶ T ×ₘ 𝟙 V)`: its objects are the pairs `(X, V)`, which the landed slot lemmas
(`tensorRight_map₂_whiskerLeft_weak`, …, all stated in that form) and the rows here match. Never rewrite with `tensorRight_map₂` to get
there: its right-hand side carries the objects `(Prod.sectL B V).obj X`, syntactically different from `(X, V)`, and afterwards no
tensorFun-form lemma matches (`rw` reports "did not find an occurrence"; `simp only` does nothing) — the cause of three dead probes of
this hand on 2026-11-17. `(tensorRight V).map₂ c` and the ascribed form are `rfl`-equal, so a statement in one form is used in the other
by `exact`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section SlotRows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **The slot `− ⊗ U_V` splits a composite**: `⊗.map₂ ((a ≫ b) ×ₘ 𝟙 U_V) = ⊗.map₂ (a ×ₘ 𝟙 U_V) ≫ ⊗.map₂ (b ×ₘ 𝟙 U_V)` (the product category's
composition with `𝟙 ≫ 𝟙 = 𝟙`; `(tensorRight V).map₂_comp` in the letters of the slot). -/
theorem tensorRight_map₂_comp_slot {X Y : B} {f g h : X ⟶ Y} (a : f ⟶ g) (b : g ⟶ h) (V : B) :
    (tensorFun B).map₂ ((a ≫ b) ×ₘ 𝟙 (𝟙 V) : f ×ₘ 𝟙 V ⟶ h ×ₘ 𝟙 V) =
      (tensorFun B).map₂ (a ×ₘ 𝟙 (𝟙 V) : f ×ₘ 𝟙 V ⟶ g ×ₘ 𝟙 V) ≫ (tensorFun B).map₂ (b ×ₘ 𝟙 (𝟙 V) : g ×ₘ 𝟙 V ⟶ h ×ₘ 𝟙 V) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (Category.comp_id _).symm

/-- **The `ρ` slot, hom form** (twin of `tensorRight_map₂_rightUnitor_inv`): `⊗.map₂ ((ρ_ f).hom ×ₘ 𝟙 U_V)` is the inverse tensorator, the unit
constraint `mapId` under `f ⊗ U_V ◁`, then `ρ` of `f ⊗ U_V` (`Pseudofunctor.map₂_right_unitor` for `tensorRight V`). -/
theorem tensorRight_map₂_rightUnitor {A A' : B} (f : A ⟶ A') (V : B) :
    (tensorFun B).map₂ ((ρ_ f).hom ×ₘ 𝟙 (𝟙 V) : (f ≫ 𝟙 A') ×ₘ 𝟙 V ⟶ f ×ₘ 𝟙 V) =
      (tensorRightComp f (𝟙 A') V).inv ≫ (f ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId (A', V)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 V)).hom := by
  have h := (tensorRight V).map₂_right_unitor f
  rw [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_hom] at h
  exact h

end SlotRows

section PushedRows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`π ⊗ U_V`, hom form**: the pentagonator under `− ⊗ U_V` is `tensorRightIso₃₂ (pentagonator X Y Z W) V` between the tensorators
`tensorRightComp₃` (its three source letters) and `tensorRightComp` (its two target letters): the definition of `tensorRightIso₃₂` read backwards. -/
theorem pentagonator_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentagonator X Y Z W).hom ×ₘ 𝟙 (𝟙 V) : pentSrc X Y Z W ×ₘ 𝟙 V ⟶ pentTgt X Y Z W ×ₘ 𝟙 V) =
      (tensorRightComp₃ (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).inv ≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ≫ (tensorRightComp (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W)) V).hom := by
  simp only [tensorRightIso₃₂, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`π⁻¹ ⊗ U_V`, inverse form**: `tensorRightIso₃₂ (pentagonator X Y Z W) V` inverted, between `tensorRightComp` (the two target letters,
split) and `tensorRightComp₃` (the three source letters, merged). -/
theorem pentagonator_tensorRight_inv (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentagonator X Y Z W).inv ×ₘ 𝟙 (𝟙 V) : pentTgt X Y Z W ×ₘ 𝟙 V ⟶ pentSrc X Y Z W ×ₘ 𝟙 V) =
      (tensorRightComp (assoc (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W)) V).inv ≫ (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ≫
        (tensorRightComp₃ (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom := by
  simp only [tensorRightIso₃₂, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`pentVar₁ X Y Z W` under `− ⊗ U_V`, as a 2-cell** (`π_1 ⊗ U_V` in normal form; the value of `pentVar₁_tensorRight_hom`): `pentVar₁_hom`
pushed through the pseudofunctor `tensorRight V` letter by letter (`tensorRight_map₂_whiskerLeft_weak`, `tensorRight_map₂_whiskerRight_weak`,
`tensorRight_map₂_associator(_inv)`, the unitor slots), the pentagonator as `(tensorRightIso₃₂ (pentagonator X Y Z W) V).inv` between
`tensorRightComp` and `tensorRightComp₃` (`pentagonator_tensorRight_inv`), the unit `η^a_{X,Y,Z⊗W}` and the counit
`whiskerRightEquivCounit (assocCounit X Y Z) W` as `(tensorFun B).map₂ (c ×ₘ 𝟙 (𝟙 V))` atoms, every tensorator pair that meets its inverse
(also across `whisker_assoc`) cancelled; the remaining `tensorRightComp` / `mapId` cells are the glue of the slot. A definition so that the
cells built on it (`chiSimp_tensorRight_hom`) stay readable: `unfold pentVar₁TensorRight` / `simp only [pentVar₁TensorRight]` opens it. -/
def pentVar₁TensorRight (X Y Z W V : B) :
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗ₘ 𝟙 V ⟶ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗ₘ 𝟙 V :=
    (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W) V).inv ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (ρ_ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V)).inv ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId ((X ⊗ Y) ⊗ Z ⊗ W, V)).inv ≫
    (α_ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W) ⊗ₘ 𝟙 V)).inv ≫
    (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W) V).hom ▷ (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorFun B).map₂ ((assocUnit X Y (Z ⊗ W)).hom ×ₘ 𝟙 (𝟙 V)) ≫
    (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc (X ⊗ Y) Z W) V).inv ▷
    (assoc X Y (Z ⊗ W) ≫ assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    (α_ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V)
    (assoc X Y (Z ⊗ W) ≫ assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y (Z ⊗ W)) (assocInv X Y (Z ⊗ W)) V).inv ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (α_ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).inv ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷ (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (tensorRightComp₃ (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom ▷
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))
    V).inv ▷
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) (assocInv X Y (Z ⊗ W))
    V).hom ≫
    (α_ ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)
    ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ assocInv X Y (Z ⊗ W) ⊗ₘ
    𝟙 V)).inv ≫
    (tensorRightComp (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W) V).hom ▷
    ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫ assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))
    (assocInv X Y (Z ⊗ W)) V).inv ≫
    (α_ ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)
    (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).inv ≫
    (tensorFun B).map₂
    ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom ×ₘ 𝟙 (𝟙 V)) ▷
    (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ▷
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    (α_ (𝟙 ((X ⊗ Y ⊗ Z) ⊗ W) ⊗ₘ 𝟙 V)
    (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom ≫
    (𝟙 ((X ⊗ Y ⊗ Z) ⊗ W) ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))
    (assocInv X Y (Z ⊗ W)) V).hom ≫
    ((tensorFun B).mapId ((X ⊗ Y ⊗ Z) ⊗ W, V)).hom ▷
    ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
    assocInv X Y (Z ⊗ W) ⊗ₘ
    𝟙 V) ≫
    (λ_
    ((assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≫
    assocInv X Y (Z ⊗ W) ⊗ₘ
    𝟙 V)).hom ≫
    (tensorRightComp (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))
    (assocInv X Y (Z ⊗ W)) V).inv ≫
    (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).inv ▷
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫
    (α_ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)
    (assocInv X Y (Z ⊗ W) ⊗ₘ 𝟙 V)).hom ≫
    (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (𝟙 X ⊗ₘ assoc Y Z W)
    (assocInv X Y (Z ⊗ W)) V).hom ≫
    (tensorRightComp (assoc X (Y ⊗ Z) W)
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) V).hom

/-- **`pentVar₁ X Y Z W` under `− ⊗ U_V`** is `pentVar₁TensorRight X Y Z W V` (Lean's printed normal form of the push; the proof is the pipeline
that produces it: `pentVar₁_hom`, the `⊗≫` glue unfolded, `tensorRight_map₂_comp_slot`, the slot lemmas, `pentagonator_tensorRight_inv`,
`whisker_assoc`, merge and cancel). -/
theorem pentVar₁_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentVar₁ X Y Z W).hom ×ₘ 𝟙 (𝟙 V) :
      ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ×ₘ 𝟙 V ⟶ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ×ₘ 𝟙 V) =
      pentVar₁TensorRight X Y Z W V := by
  unfold pentVar₁TensorRight
  rw [pentVar₁_hom]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat (first
    | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_whiskerRight_weak]
    | rw [tensorRight_map₂_associator] | rw [tensorRight_map₂_associator_inv]
    | rw [tensorRight_map₂_leftUnitor] | rw [tensorRight_map₂_rightUnitor_inv])
  repeat rw [pentagonator_tensorRight_inv]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`pentShiftRight X Y Z W` under `− ⊗ U_V`, as a 2-cell** (normal form, as `pentVar₁TensorRight`; from `pentShiftRight_hom`): the pentagonator as
`(tensorRightIso₃₂ (pentagonator X Y Z W) V).hom`, the units `η^a_{X⊗Y,Z,W}`, `whiskerLeftEquivUnit X (assocUnit Y Z W)` and the counit
`ε^a_{X⊗Y,Z,W}` as `(tensorFun B).map₂ (c ×ₘ 𝟙 (𝟙 V))` atoms, the tensorators and unit constraints of the slot as glue. -/
def pentShiftRightTensorRight (X Y Z W V : B) :
    ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ⊗ₘ 𝟙 V ⟶ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗ₘ 𝟙 V :=
    (λ_ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)).inv ≫
    ((tensorFun B).mapId (((X ⊗ Y) ⊗ Z) ⊗ W, V)).inv ▷ ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
    (tensorFun B).map₂ ((assocUnit (X ⊗ Y) Z W).hom ×ₘ 𝟙 (𝟙 V)) ▷
    ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
    (tensorRightComp (assoc (X ⊗ Y) Z W) (assocInv (X ⊗ Y) Z W) V).inv ▷
    ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
    (α_ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V)
    ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)).hom ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (ρ_ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId (X ⊗ (Y ⊗ Z) ⊗ W, V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)
    (𝟙 (X ⊗ (Y ⊗ Z) ⊗ W) ⊗ₘ 𝟙 V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom ▷
    (𝟙 (X ⊗ (Y ⊗ Z) ⊗ W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)
    (𝟙 (X ⊗ (Y ⊗ Z) ⊗ W) ⊗ₘ 𝟙 V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)
    V).hom ▷
    (𝟙 (X ⊗ (Y ⊗ Z) ⊗ W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
    (tensorFun B).map₂ ((whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ×ₘ 𝟙 (𝟙 V)) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assocInv (X ⊗ Y) Z W) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)
    V).inv ▷
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).hom ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).inv ▷
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)
    ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).hom ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (𝟙 X ⊗ₘ assoc Y Z W) (𝟙 X ⊗ₘ assocInv Y Z W) V).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (α_ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) V).hom ▷
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)
    (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y Z ⊗ₘ 𝟙 W)
    (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) V).hom ▷
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp₃ (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W)
    (𝟙 X ⊗ₘ assoc Y Z W) V).inv ▷
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).hom ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y (Z ⊗ W))
    (𝟙 X ⊗ₘ assocInv Y Z W) V).hom ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V)
    (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ
    𝟙 V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assocInv (X ⊗ Y) Z W)
    (assoc (X ⊗ Y) Z W) V).hom ▷
    (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (assocInv (X ⊗ Y) Z W ≫ assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y (Z ⊗ W))
    (𝟙 X ⊗ₘ assocInv Y Z W) V).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ (assocInv (X ⊗ Y) Z W ≫ assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V)
    (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (tensorFun B).map₂
    ((assocCounit (X ⊗ Y) Z W).hom ×ₘ 𝟙 (𝟙 V)) ▷
    (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ▷
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (α_ (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W) ⊗ₘ 𝟙 V)
    (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V)
    ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).hom ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (𝟙 ((X ⊗ Y) ⊗ Z ⊗ W) ⊗ₘ 𝟙 V) ◁
    (tensorRightComp (assoc X Y (Z ⊗ W))
    (𝟙 X ⊗ₘ assocInv Y Z W) V).hom ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    ((tensorFun B).mapId
    ((X ⊗ Y) ⊗ Z ⊗ W, V)).hom ▷
    (assoc X Y (Z ⊗ W) ≫
    (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ
    𝟙 V) ≫
    (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
    (λ_
    (assoc X Y (Z ⊗ W) ≫
    (𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ
    𝟙 V)).hom ≫
    (tensorRightComp (assoc (X ⊗ Y) Z W)
    (assoc X Y (Z ⊗ W) ≫
    (𝟙 X ⊗ₘ assocInv Y Z W))
    V).hom

/-- **`pentShiftRight X Y Z W` under `− ⊗ U_V`** is `pentShiftRightTensorRight X Y Z W V` (same pipeline as `pentVar₁_tensorRight_hom`). -/
theorem pentShiftRight_tensorRight_hom (X Y Z W V : B) :
    (tensorFun B).map₂ ((pentShiftRight X Y Z W).hom ×ₘ 𝟙 (𝟙 V) :
      ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ×ₘ 𝟙 V ⟶ (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ×ₘ 𝟙 V) =
      pentShiftRightTensorRight X Y Z W V := by
  unfold pentShiftRightTensorRight
  rw [pentShiftRight_hom]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat (first
    | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_whiskerRight_weak]
    | rw [tensorRight_map₂_associator] | rw [tensorRight_map₂_associator_inv]
    | rw [tensorRight_map₂_leftUnitor] | rw [tensorRight_map₂_leftUnitor_inv]
    | rw [tensorRight_map₂_rightUnitor_inv])
  repeat rw [pentagonator_tensorRight_hom]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`cancelInner` is a whiskered counit**: `cancelInner v x p t s` (ShadowThreeBlockRebracket l. 128) is the counit `ε^a_{x,p,t}` whiskered by
`U_v` on the left (`whiskerLeftEquivCounit`) and then by `U_s` on the right (`whiskerRightEquivCounit`), definitionally: the same tensorators,
`⊗.map₂`s and unit constraints in the same order. -/
theorem cancelInner_eq_whiskerRightEquivCounit (v x p t s : B) :
    cancelInner v x p t s = whiskerRightEquivCounit (whiskerLeftEquivCounit v (assocCounit x p t)) s := rfl

/-- **`cancelInner`, outer form** (hom): the counit of `a_{x,p,t}` under `U_v ⊗ −` and `− ⊗ U_s` as the library's whiskered-counit letters, with
nothing left inside a `(tensorFun B).map₂ (… ×ₘ 𝟙 (𝟙 s))` slot (for F2's instantiation). -/
theorem cancelInner_hom_outer (v x p t s : B) :
    (cancelInner v x p t s).hom = (whiskerRightEquivCounit (whiskerLeftEquivCounit v (assocCounit x p t)) s).hom := rfl

/-- **`rebracketPostB` in normal form, outer** (`rebracketPostB_hom_normal` with `cancelInner_hom_outer`): the counit of `a_{(r⊗q),p,t}` under
`U_v ⊗ −`, `− ⊗ U_s` as the whiskered-counit letter `whiskerRightEquivCounit (whiskerLeftEquivCounit v ε) s`, nothing left inside a
`(tensorFun B).map₂ (… ×ₘ 𝟙 (𝟙 s))` slot. -/
theorem rebracketPostB_hom_normal_outer (v r q p t s : B) :
    (rebracketPostB v r q p t s).hom =
      𝟙 ((𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s) ≫ assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ≫ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ⊗≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ◁ (assocInvNat (𝟙 v) (assocInv (r ⊗ q) p t) (𝟙 s)).hom ▷ (((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ⊗≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ◁ assocInv v ((r ⊗ q) ⊗ p ⊗ t) s ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit v (assocCounit (r ⊗ q) p t)) s).hom ▷ ((assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ⊗≫ (𝟙 ((𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ≫ assocInv v ((r ⊗ q) ⊗ p ⊗ t) s ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s)) ⊗≫ ((𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ≫ assocInv v ((r ⊗ q) ⊗ p ⊗ t) s ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s)) ◁ (assocUnit (v ⊗ r ⊗ q) (p ⊗ t) s).hom ⊗≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ◁ (𝟙 (assocInv v ((r ⊗ q) ⊗ p ⊗ t) s ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r ⊗ q) (p ⊗ t) s) ⊗≫ (assocInv v ((r ⊗ q) ⊗ p ⊗ t) s ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r ⊗ q) (p ⊗ t) s) ◁ (assocUnit v (r ⊗ q) ((p ⊗ t) ⊗ s)).hom ⊗≫ ((assocInv v ((r ⊗ q) ⊗ p ⊗ t) s ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s)) ◁ (pentagonator v (r ⊗ q) (p ⊗ t) s).inv) ▷ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ⊗≫ (assocInv v ((r ⊗ q) ⊗ p ⊗ t) s ◁ (whiskerRightEquivCounit (assocCounit v (r ⊗ q) (p ⊗ t)) s).hom ▷ (assoc v ((r ⊗ q) ⊗ p ⊗ t) s ≫ (𝟙 v ⊗ₘ assoc (r ⊗ q) (p ⊗ t) s))) ▷ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ⊗≫ (assocCounit v ((r ⊗ q) ⊗ p ⊗ t) s).hom ▷ (𝟙 v ⊗ₘ assoc (r ⊗ q) (p ⊗ t) s) ▷ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ⊗≫ 𝟙 ((𝟙 v ⊗ₘ assoc (r ⊗ q) (p ⊗ t) s) ≫ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s))) ▷ assocInv (v ⊗ r ⊗ q) (p ⊗ t) s ⊗≫ (whiskerLeftEquivCounit v (assocCounit (r ⊗ q) (p ⊗ t) s)).hom ▷ (assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ≫ assocInv (v ⊗ r ⊗ q) (p ⊗ t) s) ⊗≫ 𝟙 (assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ≫ assocInv (v ⊗ r ⊗ q) (p ⊗ t) s)) ▷ (((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ⊗≫ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ◁ ((assocInvNat (assocInv v r q) (𝟙 (p ⊗ t)) (𝟙 s)).inv ≫ (tensorIdRight (assocInv v r q) (p ⊗ t) s).hom ▷ assocInv ((v ⊗ r) ⊗ q) (p ⊗ t) s) ▷ ((assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ⊗≫ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ◁ (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s)) ◁ assocInv ((v ⊗ r) ⊗ q) (p ⊗ t) s ◁ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ◁ (assocNat (𝟙 (v ⊗ r)) (assocInv q p t) (𝟙 s)).hom ▷ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s) ⊗≫ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ◁ (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s)) ◁ (𝟙 (assocInv ((v ⊗ r) ⊗ q) (p ⊗ t) s ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) (q ⊗ p ⊗ t) s) ⊗≫ (assocInv ((v ⊗ r) ⊗ q) (p ⊗ t) s ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) (q ⊗ p ⊗ t) s) ◁ (whiskerLeftEquivUnit (v ⊗ r) (assocUnit q (p ⊗ t) s)).hom ⊗≫ (assocInv ((v ⊗ r) ⊗ q) (p ⊗ t) s ◁ (pentagonator (v ⊗ r) q (p ⊗ t) s).hom) ▷ (𝟙 (v ⊗ r) ⊗ₘ assocInv q (p ⊗ t) s) ⊗≫ (assocCounit ((v ⊗ r) ⊗ q) (p ⊗ t) s).hom ▷ assoc (v ⊗ r) q ((p ⊗ t) ⊗ s) ▷ (𝟙 (v ⊗ r) ⊗ₘ assocInv q (p ⊗ t) s) ⊗≫ 𝟙 (assoc (v ⊗ r) q ((p ⊗ t) ⊗ s) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q (p ⊗ t) s))) ▷ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t ⊗ₘ 𝟙 s) ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ⊗≫ assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ◁ (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s)) ◁ assoc (v ⊗ r) q ((p ⊗ t) ⊗ s) ◁ (tensorLeftComp₃ (v ⊗ r) (assocInv q (p ⊗ t) s) (assocInv q p t ⊗ₘ 𝟙 s) (assoc (q ⊗ p) t s)).hom ⊗≫ 𝟙 (assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ≫ (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s)) ≫ assoc (v ⊗ r) q ((p ⊗ t) ⊗ s) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q (p ⊗ t) s ≫ (assocInv q p t ⊗ₘ 𝟙 s) ≫ assoc (q ⊗ p) t s)) := by
  rw [rebracketPostB_hom_normal]
  simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

end PushedRows

end Cattrace.MonoidalBicategory
