import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp

/-!
# S2° toolkit (upper): the generic k3°/k11°/k12° cells and S2° for k3° at a composite box

The upper analogues of bc's `KappaGenericCells` (`k2Gen`, `k3Gen`, `k8Gen`) and SB's `BoxMoveGenericCells` (`k9Gen`, …,
`k12Gen`): the cells `k3Mirror`, `k11Mirror`, `k12Mirror` of `kappaMirror` (`ShadowRearrangementUpper`) with the factor
`f : X ⟶ Z` AND both its endpoints free, the passive strand's dual a free 0-cell `W`, and the opened block's data free
(`C : I ⟶ A ⊗ A'` for the coevaluation, 0-cells `Y`, `A` for the block). They are needed because `k3Mirror dR dS M`,
`k11Mirror dR dS N`, `k12Mirror dR dS N` pin both endpoints of the factor to the data's objects and the inner-opening cells
`w11Mirror dX dY N`, `w12Mirror dX dY N` still pin its source, so that at a composite box `f ≫ g` the cells at the factors are
not cells of either family. The bridges `k3Mirror_eq_k3MirrorGen`, …, `w12Mirror_eq_k12MirrorGen` are `rfl` (same text).

`k3MirrorGen_comp_inv` is S2° for k3° at a composite box: `(k3MirrorGen W C (f ≫ g)).inv` (the slot lift of
`blockInterchange (f ≫ g) C`) is the pasting of `(k3MirrorGen W C f).inv` and `(k3MirrorGen W C g).inv`, the box
`(f ≫ g) ⊗ U_{A⊗A'}` split in front (`tensorRightComp f g (A ⊗ A')` in the slot, then `tensorLeftComp W`) and the box
`(f ≫ g) ⊗ U_I` merged behind — SB's `blockInterchange_comp_hom` (`BlockInterchangeCompFirst`) lifted into the slot by
`tensorLeft_slot_pasting` (`TensorSlotPastingLeft`).

`k11MirrorGen_comp_inv` is S2° for k11° at a composite box: the inner cell `a•_{(U_Y,U_A,f)} ; (a• ◁ tensorIdLeft Y A f)` at
`f ≫ g` is the pasting of the inner cells at `f` and `g` (`assocInvNat_tensorIdLeft_comp`: the slot-3 brick
`assocInvNat_id_id_comp` of `AssocSlotComp`, the unit constraint at a composite `tensorIdLeft_comp_tensorLeftComp_hom` of
`TensorIdLeftComp`, and the exchange of the two squares `whisker_exchange`), lifted into the slot by `tensorLeft_slot_pasting_rev`.

`k12MirrorGen_comp_inv` is S2° for k12° at a composite box (the cell is not in a slot): the naturality of `a` in its third slot
along the tensorator `tensorLeftComp A f g` (`StrongTrans.naturality_naturality` of `assocEquiv`), the slot-3 brick
`assocNat_id_id_comp` of `AssocSlotComp2` at `(U_A ⊗ f) ⊙ (U_A ⊗ g)`, the unit constraint at a composite
`tensorIdLeft_comp_tensorLeftComp_inv`, and the exchange of the square `tensorIdLeft W Y (U_A ⊗ f)` with the cell at `g`.
Every cell genuine, no cast; binders those of the cells. Registry: `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- (k11°) with everything free: `(U_W ⊗ a•_{Y,A,X}) ⊙ (U_W ⊗ (U_{Y⊗A} ⊗ f)) ≅ (U_W ⊗ (U_Y ⊗ (U_A ⊗ f))) ⊙ (U_W ⊗ a•_{Y,A,Z})`,
the unit constraint `tensorIdLeft Y A f` and the naturality of `a•` at `(U_Y, U_A, f)` in the slot `U_W ⊗ (−)`
(`k11Mirror dR dS N = k11MirrorGen dR.dual S dS.dual N`, `w11Mirror dX dY N = k11MirrorGen dX.dual Y dY.dual N`). -/
def k11MirrorGen (W Y A : B) {X Z : B} (f : X ⟶ Z) :
    (𝟙 W ⊗ₘ assocInv Y A X) ≫ (𝟙 W ⊗ₘ (𝟙 (Y ⊗ A) ⊗ₘ f)) ≅
      (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f))) ≫ (𝟙 W ⊗ₘ assocInv Y A Z) :=
  tensorLeftComp W _ _ ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod (Iso.refl (𝟙 W))
        (whiskerLeftIso _ (tensorIdLeft Y A f).symm ≪≫ (assocInvNat (𝟙 Y) (𝟙 A) f).symm)) ≪≫
    (tensorLeftComp W _ _).symm

/-- (k12°) with everything free: `a_{W,Y,A⊗X} ⊙ (U_W ⊗ (U_Y ⊗ (U_A ⊗ f))) ≅ (U_{W⊗Y} ⊗ (U_A ⊗ f)) ⊙ a_{W,Y,A⊗Z}`, the
naturality of `a` at `(U_W, U_Y, U_A ⊗ f)` and the unit constraint `tensorIdLeft W Y (U_A ⊗ f)`
(`k12Mirror dR dS N = k12MirrorGen dR.dual S dS.dual N`, `w12Mirror dX dY N = k12MirrorGen dX.dual Y dY.dual N`). -/
def k12MirrorGen (W Y A : B) {X Z : B} (f : X ⟶ Z) :
    assoc W Y (A ⊗ X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f))) ≅
      (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ f)) ≫ assoc W Y (A ⊗ Z) :=
  (assocNat (𝟙 W) (𝟙 Y) (𝟙 A ⊗ₘ f)).symm ≪≫
    whiskerRightIso (tensorIdLeft W Y (𝟙 A ⊗ₘ f)) _

/-- **S2° for the inner cell of k11° at a composite box.** The cell `a•_{(U_Y,U_A,f ≫ g)} ; (a•_{Y,A,Z₀} ◁ tensorIdLeft Y A (f ≫ g))`
is the pasting of the cells at `g` and at `f`: the box `U_Y ⊗ (U_A ⊗ (f ≫ g))` split in front (`tensorLeftComp A f g` in the
slot `U_Y ⊗ (−)`, then `tensorLeftComp Y`) and the box `U_{Y⊗A} ⊗ (f ≫ g)` merged behind (`tensorLeftComp (Y ⊗ A) f g`). By
`assocInvNat_id_id_comp`, `tensorIdLeft_comp_tensorLeftComp_hom` and the exchange `whisker_exchange` of the square
`a•_{(U_Y,U_A,f)}` with `tensorIdLeft Y A g`. -/
theorem assocInvNat_tensorIdLeft_comp (Y A : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (assocInvNat (𝟙 Y) (𝟙 A) (f ≫ g)).hom ≫ assocInv Y A Z₀ ◁ (tensorIdLeft Y A (f ≫ g)).hom =
      ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).inv) ≫ (tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).inv) ▷
          assocInv Y A Z₂ ≫ (α_ _ _ _).hom ≫
        (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) ◁ ((assocInvNat (𝟙 Y) (𝟙 A) g).hom ≫ assocInv Y A Z₁ ◁ (tensorIdLeft Y A g).hom) ≫
        (α_ _ _ _).inv ≫
        ((assocInvNat (𝟙 Y) (𝟙 A) f).hom ≫ assocInv Y A Z₀ ◁ (tensorIdLeft Y A f).hom) ▷ (𝟙 (Y ⊗ A) ⊗ₘ g) ≫
        (α_ _ _ _).hom ≫ assocInv Y A Z₀ ◁ (tensorLeftComp (Y ⊗ A) f g).hom := by
  rw [assocInvNat_id_id_comp]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp]
  simp only [Category.assoc]
  rw [tensorIdLeft_comp_tensorLeftComp_hom]
  have key := whisker_exchange (assocInvNat (𝟙 Y) (𝟙 A) f).hom (tensorIdLeft Y A g).hom
  simp only [comp_whiskerLeft, Category.assoc] at key
  have k2 := congrArg (fun x => x ≫ (α_ (assocInv Y A Z₀) ((𝟙 Y ⊗ₘ 𝟙 A) ⊗ₘ f) (𝟙 (Y ⊗ A) ⊗ₘ g)).hom) key.symm
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at k2
  simp only [whiskerLeft_comp, comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% k2]
  simp only [Iso.inv_hom_id_assoc]

/-- `(k11MirrorGen W Y A f).inv` is the slot lift of the inner cell `a•_{(U_Y,U_A,f)} ; (a• ◁ tensorIdLeft Y A f)`. -/
theorem k11MirrorGen_inv_eq (W Y A : B) {X Z : B} (f : X ⟶ Z) :
    (k11MirrorGen W Y A f).inv =
      (tensorLeftComp W (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) (assocInv Y A Z)).hom ≫
        (tensorFun B).map₂
          (𝟙 (𝟙 W) ×ₘ ((assocInvNat (𝟙 Y) (𝟙 A) f).hom ≫ assocInv Y A X ◁ (tensorIdLeft Y A f).hom)) ≫
        (tensorLeftComp W (assocInv Y A X) (𝟙 (Y ⊗ A) ⊗ₘ f)).inv := by
  simp only [k11MirrorGen, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    whiskerLeftIso_inv, Iso.symm_symm_eq, Category.assoc]

/-- **S2° for k11° at a composite box.** `(k11MirrorGen W Y A (f ≫ g)).inv` is the pasting of `(k11MirrorGen W Y A g).inv` and
`(k11MirrorGen W Y A f).inv`: the box `U_W ⊗ (U_Y ⊗ (U_A ⊗ (f ≫ g)))` is split in front (`tensorLeftComp A f g`,
`tensorLeftComp Y` in the slot, then `tensorLeftComp W`) and the box `U_W ⊗ (U_{Y⊗A} ⊗ (f ≫ g))` merged behind.
`assocInvNat_tensorIdLeft_comp` lifted by `tensorLeft_slot_pasting_rev`. -/
theorem k11MirrorGen_comp_inv (W Y A : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (k11MirrorGen W Y A (f ≫ g)).inv =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).inv) ≫
          (tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).inv)) ▷ (𝟙 W ⊗ₘ assocInv Y A Z₂) ≫
        (tensorLeftComp W (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g))).inv ▷ (𝟙 W ⊗ₘ assocInv Y A Z₂) ≫
        (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f))) ◁ (k11MirrorGen W Y A g).inv ≫
        (α_ _ _ _).inv ≫
        (k11MirrorGen W Y A f).inv ▷ (𝟙 W ⊗ₘ (𝟙 (Y ⊗ A) ⊗ₘ g)) ≫
        (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ assocInv Y A Z₀) ◁ (tensorLeftComp W (𝟙 (Y ⊗ A) ⊗ₘ f) (𝟙 (Y ⊗ A) ⊗ₘ g)).hom ≫
        (𝟙 W ⊗ₘ assocInv Y A Z₀) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp (Y ⊗ A) f g).hom) := by
  rw [k11MirrorGen_inv_eq, k11MirrorGen_inv_eq, k11MirrorGen_inv_eq, assocInvNat_tensorIdLeft_comp]
  exact tensorLeft_slot_pasting_rev W (assocInv Y A Z₀) (assocInv Y A Z₁) (assocInv Y A Z₂)
    (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g)) (𝟙 (Y ⊗ A) ⊗ₘ f) (𝟙 (Y ⊗ A) ⊗ₘ g)
    ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).inv) ≫ (tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).inv)
    (tensorLeftComp (Y ⊗ A) f g).hom
    ((assocInvNat (𝟙 Y) (𝟙 A) f).hom ≫ assocInv Y A Z₀ ◁ (tensorIdLeft Y A f).hom)
    ((assocInvNat (𝟙 Y) (𝟙 A) g).hom ≫ assocInv Y A Z₁ ◁ (tensorIdLeft Y A g).hom)

/-- `(k12MirrorGen W Y A f).inv` is `tensorIdLeft W Y (U_A ⊗ f)⁻¹` over `a`, then the cell `a_{(U_W,U_Y,U_A ⊗ f)}`. -/
theorem k12MirrorGen_inv_eq (W Y A : B) {X Z : B} (f : X ⟶ Z) :
    (k12MirrorGen W Y A f).inv =
      (tensorIdLeft W Y (𝟙 A ⊗ₘ f)).inv ▷ assoc W Y (A ⊗ Z) ≫ (assocNat (𝟙 W) (𝟙 Y) (𝟙 A ⊗ₘ f)).hom := by
  simp only [k12MirrorGen, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv]

/-- **S2° for k12° at a composite box.** `(k12MirrorGen W Y A (f ≫ g)).inv` is the pasting of `(k12MirrorGen W Y A g).inv` and
`(k12MirrorGen W Y A f).inv`: the box `U_{W⊗Y} ⊗ (U_A ⊗ (f ≫ g))` is split in front (`tensorLeftComp A f g` in the slot, then
`tensorLeftComp (W ⊗ Y)`) and the box `U_W ⊗ (U_Y ⊗ (U_A ⊗ (f ≫ g)))` merged behind (`tensorLeftComp W`, then `tensorLeftComp Y`
and `tensorLeftComp A f g` in the slots). By the naturality of `a_{(U_W,U_Y,−)}` along `tensorLeftComp A f g`,
`assocNat_id_id_comp`, `tensorIdLeft_comp_tensorLeftComp_inv` and `whisker_exchange`. -/
theorem k12MirrorGen_comp_inv (W Y A : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (k12MirrorGen W Y A (f ≫ g)).inv =
      ((tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ Y)) ×ₘ (tensorLeftComp A f g).inv) ≫
          (tensorLeftComp (W ⊗ Y) (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).inv) ▷ assoc W Y (A ⊗ Z₂) ≫
        (α_ _ _ _).hom ≫
        (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ f)) ◁ (k12MirrorGen W Y A g).inv ≫
        (α_ _ _ _).inv ≫
        (k12MirrorGen W Y A f).inv ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g))) ≫
        (α_ _ _ _).hom ≫
        assoc W Y (A ⊗ Z₀) ◁ ((tensorLeftComp W (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).hom)))) := by
  rw [k12MirrorGen_inv_eq, k12MirrorGen_inv_eq, k12MirrorGen_inv_eq]
  -- the naturality of `a_{(U_W,U_Y,−)}` in its third slot along the tensorator
  have nat0 : (tensorFun B).map₂ (𝟙 (𝟙 W ⊗ₘ 𝟙 Y) ×ₘ (tensorLeftComp A f g).hom) ▷ assoc W Y (A ⊗ Z₂) ≫
        (assocNat (𝟙 W) (𝟙 Y) (𝟙 A ⊗ₘ (f ≫ g))).hom =
      (assocNat (𝟙 W) (𝟙 Y) ((𝟙 A ⊗ₘ f) ≫ (𝟙 A ⊗ₘ g))).hom ≫
        assoc W Y (A ⊗ Z₀) ◁ (tensorLeft W).map₂ ((tensorLeft Y).map₂ (tensorLeftComp A f g).hom) := by
    have h : (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W ×ₘ 𝟙 Y)) ×ₘ (tensorLeftComp A f g).hom) ▷
          assoc W Y (A ⊗ Z₂) ≫ (assocNat (𝟙 W) (𝟙 Y) (𝟙 A ⊗ₘ (f ≫ g))).hom =
        (assocNat (𝟙 W) (𝟙 Y) ((𝟙 A ⊗ₘ f) ≫ (𝟙 A ⊗ₘ g))).hom ≫
          assoc W Y (A ⊗ Z₀) ◁ (tensorLeft W).map₂ ((tensorLeft Y).map₂ (tensorLeftComp A f g).hom) :=
      (assocEquiv B).hom.naturality_naturality (a := (W, Y, A ⊗ Z₀)) (b := (W, Y, A ⊗ Z₂))
        (f := 𝟙 W ×ₘ (𝟙 Y ×ₘ ((𝟙 A ⊗ₘ f) ≫ (𝟙 A ⊗ₘ g)))) (g := 𝟙 W ×ₘ (𝟙 Y ×ₘ (𝟙 A ⊗ₘ (f ≫ g))))
        (𝟙 (𝟙 W) ×ₘ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).hom))
    rw [PrelaxFunctor.map₂_id] at h
    exact h
  -- `tensorIdLeft` is natural in its 1-cell
  have tn : (tensorIdLeft W Y (𝟙 A ⊗ₘ (f ≫ g))).inv =
      (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ Y)) ×ₘ (tensorLeftComp A f g).inv) ≫
        (tensorIdLeft W Y ((𝟙 A ⊗ₘ f) ≫ (𝟙 A ⊗ₘ g))).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W ⊗ₘ 𝟙 Y) ×ₘ (tensorLeftComp A f g).hom) := by
    simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  -- the merged box behind, split (whiskered under `a`)
  have t1 : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).hom))) =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).hom) ≫
        (tensorLeft W).map₂ ((tensorLeft Y).map₂ (tensorLeftComp A f g).hom) := by
    erw [← tensorLeft_map₂, PrelaxFunctor.map₂_comp, tensorLeft_map₂]
    try rfl
  have tail : assoc W Y (A ⊗ Z₀) ◁ ((tensorLeftComp W (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorLeftComp A f g).hom)))) =
      assoc W Y (A ⊗ Z₀) ◁ (tensorLeftComp W (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ f)) (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g))).hom ≫
        assoc W Y (A ⊗ Z₀) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).hom) ≫
        assoc W Y (A ⊗ Z₀) ◁ (tensorLeft W).map₂ ((tensorLeft Y).map₂ (tensorLeftComp A f g).hom) := by
    erw [t1, whiskerLeft_comp, whiskerLeft_comp (assoc W Y (A ⊗ Z₀))
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp Y (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).hom))
      ((tensorLeft W).map₂ ((tensorLeft Y).map₂ (tensorLeftComp A f g).hom))]
    try rfl
  -- the unit constraint at the composite box, over `a`
  have bk : (tensorIdLeft W Y ((𝟙 A ⊗ₘ f) ≫ (𝟙 A ⊗ₘ g))).inv ▷ assoc W Y (A ⊗ Z₂) ≫
        ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ (𝟙 Y)).inv) ≫ (tensorLeftComp W (𝟙 Y) (𝟙 Y)).inv) ×ₘ
            𝟙 ((𝟙 A ⊗ₘ f) ≫ (𝟙 A ⊗ₘ g))) ≫
          ((tensorFun B).mapComp ((𝟙 W ⊗ₘ 𝟙 Y) ×ₘ (𝟙 A ⊗ₘ f)) ((𝟙 W ⊗ₘ 𝟙 Y) ×ₘ (𝟙 A ⊗ₘ g))).hom) ▷
          assoc W Y (A ⊗ Z₂) =
      (tensorLeftComp (W ⊗ Y) (𝟙 A ⊗ₘ f) (𝟙 A ⊗ₘ g)).inv ▷ assoc W Y (A ⊗ Z₂) ≫
        ((tensorIdLeft W Y (𝟙 A ⊗ₘ f)).inv ▷ (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ g))) ▷ assoc W Y (A ⊗ Z₂) ≫
        (((𝟙 W ⊗ₘ 𝟙 Y) ⊗ₘ (𝟙 A ⊗ₘ f)) ◁ (tensorIdLeft W Y (𝟙 A ⊗ₘ g)).inv) ▷ assoc W Y (A ⊗ Z₂) := by
    rw [← comp_whiskerRight, tensorIdLeft_comp_tensorLeftComp_inv]
    simp only [comp_whiskerRight, Category.assoc]
  -- the exchange of the square `tensorIdLeft W Y (U_A ⊗ f)` with the cell at `g`
  have key := whisker_exchange (tensorIdLeft W Y (𝟙 A ⊗ₘ f)).inv
    ((tensorIdLeft W Y (𝟙 A ⊗ₘ g)).inv ▷ assoc W Y (A ⊗ Z₂) ≫ (assocNat (𝟙 W) (𝟙 Y) (𝟙 A ⊗ₘ g)).hom)
  have k2 : ((tensorIdLeft W Y (𝟙 A ⊗ₘ f)).inv ▷ (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ g))) ▷ assoc W Y (A ⊗ Z₂) ≫
        (((𝟙 W ⊗ₘ 𝟙 Y) ⊗ₘ (𝟙 A ⊗ₘ f)) ◁ (tensorIdLeft W Y (𝟙 A ⊗ₘ g)).inv) ▷ assoc W Y (A ⊗ Z₂) ≫
        (α_ ((𝟙 W ⊗ₘ 𝟙 Y) ⊗ₘ (𝟙 A ⊗ₘ f)) ((𝟙 W ⊗ₘ 𝟙 Y) ⊗ₘ (𝟙 A ⊗ₘ g)) (assoc W Y (A ⊗ Z₂))).hom ≫
        ((𝟙 W ⊗ₘ 𝟙 Y) ⊗ₘ (𝟙 A ⊗ₘ f)) ◁ (assocNat (𝟙 W) (𝟙 Y) (𝟙 A ⊗ₘ g)).hom =
      (α_ (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ f)) (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ g)) (assoc W Y (A ⊗ Z₂))).hom ≫
        (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ f)) ◁
          ((tensorIdLeft W Y (𝟙 A ⊗ₘ g)).inv ▷ assoc W Y (A ⊗ Z₂) ≫ (assocNat (𝟙 W) (𝟙 Y) (𝟙 A ⊗ₘ g)).hom) ≫
        (α_ (𝟙 (W ⊗ Y) ⊗ₘ (𝟙 A ⊗ₘ f)) (assoc W Y (A ⊗ Z₁)) (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g)))).inv ≫
        ((tensorIdLeft W Y (𝟙 A ⊗ₘ f)).inv ▷ assoc W Y (A ⊗ Z₁)) ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g))) ≫
        (α_ ((𝟙 W ⊗ₘ 𝟙 Y) ⊗ₘ (𝟙 A ⊗ₘ f)) (assoc W Y (A ⊗ Z₁)) (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 A ⊗ₘ g)))).hom := by
    rw [whisker_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp, reassoc_of% associator_naturality_left, ← key, whiskerRight_comp]
  rw [tn]
  simp only [comp_whiskerRight, Category.assoc]
  rw [nat0, assocNat_id_id_comp]
  simp only [Category.assoc]
  erw [reassoc_of% bk]
  erw [tail]
  erw [reassoc_of% k2]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  try rfl

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (k3°) with everything free: `(U_W ⊗ (f ⊗ U_I)) ⊙ (U_W ⊗ (U_Z ⊗ C)) ≅ (U_W ⊗ (U_X ⊗ C)) ⊙ (U_W ⊗ (f ⊗ U_{A⊗A'}))`, the
interchange of the blocks `f` and `C` in the slot `U_W ⊗ (−)` (`k3Mirror dR dS M = k3MirrorGen dR.dual dS.coev M`). -/
def k3MirrorGen (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Z : B} (f : X ⟶ Z) :
    (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≅
      (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (A ⊗ A'))) :=
  tensorLeftComp W _ _ ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (blockInterchange f C).symm) ≪≫
    (tensorLeftComp W _ _).symm

/-- `(k3MirrorGen W C f).inv` is the slot lift of `(blockInterchange f C).hom`. -/
theorem k3MirrorGen_inv_eq (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Z : B} (f : X ⟶ Z) :
    (k3MirrorGen W C f).inv =
      (tensorLeftComp W (𝟙 X ⊗ₘ C) (f ⊗ₘ 𝟙 (A ⊗ A'))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (blockInterchange f C).hom) ≫
        (tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (𝟙 Z ⊗ₘ C)).inv := by
  simp only [k3MirrorGen, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Iso.symm_symm_eq, Category.assoc]

/-- **S2° for k3° at a composite box.** `(k3MirrorGen W C (f ≫ g)).inv` is the pasting of `(k3MirrorGen W C f).inv` and
`(k3MirrorGen W C g).inv`: the box `(f ≫ g) ⊗ U_{A⊗A'}` is split in front (`tensorRightComp f g (A ⊗ A')` in the slot, then
`tensorLeftComp W`) and the box `(f ≫ g) ⊗ U_I` merged behind. `blockInterchange_comp_hom` lifted by
`tensorLeft_slot_pasting`. -/
theorem k3MirrorGen_comp_inv (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (k3MirrorGen W C (f ≫ g)).inv =
      (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g (A ⊗ A')).inv) ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ (tensorLeftComp W (f ⊗ₘ 𝟙 (A ⊗ A')) (g ⊗ₘ 𝟙 (A ⊗ A'))).inv ≫
        (α_ _ _ _).inv ≫
        (k3MirrorGen W C f).inv ▷ (𝟙 W ⊗ₘ (g ⊗ₘ 𝟙 (A ⊗ A'))) ≫
        (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C g).inv ≫
        (α_ _ _ _).inv ≫
        (tensorLeftComp W (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B))).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorRightComp f g (unitObj B)).hom) ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) := by
  rw [k3MirrorGen_inv_eq, k3MirrorGen_inv_eq, k3MirrorGen_inv_eq, blockInterchange_comp_hom]
  exact tensorLeft_slot_pasting W (𝟙 X ⊗ₘ C) (𝟙 Y ⊗ₘ C) (𝟙 Z ⊗ₘ C) (f ⊗ₘ 𝟙 (A ⊗ A')) (g ⊗ₘ 𝟙 (A ⊗ A'))
    (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B)) (tensorRightComp f g (A ⊗ A')).inv
    (tensorRightComp f g (unitObj B)).hom (blockInterchange f C).hom (blockInterchange g C).hom

end Weak

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `k3Mirror` is the generic cell at the datum's data (same text). -/
theorem k3Mirror_eq_k3MirrorGen {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) :
    k3Mirror dR dS M = k3MirrorGen dR.dual dS.coev M := rfl

/-- `k11Mirror` is the generic cell at the datum's data (same text). -/
theorem k11Mirror_eq_k11MirrorGen {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (N : S ⟶ R) :
    k11Mirror dR dS N = k11MirrorGen dR.dual S dS.dual N := rfl

/-- `k12Mirror` is the generic cell at the datum's data (same text). -/
theorem k12Mirror_eq_k12MirrorGen {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (N : S ⟶ R) :
    k12Mirror dR dS N = k12MirrorGen dR.dual S dS.dual N := rfl

/-- `w11Mirror` is the generic cell at the datum's data (same text). -/
theorem w11Mirror_eq_k11MirrorGen {X Y Z : B} (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y) (N : Y ⟶ Z) :
    w11Mirror dX dY N = k11MirrorGen dX.dual Y dY.dual N := rfl

/-- `w12Mirror` is the generic cell at the datum's data (same text). -/
theorem w12Mirror_eq_k12MirrorGen {X Y Z : B} (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y) (N : Y ⟶ Z) :
    w12Mirror dX dY N = k12MirrorGen dX.dual Y dY.dual N := rfl

end Cattrace.ShadowDatum
