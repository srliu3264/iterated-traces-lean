import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3

/-!
# Two mate identities of the naturality squares of `a` (bricks for R4a, Phase C)

PROVED by G1 hand BB 2026-11-18 on LA's frozen statements (stub: G1 hand LA, 02:5xZ); the two imports SlotCellsComp2/3 added for `k16Gen_comp`/`k16Gen_natural`.
Both are identities of the weak class `MonoidalBicategoryWeak` about the naturality squares of the
associator `a` folded with the unit constraints of `⊗` (`k16Gen`, `k6Gen`, `assocNatFirst` of AssocGenericCells / PentagonInvPairNatural) and the
unit/counit of the adjoint equivalence `a ⊣ a•` (`assocUnit`, `assocCounit`, their whiskered forms `whiskerLeftEquivUnit`).

* `k16Gen_unit_pair`: a unit pair `ι : 𝟙 V ≅ f ≫ g` whiskered into the last slot of `a_{X,Y,V}`: carrying `U_X ⊗ (U_Y ⊗ f)` and `U_X ⊗ (U_Y ⊗ g)`
  past `a` by the two last-slot squares `k16Gen X Y f`, `k16Gen X Y g` and cancelling the pair there (`whiskerLeftEquivUnit (X ⊗ Y) ι`
  inverted) equals cancelling the pair in place (`whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y ι)` inverted under `a ◁`).
  Proof in words: `k16Gen X Y (f ≫ g)` is the two squares with the tensorators `tensorLeftComp` (`k16Gen_comp`, SlotCellsComp2);
  `k16Gen` is natural in its 2-cell argument (`k16Gen_natural`, SlotCellsComp3) — at `ι.inv : f ≫ g ⟶ 𝟙 V` the square at `f ≫ g` becomes the
  square at `𝟙 V` conjugated by the slot cells of `ι`; the square at `𝟙 V` is the unit swap of the unit constraints (`assocNat_id_id_id`,
  SlotRemovalSteps; `k16Gen` = `assocNat⁻¹` + `tensorIdLeft`); `mapId`, `tensorLeftComp`, `tensorIdLeft` assemble to the two
  `whiskerLeftEquivUnit`s (their definitions, Struct l. 500). (The last-slot twin of `assocNatFirst_counit_pair`, TailPentagonPairY4, which was
  proved from MF's `assocNat_assocInv_first_demate` and a triangle identity; the twin route through `k16Gen_assocUnit_mate₂` (AssocUnitMate)
  is also open.)
  USE in R4a Phase C (hand LA): on the left side L⁵ (TailPentagonPairY4K) the atoms `g3 = k16Gen X' X (assoc Y' Y Ez)` (as `assocNat⁻¹`,
  `tensorIdLeft`), `L3a/b = k16Gen X' X (assocInv Y' Y Ez)` and `whiskerLeftEquivUnit (X' ⊗ X) (assocUnit Y' Y Ez)` inverted (after the
  exchange of `η⁻¹_{X',X,Ey⊗Ez}` and M2's squares past it) are rewritten, with `X := X'`, `Y := X`, `V := Ey ⊗ Ez`, `V' := Y' ⊗ (Y ⊗ Ez)`,
  `f := assoc Y' Y Ez`, `g := assocInv Y' Y Ez`, `ι := assocUnit Y' Y Ez`, into the right side's in-slot cancellation
  `a_{X',X,Ey⊗Ez} ◁ (whiskerLeftEquivUnit X' (whiskerLeftEquivUnit X (assocUnit Y' Y Ez))).inv` (the last atom of `fiveStrand⁻¹` pushed
  through the slot `U_{X'} ⊗ −`, `fiveStrand_inv_tensorLeft_normal`).
* `k6Gen_eq_assocNatFirst_mate`: the first-slot a•-square `k6Gen g A W` (`assocInvNat g U U` inverted + `tensorIdRight`) is the mate of the
  first-slot a-square `assocNatFirst g A W` (`assocNat g U U` + `tensorIdRight`) along `a_{X,A,W} ⊣ a•_{X,A,W}` and `a_{Y,A,W} ⊣ a•_{Y,A,W}`:
  insert `η_{Y,A,W}`, apply the a-square, cancel with `ε_{X,A,W}`.
  Proof in words: `assocInvNat` is the naturality cell of the inverse transformation `(assocEquiv B).inv`, the mate of `assocNat` (the
  project's `assocInvNat_*` lemmas of SlotRemovalSteps / DualPairHomEquiv give it as the conjugate of `assocNat⁻¹` by the unit and the
  counit); `tensorIdRight` passes through the whiskers; the triangle identities of AssocEquivTriangles close the zigzag.
  USE in R4a Phase C: the left side's `k6GenRight (assocInv X' X Y') Y Z' Z` inverted (M2's square under `− ⊗ U_Z`) is, by
  `k6GenRight_eq_whiskerNatRight`, the slot of `(k6Gen (assocInv X' X Y') Y Z').hom` with tensorators; the right side's `chiSimp X' X Y' Y Z'`
  under `− ⊗ U_Z` (lv's `chiSimp_tensorRight_hom`) carries the a-square `assocNat (assocInv X' X Y') U U` + `tensorIdRight` =
  `assocNatFirst (assocInv X' X Y') Y Z'` in the same slot; the brick with `g := assocInv X' X Y'` (`X := X' ⊗ Bx`, `Y := Ex ⊗ Y'`), `A := Y`,
  `W := Z'` turns the one into the other up to the zigzag `η_{Ex⊗Y',Y,Z'}`, `ε_{X'⊗Bx,Y,Z'}`, which the matching cancels against the right
  side's own `η_{Ex⊗Y',Y,Z'}` (the unit of its `pentShiftRight (X' ⊗ X) Y' Y Z'`) and counit letters.
Binder `MonoidalBicategoryWeak`; namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **A unit pair through the two last-slot squares of `a`** (the last-slot twin of `assocNatFirst_counit_pair`): for `ι : 𝟙 V ≅ f ≫ g`, the
letters `U_X ⊗ (U_Y ⊗ f)`, `U_X ⊗ (U_Y ⊗ g)` carried past `a_{X,Y,V}` by `k16Gen X Y f`, `k16Gen X Y g` and cancelled there by
`(whiskerLeftEquivUnit (X ⊗ Y) ι)⁻¹` equal the pair cancelled in place by `(whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y ι))⁻¹` under `a ◁`. -/
theorem k16Gen_unit_pair (X Y : B) {V V' : B} {f : V ⟶ V'} {g : V' ⟶ V} (ι : 𝟙 V ≅ f ≫ g) :
    (𝟙 _ ⊗≫ (k16Gen X Y f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ⊗≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (k16Gen X Y g).hom ⊗≫
        (whiskerLeftEquivUnit (X ⊗ Y) ι).inv ▷ assoc X Y V ⊗≫ 𝟙 _ :
        assoc X Y V ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ⟶ assoc X Y V) =
      (𝟙 _ ⊗≫ assoc X Y V ◁ (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y ι)).inv ⊗≫ 𝟙 _ :
        assoc X Y V ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ⟶ assoc X Y V) := by
  -- `⊗` on a composite in the second slot splits (the instance of `tensor_map₂_prod_id_comp` needed here)
  have split : ∀ {a b c : Y ⊗ V ⟶ Y ⊗ V} (p : a ⟶ b) (q : b ⟶ c),
      (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (p ≫ q) : (𝟙 X ×ₘ a) ⟶ (𝟙 X ×ₘ c)) =
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ p : (𝟙 X ×ₘ a) ⟶ (𝟙 X ×ₘ b)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ q : (𝟙 X ×ₘ b) ⟶ (𝟙 X ×ₘ c)) := by
    intro a b c p q
    rw [← PrelaxFunctor.map₂_comp, prod_comp, Category.comp_id]
  have e1 : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom : (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g)))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).inv : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))) ⟶ (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g)))) = 𝟙 _ := by
    rw [← split, Iso.hom_inv_id, ← prod_id, PrelaxFunctor.map₂_id]
  have e2 : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((tensorFun B).mapId (Y, V)).inv : (𝟙 X ×ₘ 𝟙 (Y ⊗ V)) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((tensorFun B).mapId (Y, V)).hom : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V)) ⟶ (𝟙 X ×ₘ 𝟙 (Y ⊗ V))) = 𝟙 _ := by
    rw [← split, Iso.inv_hom_id, ← prod_id, PrelaxFunctor.map₂_id]
  -- (i) the two squares with the tensorators are the square at `f ≫ g` (`k16Gen_comp`, solved for the squares)
  have hG : assoc X Y V ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom : (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))))) ≫ (k16Gen X Y (f ≫ g)).hom = (α_ _ _ _).inv ≫ (k16Gen X Y f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (k16Gen X Y g).hom ≫ (α_ _ _ _).inv ≫ (tensorLeftComp (X ⊗ Y) f g).hom ▷ assoc X Y V := by
    rw [k16Gen_comp, ← Category.assoc, ← whiskerLeft_comp]
    have e : ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom : (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))))) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).inv : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))) ⟶ (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g)))) ≫ (tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).inv) = 𝟙 _ := by
      simp only [Category.assoc, reassoc_of% e1, Iso.hom_inv_id]
    rw [e, whiskerLeft_id, Category.id_comp]
  -- (iii) the square at the identity letter is the unit swap of the unit constraints (`assocNat_id_id_id`)
  have hI : (k16Gen X Y (𝟙 V)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, V)).hom ▷ assoc X Y V =
      assoc X Y V ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((tensorFun B).mapId (Y, V)).hom : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V)) ⟶ (𝟙 X ×ₘ 𝟙 (Y ⊗ V))) ≫ ((tensorFun B).mapId (X, Y ⊗ V)).hom) ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
    have e2' : assoc X Y V ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((tensorFun B).mapId (Y, V)).inv : (𝟙 X ×ₘ 𝟙 (Y ⊗ V)) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V))) ≫ assoc X Y V ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((tensorFun B).mapId (Y, V)).hom : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V)) ⟶ (𝟙 X ×ₘ 𝟙 (Y ⊗ V))) = 𝟙 _ := by
      rw [← whiskerLeft_comp, e2, whiskerLeft_id]
    have e3 : assoc X Y V ◁ ((tensorFun B).mapId (X, Y ⊗ V)).inv ≫ assoc X Y V ◁ ((tensorFun B).mapId (X, Y ⊗ V)).hom =
        𝟙 _ := by
      rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
    simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    rw [← cancel_epi (assocNat (𝟙 X) (𝟙 Y) (𝟙 V)).hom]
    conv_rhs => rw [assocNat_id_id_id, unitSwapIso_hom]
    simp only [Iso.trans_hom, Iso.trans_inv, tlWhisk, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc,
      comp_whiskerRight, whiskerLeft_comp, Iso.hom_inv_id_assoc, reassoc_of% e2', reassoc_of% e3, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  -- (iv) the two units unfolded
  have hU1 : (whiskerLeftEquivUnit (X ⊗ Y) ι).inv = (tensorLeftComp (X ⊗ Y) f g).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ ι.inv : (𝟙 (X ⊗ Y) ×ₘ (f ≫ g)) ⟶ (𝟙 (X ⊗ Y) ×ₘ 𝟙 V)) ≫ ((tensorFun B).mapId (X ⊗ Y, V)).hom := by
    simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  have hU2 : (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y ι)).inv = (tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom : (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g)))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ ι.inv : (𝟙 Y ×ₘ (f ≫ g)) ⟶ (𝟙 Y ×ₘ 𝟙 V)) : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((tensorFun B).mapId (Y, V)).hom : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V)) ⟶ (𝟙 X ×ₘ 𝟙 (Y ⊗ V))) ≫ ((tensorFun B).mapId (X, Y ⊗ V)).hom := by
    simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
    rw [split, split]
    simp only [Category.assoc]
  -- the assembly: (i), the naturality of `k16Gen` at `ι⁻¹` (ii), (iii), the units
  calc _ = 𝟙 _ ⊗≫ ((α_ _ _ _).inv ≫ (k16Gen X Y f).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (α_ _ _ _).hom ≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (k16Gen X Y g).hom ≫ (α_ _ _ _).inv ≫ (tensorLeftComp (X ⊗ Y) f g).hom ▷ assoc X Y V) ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ ι.inv : (𝟙 (X ⊗ Y) ×ₘ (f ≫ g)) ⟶ (𝟙 (X ⊗ Y) ×ₘ 𝟙 V)) ▷ assoc X Y V ⊗≫ ((tensorFun B).mapId (X ⊗ Y, V)).hom ▷ assoc X Y V ⊗≫ 𝟙 _ := by
        rw [hU1]; bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y V ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom : (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))))) ⊗≫ ((k16Gen X Y (f ≫ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ ι.inv : (𝟙 (X ⊗ Y) ×ₘ (f ≫ g)) ⟶ (𝟙 (X ⊗ Y) ×ₘ 𝟙 V)) ▷ assoc X Y V) ⊗≫
          ((tensorFun B).mapId (X ⊗ Y, V)).hom ▷ assoc X Y V ⊗≫ 𝟙 _ := by
        rw [← hG]; bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y V ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom : (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))))) ⊗≫ assoc X Y V ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ ι.inv : (𝟙 Y ×ₘ (f ≫ g)) ⟶ (𝟙 Y ×ₘ 𝟙 V)) : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V))) ⊗≫
          ((k16Gen X Y (𝟙 V)).hom ≫ ((tensorFun B).mapId (X ⊗ Y, V)).hom ▷ assoc X Y V) ⊗≫ 𝟙 _ := by
        rw [← k16Gen_natural X Y ι.inv]; bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y V ◁ ((tensorLeftComp X (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorLeftComp Y f g).hom : (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ f) ≫ (𝟙 Y ⊗ₘ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))))) ⊗≫ assoc X Y V ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ ι.inv : (𝟙 Y ×ₘ (f ≫ g)) ⟶ (𝟙 Y ×ₘ 𝟙 V)) : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ (f ≫ g))) ⟶ (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V))) ⊗≫ assoc X Y V ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((tensorFun B).mapId (Y, V)).hom : (𝟙 X ×ₘ (𝟙 Y ⊗ₘ 𝟙 V)) ⟶ (𝟙 X ×ₘ 𝟙 (Y ⊗ V))) ≫ ((tensorFun B).mapId (X, Y ⊗ V)).hom) ⊗≫ 𝟙 _ := by
        rw [hI]; bicategory
    _ = _ := by
        rw [hU2]; bicategory

/-- **The first-slot a•-square as the mate of the a-square**: `(k6Gen g A W).hom` — `a•_{X,A,W} ⊙ ((g ⊗ U_A) ⊗ U_W) ⟶ (g ⊗ U_{A⊗W}) ⊙ a•_{Y,A,W}` — is
the unit `η_{Y,A,W}` inserted behind, the a-square `assocNatFirst g A W` under `a•_{X,A,W} ◁ (− ▷ a•_{Y,A,W})`, the counit `ε_{X,A,W}` in front. -/
theorem k6Gen_eq_assocNatFirst_mate {X Y : B} (g : X ⟶ Y) (A W : B) :
    (k6Gen g A W).hom =
      (𝟙 _ ⊗≫ (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (assocUnit Y A W).hom ⊗≫
        assocInv X A W ◁ ((assocNatFirst g A W).hom ▷ assocInv Y A W) ⊗≫
        (assocCounit X A W).hom ▷ ((g ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y A W) ⊗≫ 𝟙 _ :
        assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⟶ (g ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y A W) := by
  -- the counit-form compatibility of the a•-square `N' = assocInvNat g 𝟙 𝟙` with the a-square `N = assocNat g 𝟙 𝟙`
  have CM := assocCounit_isModif g (𝟙 A) (𝟙 W)
  simp only [IsModif, compNat, idNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at CM
  have star : (α_ _ _ _).hom ≫ assocInv X A W ◁ (assocNat g (𝟙 A) (𝟙 W)).hom ≫ (α_ _ _ _).inv ≫
        (assocCounit X A W).hom ▷ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) =
      (assocInvNat g (𝟙 A) (𝟙 W)).inv ▷ assoc Y A W ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (assocCounit Y A W).hom ≫
        (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [CM]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  -- the same with the unit constraint `tensorIdRight` in place: `k6Gen ▷ a_Y ; α ; x' ◁ ε_Y = α ; a•_X ◁ assocNatFirst ; α⁻¹ ; ε_X ▷ x' ; λ ; ρ⁻¹`
  have H : (k6Gen g A W).hom ▷ assoc Y A W ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (assocCounit Y A W).hom =
      (α_ _ _ _).hom ≫ assocInv X A W ◁ (assocNatFirst g A W).hom ≫ (α_ _ _ _).inv ≫
        (assocCounit X A W).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W)) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    simp only [k6Gen, assocNatFirst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
      whiskerLeft_comp, Category.assoc]
    calc _ = (assocInvNat g (𝟙 A) (𝟙 W)).inv ▷ assoc Y A W ≫ (α_ _ _ _).hom ≫
          ((tensorIdRight g A W).hom ▷ (assocInv Y A W ≫ assoc Y A W) ≫ (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (assocCounit Y A W).hom) := by
          bicategory
      _ = (assocInvNat g (𝟙 A) (𝟙 W)).inv ▷ assoc Y A W ≫ (α_ _ _ _).hom ≫
          ((g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (assocCounit Y A W).hom ≫ (tensorIdRight g A W).hom ▷ 𝟙 _) := by
          rw [← whisker_exchange]
      _ = ((assocInvNat g (𝟙 A) (𝟙 W)).inv ▷ assoc Y A W ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (assocCounit Y A W).hom ≫
          (ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ _).hom ≫ (tensorIdRight g A W).hom ≫ (ρ_ _).inv := by
          bicategory
      _ = ((α_ _ _ _).hom ≫ assocInv X A W ◁ (assocNat g (𝟙 A) (𝟙 W)).hom ≫ (α_ _ _ _).inv ≫
          (assocCounit X A W).hom ▷ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ≫ (λ_ _).hom ≫ (tensorIdRight g A W).hom ≫ (ρ_ _).inv := by
          rw [star]
      _ = (α_ _ _ _).hom ≫ assocInv X A W ◁ (assocNat g (𝟙 A) (𝟙 W)).hom ≫ (α_ _ _ _).inv ≫
          ((assocInv X A W ≫ assoc X A W) ◁ (tensorIdRight g A W).hom ≫ (assocCounit X A W).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W))) ≫
          (λ_ _).hom ≫ (ρ_ _).inv := by
          rw [whisker_exchange]
          bicategory
      _ = _ := by
          bicategory
  -- the mate formula from `H` and the right triangle of `a_{Y,A,W} ⊣ a•_{Y,A,W}` (the argument of `eq_vmate_of_whiskerRight`, inlined)
  have tri := assocUnit_assocCounit_right Y A W
  calc (k6Gen g A W).hom
      = 𝟙 _ ⊗≫ (k6Gen g A W).hom ▷ 𝟙 _ ⊗≫
          (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (assocInv Y A W ◁ (assocUnit Y A W).hom ≫ (α_ _ _ _).inv ≫
            (assocCounit Y A W).hom ▷ assocInv Y A W) ⊗≫ 𝟙 _ := by
        rw [tri]; bicategory
    _ = 𝟙 _ ⊗≫ ((k6Gen g A W).hom ▷ 𝟙 _ ≫ ((g ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y A W) ◁ (assocUnit Y A W).hom) ⊗≫
          (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ ((assocCounit Y A W).hom ▷ assocInv Y A W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (assocUnit Y A W).hom ≫
            (k6Gen g A W).hom ▷ (assoc Y A W ≫ assocInv Y A W)) ⊗≫
          (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ ((assocCounit Y A W).hom ▷ assocInv Y A W) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (assocUnit Y A W).hom ⊗≫
          ((k6Gen g A W).hom ▷ assoc Y A W ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (assocCounit Y A W).hom) ▷ assocInv Y A W ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (assocUnit Y A W).hom ⊗≫
          ((α_ _ _ _).hom ≫ assocInv X A W ◁ (assocNatFirst g A W).hom ≫ (α_ _ _ _).inv ≫
            (assocCounit X A W).hom ▷ (g ⊗ₘ 𝟙 (A ⊗ W)) ≫ (λ_ _).hom ≫ (ρ_ _).inv) ▷ assocInv Y A W ⊗≫ 𝟙 _ := by
        rw [H]
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory
