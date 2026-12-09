import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBoxLeftAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The left scalar box read behind `L`, and the left twin of the mate square at the scalar

Two definitions and two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand S1W, 2026-12-02; the text is generated, by
G4's script `lean/.sandbox/G4/s1_unit_S1U/tools/port_mate_L.py`: do not edit, change the generator). They are the LEFT twins of
`boxOfRunit` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`) and of `boxOfRunitL`, `boxOfRunitL_hom`, `k16Rho_boxOfRunit`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`), which read the right scalar box next to the right unitor.

## In words

`I` is the unit 0-cell, `U` an identity 1-cell, `L`, `L•` the left unitor and its adjoint inverse, `a•` the adjoint inverse of the
associator. The LEFT SCALAR BOX of a scalar `s : I ⟶ I` at a 0-cell `X` is `scalarBoxL s = L•_X ⊙ (s ⊗ U_X) ⊙ L_X`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`, which reads the bare block `s ⊗ U_X` as a box in front of `L•_X`,
`boxOfLunitInv`). Here the bare block is read as a box BEHIND `L`:

* `boxOfLunit X s : (s ⊗ U_X) ⊙ L_X ≅ L_X ⊙ scalarBoxL s` — the unit `lUnit X : 𝟙 ≅ L_X ⊙ L•_X` of the adjoint equivalence `L ⊣ L•`
  inserted in front of the block (a unitor, the unit whiskered, an associator).
* `boxOfLunitR A W s : ((s ⊗ U_A) ⊗ U_W) ⊙ (L_A ⊗ U_W) ≅ (L_A ⊗ U_W) ⊙ (scalarBoxL s ⊗ U_W)` — `boxOfLunit A s` under `− ⊗ U_W`, between
  the two tensorators `tensorRightComp`.
* `boxOfLunitR_hom A W s` — `boxOfLunitR A W s` is the unit `lunitUnitR A W` of the whiskered equivalence `L_A ⊗ U_W ⊣ L•_A ⊗ U_W`
  (`Cattrace.Bicategory.Monoidal.ScalarBoxLeftAssoc`), whiskered, between the tensorators:
  `tensorRightComp (s ⊗ U_A) L_A W`, a unitor, `lunitUnitR A W ▷ (((s ⊗ U_A) ⊙ L_A) ⊗ U_W)`, an associator,
  `(L_A ⊗ U_W) ◁ tensorRightComp L•_A ((s ⊗ U_A) ⊙ L_A) W`.
* `k6Tau_boxOfLunit A W s` — THE MATE SQUARE AT THE SCALAR, LEFT. `k6Tau A W s` is the pseudonaturality of `a•` at `(s, U_A, U_W)`
  with the unit constraint of `⊗` (the cell `k6Gen s A W`, called (k6) in the declaration docstrings), followed by Stay's `λ_{A,W}` in
  the form
  `leftTwoUnitorAssocInv A W : a•_{I,A,W} ⊙ (L_A ⊗ U_W) ≅ L_{A⊗W}`. The square: `k6Tau A W s`, then the box read behind `L_{A⊗W}`
  (`boxOfLunit (A ⊗ W) s`), is the box read behind `L_A ⊗ U_W` (`boxOfLunitR A W s`), then
  `scalarBoxLTensorRight A W s : scalarBoxL_A s ⊗ U_W ≅ scalarBoxL_{A⊗W} s`, then `leftTwoUnitorAssocInv A W`.

No datum of a dualizable 0-cell, no braiding and no duality 2-cell occurs.

## The class

All four declarations bind `MonoidalBicategoryWeak`.

## Proofs

* `boxOfLunitR_hom`: `⊗.map₂ (−, 𝟙)` is functorial and carries the three factors of `boxOfLunit A s` into the slot `− ⊗ U_W` by
  `tensorRight_map₂_leftUnitor_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRight`),
  `tensorRight_map₂_whiskerRight_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`) and
  `tensorRight_map₂_associator` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`); the adjacent tensorators
  cancel.
* `k6Tau_boxOfLunit`: `boxOfLunitR_hom`; `scalarBoxLTensorRight_hom A W s` (the box under `− ⊗ U_W` with `k6Tau` as its last cell) and
  the mate `leftTwoUnitor_mate A W` — the unit of `L_A ⊗ U_W` behind `a•_{I,A,W}`, carried by `lunitInvTensor A W` and
  `leftTwoUnitorAssocInv A W`, is the unit of `L` at `A ⊗ W` (both: `Cattrace.Bicategory.Monoidal.ScalarBoxLeftAssoc`);
  three interchanges (`whisker_exchange`) and the cancellation of two tensorators against their inverses.

**Source.** No document states it; these are bookkeeping cells of the scalar-head square of G4's direct route for the weak big
square. They are used in `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBMain`,
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxNatUnit`, `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTransfer`
and `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTensorRight`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The bare scalar block next to `L_X` read as a left scalar box behind it: `(s ⊗ U_X) ≫ L_X ≅ L_X ≫ scalarBoxL s`, by the unit of
`L ⊣ L•` at `X` (the mirror of `boxOfRunit`). -/
def boxOfLunit (X : B) (s : unitObj B ⟶ unitObj B) :
    (s ⊗ₘ 𝟙 X) ≫ lunit X ≅ lunit X ≫ scalarBoxL s :=
  (λ_ _).symm ≪≫ whiskerRightIso (lUnit X) ((s ⊗ₘ 𝟙 X) ≫ lunit X) ≪≫ α_ _ _ _

/-- `boxOfLunit A s` under `− ⊗ U_W`: `((s ⊗ U_A) ⊗ U_W) ≫ (L_A ⊗ U_W) ≅ (L_A ⊗ U_W) ≫ (scalarBoxL s ⊗ U_W)` (the mirror of
`boxOfRunitL`). -/
def boxOfLunitR (A W : B) (s : unitObj B ⟶ unitObj B) :
    ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W) ≅ (lunit A ⊗ₘ 𝟙 W) ≫ (scalarBoxL (X := A) s ⊗ₘ 𝟙 W) :=
  tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W ≪≫ (tensorFun B).map₂Iso (Iso.prod (boxOfLunit A s) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (lunit A) (scalarBoxL s) W).symm

/-- `boxOfLunitR` is the whiskered unit `lunitUnitR A W` between the tensorators (the unit, whisker and associator laws of
`− ⊗ U_W`). -/
theorem boxOfLunitR_hom (A W : B) (s : unitObj B ⟶ unitObj B) :
    (boxOfLunitR A W s).hom =
      (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).hom ≫ (λ_ _).inv ≫
        (lunitUnitR A W).hom ▷ (((s ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (lunit A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).hom := by
  have e : (((λ_ ((s ⊗ₘ 𝟙 A) ≫ lunit A)).inv ≫ (lUnit A).hom ▷ ((s ⊗ₘ 𝟙 A) ≫ lunit A) ≫
        (α_ (lunit A) (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A)).hom) ×ₘ 𝟙 (𝟙 W)) =
      ((λ_ ((s ⊗ₘ 𝟙 A) ≫ lunit A)).inv ×ₘ 𝟙 (𝟙 W)) ≫ (((lUnit A).hom ▷ ((s ⊗ₘ 𝟙 A) ≫ lunit A)) ×ₘ 𝟙 (𝟙 W)) ≫
        ((α_ (lunit A) (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A)).hom ×ₘ 𝟙 (𝟙 W)) :=
    Prod.ext (by simp) (by simp)
  simp only [boxOfLunitR, boxOfLunit, lunitUnitR, whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, tensorRight_map₂_leftUnitor_inv,
    tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The mate square at the scalar, left**: `(k6)` at `s`, `λ_{A,W}`, then the box behind `L_{A⊗W}` is the box behind `L_A ⊗ U_W`
(`boxOfLunitR`), `scalarBoxLTensorRight`, then `λ_{A,W}` — the mate `leftTwoUnitor_mate` and three interchanges (the left
twin of `k16Rho_boxOfRunit`, ported). -/
theorem k6Tau_boxOfLunit (A W : B) (s : unitObj B ⟶ unitObj B) :
    k6Tau A W s ≫ (boxOfLunit (A ⊗ W) s).hom =
      𝟙 _ ⊗≫ assocInv (unitObj B) A W ◁ (boxOfLunitR A W s).hom ⊗≫
        (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (scalarBoxLTensorRight A W s).hom ⊗≫
        (leftTwoUnitorAssocInv A W).hom ▷ scalarBoxL (X := A ⊗ W) s ⊗≫ 𝟙 _ := by
  have hb : (boxOfLunit (A ⊗ W) s).hom =
      (λ_ _).inv ≫ (lUnit (A ⊗ W)).hom ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W)) ≫ (α_ _ _ _).hom := rfl
  have hex1 : (lunitUnitR A W).hom ▷ (((s ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 W) ≫
        ((lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W)) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv =
      𝟙 ((unitObj B ⊗ A) ⊗ W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv ≫
        (lunitUnitR A W).hom ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) := by
    rw [← whisker_exchange]
  have hex2 : ((assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ≫ lunitInv (A ⊗ W)) ◁ k6Tau A W s ≫
        ((leftTwoUnitorAssocInv A W).hom ▷ lunitInv (A ⊗ W)) ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W)) =
      ((leftTwoUnitorAssocInv A W).hom ▷ lunitInv (A ⊗ W)) ▷
          ((assocInv (unitObj B) A W ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ≫ (lunit A ⊗ₘ 𝟙 W)) ≫
        (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ k6Tau A W s := by
    rw [whisker_exchange]
  have hex3 : (lUnit (A ⊗ W)).hom ▷ ((assocInv (unitObj B) A W ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ≫ (lunit A ⊗ₘ 𝟙 W)) ≫
        (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ k6Tau A W s =
      𝟙 (unitObj B ⊗ (A ⊗ W)) ◁ k6Tau A W s ≫
        (lUnit (A ⊗ W)).hom ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W)) := by
    rw [← whisker_exchange]
  have hc1 : (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).hom ≫ (λ_ _).inv ≫ 𝟙 ((unitObj B ⊗ A) ⊗ W) ◁
        (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv = (λ_ _).inv := by
    simp
  rw [hb, boxOfLunitR_hom, scalarBoxLTensorRight_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ assocInv (unitObj B) A W ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).hom ⊗≫
          assocInv (unitObj B) A W ◁ ((lunitUnitR A W).hom ▷ (((s ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 W) ≫
            ((lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W)) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv) ⊗≫
          (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁
            (lunitInvTensor A W).hom ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ⊗≫
          (((assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ≫ lunitInv (A ⊗ W)) ◁ k6Tau A W s ≫
            ((leftTwoUnitorAssocInv A W).hom ▷ lunitInv (A ⊗ W)) ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W))) ⊗≫ 𝟙 _ := by
        have hc : (tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).hom ≫
            (tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv = 𝟙 _ := Iso.hom_inv_id _
        calc _ = 𝟙 _ ⊗≫ assocInv (unitObj B) A W ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).hom ⊗≫
              assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ▷ (((s ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 W) ⊗≫
              (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁
                ((tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).hom ≫
                  (tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv) ⊗≫
              (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W)) ◁
                (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv ⊗≫
              (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁
                (lunitInvTensor A W).hom ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ⊗≫
              ((assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ≫ lunitInv (A ⊗ W)) ◁ k6Tau A W s ⊗≫
              ((leftTwoUnitorAssocInv A W).hom ▷ lunitInv (A ⊗ W)) ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W)) ⊗≫ 𝟙 _ := by
              bicategory
          _ = _ := by
              rw [hc]
              bicategory
    _ = 𝟙 _ ⊗≫ assocInv (unitObj B) A W ◁ ((tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).hom ≫ (λ_ _).inv ≫
            𝟙 ((unitObj B ⊗ A) ⊗ W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv) ⊗≫
          (assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ⊗≫
            (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ⊗≫
            (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W)) ▷
              (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ⊗≫
          (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ k6Tau A W s ⊗≫ 𝟙 _ := by
        rw [hex1, hex2]
        bicategory
    _ = 𝟙 _ ⊗≫ ((lUnit (A ⊗ W)).hom ▷ ((assocInv (unitObj B) A W ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ≫ (lunit A ⊗ₘ 𝟙 W)) ≫
            (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ k6Tau A W s) ⊗≫ 𝟙 _ := by
        rw [hc1, leftTwoUnitor_mate]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (unitObj B ⊗ (A ⊗ W)) ◁ k6Tau A W s ≫
            (lUnit (A ⊗ W)).hom ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W))) ⊗≫ 𝟙 _ := by
        rw [hex3]
    _ = _ := by bicategory

end Cattrace.MonoidalBicategory
