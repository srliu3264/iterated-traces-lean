import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# The mate of the left 2-unitor and the left scalar box under `− ⊗ U_W`

Two definitions and four theorems, proved (by SHEAF G4 hand N3C, 2026-12-02; the declarations after the first two are generated, by the
script `lean/.sandbox/G4/scalar_tail_N3C/gen/port_mate.py`). `L_A` is the left unitor (`lunit A`), `L•_A` its adjoint inverse, `a•` the
adjoint inverse of the associator (`assocInv`), `I` the unit 0-cell. The left 2-unitor enters in the form
`leftTwoUnitorAssocInv A W : a•_{I,A,W} ⊙ (L_A ⊗ U_W) ≅ L_{A⊗W}`, and `lunitInvTensor A W : L•_A ⊗ U_W ≅ L•_{A⊗W} ⊙ a•_{I,A,W}` is the cell (k4)
of the chain `κ` of the lower shadow. No shadow datum, no event, no braiding.

* `lunitUnitR A W : 1 ≅ (L_A ⊗ U_W) ⊙ (L•_A ⊗ U_W)` — the unit of the whiskered equivalence, `whiskerRightEquivUnit (lUnit A) W`.
* `lunitInvTensor_hom_eq A W` — `lunitInvTensor A W` written out: the inverse counit `lCounit (A ⊗ W)`, the inverse of
  `leftTwoUnitorAssocInv A W`, the inverse unit `lunitUnitR A W`, with the associators and unitors between them. Proof: the landed
  `lunitInvTensor_eq` and `lunitAssocInv_eq_comp`, unfolding, `rfl`.
* `lunit_whiskerLeft_lCounit_inv X` — the left triangle identity of `L_X ⊣ L•_X`, solved for the inverse counit:
  `L_X ◁ (lCounit X)⁻¹ = ρ ≫ λ⁻¹ ≫ (lUnit X) ▷ L_X ≫ α`.
* **`leftTwoUnitor_mate A W`** — the mate of the left 2-unitor: the unit `lunitUnitR A W` behind `a•_{I,A,W}`, followed by
  `lunitInvTensor A W` and by `leftTwoUnitorAssocInv A W`, is the unit `lUnit (A ⊗ W)` of `L` at `A ⊗ W` in front of `a•_{I,A,W}` (up to
  coherence). Proof: `lunitInvTensor_hom_eq`, `lunit_whiskerLeft_lCounit_inv` at `A ⊗ W`, two interchanges and one cancellation. It is
  the left twin of `rightTwoUnitor_mate` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`).
* `k6Tau A W e : (a•_{V,A,W} ⊙ ((e ⊗ U_A) ⊗ U_W)) ⊙ (L_A ⊗ U_W) ⟶ (e ⊗ U_{A⊗W}) ⊙ L_{A⊗W}` for a 1-cell `e : V ⟶ I` — a 2-cell: the generic
  cell `k6Gen e A W` (the naturality of `a•` at `(e, U_A, U_W)` and the unit constraint `tensorIdRight`; written (k6) in the declaration
  docstrings), followed by `leftTwoUnitorAssocInv A W` behind `e ⊗ U_{A⊗W}`.
* `scalarBoxLTensorRight_hom A W s` — `scalarBoxLTensorRight A W s` with its last three cells (the inverse of `assocInvNat`,
  `leftTwoUnitorAssocInv`, `tensorIdRight`) read as `k6Tau A W s`: the two inverse tensorators, `lunitInvTensor A W`, then `k6Tau A W s`
  behind `L•_{A⊗W}`. Proof: one interchange and coherence.

`lunitUnitR`, `leftTwoUnitor_mate` and `k6Tau` are the left twins of `runitUnitL`, `rightTwoUnitor_mate` and `k16Rho`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`). The module serves the associator square `scalarHeadAssocSquareLo`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.AssocSquare`).

**The class.** Typed over and binding `MonoidalBicategoryWeak`.

**The landed facts used.** `lunitInvTensor_eq` and `lunitAssocInv_eq_comp` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop`);
`lunitInvTensor` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `leftTwoUnitorAssocInv`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`); `k6Gen` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells`);
`whiskerRightEquivUnit`, `lunitEquiv`, `assocInvNat`, `tensorIdRight` and `tensorRightComp` (`Cattrace.Bicategory.Monoidal.Struct`). The
cells of the route: `lUnit`, `lCounit` and `scalarBoxLTensorRight` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The unit of the whiskered equivalence `L_A ⊗ U_W ⊣ L•_A ⊗ U_W` (the twin of `runitUnitL`). -/
def lunitUnitR (A W : B) :
    𝟙 ((unitObj B ⊗ A) ⊗ W) ≅ (lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W) :=
  whiskerRightEquivUnit (lUnit A) W

/-- `lunitInvTensor A W` unfolded on the unit `lunitUnitR A W` and the counit of `L` at `A ⊗ W`: the mate of `λ_{A,W}` (in the form
`leftTwoUnitorAssocInv`). -/
theorem lunitInvTensor_hom_eq (A W : B) :
    (lunitInvTensor A W).hom =
      (λ_ _).inv ≫ (lCounit (A ⊗ W)).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        lunitInv (A ⊗ W) ◁ ((leftTwoUnitorAssocInv A W).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
          assocInv (unitObj B) A W ◁ (lunitUnitR A W).inv ≫ (ρ_ _).hom) := by
  rw [lunitInvTensor_eq, lunitAssocInv_eq_comp]
  simp only [varSrcFirst, leftTwoUnitorAssocInv, lunitUnitR, whiskerRightEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv]
  rfl

/-- The left triangle identity of `L_X ⊣ L•_X`, solved for the inverse counit. -/
theorem lunit_whiskerLeft_lCounit_inv (X : B) :
    lunit X ◁ (lCounit X).inv = (ρ_ _).hom ≫ (λ_ _).inv ≫ (lUnit X).hom ▷ lunit X ≫ (α_ _ _ _).hom := by
  have htri : (lUnit X).hom ▷ lunit X ⊗≫ lunit X ◁ (lCounit X).hom = (λ_ (lunit X)).hom ≫ (ρ_ (lunit X)).inv :=
    ((lunitEquiv B).app X).left_triangle_hom
  rw [← cancel_mono (lunit X ◁ (lCounit X).hom), whiskerLeft_inv_hom]
  have : ((ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫ (lUnit X).hom ▷ lunit X ≫ (α_ _ _ _).hom) ≫ lunit X ◁ (lCounit X).hom =
      (ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫ ((lUnit X).hom ▷ lunit X ⊗≫ lunit X ◁ (lCounit X).hom) := by
    bicategory
  rw [this, htri]
  simp

/-- **The mate of `λ_{A,W}`**: the unit of `L_A ⊗ U_W` behind `a•_{I,A,W}`, carried by `lunitInvTensor A W` and
`leftTwoUnitorAssocInv A W`, is the unit of `L` at `A ⊗ W` — `lunitInvTensor` is the mate of `λ` along these two units
(`lunitInvTensor_hom_eq`, the left triangle of `L_{A⊗W}`). The left twin of `rightTwoUnitor_mate`. -/
theorem leftTwoUnitor_mate (A W : B) :
    assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ⊗≫
        (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ⊗≫
        (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W) =
      𝟙 _ ⊗≫ (lUnit (A ⊗ W)).hom ▷ assocInv (unitObj B) A W ⊗≫ 𝟙 _ := by
  have hrIT := lunitInvTensor_hom_eq A W
  have htri := lunit_whiskerLeft_lCounit_inv (B := B) (A ⊗ W)
  have hexA : (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ≫
        (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W) =
      (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ lunit (A ⊗ W) ◁ (lunitInvTensor A W).hom := by
    rw [whisker_exchange]
  have hexC : 𝟙 (unitObj B ⊗ (A ⊗ W)) ◁ (assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ≫
          (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫
          (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) ≫
        (lUnit (A ⊗ W)).hom ▷ (lunit (A ⊗ W) ≫ (lunitInv A ⊗ₘ 𝟙 W)) =
      (lUnit (A ⊗ W)).hom ▷ (assocInv (unitObj B) A W ≫ 𝟙 ((unitObj B ⊗ A) ⊗ W)) ≫
        (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ (assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ≫
          (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫
          (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) := by
    rw [whisker_exchange]
  have hcancel : (assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ≫
          (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫
          (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) ≫
        (leftTwoUnitorAssocInv A W).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫
        (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).hom ≫
        assocInv (unitObj B) A W ◁ (lunitUnitR A W).inv =
      𝟙 (assocInv (unitObj B) A W ≫ 𝟙 ((unitObj B ⊗ A) ⊗ W)) := by
    simp
  calc _ = assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ⊗≫
          ((assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ≫
            (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W)) := by
        bicategory
    _ = assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ⊗≫
          ((leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ lunit (A ⊗ W) ◁ (lunitInvTensor A W).hom) := by
        rw [hexA]
    _ = assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ⊗≫ (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫
          (lunit (A ⊗ W) ◁ (lCounit (A ⊗ W)).inv) ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫
          (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ ((leftTwoUnitorAssocInv A W).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫
            (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).hom ≫
            assocInv (unitObj B) A W ◁ (lunitUnitR A W).inv) ⊗≫ 𝟙 _ := by
        rw [hrIT]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (unitObj B ⊗ (A ⊗ W)) ◁ (assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ≫
              (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫
              (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) ≫
            (lUnit (A ⊗ W)).hom ▷ (lunit (A ⊗ W) ≫ (lunitInv A ⊗ₘ 𝟙 W))) ⊗≫
          (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ ((leftTwoUnitorAssocInv A W).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫
            (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).hom ≫
            assocInv (unitObj B) A W ◁ (lunitUnitR A W).inv) ⊗≫ 𝟙 _ := by
        rw [htri]
        bicategory
    _ = 𝟙 _ ⊗≫ (lUnit (A ⊗ W)).hom ▷ assocInv (unitObj B) A W ⊗≫
          (lunit (A ⊗ W) ≫ lunitInv (A ⊗ W)) ◁ ((assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ≫
              (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫
              (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) ≫
            (leftTwoUnitorAssocInv A W).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫
            (α_ (assocInv (unitObj B) A W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).hom ≫
            assocInv (unitObj B) A W ◁ (lunitUnitR A W).inv) ⊗≫ 𝟙 _ := by
        rw [hexC]
        bicategory
    _ = _ := by
        rw [hcancel]
        bicategory

/-- `(k6)` at a 1-cell `e` into the unit, followed by `leftTwoUnitorAssocInv A W`:
`(a•_{V,A,W} ≫ ((e ⊗ U_A) ⊗ U_W)) ≫ (L_A ⊗ U_W) ⟶ (e ⊗ U_{A⊗W}) ≫ L_{A⊗W}` (the twin of `k16Rho`). -/
def k6Tau (A W : B) {V : B} (e : V ⟶ unitObj B) :
    (assocInv V A W ≫ ((e ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ≫ (lunit A ⊗ₘ 𝟙 W) ⟶ (e ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W) :=
  (k6Gen e A W).hom ▷ (lunit A ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (e ⊗ₘ 𝟙 (A ⊗ W)) ◁ (leftTwoUnitorAssocInv A W).hom

/-- `scalarBoxLTensorRight` with its last three cells (`assocInvNat⁻¹`, `leftTwoUnitorAssocInv`, `tensorIdRight`) read as `(k6)` at
`s` followed by `leftTwoUnitorAssocInv` (one interchange). -/
theorem scalarBoxLTensorRight_hom (A W : B) (s : unitObj B ⟶ unitObj B) :
    (scalarBoxLTensorRight A W s).hom =
      (tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv ≫
        (lunitInv A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv ⊗≫
        (lunitInvTensor A W).hom ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ⊗≫
        lunitInv (A ⊗ W) ◁ k6Tau A W s ⊗≫ 𝟙 _ := by
  have hex : (s ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (leftTwoUnitorAssocInv A W).hom ≫ (tensorIdRight s A W).hom ▷ lunit (A ⊗ W) =
      (tensorIdRight s A W).hom ▷ (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ≫
        (s ⊗ₘ 𝟙 (A ⊗ W)) ◁ (leftTwoUnitorAssocInv A W).hom := by
    rw [whisker_exchange]
  have hk : k6Tau A W s =
      ((assocInvNat s (𝟙 A) (𝟙 W)).inv ≫ (tensorIdRight s A W).hom ▷ assocInv (unitObj B) A W) ▷ (lunit A ⊗ₘ 𝟙 W) ≫
        (α_ _ _ _).hom ≫ (s ⊗ₘ 𝟙 (A ⊗ W)) ◁ (leftTwoUnitorAssocInv A W).hom := rfl
  rw [hk]
  simp only [scalarBoxLTensorRight, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.comp_id]
  calc _ = (tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv ≫
          (lunitInv A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv ⊗≫
          (lunitInvTensor A W).hom ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ⊗≫
          lunitInv (A ⊗ W) ◁ (assocInvNat s (𝟙 A) (𝟙 W)).inv ▷ (lunit A ⊗ₘ 𝟙 W) ⊗≫
          lunitInv (A ⊗ W) ◁ ((s ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ◁ (leftTwoUnitorAssocInv A W).hom ≫
            (tensorIdRight s A W).hom ▷ lunit (A ⊗ W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = (tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv ≫
          (lunitInv A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv ⊗≫
          (lunitInvTensor A W).hom ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ⊗≫
          lunitInv (A ⊗ W) ◁ (assocInvNat s (𝟙 A) (𝟙 W)).inv ▷ (lunit A ⊗ₘ 𝟙 W) ⊗≫
          lunitInv (A ⊗ W) ◁ ((tensorIdRight s A W).hom ▷ (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ≫
            (s ⊗ₘ 𝟙 (A ⊗ W)) ◁ (leftTwoUnitorAssocInv A W).hom) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by bicategory

end Cattrace.MonoidalBicategory
