import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The centrality of the right scalar box at `U_X ⊗ e` is its centrality at `e` under `U_X ⊗ −` — the proof of `ScalarBoxSqTensorLeft X e s`

One theorem, two lemmas and three formal lemmas, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02):

`TwoDualizableData.scalarBoxSqTensorLeft (X : B) (e : V ⟶ V') (s : I ⟶ I) : ScalarBoxSqTensorLeft X e s`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`,
where it is numbered (Q4)): with `[s]_V` the right scalar box, `sbn` its centrality and `STL` its reading under `U ⊗ −`
(`Cattrace.ScalarBox.scalarBox`, `Cattrace.ScalarBox.scalarBoxNat`, `Cattrace.ScalarBox.scalarBoxTensorLeft`, `Cattrace.Bicategory.Monoidal.ScalarBox`),

`STL(X, V) ▷ (U_X ⊗ e) ≫ sbn(U_X ⊗ e)` is `U_X ⊗ sbn(e)` between the two tensorators `tensorLeftComp`, then `(U_X ⊗ e) ◁ STL(X, V')`.

## The proof

By the transfer `scalarBoxSquare_of_shiftCell` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer`) at
`ℓ = U_X ⊗ e` the square follows from its hypothesis about the bare block `U ⊗ s`. That hypothesis is the formal lemma `scalarBoxSqBlock_transfer_abs` of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock`, with the interchanges of that module replaced by the images
under `U_X ⊗ −` (`whiskerNatLeft (𝟙 X) −`) of the three naturality squares of `e`, at:

* the evaluator shift `shiftCell (U_X ⊗ e) s` in letters, by the formal lemma `evaluatorShift_abs` from its definition, the two
  windows (`evalWindow`, `evalWindow_inv`, `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift`), the landed
  `k16Gen_evaluator_shift e s` (the slot cell through the evaluator strand) and the modification axiom of the 2-unitor `ρ` at
  `(U_X, e)` read backwards (`rightTwoUnitor_naturality_inv`, `rightTwoUnitorTgtNat_inv_eq`; all three in
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp`);
* `MonoidalBicategory.boxOfRunitL_window X e s` — the box behind `U_X ⊗ R` (`boxOfRunitL`,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`) against the images of the naturality squares of `e`. It comes from
  `MonoidalBicategory.boxOfRunit_isModif e s` — the unit square `boxOfRunit_scalarBoxNat e s`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`) read as a modification axiom (`IsModif`,
  `Cattrace.Bicategory.ComponentModification`) by the formal lemma `unitSquare_eq_modification_abs` —, carried through the pseudofunctor
  `U_X ⊗ −` (`IsModif.map₂`, `postNat_tensorLeft` of `Cattrace.Bicategory.Monoidal.ModificationAxioms`) between the tensorators
  (`tensorLeftComp_whiskerNatLeft_isModif_weak`,
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror`) and composed by the formal lemma
  `modification_trans₃_abs`.

The landed `whiskerNatLeft_id_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp`) writes the image of a square
under `U_X ⊗ −` through the two tensorators, which is the form of the proposition.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the statement module types the proposition; the two
lemmas bind `MonoidalBicategoryWeak`; the three formal lemmas hold in any bicategory. No braiding and no syllepsis occur.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- A unit square in the form of `boxOfRunit_scalarBoxNat` is the modification axiom of the 2-cells `A`, `A'` between the pastings of the
naturality squares. -/
theorem unitSquare_eq_modification_abs {C : Type u} [Bicategory.{w, v} C] {x y xi yi : C} {e : x ⟶ y} {eI : xi ⟶ yi}
    {r : xi ⟶ x} {r' : yi ⟶ y} {v : xi ⟶ xi} {v' : yi ⟶ yi} {b : x ⟶ x} {b' : y ⟶ y}
    {A : v ≫ r ⟶ r ≫ b} {A' : v' ≫ r' ⟶ r' ≫ b'} {S : b ≫ e ≅ e ≫ b'} {rn : eI ≫ r' ≅ r ≫ e} {bi : v ≫ eI ≅ eI ≫ v'}
    (h : A ▷ e ≫ (α_ _ _ _).hom ≫ r ◁ S.hom = (α_ _ _ _).hom ≫ v ◁ rn.inv ≫ (α_ _ _ _).inv ≫ bi.hom ▷ r' ≫
      (α_ _ _ _).hom ≫ eI ◁ A' ≫ (α_ _ _ _).inv ≫ rn.hom ▷ b' ≫ (α_ _ _ _).hom) :
    eI ◁ A' ≫ ((α_ eI r' b').inv ≫ rn.hom ▷ b' ≫ (α_ r e b').hom ≫ r ◁ S.inv ≫ (α_ r b e).inv) =
      ((α_ eI v' r').inv ≫ bi.inv ▷ r' ≫ (α_ v eI r').hom ≫ v ◁ rn.hom ≫ (α_ v r e).inv) ≫ A ▷ e := by
  have h' : eI ◁ A' ≫ (α_ _ _ _).inv ≫ rn.hom ▷ b' ≫ (α_ _ _ _).hom =
      ((α_ eI v' r').inv ≫ bi.inv ▷ r' ≫ (α_ v eI r').hom ≫ v ◁ rn.hom ≫ (α_ v r e).inv) ≫
        (A ▷ e ≫ (α_ _ _ _).hom ≫ r ◁ S.hom) := by
    rw [h]; simp
  calc _ = (eI ◁ A' ≫ (α_ _ _ _).inv ≫ rn.hom ▷ b' ≫ (α_ _ _ _).hom) ≫ r ◁ S.inv ≫ (α_ r b e).inv := by
        simp only [Category.assoc]
    _ = _ := by rw [h']; simp

/-- Three modification axioms in a row (the third given for the inverse 2-cells), solved for the inverse squares at the two ends. -/
theorem modification_trans₃_abs {C : Type u} [Bicategory.{w, v} C] {P Q R S : C} {x : P ⟶ Q} {y : S ⟶ R}
    {s0 s1 s2 s3 : Q ⟶ R} {t0 t1 t2 t3 : P ⟶ S}
    {n0 : x ≫ s0 ≅ t0 ≫ y} {n1 : x ≫ s1 ≅ t1 ≫ y} {n2 : x ≫ s2 ≅ t2 ≫ y} {n3 : x ≫ s3 ≅ t3 ≫ y}
    {θ1 : s0 ⟶ s1} {θ2 : s1 ⟶ s2} {τ3 : s3 ≅ s2} {φ1 : t0 ⟶ t1} {φ2 : t1 ⟶ t2} {σ3 : t3 ≅ t2}
    (h1 : x ◁ θ1 ≫ n1.hom = n0.hom ≫ φ1 ▷ y) (h2 : x ◁ θ2 ≫ n2.hom = n1.hom ≫ φ2 ▷ y)
    (h3 : x ◁ τ3.hom ≫ n2.hom = n3.hom ≫ σ3.hom ▷ y) :
    n0.inv ≫ x ◁ (θ1 ≫ θ2 ≫ τ3.inv) = (φ1 ≫ φ2 ≫ σ3.inv) ▷ y ≫ n3.inv := by
  have h3' : x ◁ τ3.inv ≫ n3.hom = n2.hom ≫ σ3.inv ▷ y := by
    rw [← cancel_mono (σ3.hom ▷ y), Category.assoc, Category.assoc, inv_hom_whiskerRight, Category.comp_id, ← h3,
      whiskerLeft_inv_hom_assoc]
  have key : x ◁ (θ1 ≫ θ2 ≫ τ3.inv) ≫ n3.hom = n0.hom ≫ (φ1 ≫ φ2 ≫ σ3.inv) ▷ y := by
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [h3', reassoc_of% h2, reassoc_of% h1]
  rw [Iso.inv_comp_eq, ← Category.assoc n0.hom, Iso.eq_comp_inv]
  exact key

/-- The evaluator shift in letters, formally: from its definition `hdef`, the two windows `hWX`, `hWY`, the naturality `hρ` of
`a ⊙ (U ⊗ R)` at `ℓ` (inverse form) and the slot cell through the strand `hK`. -/
theorem evaluatorShift_abs {C : Type u} [Bicategory.{w, v} C] {xw yw xwi ywi xwI ywI : C}
    {ℓ : xw ⟶ yw} {ℓI : xwI ⟶ ywI} {cI : xwi ⟶ ywi} {aX : xwI ⟶ xwi} {aY : ywI ⟶ ywi}
    {uX : xwi ⟶ xw} {uY : ywi ⟶ yw} {vX : xwi ⟶ xwi} {vY : ywi ⟶ ywi}
    {rP : xwI ⟶ xw} {rQ : ywI ⟶ yw} {tP : xwI ⟶ xwI} {tQ : ywI ⟶ ywI}
    {biR : uX ≫ ℓ ≅ cI ≫ uY} {biV : vX ≫ cI ≅ cI ≫ vY}
    {anf : ℓI ≫ aY ≅ aX ≫ cI}
    {ρX : rP ≅ aX ≫ uX} {ρY : rQ ≅ aY ≫ uY} {rn : ℓI ≫ rQ ≅ rP ≫ ℓ}
    {kX : aX ≫ vX ≅ tP ≫ aX} {kY : aY ≫ vY ≅ tQ ≫ aY} {bi : tP ≫ ℓI ≅ ℓI ≫ tQ}
    {WX : tP ≫ rP ≅ aX ≫ (vX ≫ uX)} {WY : tQ ≫ rQ ≅ aY ≫ (vY ≫ uY)}
    {sh : (aX ≫ (vX ≫ uX)) ≫ ℓ ⟶ ℓI ≫ (aY ≫ (vY ≫ uY))}
    (hdef : sh = 𝟙 _ ⊗≫ WX.inv ▷ ℓ ⊗≫ tP ◁ rn.inv ⊗≫ bi.hom ▷ rQ ⊗≫ ℓI ◁ WY.hom ⊗≫ 𝟙 _)
    (hWX : WX.inv = (α_ _ _ _).inv ≫ kX.hom ▷ uX ≫ (α_ _ _ _).hom ≫ tP ◁ ρX.inv)
    (hWY : WY.hom = tQ ◁ ρY.hom ≫ (α_ _ _ _).inv ≫ kY.inv ▷ uY ≫ (α_ _ _ _).hom)
    (hρ : ρX.inv ▷ ℓ ≫ rn.inv = (α_ _ _ _).hom ≫ aX ◁ biR.hom ≫ (α_ _ _ _).inv ≫ anf.inv ▷ uY ≫ (α_ _ _ _).hom ≫
      ℓI ◁ ρY.inv)
    (hK : kX.hom ▷ cI ≫ (α_ _ _ _).hom ≫ tP ◁ anf.inv ≫ (α_ _ _ _).inv ≫ bi.hom ▷ aY =
      (α_ _ _ _).hom ≫ aX ◁ biV.hom ≫ (α_ _ _ _).inv ≫ anf.inv ▷ vY ≫ (α_ _ _ _).hom ≫ ℓI ◁ kY.hom ≫ (α_ _ _ _).inv) :
    sh = 𝟙 _ ⊗≫ aX ◁ vX ◁ biR.hom ⊗≫ aX ◁ (biV.hom ▷ uY) ⊗≫ anf.inv ▷ (vY ≫ uY) ⊗≫ 𝟙 _ := by
  have hex1 : (tP ≫ ℓI) ◁ ρY.inv ≫ bi.hom ▷ rQ = bi.hom ▷ (aY ≫ uY) ≫ (ℓI ≫ tQ) ◁ ρY.inv := by
    rw [whisker_exchange]
  have hc1 : (ℓI ≫ tQ) ◁ ρY.inv ≫ (ℓI ≫ tQ) ◁ ρY.hom = 𝟙 _ := by rw [whiskerLeft_inv_hom]
  have hex2 : kX.hom ▷ (uX ≫ ℓ) ≫ (tP ≫ aX) ◁ biR.hom = (aX ≫ vX) ◁ biR.hom ≫ kX.hom ▷ (cI ≫ uY) := by
    rw [whisker_exchange]
  have hc2 : ℓI ◁ kY.hom ▷ uY ≫ ℓI ◁ kY.inv ▷ uY = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  rw [hdef, hWX, hWY]
  calc _ = 𝟙 _ ⊗≫ kX.hom ▷ (uX ≫ ℓ) ⊗≫ tP ◁ (ρX.inv ▷ ℓ ≫ rn.inv) ⊗≫ bi.hom ▷ rQ ⊗≫ (ℓI ≫ tQ) ◁ ρY.hom ⊗≫
          ℓI ◁ kY.inv ▷ uY ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ kX.hom ▷ (uX ≫ ℓ) ⊗≫ (tP ≫ aX) ◁ biR.hom ⊗≫ tP ◁ anf.inv ▷ uY ⊗≫
          ((tP ≫ ℓI) ◁ ρY.inv ≫ bi.hom ▷ rQ) ⊗≫ (ℓI ≫ tQ) ◁ ρY.hom ⊗≫ ℓI ◁ kY.inv ▷ uY ⊗≫ 𝟙 _ := by
        rw [hρ]; bicategory
    _ = 𝟙 _ ⊗≫ (kX.hom ▷ (uX ≫ ℓ) ≫ (tP ≫ aX) ◁ biR.hom) ⊗≫ tP ◁ anf.inv ▷ uY ⊗≫
          bi.hom ▷ (aY ≫ uY) ⊗≫ ((ℓI ≫ tQ) ◁ ρY.inv ≫ (ℓI ≫ tQ) ◁ ρY.hom) ⊗≫ ℓI ◁ kY.inv ▷ uY ⊗≫ 𝟙 _ := by
        rw [hex1]; bicategory
    _ = 𝟙 _ ⊗≫ (aX ≫ vX) ◁ biR.hom ⊗≫
          (kX.hom ▷ cI ≫ (α_ _ _ _).hom ≫ tP ◁ anf.inv ≫ (α_ _ _ _).inv ≫ bi.hom ▷ aY) ▷ uY ⊗≫
          ℓI ◁ kY.inv ▷ uY ⊗≫ 𝟙 _ := by
        rw [hex2, hc1]; bicategory
    _ = 𝟙 _ ⊗≫ (aX ≫ vX) ◁ biR.hom ⊗≫ aX ◁ biV.hom ▷ uY ⊗≫ anf.inv ▷ (vY ≫ uY) ⊗≫
          (ℓI ◁ kY.hom ▷ uY ≫ ℓI ◁ kY.inv ▷ uY) ⊗≫ 𝟙 _ := by
        rw [hK]; bicategory
    _ = _ := by
        rw [hc2]; bicategory

namespace MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The unit square `boxOfRunit_scalarBoxNat` as a modification axiom: `boxOfRunit` is a modification from "the bare block, then
`R`" to "`R`, then the box", at the 1-cell `e`. -/
theorem boxOfRunit_isModif {V V' : B} (e : V ⟶ V') (s : unitObj B ⟶ unitObj B) :
    IsModif (compNat (blockInterchange e s).symm (runitNat e)) (compNat (runitNat e) (scalarBoxNat e s).symm)
      (boxOfRunit V' s).hom (boxOfRunit V s).hom := by
  unfold IsModif
  rw [compNat_hom, compNat_hom]
  exact unitSquare_eq_modification_abs (boxOfRunit_scalarBoxNat e s)

/-- `boxOfRunit_scalarBoxNat` under `U_X ⊗ −`: the window of `boxOfRunitL` at the images of the naturality squares of `e`. -/
theorem boxOfRunitL_window (X : B) {V V' : B} (e : V ⟶ V') (s : unitObj B ⟶ unitObj B) :
    (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ (𝟙 V ⊗ₘ s)) ◁ (whiskerNatLeft (𝟙 X) (runitNat e)).inv ≫ (α_ _ _ _).inv ≫
        (whiskerNatLeft (𝟙 X) (blockInterchange e s).symm).inv ▷ (𝟙 X ⊗ₘ runit V') ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ (e ⊗ₘ 𝟙 (unitObj B))) ◁ (boxOfRunitL X V' s).hom =
      (boxOfRunitL X V s).hom ▷ (𝟙 X ⊗ₘ e) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ runit V) ◁ (whiskerNatLeft (𝟙 X) (scalarBoxNat e s).symm).inv ≫ (α_ _ _ _).inv ≫
        (whiskerNatLeft (𝟙 X) (runitNat e)).inv ▷ (𝟙 X ⊗ₘ scalarBox (X := V') s) ≫ (α_ _ _ _).hom := by
  have h1 := tensorLeftComp_whiskerNatLeft_isModif_weak (blockInterchange e s).symm (runitNat e) (𝟙 X)
  have h2 := IsModif.map₂ (tensorLeft X) (boxOfRunit_isModif e s)
  rw [postNat_tensorLeft, postNat_tensorLeft] at h2
  have h3 := tensorLeftComp_whiskerNatLeft_isModif_weak (runitNat e) (scalarBoxNat e s).symm (𝟙 X)
  unfold IsModif at h1 h2 h3
  have key := modification_trans₃_abs h1 h2 h3
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at key
  exact key

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Q4)** `ScalarBoxSqTensorLeft X e s`: the centrality of the scalar box at `U_X ⊗ e`, between the readings
`scalarBoxTensorLeft`, is its centrality at `e` under `U_X ⊗ −`. -/
theorem scalarBoxSqTensorLeft (X : B) {V V' : B} (e : V ⟶ V') (s : unitObj B ⟶ unitObj B) :
    ScalarBoxSqTensorLeft X e s := by
  have hρ : (rightTwoUnitor X V).inv ▷ (𝟙 X ⊗ₘ e) ≫ (runitNat (𝟙 X ⊗ₘ e)).inv =
      (α_ _ _ _).hom ≫ assoc X V (unitObj B) ◁ (whiskerNatLeft (𝟙 X) (runitNat e)).symm.hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X) e (𝟙 (unitObj B))).inv ▷ (𝟙 X ⊗ₘ runit V') ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ e) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X V').inv := by
    have h0 := rightTwoUnitor_naturality_inv (𝟙 X) e
    rw [rightTwoUnitorTgtNat_inv_eq] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  have hw := whiskerNatLeft_id_inv X (blockInterchange e s).symm
  rw [Iso.symm_inv] at hw
  have hK := k16Gen_evaluator_shift (X' := X) e s
  rw [← hw] at hK
  have hsh := evaluatorShift_abs (sh := shiftCell (𝟙 X ⊗ₘ e) s) (WX := evalWindow X V s) (WY := evalWindow X V' s)
    (kX := k16Gen X V s) (kY := k16Gen X V' s) (biV := (whiskerNatLeft (𝟙 X) (blockInterchange e s).symm).symm)
    (by unfold shiftCell; bicategory) (evalWindow_inv X V s) (by simp [evalWindow]) hρ hK
  have key := scalarBoxSquare_of_shiftCell (𝟙 X ⊗ₘ e) s (whiskerNatLeft (𝟙 X) (scalarBoxNat e s).symm).inv
    (scalarBoxSqBlock_transfer_abs (biR := (whiskerNatLeft (𝟙 X) (runitNat e)).symm)
      (biV := (whiskerNatLeft (𝟙 X) (blockInterchange e s).symm).symm)
      (biB := (whiskerNatLeft (𝟙 X) (scalarBoxNat e s).symm).symm) hsh hρ (boxOfRunitL_window X e s))
  rw [whiskerNatLeft_id_inv] at key
  unfold ScalarBoxSqTensorLeft
  simpa only [Category.assoc, Iso.symm_inv] using key

end TwoDualizableData

end Cattrace
