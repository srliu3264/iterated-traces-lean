import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBoxLeftAssoc
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxNatUnit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The transfer for the left scalar box: a square of the box at a 1-cell between tensor objects follows from a statement on the bare block

Two theorems over a fully weak monoidal bicategory, proved, no `sorry` (proved by SHEAF G2 hand FR for G4, 2026-12-02). Generic: 0-cells,
a 1-cell `ℓ : X ⊗ X' ⟶ Y ⊗ Y'` and a scalar `s : I ⟶ I`; no datum, no braiding, no syllepsis, no triangle 2-cell of a duality.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `a•_{I,A,W}` the inverse associator (`assocInv`), `L_W : I ⊗ W ⟶ W` the left unitor,
`L_ℓ` its pseudonaturality square (`lunitNat ℓ`), `λ'_{A,W} : a•_{I,A,W} ⊙ (L_A ⊗ U_W) ≅ L_{A⊗W}` the 2-unitor of `L` solved along the
associator (`leftTwoUnitorAssocInv A W`). The left scalar box is `[s]_W = L•_W ⊙ (s ⊗ U_W) ⊙ L_W` (`scalarBoxL s`), with its centrality
`cL_ℓ : [s] ⊙ ℓ ≅ ℓ ⊙ [s]` (`scalarBoxLNat ℓ s`) and its reading under `− ⊗ U_W`, `STR(A, W) : [s]_A ⊗ U_W ≅ [s]_{A⊗W}`
(`scalarBoxLTensorRight A W s`). The bare block `s ⊗ U_W` is read as a box behind `L_W` by `β_W : (s ⊗ U_W) ⊙ L_W ≅ L_W ⊙ [s]_W`
(`boxOfLunit W s`), and under `− ⊗ U_W` by `βR(A, W) : ((s ⊗ U_A) ⊗ U_W) ⊙ (L_A ⊗ U_W) ≅ (L_A ⊗ U_W) ⊙ ([s]_A ⊗ U_W)` (`boxOfLunitR A W s`).
The WINDOW of a pair `(A, W)` is the reading of the bare block of `A ⊗ W` on its factors,
`evalWindowMirror W A s : (s ⊗ U_{A⊗W}) ⊙ L_{A⊗W} ≅ a•_{I,A,W} ⊙ ((s ⊗ U_A) ⊗ U_W) ⊙ (L_A ⊗ U_W)`, and `shiftCellMirror ℓ s` carries the window of
`(X, X')` past `ℓ` to the window of `(Y, Y')` behind `U_I ⊗ ℓ` (the inverse window, the inverse of `L_ℓ`, the inverse of the interchange
of `s` and `ℓ`, the window).

* `evalWindowMirror_inv_boxOfLunit A W s` — the inverse window of `(A, W)` followed by the box behind `L_{A⊗W}` (`β_{A⊗W}`) is the box
  behind `L_A ⊗ U_W` (`βR(A, W)`, whiskered by `a•_{I,A,W}`), then `STR(A, W)` (behind `a•_{I,A,W} ⊙ (L_A ⊗ U_W)`), then `λ'_{A,W}` (in front of
  `[s]_{A⊗W}`): 2-cells `a•_{I,A,W} ⊙ ((s ⊗ U_A) ⊗ U_W) ⊙ (L_A ⊗ U_W) ⟹ L_{A⊗W} ⊙ [s]_{A⊗W}`.
* `scalarBoxLSquare_of_shiftCellMirror ℓ s σ h` — THE TRANSFER. For a 2-cell `σ : ([s]_X ⊗ U_{X'}) ⊙ ℓ ⟹ ℓ ⊙ ([s]_Y ⊗ U_{Y'})`, the square of the
  box `STR(X, X') ▷ ℓ ; cL_ℓ = σ ; ℓ ◁ STR(Y, Y')` (the centrality of the box at `ℓ` between its two readings under `− ⊗ U`) follows from
  the hypothesis `h`, a statement on the bare block: `shiftCellMirror ℓ s`, followed by the box behind `L_Y ⊗ U_{Y'}` (`βR(Y, Y')`) and by
  the naturality `(U_I ⊗ ℓ) ◁ λ'_{Y,Y'} ; L_ℓ ; λ'_{X,X'}⁻¹ ▷ ℓ` of `a• ⊙ (L ⊗ U)` at `ℓ`, equals the box behind `L_X ⊗ U_{X'}` (`βR(X, X') ▷ ℓ`)
  followed by `σ` (behind `a•_{I,X,X'} ⊙ (L_X ⊗ U_{X'})`), with the associators of the bicategory between.

**The class.** Both are typed over and bind `MonoidalBicategoryWeak`.

**Proof.** The first theorem is the mate square of the box at the scalar, `k6Tau_boxOfLunit A W s`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate`), read on the window by `evalWindow_inv_mirror`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift`, which also defines `evalWindowMirror` and `shiftCellMirror`).
The transfer: whiskering by the equivalences `L_X ⊗ U_{X'}` and `a•_{I,X,X'}` is injective on 2-cells
(`whiskerLeft_injective_of_counit`, `Cattrace.Bicategory.VerticalMate`); the whiskered equation is the formal pasting
`scalarBoxTransfer_abs` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer`, a statement over any bicategory) applied to the
first theorem at `(X, X')` and at `(Y, Y')`, to the unit square of the box `boxOfLunit_scalarBoxLNat ℓ s`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxNatUnit`), to the definition of `shiftCellMirror` and to `h`. The cells of the
box are those of `Cattrace.Bicategory.Monoidal.ScalarBoxLeft` (`scalarBoxL`, `scalarBoxLNat`, `scalarBoxLTensorRight`) and
of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.LeftBoxMate` (`boxOfLunit`, `boxOfLunitR`); `leftTwoUnitorAssocInv` is
`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`'s.

**Source.** No document states it; it is a formal pasting. It is the left twin of `scalarBoxSquare_of_shiftCell`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer`), the transfer for the right scalar box, whose formal part
`scalarBoxTransfer_abs` it shares.

**The consumer.** `scalarBoxLNat_tensorRight` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTensorRight`) takes the transfer
at `ℓ = g ⊗ U_W`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Hand S1W's mate square `k6Tau_boxOfLunit` read on G2's mirror window: `evalWindowMirror⁻¹`, then the box behind `L_{A ⊗ W}`, is the
box behind `L_A ⊗ U_W` (`boxOfLunitR`), `scalarBoxLTensorRight`, then `λ_{A,W}` (the left twin of
`evalWindow_inv_boxOfRunit`). -/
theorem evalWindowMirror_inv_boxOfLunit (A W : B) (s : unitObj B ⟶ unitObj B) :
    (evalWindowMirror W A s).inv ≫ (boxOfLunit (A ⊗ W) s).hom =
      𝟙 _ ⊗≫ assocInv (unitObj B) A W ◁ (boxOfLunitR A W s).hom ⊗≫
        (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (scalarBoxLTensorRight A W s).hom ⊗≫
        (leftTwoUnitorAssocInv A W).hom ▷ scalarBoxL (X := A ⊗ W) s ⊗≫ 𝟙 _ := by
  have hk := k6Tau_boxOfLunit A W s
  rw [evalWindow_inv_mirror]
  calc _ = (α_ _ _ _).inv ≫ (k6Tau A W s ≫ (boxOfLunit (A ⊗ W) s).hom) := by
        simp only [k6Tau, Category.assoc]
    _ = _ := by
        rw [hk]
        bicategory

/-- **The transfer, left**: a square of the left scalar box at a 1-cell `ℓ : X ⊗ X' ⟶ Y ⊗ Y'` between the readings
`scalarBoxLTensorRight` follows from the statement `h` about the bare block (`shiftCellMirror ℓ s`, the boxes behind the whiskered
unitors, the naturality of `a• ⊙ (L ⊗ U)` at `ℓ`). -/
theorem scalarBoxLSquare_of_shiftCellMirror {X' X Y' Y : B} (ℓ : X ⊗ X' ⟶ Y ⊗ Y') (s : unitObj B ⟶ unitObj B)
    (sg : (scalarBoxL (X := X) s ⊗ₘ 𝟙 X') ≫ ℓ ⟶ ℓ ≫ (scalarBoxL (X := Y) s ⊗ₘ 𝟙 Y'))
    (h : shiftCellMirror ℓ s ≫ (𝟙 (unitObj B) ⊗ₘ ℓ) ◁ (assocInv (unitObj B) Y Y' ◁ (boxOfLunitR Y Y' s).hom) ≫
        (𝟙 (unitObj B) ⊗ₘ ℓ) ◁ (α_ (assocInv (unitObj B) Y Y') (lunit Y ⊗ₘ 𝟙 Y') (scalarBoxL (X := Y) s ⊗ₘ 𝟙 Y')).inv ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ ℓ) (assocInv (unitObj B) Y Y' ≫ (lunit Y ⊗ₘ 𝟙 Y')) (scalarBoxL (X := Y) s ⊗ₘ 𝟙 Y')).inv ≫
        ((𝟙 (unitObj B) ⊗ₘ ℓ) ◁ (leftTwoUnitorAssocInv Y Y').hom ≫ (lunitNat ℓ).hom ≫ (leftTwoUnitorAssocInv X X').inv ▷ ℓ) ▷
          (scalarBoxL (X := Y) s ⊗ₘ 𝟙 Y') =
      (α_ (assocInv (unitObj B) X X') (((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ℓ).hom ≫
        assocInv (unitObj B) X X' ◁ ((boxOfLunitR X X' s).hom ▷ ℓ) ≫
        assocInv (unitObj B) X X' ◁ (α_ (lunit X ⊗ₘ 𝟙 X') (scalarBoxL (X := X) s ⊗ₘ 𝟙 X') ℓ).hom ≫
        (α_ (assocInv (unitObj B) X X') (lunit X ⊗ₘ 𝟙 X') ((scalarBoxL (X := X) s ⊗ₘ 𝟙 X') ≫ ℓ)).inv ≫
        (assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ◁ sg ≫
        (α_ (assocInv (unitObj B) X X' ≫ (lunit X ⊗ₘ 𝟙 X')) ℓ (scalarBoxL (X := Y) s ⊗ₘ 𝟙 Y')).inv) :
    (scalarBoxLTensorRight X X' s).hom ▷ ℓ ≫ (scalarBoxLNat ℓ s).hom =
      sg ≫ ℓ ◁ (scalarBoxLTensorRight Y Y' s).hom := by
  apply whiskerLeft_injective_of_counit (whiskerRightEquivCounit (lCounit X) X')
  apply whiskerLeft_injective_of_counit (assocUnit (unitObj B) X X').symm
  refine scalarBoxTransfer_abs (ρX := (leftTwoUnitorAssocInv X X').symm) (ρY := (leftTwoUnitorAssocInv Y Y').symm)
    (evalWindowMirror_inv_boxOfLunit X X' s) (evalWindowMirror_inv_boxOfLunit Y Y' s)
    (boxOfLunit_scalarBoxLNat ℓ s) ?hsh h
  case hsh =>
    unfold shiftCellMirror
    bicategory

end MonoidalBicategory

end Cattrace
