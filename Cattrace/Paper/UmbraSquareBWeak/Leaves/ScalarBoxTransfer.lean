import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The transfer: a square of the right scalar box at a 1-cell between two pairs follows from a statement about the bare block

One theorem, a lemma and a formal lemma, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `a` the associator, `R` the right unitor, `R•` its adjoint inverse,
`ρ_{X',X} = rightTwoUnitor X' X : R_{X'⊗X} ≅ a_{X',X,I} ⊙ (U_{X'} ⊗ R_X)`. For a scalar `s : I ⟶ I`:
`[s]_X = Cattrace.ScalarBox.scalarBox (X := X) s = R•_X ⊙ (U_X ⊗ s) ⊙ R_X` is the right scalar box, `sbn = Cattrace.ScalarBox.scalarBoxNat` its centrality,
`STL X' X s = Cattrace.ScalarBox.scalarBoxTensorLeft X' X s : U_{X'} ⊗ [s]_X ≅ [s]_{X'⊗X}` the box under `U_{X'} ⊗ −` read as the box of the tensor
(`Cattrace.Bicategory.Monoidal.ScalarBox`).

* `MonoidalBicategory.scalarBoxSquare_of_shiftCell ℓ s sg h` — THE TRANSFER. For a 1-cell `ℓ : X' ⊗ X ⟶ Y' ⊗ Y` between two pairs
  and a 2-cell `sg : (U_{X'} ⊗ [s]_X) ⊙ ℓ ⟶ ℓ ⊙ (U_{Y'} ⊗ [s]_Y)`, the square
  `STL(X', X) ▷ ℓ ≫ sbn(ℓ) = sg ≫ ℓ ◁ STL(Y', Y)`
  follows from the hypothesis `h`, a statement about the BARE block `U ⊗ s`: the landed evaluator shift `shiftCell ℓ s`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift`: the window `a ⊙ (U ⊗ (U ⊗ s)) ⊙ (U ⊗ R)` carried past `ℓ` by
  `R_ℓ⁻¹` and `blockInterchange ℓ s`), followed by the box behind `U_{Y'} ⊗ R_Y` (`boxOfRunitL Y' Y s`,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`) and by the naturality `(ℓ ⊗ U_I) ◁ ρ_{Y',Y}⁻¹ ; R_ℓ ; ρ_{X',X} ▷ ℓ` of
  `a ⊙ (U ⊗ R)` at `ℓ`, is the box behind `U_{X'} ⊗ R_X` (`boxOfRunitL X' X s`) followed by `sg`.
* `MonoidalBicategory.evalWindow_inv_boxOfRunit W A s` — the inverse of the window `evalWindow W A s`, then the box behind
  `R_{W⊗A}` (`boxOfRunit (W ⊗ A) s`, `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`), is the box behind `U_W ⊗ R_A`
  (`boxOfRunitL W A s`), then `STL(W, A)`, then `ρ_{W,A}⁻¹`.

## The proofs

`evalWindow_inv_boxOfRunit` is the mate square `k16Rho_boxOfRunit W A s` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`)
read on the window through the landed `evalWindow_inv`. The transfer: whiskering on the left by the equivalences `U_{X'} ⊗ R_X` and
`a_{X',X,I}` is injective on 2-cells (the landed `whiskerLeft_injective_of_counit`, `Cattrace.Bicategory.VerticalMate`, at their
counits); the whiskered equation is the formal lemma `scalarBoxTransfer_abs` (any bicategory, one letter per cell) at
`evalWindow_inv_boxOfRunit` for both pairs, the unit square `boxOfRunit_scalarBoxNat ℓ s` of the box at `ℓ`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`: the box passes `ℓ` as the bare block does), the definition of `shiftCell`,
and `h`.

## The class

The two theorems bind `MonoidalBicategoryWeak`; the formal lemma holds in any bicategory. No braiding and no syllepsis occur.

## Use

The transfer is the common part of the proofs of three of the five squares of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`: at `c ⊗ U_W`, at the associator and at `U_X ⊗ e`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqBlock`,
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqAssoc`,
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### The formal lemma (any bicategory) -/

/-- The transfer, formally: `WX`, `WY` the windows, `bLX`, `bLY` the boxes behind the whiskered unitors, `ρX`, `ρY` the 2-unitors,
`borP`, `borQ` the boxes behind the unitors, `hMX`, `hMY` the mate squares, `hU1` the unit square of the box at `ℓ`, `hsh` the
definition of the shift, `hH` the statement about the bare block. -/
theorem scalarBoxTransfer_abs {C : Type u} [Bicategory.{w, v} C] {p pi q qi mx my : C}
    {ℓ : p ⟶ q} {ℓI : pi ⟶ qi} {rP : pi ⟶ p} {rP' : p ⟶ pi} {rQ : qi ⟶ q} {rQ' : q ⟶ qi}
    {tP : pi ⟶ pi} {tQ : qi ⟶ qi} {aX : pi ⟶ mx} {uX : mx ⟶ p} {vX : mx ⟶ mx} {bX : p ⟶ p}
    {aY : qi ⟶ my} {uY : my ⟶ q} {vY : my ⟶ my} {bY : q ⟶ q}
    {borP : tP ≫ rP ⟶ rP ≫ (rP' ≫ (tP ≫ rP))} {borQ : tQ ≫ rQ ⟶ rQ ≫ (rQ' ≫ (tQ ≫ rQ))}
    {bLX : vX ≫ uX ≅ uX ≫ bX} {bLY : vY ≫ uY ≅ uY ≫ bY}
    {WX : tP ≫ rP ≅ aX ≫ (vX ≫ uX)} {WY : tQ ≫ rQ ≅ aY ≫ (vY ≫ uY)}
    {ρX : rP ≅ aX ≫ uX} {ρY : rQ ≅ aY ≫ uY}
    {stlX : bX ⟶ rP' ≫ (tP ≫ rP)} {stlY : bY ⟶ rQ' ≫ (tQ ≫ rQ)}
    {sbn : (rP' ≫ (tP ≫ rP)) ≫ ℓ ⟶ ℓ ≫ (rQ' ≫ (tQ ≫ rQ))}
    {rn : ℓI ≫ rQ ≅ rP ≫ ℓ} {bi : tP ≫ ℓI ⟶ ℓI ≫ tQ}
    {sh : (aX ≫ (vX ≫ uX)) ≫ ℓ ⟶ ℓI ≫ (aY ≫ (vY ≫ uY))}
    {sg : bX ≫ ℓ ⟶ ℓ ≫ bY}
    (hMX : WX.inv ≫ borP = 𝟙 _ ⊗≫ aX ◁ bLX.hom ⊗≫ (aX ≫ uX) ◁ stlX ⊗≫ ρX.inv ▷ (rP' ≫ (tP ≫ rP)) ⊗≫ 𝟙 _)
    (hMY : WY.inv ≫ borQ = 𝟙 _ ⊗≫ aY ◁ bLY.hom ⊗≫ (aY ≫ uY) ◁ stlY ⊗≫ ρY.inv ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ 𝟙 _)
    (hU1 : borP ▷ ℓ ≫ (α_ _ _ _).hom ≫ rP ◁ sbn = (α_ _ _ _).hom ≫ tP ◁ rn.inv ≫ (α_ _ _ _).inv ≫ bi ▷ rQ ≫
      (α_ _ _ _).hom ≫ ℓI ◁ borQ ≫ (α_ _ _ _).inv ≫ rn.hom ▷ (rQ' ≫ (tQ ≫ rQ)) ≫ (α_ _ _ _).hom)
    (hsh : sh = 𝟙 _ ⊗≫ WX.inv ▷ ℓ ⊗≫ tP ◁ rn.inv ⊗≫ bi ▷ rQ ⊗≫ ℓI ◁ WY.hom ⊗≫ 𝟙 _)
    (hH : sh ≫ ℓI ◁ (aY ◁ bLY.hom) ≫ ℓI ◁ (α_ aY uY bY).inv ≫ (α_ ℓI (aY ≫ uY) bY).inv ≫
        (ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ) ▷ bY =
      (α_ aX (vX ≫ uX) ℓ).hom ≫ aX ◁ (bLX.hom ▷ ℓ) ≫ aX ◁ (α_ uX bX ℓ).hom ≫ (α_ aX uX (bX ≫ ℓ)).inv ≫
        (aX ≫ uX) ◁ sg ≫ (α_ (aX ≫ uX) ℓ bY).inv) :
    aX ◁ (uX ◁ (stlX ▷ ℓ ≫ sbn)) = aX ◁ (uX ◁ (sg ≫ ℓ ◁ stlY)) := by
  have hc : ρX.inv ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) = 𝟙 _ := by
    rw [inv_hom_whiskerRight]
  have hw : ℓI ◁ WY.hom ≫ ℓI ◁ WY.inv = 𝟙 _ := by rw [whiskerLeft_hom_inv]
  have key : (𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) :
        aX ≫ ((vX ≫ uX) ≫ ℓ) ⟶ (aX ≫ uX) ≫ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ)))) =
      𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (sg ≫ ℓ ◁ stlY) := by
    calc _ = 𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ ((aX ≫ uX) ◁ stlX) ▷ ℓ ⊗≫
            (ρX.inv ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ)) ⊗≫ (aX ≫ uX) ◁ sbn ⊗≫ 𝟙 _ := by
          rw [hc]; bicategory
      _ = 𝟙 _ ⊗≫ (WX.inv ≫ borP) ▷ ℓ ⊗≫
            (ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ (aX ≫ uX) ◁ sbn) ⊗≫ 𝟙 _ := by
          rw [hMX]; bicategory
      _ = 𝟙 _ ⊗≫ (WX.inv ≫ borP) ▷ ℓ ⊗≫
            (rP ◁ sbn ≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ)))) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ WX.inv ▷ ℓ ⊗≫ (borP ▷ ℓ ≫ (α_ _ _ _).hom ≫ rP ◁ sbn) ⊗≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ))) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ WX.inv ▷ ℓ ⊗≫ tP ◁ rn.inv ⊗≫ bi ▷ rQ ⊗≫ (ℓI ◁ WY.hom ≫ ℓI ◁ WY.inv) ⊗≫ ℓI ◁ borQ ⊗≫
            rn.hom ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ))) ⊗≫ 𝟙 _ := by
          rw [hU1, hw]; bicategory
      _ = 𝟙 _ ⊗≫ sh ⊗≫ ℓI ◁ (WY.inv ≫ borQ) ⊗≫
            rn.hom ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ))) ⊗≫ 𝟙 _ := by
          rw [hsh]; bicategory
      _ = 𝟙 _ ⊗≫ sh ⊗≫ ℓI ◁ aY ◁ bLY.hom ⊗≫
            ((ℓI ≫ (aY ≫ uY)) ◁ stlY ≫ (ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ) ▷ (rQ' ≫ (tQ ≫ rQ))) ⊗≫ 𝟙 _ := by
          rw [hMY]; bicategory
      _ = 𝟙 _ ⊗≫ (sh ≫ ℓI ◁ (aY ◁ bLY.hom) ≫ ℓI ◁ (α_ aY uY bY).inv ≫ (α_ ℓI (aY ≫ uY) bY).inv ≫
              (ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ) ▷ bY) ⊗≫
            ((aX ≫ uX) ≫ ℓ) ◁ stlY ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by
          rw [hH]; bicategory
  have hi : aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ = 𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ (aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ) ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) ⊗≫ 𝟙 _ := by
        rw [hi]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ bLX.inv ▷ ℓ ⊗≫ (𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) :
        aX ≫ ((vX ≫ uX) ≫ ℓ) ⟶ (aX ≫ uX) ≫ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ) ⊗≫ (aX ≫ uX) ◁ (sg ≫ ℓ ◁ stlY) ⊗≫ 𝟙 _ := by
        rw [key]; bicategory
    _ = _ := by
        rw [hi]; bicategory

namespace MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The mate square `k16Rho_boxOfRunit` read on the evaluator window: `evalWindow⁻¹`, then the box behind `R_{W ⊗ A}`, is the box behind
`U_W ⊗ R_A` (`boxOfRunitL`), `Cattrace.ScalarBox.scalarBoxTensorLeft`, then `ρ_{W,A}⁻¹`. -/
theorem evalWindow_inv_boxOfRunit (W A : B) (s : unitObj B ⟶ unitObj B) :
    (evalWindow W A s).inv ≫ (boxOfRunit (W ⊗ A) s).hom =
      𝟙 _ ⊗≫ assoc W A (unitObj B) ◁ (boxOfRunitL W A s).hom ⊗≫
        (assoc W A (unitObj B) ≫ (𝟙 W ⊗ₘ runit A)) ◁ (scalarBoxTensorLeft W A s).hom ⊗≫
        (rightTwoUnitor W A).inv ▷ scalarBox (X := W ⊗ A) s ⊗≫ 𝟙 _ := by
  have hk := k16Rho_boxOfRunit W A s
  rw [evalWindow_inv]
  calc _ = (α_ _ _ _).inv ≫ (k16Rho W A s ≫ (boxOfRunit (W ⊗ A) s).hom) := by
        simp only [k16Rho, Category.assoc]
    _ = _ := by
        rw [hk]
        bicategory

/-- **The transfer**: a square of the scalar box at a 1-cell `ℓ : X' ⊗ X ⟶ Y' ⊗ Y` between the readings `scalarBoxTensorLeft` follows
from the statement `h` about the bare block (`shiftCell ℓ s`, the boxes behind the whiskered unitors, the naturality of
`a ⊙ (U ⊗ R)` at `ℓ`). -/
theorem scalarBoxSquare_of_shiftCell {X' X Y' Y : B} (ℓ : X' ⊗ X ⟶ Y' ⊗ Y) (s : unitObj B ⟶ unitObj B)
    (sg : (𝟙 X' ⊗ₘ scalarBox (X := X) s) ≫ ℓ ⟶ ℓ ≫ (𝟙 Y' ⊗ₘ scalarBox (X := Y) s))
    (h : shiftCell ℓ s ≫ (ℓ ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc Y' Y (unitObj B) ◁ (boxOfRunitL Y' Y s).hom) ≫
        (ℓ ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ (assoc Y' Y (unitObj B)) (𝟙 Y' ⊗ₘ runit Y) (𝟙 Y' ⊗ₘ scalarBox (X := Y) s)).inv ≫
        (α_ (ℓ ⊗ₘ 𝟙 (unitObj B)) (assoc Y' Y (unitObj B) ≫ (𝟙 Y' ⊗ₘ runit Y)) (𝟙 Y' ⊗ₘ scalarBox (X := Y) s)).inv ≫
        ((ℓ ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor Y' Y).inv ≫ (runitNat ℓ).hom ≫ (rightTwoUnitor X' X).hom ▷ ℓ) ▷
          (𝟙 Y' ⊗ₘ scalarBox (X := Y) s) =
      (α_ (assoc X' X (unitObj B)) ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ s)) ≫ (𝟙 X' ⊗ₘ runit X)) ℓ).hom ≫
        assoc X' X (unitObj B) ◁ ((boxOfRunitL X' X s).hom ▷ ℓ) ≫
        assoc X' X (unitObj B) ◁ (α_ (𝟙 X' ⊗ₘ runit X) (𝟙 X' ⊗ₘ scalarBox (X := X) s) ℓ).hom ≫
        (α_ (assoc X' X (unitObj B)) (𝟙 X' ⊗ₘ runit X) ((𝟙 X' ⊗ₘ scalarBox (X := X) s) ≫ ℓ)).inv ≫
        (assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ◁ sg ≫
        (α_ (assoc X' X (unitObj B) ≫ (𝟙 X' ⊗ₘ runit X)) ℓ (𝟙 Y' ⊗ₘ scalarBox (X := Y) s)).inv) :
    (scalarBoxTensorLeft X' X s).hom ▷ ℓ ≫ (scalarBoxNat ℓ s).hom =
      sg ≫ ℓ ◁ (scalarBoxTensorLeft Y' Y s).hom := by
  apply whiskerLeft_injective_of_counit (whiskerLeftEquivCounit X' (rCounit X))
  apply whiskerLeft_injective_of_counit (assocCounit X' X (unitObj B))
  refine scalarBoxTransfer_abs (evalWindow_inv_boxOfRunit X' X s) (evalWindow_inv_boxOfRunit Y' Y s)
    (boxOfRunit_scalarBoxNat ℓ s) ?hsh h
  case hsh =>
    unfold shiftCell
    bicategory

end MonoidalBicategory

end Cattrace
