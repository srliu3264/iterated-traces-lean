import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftTensorRight
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The centrality of the right scalar box at `c ⊗ U_W` is the interchange of `c` and the box — the proof of `ScalarBoxSqBlock c W s`

One theorem, a lemma and two formal lemmas, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02):

`TwoDualizableData.scalarBoxSqBlock (c : X ⟶ Y) (W : B) (s : I ⟶ I) : ScalarBoxSqBlock c W s`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`,
where it is numbered (Q2)): with `[s]_W` the right scalar box, `sbn` its centrality and `STL` its reading under `U ⊗ −`
(`Cattrace.ScalarBox.scalarBox`, `Cattrace.ScalarBox.scalarBoxNat`, `Cattrace.ScalarBox.scalarBoxTensorLeft`, `Cattrace.Bicategory.Monoidal.ScalarBox`),

`STL(X, W) ▷ (c ⊗ U_W) ≫ sbn(c ⊗ U_W) = blockInterchange c [s]_W ≫ (c ⊗ U_W) ◁ STL(Y, W)`.

## The proof

By the transfer `scalarBoxSquare_of_shiftCell` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer`) at
`ℓ = c ⊗ U_W` the square follows from its hypothesis about the bare block `U ⊗ s`, which is the formal lemma `scalarBoxSqBlock_transfer_abs` (any
bicategory) at three facts:

* the landed evaluator shift at `c ⊗ U_W` in letters, `shiftCell_tensorRight c s`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftTensorRight`): the interchanges of `c` with `U ⊗ R_W` and with
  `U ⊗ (U_W ⊗ s)`, and the pseudonaturality cell of `a` at `(c, U_W, U_I)` (`assocNatFirst`);
* the lemma of this module `MonoidalBicategory.rightTwoUnitor_inv_runitNat_tensorRight_inv c W` — the modification axiom of the
  2-unitor `ρ` (`rightTwoUnitor`) at `(c, U_W)` read backwards: `ρ_{X,W}⁻¹ ▷ (c ⊗ U_W) ; R_{c ⊗ U_W}⁻¹` is the interchange of `c` and
  `R_W`, `a` at `(c, U_W, U_I)` backwards and `ρ_{Y,W}⁻¹`; from the landed `rightTwoUnitor_naturality_inv`,
  `rightTwoUnitorTgtNat_inv_eq` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp`),
  `whiskerNatLeft_runitNat_id_inv` (the unit axiom of `R` at `U_W` under `c ⊗ −`) and
  `blockInterchange_eq_interchanger_symm_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftTensorRight`);
* the formal lemma `blockInterchange_window_abs` (an interchange family that is multiplicative and natural, at a 2-cell between two composites)
  at the landed `blockInterchange_comp_right` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp`), twice,
  and `blockInterchange_natural_right` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`) at the 2-cell
  `boxOfRunit W s : (U_W ⊗ s) ⊙ R_W ⟶ R_W ⊙ [s]_W` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`).

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the statement module types the proposition; the lemma
binds `MonoidalBicategoryWeak`; the two formal lemmas hold in any bicategory. No braiding and no syllepsis occur.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- An interchange family that is multiplicative (`hcg`, `hch`) and natural (`hnat`), at a 2-cell `m` between two composites, each
read through its tensorator: the pasting of the squares of `g₁`, `g₂` followed by `m` on the far side is `m` on the near side followed
by the pasting of the squares of `h₁`, `h₂`. -/
theorem blockInterchange_window_abs {C : Type u} [Bicategory.{w, v} C] {x0 x1 x1' x2 y0 y1 y1' y2 : C}
    {g1X : x0 ⟶ x1} {g2X : x1 ⟶ x2} {h1X : x0 ⟶ x1'} {h2X : x1' ⟶ x2} {gX hX : x0 ⟶ x2}
    {g1Y : y0 ⟶ y1} {g2Y : y1 ⟶ y2} {h1Y : y0 ⟶ y1'} {h2Y : y1' ⟶ y2} {gY hY : y0 ⟶ y2}
    {c0 : x0 ⟶ y0} {c1 : x1 ⟶ y1} {c1' : x1' ⟶ y1'} {c2 : x2 ⟶ y2}
    {tXg : g1X ≫ g2X ≅ gX} {tXh : h1X ≫ h2X ≅ hX} {tYg : g1Y ≫ g2Y ≅ gY} {tYh : h1Y ≫ h2Y ≅ hY}
    {mX : gX ⟶ hX} {mY : gY ⟶ hY}
    {big1 : g1X ≫ c1 ≅ c0 ≫ g1Y} {big2 : g2X ≫ c2 ≅ c1 ≫ g2Y}
    {bih1 : h1X ≫ c1' ≅ c0 ≫ h1Y} {bih2 : h2X ≫ c2 ≅ c1' ≫ h2Y}
    {biG : gX ≫ c2 ≅ c0 ≫ gY} {biH : hX ≫ c2 ≅ c0 ≫ hY}
    (hcg : biG.hom = tXg.inv ▷ c2 ≫ (α_ _ _ _).hom ≫ g1X ◁ big2.hom ≫ (α_ _ _ _).inv ≫ big1.hom ▷ g2Y ≫
      (α_ _ _ _).hom ≫ c0 ◁ tYg.hom)
    (hch : biH.hom = tXh.inv ▷ c2 ≫ (α_ _ _ _).hom ≫ h1X ◁ bih2.hom ≫ (α_ _ _ _).inv ≫ bih1.hom ▷ h2Y ≫
      (α_ _ _ _).hom ≫ c0 ◁ tYh.hom)
    (hnat : mX ▷ c2 ≫ biH.hom = biG.hom ≫ c0 ◁ mY) :
    (α_ g1X g2X c2).hom ≫ g1X ◁ big2.hom ≫ (α_ _ _ _).inv ≫ big1.hom ▷ g2Y ≫ (α_ _ _ _).hom ≫
        c0 ◁ (tYg.hom ≫ mY ≫ tYh.inv) =
      (tXg.hom ≫ mX ≫ tXh.inv) ▷ c2 ≫ (α_ _ _ _).hom ≫ h1X ◁ bih2.hom ≫ (α_ _ _ _).inv ≫ bih1.hom ▷ h2Y ≫
        (α_ _ _ _).hom := by
  have hg : (α_ g1X g2X c2).hom ≫ g1X ◁ big2.hom ≫ (α_ _ _ _).inv ≫ big1.hom ▷ g2Y ≫ (α_ _ _ _).hom =
      tXg.hom ▷ c2 ≫ biG.hom ≫ c0 ◁ tYg.inv := by
    rw [hcg]; simp
  have hh : (α_ h1X h2X c2).hom ≫ h1X ◁ bih2.hom ≫ (α_ _ _ _).inv ≫ bih1.hom ▷ h2Y ≫ (α_ _ _ _).hom =
      tXh.hom ▷ c2 ≫ biH.hom ≫ c0 ◁ tYh.inv := by
    rw [hch]; simp
  calc _ = ((α_ g1X g2X c2).hom ≫ g1X ◁ big2.hom ≫ (α_ _ _ _).inv ≫ big1.hom ▷ g2Y ≫ (α_ _ _ _).hom) ≫
          c0 ◁ (tYg.hom ≫ mY ≫ tYh.inv) := by simp only [Category.assoc]
    _ = tXg.hom ▷ c2 ≫ (biG.hom ≫ c0 ◁ mY) ≫ c0 ◁ tYh.inv := by
        rw [hg]; simp
    _ = tXg.hom ▷ c2 ≫ mX ▷ c2 ≫ (tXh.inv ▷ c2 ≫ tXh.hom ▷ c2) ≫ biH.hom ≫ c0 ◁ tYh.inv := by
        rw [← hnat]; simp
    _ = (tXg.hom ≫ mX ≫ tXh.inv) ▷ c2 ≫ (tXh.hom ▷ c2 ≫ biH.hom ≫ c0 ◁ tYh.inv) := by
        simp
    _ = _ := by rw [← hh]

/-- The hypothesis of the transfer about the bare block, at `ℓ = c ⊗ U_W`, formally: `hsh` the shift in letters,
`hρ` the naturality of `a ⊙ (U ⊗ R)` at `ℓ` in letters (inverse form),
`hL2` the window of the interchange at the box behind the whiskered unitor. -/
theorem scalarBoxSqBlock_transfer_abs {C : Type u} [Bicategory.{w, v} C] {xw yw xwi ywi xwI ywI : C}
    {ℓ : xw ⟶ yw} {ℓI : xwI ⟶ ywI} {cI : xwi ⟶ ywi} {aX : xwI ⟶ xwi} {aY : ywI ⟶ ywi}
    {uX : xwi ⟶ xw} {uY : ywi ⟶ yw} {vX : xwi ⟶ xwi} {vY : ywi ⟶ ywi} {bX : xw ⟶ xw} {bY : yw ⟶ yw}
    {rP : xwI ⟶ xw} {rQ : ywI ⟶ yw}
    {biR : uX ≫ ℓ ≅ cI ≫ uY} {biV : vX ≫ cI ≅ cI ≫ vY} {biB : bX ≫ ℓ ≅ ℓ ≫ bY}
    {anf : ℓI ≫ aY ≅ aX ≫ cI} {bLX : vX ≫ uX ≅ uX ≫ bX} {bLY : vY ≫ uY ≅ uY ≫ bY}
    {ρX : rP ≅ aX ≫ uX} {ρY : rQ ≅ aY ≫ uY} {rn : ℓI ≫ rQ ≅ rP ≫ ℓ}
    {sh : (aX ≫ (vX ≫ uX)) ≫ ℓ ⟶ ℓI ≫ (aY ≫ (vY ≫ uY))}
    (hsh : sh = 𝟙 _ ⊗≫ aX ◁ vX ◁ biR.hom ⊗≫ aX ◁ (biV.hom ▷ uY) ⊗≫ anf.inv ▷ (vY ≫ uY) ⊗≫ 𝟙 _)
    (hρ : ρX.inv ▷ ℓ ≫ rn.inv = (α_ _ _ _).hom ≫ aX ◁ biR.hom ≫ (α_ _ _ _).inv ≫ anf.inv ▷ uY ≫ (α_ _ _ _).hom ≫
      ℓI ◁ ρY.inv)
    (hL2 : (α_ vX uX ℓ).hom ≫ vX ◁ biR.hom ≫ (α_ _ _ _).inv ≫ biV.hom ▷ uY ≫ (α_ _ _ _).hom ≫ cI ◁ bLY.hom =
      bLX.hom ▷ ℓ ≫ (α_ _ _ _).hom ≫ uX ◁ biB.hom ≫ (α_ _ _ _).inv ≫ biR.hom ▷ bY ≫ (α_ _ _ _).hom) :
    sh ≫ ℓI ◁ (aY ◁ bLY.hom) ≫ ℓI ◁ (α_ aY uY bY).inv ≫ (α_ ℓI (aY ≫ uY) bY).inv ≫
        (ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ) ▷ bY =
      (α_ aX (vX ≫ uX) ℓ).hom ≫ aX ◁ (bLX.hom ▷ ℓ) ≫ aX ◁ (α_ uX bX ℓ).hom ≫ (α_ aX uX (bX ≫ ℓ)).inv ≫
        (aX ≫ uX) ◁ biB.hom ≫ (α_ (aX ≫ uX) ℓ bY).inv := by
  have e : (whiskerRightIso ρX.symm ℓ ≪≫ rn.symm) =
      (α_ _ _ _ ≪≫ whiskerLeftIso aX biR ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso anf.symm uY ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ℓI ρY.symm) := Iso.ext (by simpa using hρ)
  have e' := congrArg Iso.inv e
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at e'
  have hT : ℓI ◁ ρY.inv ≫ rn.hom ≫ ρX.hom ▷ ℓ =
      (α_ _ _ _).inv ≫ anf.hom ▷ uY ≫ (α_ _ _ _).hom ≫ aX ◁ biR.inv ≫ (α_ _ _ _).inv := by
    rw [e']; simp
  have hex : anf.inv ▷ (vY ≫ uY) ≫ (ℓI ≫ aY) ◁ bLY.hom = (aX ≫ cI) ◁ bLY.hom ≫ anf.inv ▷ (uY ≫ bY) := by
    rw [whisker_exchange]
  have hc : anf.inv ▷ (uY ≫ bY) ≫ anf.hom ▷ (uY ≫ bY) = 𝟙 _ := by rw [inv_hom_whiskerRight]
  have hc2 : aX ◁ biR.hom ▷ bY ≫ aX ◁ biR.inv ▷ bY = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  rw [hT, hsh]
  calc _ = 𝟙 _ ⊗≫ aX ◁ vX ◁ biR.hom ⊗≫ aX ◁ (biV.hom ▷ uY) ⊗≫
          (anf.inv ▷ (vY ≫ uY) ≫ (ℓI ≫ aY) ◁ bLY.hom) ⊗≫ anf.hom ▷ (uY ≫ bY) ⊗≫ aX ◁ biR.inv ▷ bY ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ vX ◁ biR.hom ⊗≫ aX ◁ (biV.hom ▷ uY) ⊗≫ (aX ≫ cI) ◁ bLY.hom ⊗≫
          (anf.inv ▷ (uY ≫ bY) ≫ anf.hom ▷ (uY ≫ bY)) ⊗≫ aX ◁ biR.inv ▷ bY ⊗≫ 𝟙 _ := by
        rw [hex]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ ((α_ vX uX ℓ).hom ≫ vX ◁ biR.hom ≫ (α_ _ _ _).inv ≫ biV.hom ▷ uY ≫ (α_ _ _ _).hom ≫
            cI ◁ bLY.hom) ⊗≫ aX ◁ biR.inv ▷ bY ⊗≫ 𝟙 _ := by
        rw [hc]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ (bLX.hom ▷ ℓ) ⊗≫ aX ◁ uX ◁ biB.hom ⊗≫ (aX ◁ biR.hom ▷ bY ≫ aX ◁ biR.inv ▷ bY) ⊗≫ 𝟙 _ := by
        rw [hL2]; bicategory
    _ = _ := by
        rw [hc2]; bicategory

namespace MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The modification axiom of `ρ` at `(c, U_W)` read backwards, in letters: `ρ_{X,W}⁻¹ ▷ (c ⊗ U_W) ; R_{c ⊗ U_W}⁻¹` is the interchange
of `c` and `R_W`, `a` at `(c, U_W, U_I)` backwards and `ρ_{Y,W}⁻¹` (`rightTwoUnitor_naturality_inv`, the unit axiom of `R` at `U_W`
under `c ⊗ −`: `whiskerNatLeft_runitNat_id_inv`). -/
theorem rightTwoUnitor_inv_runitNat_tensorRight_inv {X Y : B} (c : X ⟶ Y) (W : B) :
    (rightTwoUnitor X W).inv ▷ (c ⊗ₘ 𝟙 W) ≫ (runitNat (c ⊗ₘ 𝟙 W)).inv =
      (α_ _ _ _).hom ≫ assoc X W (unitObj B) ◁ (blockInterchange c (runit W)).hom ≫ (α_ _ _ _).inv ≫
        (assocNatFirst c W (unitObj B)).inv ▷ (𝟙 Y ⊗ₘ runit W) ≫ (α_ _ _ _).hom ≫
        ((c ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor Y W).inv := by
  have hρ : (rightTwoUnitor X W).inv ▷ (c ⊗ₘ 𝟙 W) ≫ (runitNat (c ⊗ₘ 𝟙 W)).inv =
      (α_ _ _ _).hom ≫ assoc X W (unitObj B) ◁ (whiskerNatLeft c (runitNat (𝟙 W))).inv ≫ (α_ _ _ _).inv ≫
        (assocNat c (𝟙 W) (𝟙 (unitObj B))).inv ▷ (𝟙 Y ⊗ₘ runit W) ≫ (α_ _ _ _).hom ≫
        ((c ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor Y W).inv := by
    have h0 := rightTwoUnitor_naturality_inv c (𝟙 W)
    rw [rightTwoUnitorTgtNat_inv_eq] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  rw [whiskerNatLeft_runitNat_id_inv] at hρ
  rw [hρ, blockInterchange_eq_interchanger_symm_weak c (runit W), Iso.symm_hom]
  simp only [assocNatFirst, Iso.trans_inv, whiskerLeftIso_inv]
  bicategory

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Q2)** `ScalarBoxSqBlock c W s`: the centrality of the scalar box at `c ⊗ U_W`, between the readings `scalarBoxTensorLeft`, is
the interchange of `c` and the box. -/
theorem scalarBoxSqBlock {X Y : B} (c : X ⟶ Y) (W : B) (s : unitObj B ⟶ unitObj B) : ScalarBoxSqBlock c W s := by
  have hL2 := blockInterchange_window_abs
    (Cattrace.MonoidalBicategory.blockInterchange_comp_right c (𝟙 W ⊗ₘ s) (runit W))
    (Cattrace.MonoidalBicategory.blockInterchange_comp_right c (runit W) (scalarBox (X := W) s))
    (Cattrace.MonoidalBicategory.blockInterchange_natural_right c (boxOfRunit W s).hom)
  unfold ScalarBoxSqBlock
  refine scalarBoxSquare_of_shiftCell (c ⊗ₘ 𝟙 W) s _ ?_
  exact scalarBoxSqBlock_transfer_abs (shiftCell_tensorRight (W := W) c s) (rightTwoUnitor_inv_runitNat_tensorRight_inv c W) hL2

end TwoDualizableData

end Cattrace
