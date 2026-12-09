import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquaresRB
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex

/-! # The hexagon atoms under a rebracketing of their block argument (`hexRVar₁W_assoc₃`, `hexSVar₁W_assoc₃`)

FROZEN statement file (G3 worker a8b00, 2026-10-27 03:00Z; decided by a3502 02:34Z) for a G2 hand; proposed module
`Cattrace.Bicategory.Monoidal.SlotUnitForms.HexVarAssoc`. Two `sorry`s; landed imports only; profile: rebr (bookkeeping).

## What it is for

`k1b_plan.md` (step A0/B0 of the K1b slot link): Compare1A1's generator splits `⟦4 ▷ (5 6 7 8)⟧` from the left, `hexRVar₁W X₄ X₅ (X₆ ⊗ (X₇ ⊗ X₈))`,
while the `hexR3_pair` route to the right-nested block `X₅ ⊗ (X₆ ⊗ X₇)` of `xcK1b_slotLink` needs the same split with the block
written `(X₆ ⊗ X₇) ⊗ X₈`. The two atoms differ only in the bracketing of their block argument; the braid letters they act on,
`braid X (Y ⊗ (Z₁ ⊗ (Z₂ ⊗ Z₃)))` and `braid X (Y ⊗ ((Z₁ ⊗ Z₂) ⊗ Z₃))`, have the same `braids`, so in `rebrConj` form the two factors
differ by `rebr`s on the stations only. The mirror for `hexSVar₁W` (block argument `Z`) is included.

## Route

Unfold `hexRVar₁W X Y Z = hexRVar₁ X.eval Y.eval Z.eval` (MergeAssoc l.861) and `hexRVar₁_eq_pre_hexR` (MergeAssoc l.103):
`hexRVar₁ X Y Z` is `hexR X Y Z` between the associators `hexRVar₁Pre`/`a•`. The hexagon modification is natural in its arguments:
`hexR_isModif (𝟙 X) (𝟙 Y) (assoc Z₁ Z₂ Z₃)` (ModificationAxioms l.366: `IsModif (hexRSrcNat f g h) (hexRTgtNat f g h) (hexR X' Y' Z').hom
(hexR X Y Z).hom`) with `h = assoc Z₁ Z₂ Z₃ : Z₁ ⊗ (Z₂ ⊗ Z₃) ⟶ (Z₁ ⊗ Z₂) ⊗ Z₃` says exactly that `hexR` at the right-nested block, conjugated
by the naturality cells of `braid`/`assoc` along `h` (`braidNat (𝟙) h`, `assocNat`), is `hexR` at the left-nested block; those naturality
cells along a structural 1-cell are `Cell`s of the rebr calculus (`rebr_eq_cell`, `Cell.eval_unique`), so the whole conjugation is the two
`rebr`s of the statement (`rebr_hom`, `rebrConj_hom`; `ext; simp only [rebrConj_hom, ctxIso, …]`). The `S` twin: `hexSVar₁W X Y Z = hexSVar₁ …`
(XiNormalForm l.109), `hexS_isModif (𝟙 X) (𝟙 Y) (assoc Z₁ Z₂ Z₃)` (ModificationAxioms l.371), the same bookkeeping. Parts ≤ 40 s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Cells

variable (X Y Z₁ Z₂ Z₃ : Obj B)

/-- The pre letter `X ◁ Y ◁ a•_{Z₁,Z₂,Z₃}`. -/
private abbrev hva_R_x : Word (X.tensor (Y.tensor (Z₁.tensor (Z₂.tensor Z₃)))) (X.tensor (Y.tensor ((Z₁.tensor Z₂).tensor Z₃))) :=
  Word.whiskerL X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃))

/-- The letter `(Y ◁ a•) ▷ X` (the `y` of the modification law). -/
private abbrev hva_R_y' : Word ((Y.tensor (Z₁.tensor (Z₂.tensor Z₃))).tensor X) ((Y.tensor ((Z₁.tensor Z₂).tensor Z₃)).tensor X) :=
  Word.whiskerR (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃)) X

-- the letters of `wR₁Tgt` at `Z' = (Z₁ ⊗ Z₂) ⊗ Z₃` (primed) and at `Z = Z₁ ⊗ (Z₂ ⊗ Z₃)`
private abbrev hva_R_A' := Word.assocInv X Y ((Z₁.tensor Z₂).tensor Z₃)
private abbrev hva_R_A := Word.assocInv X Y (Z₁.tensor (Z₂.tensor Z₃))
private abbrev hva_R_B' := Word.whiskerR (Word.braid X Y) ((Z₁.tensor Z₂).tensor Z₃)
private abbrev hva_R_B := Word.whiskerR (Word.braid X Y) (Z₁.tensor (Z₂.tensor Z₃))
private abbrev hva_R_C' := Word.assoc Y X ((Z₁.tensor Z₂).tensor Z₃)
private abbrev hva_R_C := Word.assoc Y X (Z₁.tensor (Z₂.tensor Z₃))
private abbrev hva_R_D' := Word.whiskerL Y (Word.braid X ((Z₁.tensor Z₂).tensor Z₃))
private abbrev hva_R_D := Word.whiskerL Y (Word.braid X (Z₁.tensor (Z₂.tensor Z₃)))
private abbrev hva_R_E' := Word.assocInv Y ((Z₁.tensor Z₂).tensor Z₃) X
private abbrev hva_R_E := Word.assocInv Y (Z₁.tensor (Z₂.tensor Z₃)) X
-- the carried letter at its four intermediate positions
private abbrev hva_R_k₁ := Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)
private abbrev hva_R_k₂ := Word.whiskerL (Y.tensor X) (Word.assocInv Z₁ Z₂ Z₃)
private abbrev hva_R_k₃ := Word.whiskerL Y (Word.whiskerL X (Word.assocInv Z₁ Z₂ Z₃))
private abbrev hva_R_k₄ := Word.whiskerL Y (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) X)
-- the tails
private abbrev hva_R_R₃' := (hva_R_D' X Y Z₁ Z₂ Z₃).comp (hva_R_E' X Y Z₁ Z₂ Z₃)
private abbrev hva_R_R₂' := (hva_R_C' X Y Z₁ Z₂ Z₃).comp (hva_R_R₃' X Y Z₁ Z₂ Z₃)
private abbrev hva_R_R₁' := (hva_R_B' X Y Z₁ Z₂ Z₃).comp (hva_R_R₂' X Y Z₁ Z₂ Z₃)

/-- The carried letter past `Y ◁ b_{X,Z'}`: `braidNatR` under `Y ◁ _`, between the tensorators. -/
private abbrev hva_R_m₄ : Cell ((hva_R_k₃ X Y Z₁ Z₂ Z₃).comp (hva_R_D' X Y Z₁ Z₂ Z₃)) ((hva_R_D X Y Z₁ Z₂ Z₃).comp (hva_R_k₄ X Y Z₁ Z₂ Z₃)) :=
  Cell.trans (Cell.whiskerLComp Y (Word.whiskerL X (Word.assocInv Z₁ Z₂ Z₃)) (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)))
    (Cell.trans (Cell.whiskerL Y (Cell.braidNatR X (Word.assocInv Z₁ Z₂ Z₃) rfl))
      (Cell.symm (Cell.whiskerLComp Y (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) X))))

private abbrev hva_R_inner₃ : Cell ((hva_R_k₃ X Y Z₁ Z₂ Z₃).comp (hva_R_R₃' X Y Z₁ Z₂ Z₃))
    ((hva_R_D X Y Z₁ Z₂ Z₃).comp ((hva_R_E X Y Z₁ Z₂ Z₃).comp (hva_R_y' X Y Z₁ Z₂ Z₃))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva_R_k₃ X Y Z₁ Z₂ Z₃) (hva_R_D' X Y Z₁ Z₂ Z₃) (hva_R_E' X Y Z₁ Z₂ Z₃)))
    (Cell.trans (Cell.compR (hva_R_m₄ X Y Z₁ Z₂ Z₃) (hva_R_E' X Y Z₁ Z₂ Z₃))
      (Cell.trans (Cell.compAssoc (hva_R_D X Y Z₁ Z₂ Z₃) (hva_R_k₄ X Y Z₁ Z₂ Z₃) (hva_R_E' X Y Z₁ Z₂ Z₃))
        (Cell.compL (hva_R_D X Y Z₁ Z₂ Z₃) (Cell.assocInvNatM Y (Word.assocInv Z₁ Z₂ Z₃) X))))

private abbrev hva_R_inner₂ : Cell ((hva_R_k₂ X Y Z₁ Z₂ Z₃).comp (hva_R_R₂' X Y Z₁ Z₂ Z₃))
    ((hva_R_C X Y Z₁ Z₂ Z₃).comp ((hva_R_k₃ X Y Z₁ Z₂ Z₃).comp (hva_R_R₃' X Y Z₁ Z₂ Z₃))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva_R_k₂ X Y Z₁ Z₂ Z₃) (hva_R_C' X Y Z₁ Z₂ Z₃) (hva_R_R₃' X Y Z₁ Z₂ Z₃)))
    (Cell.trans (Cell.compR (Cell.assocNatR Y X (Word.assocInv Z₁ Z₂ Z₃)) (hva_R_R₃' X Y Z₁ Z₂ Z₃))
      (Cell.compAssoc (hva_R_C X Y Z₁ Z₂ Z₃) (hva_R_k₃ X Y Z₁ Z₂ Z₃) (hva_R_R₃' X Y Z₁ Z₂ Z₃)))

private abbrev hva_R_inner₁ : Cell ((hva_R_k₁ X Y Z₁ Z₂ Z₃).comp (hva_R_R₁' X Y Z₁ Z₂ Z₃))
    ((hva_R_B X Y Z₁ Z₂ Z₃).comp ((hva_R_k₂ X Y Z₁ Z₂ Z₃).comp (hva_R_R₂' X Y Z₁ Z₂ Z₃))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva_R_k₁ X Y Z₁ Z₂ Z₃) (hva_R_B' X Y Z₁ Z₂ Z₃) (hva_R_R₂' X Y Z₁ Z₂ Z₃)))
    (Cell.trans (Cell.compR (Cell.symm (Cell.interchange (Word.braid X Y) (Word.assocInv Z₁ Z₂ Z₃) (Or.inr rfl)))
        (hva_R_R₂' X Y Z₁ Z₂ Z₃))
      (Cell.compAssoc (hva_R_B X Y Z₁ Z₂ Z₃) (hva_R_k₂ X Y Z₁ Z₂ Z₃) (hva_R_R₂' X Y Z₁ Z₂ Z₃)))

/-- The carried letter through the five letters, right-nested. -/
private abbrev hva_R_outer : Cell ((hva_R_x X Y Z₁ Z₂ Z₃).comp ((hva_R_A' X Y Z₁ Z₂ Z₃).comp (hva_R_R₁' X Y Z₁ Z₂ Z₃)))
    ((hva_R_A X Y Z₁ Z₂ Z₃).comp ((hva_R_B X Y Z₁ Z₂ Z₃).comp ((hva_R_C X Y Z₁ Z₂ Z₃).comp
      ((hva_R_D X Y Z₁ Z₂ Z₃).comp ((hva_R_E X Y Z₁ Z₂ Z₃).comp (hva_R_y' X Y Z₁ Z₂ Z₃)))))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva_R_x X Y Z₁ Z₂ Z₃) (hva_R_A' X Y Z₁ Z₂ Z₃) (hva_R_R₁' X Y Z₁ Z₂ Z₃)))
    (Cell.trans (Cell.compR (Cell.assocInvNatR X Y (Word.assocInv Z₁ Z₂ Z₃)) (hva_R_R₁' X Y Z₁ Z₂ Z₃))
      (Cell.trans (Cell.compAssoc (hva_R_A X Y Z₁ Z₂ Z₃) (hva_R_k₁ X Y Z₁ Z₂ Z₃) (hva_R_R₁' X Y Z₁ Z₂ Z₃))
        (Cell.compL (hva_R_A X Y Z₁ Z₂ Z₃) (Cell.trans (hva_R_inner₁ X Y Z₁ Z₂ Z₃)
          (Cell.compL (hva_R_B X Y Z₁ Z₂ Z₃) (Cell.trans (hva_R_inner₂ X Y Z₁ Z₂ Z₃)
            (Cell.compL (hva_R_C X Y Z₁ Z₂ Z₃) (hva_R_inner₃ X Y Z₁ Z₂ Z₃))))))))

/-- `wR₁Tgt X Y Z ⊙ y'` right-nested. -/
private abbrev hva_R_reassoc : Cell ((wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp (hva_R_y' X Y Z₁ Z₂ Z₃))
    ((hva_R_A X Y Z₁ Z₂ Z₃).comp ((hva_R_B X Y Z₁ Z₂ Z₃).comp ((hva_R_C X Y Z₁ Z₂ Z₃).comp
      ((hva_R_D X Y Z₁ Z₂ Z₃).comp ((hva_R_E X Y Z₁ Z₂ Z₃).comp (hva_R_y' X Y Z₁ Z₂ Z₃)))))) :=
  Cell.trans (Cell.compAssoc (hva_R_A X Y Z₁ Z₂ Z₃) _ (hva_R_y' X Y Z₁ Z₂ Z₃))
    (Cell.compL (hva_R_A X Y Z₁ Z₂ Z₃) (Cell.trans (Cell.compAssoc (hva_R_B X Y Z₁ Z₂ Z₃) _ (hva_R_y' X Y Z₁ Z₂ Z₃))
      (Cell.compL (hva_R_B X Y Z₁ Z₂ Z₃) (Cell.trans (Cell.compAssoc (hva_R_C X Y Z₁ Z₂ Z₃) _ (hva_R_y' X Y Z₁ Z₂ Z₃))
        (Cell.compL (hva_R_C X Y Z₁ Z₂ Z₃)
          (Cell.compAssoc (hva_R_D X Y Z₁ Z₂ Z₃) (hva_R_E X Y Z₁ Z₂ Z₃) (hva_R_y' X Y Z₁ Z₂ Z₃)))))))

/-- The five-square carry of `wR₁Tgt` along `a•_{Z₁,Z₂,Z₃}` as a formal bookkeeping cell. -/
private abbrev hva_R_cellN :
    Cell ((hva_R_x X Y Z₁ Z₂ Z₃).comp (wR₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)))
      ((wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp (hva_R_y' X Y Z₁ Z₂ Z₃)) :=
  Cell.trans (hva_R_outer X Y Z₁ Z₂ Z₃) (Cell.symm (hva_R_reassoc X Y Z₁ Z₂ Z₃))


/-- The 2-cell of the carry cell, with the 1-cells of `B` written out (definitional). -/
private theorem hva_R_cellN_hom :
    (hva_R_cellN X Y Z₁ Z₂ Z₃).eval.hom =
      ((α_ (𝟙 X.eval ⊗ₘ (𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval))) (assocInv X.eval Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ((braid X.eval Y.eval ⊗ₘ 𝟙 ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval))))).inv ≫ ((assocInvNat (𝟙 X.eval) (𝟙 Y.eval) (assocInv Z₁.eval Z₂.eval Z₃.eval)).hom ≫ (assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ (tensorIsoL ((tensorFun B).mapId (X.eval, Y.eval)) (assocInv Z₁.eval Z₂.eval Z₃.eval)).hom) ▷ ((braid X.eval Y.eval ⊗ₘ 𝟙 ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval)))) ≫ (α_ (assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) (𝟙 (X.eval ⊗ Y.eval) ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ((braid X.eval Y.eval ⊗ₘ 𝟙 ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval))))).hom ≫ (assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ (((α_ (𝟙 (X.eval ⊗ Y.eval) ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) (braid X.eval Y.eval ⊗ₘ 𝟙 ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ((assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval)))).inv ≫ (blockInterchange (braid X.eval Y.eval) (assocInv Z₁.eval Z₂.eval Z₃.eval)).hom ▷ ((assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval))) ≫ (α_ (braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) (𝟙 (Y.eval ⊗ X.eval) ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ((assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval)))).hom) ≫ (braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ (((α_ (𝟙 (Y.eval ⊗ X.eval) ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) (assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval))).inv ≫ ((tensorIsoL ((tensorFun B).mapId (Y.eval, X.eval)).symm (assocInv Z₁.eval Z₂.eval Z₃.eval)).hom ▷ (assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocNat (𝟙 Y.eval) (𝟙 X.eval) (assocInv Z₁.eval Z₂.eval Z₃.eval)).hom) ▷ ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval)) ≫ (α_ (assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) (𝟙 Y.eval ⊗ₘ (𝟙 X.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval))) ((𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval))).hom) ≫ (assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ ((α_ (𝟙 Y.eval ⊗ₘ (𝟙 X.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval))) (𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval)).inv ≫ ((tensorLeftComp Y.eval (𝟙 X.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) (braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval))).hom ≫ (tlIso Y.eval (braidNat (𝟙 X.eval) (assocInv Z₁.eval Z₂.eval Z₃.eval))).hom ≫ (tensorLeftComp Y.eval (braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ((assocInv Z₁.eval Z₂.eval Z₃.eval) ⊗ₘ 𝟙 X.eval)).inv) ▷ (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval) ≫ (α_ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) (𝟙 Y.eval ⊗ₘ ((assocInv Z₁.eval Z₂.eval Z₃.eval) ⊗ₘ 𝟙 X.eval)) (assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval)).hom ≫ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ (assocInvNat (𝟙 Y.eval) (assocInv Z₁.eval Z₂.eval Z₃.eval) (𝟙 X.eval)).hom)))) ≫ ((assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ ((braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ ((assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ◁ (α_ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) (assocInv Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) X.eval) ((𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).inv ≫ (α_ (assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ((𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ (assocInv Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) X.eval)) ((𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).inv) ≫ (α_ (braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ((assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ (assocInv Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) X.eval)) ((𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).inv) ≫ (α_ (assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ((braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ (assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ (assocInv Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) X.eval)) ((𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).inv) := rfl

/-- The five-square carry (the `n'` of `hexRVar₁_isModif (𝟙 X) (𝟙 Y) a•`) is the 2-cell of the formal cell. -/
private theorem hva_R_cellN_eval_hom :
    (hva_R_cellN X Y Z₁ Z₂ Z₃).eval.hom =
      (compNat (assocInvNat (𝟙 X.eval) (𝟙 Y.eval) (Word.assocInv Z₁ Z₂ Z₃).eval)
        (compNat (whiskerNatRight (braidNat (𝟙 X.eval) (𝟙 Y.eval)) (Word.assocInv Z₁ Z₂ Z₃).eval)
          (compNat (assocNat (𝟙 Y.eval) (𝟙 X.eval) (Word.assocInv Z₁ Z₂ Z₃).eval)
            (compNat (whiskerNatLeft (𝟙 Y.eval) (braidNat (𝟙 X.eval) (Word.assocInv Z₁ Z₂ Z₃).eval))
              (assocInvNat (𝟙 Y.eval) (Word.assocInv Z₁ Z₂ Z₃).eval (𝟙 X.eval)))))).hom := by
  rw [hva_R_cellN_hom]
  simp only [compNat_hom, whiskerNatRight_braidNat_id_id_hom, whiskerNatLeft_id_hom, tensorIsoL, tensorIdLeft, tlIso,
    Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory


/-- The post letter `(Y ◁ a_{Z₁,Z₂,Z₃}) ▷ X` of the statement. -/
private abbrev hva_R_y : Word ((Y.tensor ((Z₁.tensor Z₂).tensor Z₃)).tensor X) ((Y.tensor (Z₁.tensor (Z₂.tensor Z₃))).tensor X) :=
  Word.whiskerR (Word.whiskerL Y (Word.assoc Z₁ Z₂ Z₃)) X

/-- The unit of the whiskered adjoint equivalence `(Y ◁ a•) ▷ X ⊣ (Y ◁ a) ▷ X` as a formal cell: `𝟙 ⟶ y' ⊙ y`. -/
private abbrev hva_R_cellU : Cell (Word.id ((Y.tensor (Z₁.tensor (Z₂.tensor Z₃))).tensor X))
    ((hva_R_y' X Y Z₁ Z₂ Z₃).comp (hva_R_y X Y Z₁ Z₂ Z₃)) :=
  Cell.trans (Cell.symm (Cell.whiskerRId (Y.tensor (Z₁.tensor (Z₂.tensor Z₃))) X))
    (Cell.trans (Cell.whiskerR (Cell.symm (Cell.whiskerLId Y (Z₁.tensor (Z₂.tensor Z₃)))) X)
      (Cell.trans (Cell.whiskerR (Cell.whiskerL Y (Cell.symm (Cell.assocCounit Z₁ Z₂ Z₃))) X)
        (Cell.trans (Cell.whiskerR (Cell.symm (Cell.whiskerLComp Y (Word.assocInv Z₁ Z₂ Z₃) (Word.assoc Z₁ Z₂ Z₃))) X)
          (Cell.symm (Cell.whiskerRComp (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃)) (Word.whiskerL Y (Word.assoc Z₁ Z₂ Z₃)) X)))))

/-- The bookkeeping from `b_{X,Y⊗Z}` to `x' ⊙ b_{X,Y⊗Z'} ⊙ y`: the unit, then `braidNatR` backwards. -/
private abbrev hva_R_cell₁ : Cell (Word.braid X (Y.tensor (Z₁.tensor (Z₂.tensor Z₃))))
    ((hva_R_x X Y Z₁ Z₂ Z₃).comp ((Word.braid X (Y.tensor ((Z₁.tensor Z₂).tensor Z₃))).comp (hva_R_y X Y Z₁ Z₂ Z₃))) :=
  Cell.trans (Cell.symm (Cell.compId (Word.braid X (Y.tensor (Z₁.tensor (Z₂.tensor Z₃))))))
    (Cell.trans (Cell.compL (Word.braid X (Y.tensor (Z₁.tensor (Z₂.tensor Z₃)))) (hva_R_cellU X Y Z₁ Z₂ Z₃))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.braid X (Y.tensor (Z₁.tensor (Z₂.tensor Z₃)))) (hva_R_y' X Y Z₁ Z₂ Z₃)
          (hva_R_y X Y Z₁ Z₂ Z₃)))
        (Cell.trans (Cell.compR (Cell.symm (Cell.braidNatR X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃)) rfl))
            (hva_R_y X Y Z₁ Z₂ Z₃))
          (Cell.compAssoc (hva_R_x X Y Z₁ Z₂ Z₃) (Word.braid X (Y.tensor ((Z₁.tensor Z₂).tensor Z₃))) (hva_R_y X Y Z₁ Z₂ Z₃)))))

/-- The bookkeeping from `x' ⊙ wR₁Tgt X Y Z' ⊙ y` to `wR₁Tgt X Y Z`: the carry cell, then the unit backwards. -/
private abbrev hva_R_cell₂ : Cell ((hva_R_x X Y Z₁ Z₂ Z₃).comp ((wR₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp (hva_R_y X Y Z₁ Z₂ Z₃)))
    (wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva_R_x X Y Z₁ Z₂ Z₃) (wR₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)) (hva_R_y X Y Z₁ Z₂ Z₃)))
    (Cell.trans (Cell.compR (hva_R_cellN X Y Z₁ Z₂ Z₃) (hva_R_y X Y Z₁ Z₂ Z₃))
      (Cell.trans (Cell.compAssoc (wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) (hva_R_y' X Y Z₁ Z₂ Z₃) (hva_R_y X Y Z₁ Z₂ Z₃))
        (Cell.trans (Cell.compL (wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.symm (hva_R_cellU X Y Z₁ Z₂ Z₃)))
          (Cell.compId (wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃)))))))

private theorem hva_R_cell₁_hom :
    (hva_R_cell₁ X Y Z₁ Z₂ Z₃).eval.hom =
      (ρ_ (braid X.eval (Y.eval ⊗ (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)))).inv ≫ (braid X.eval (Y.eval ⊗ (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval))) ◁ (hva_R_cellU X Y Z₁ Z₂ Z₃).eval.hom ≫ (α_ (braid X.eval (Y.eval ⊗ (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval))) ((𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval) ((𝟙 Y.eval ⊗ₘ (assoc Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).inv ≫
        (braidNat (𝟙 X.eval) (𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval))).inv ▷ ((𝟙 Y.eval ⊗ₘ (assoc Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval) ≫ (α_ (𝟙 X.eval ⊗ₘ (𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval))) (braid X.eval (Y.eval ⊗ ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval))) ((𝟙 Y.eval ⊗ₘ (assoc Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).hom := rfl

private theorem hva_R_cell₂_hom :
    (hva_R_cell₂ X Y Z₁ Z₂ Z₃).eval.hom =
      (α_ (𝟙 X.eval ⊗ₘ (𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval))) (assocInv X.eval Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) ≫ (braid X.eval Y.eval ⊗ₘ 𝟙 ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ assoc Y.eval X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) ≫ (𝟙 Y.eval ⊗ₘ braid X.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)) ≫ assocInv Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval) X.eval) ((𝟙 Y.eval ⊗ₘ (assoc Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).inv ≫ (hva_R_cellN X Y Z₁ Z₂ Z₃).eval.hom ▷ ((𝟙 Y.eval ⊗ₘ (assoc Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval) ≫ (α_ (assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) ≫ (braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) ≫ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ assocInv Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) X.eval) ((𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval) ((𝟙 Y.eval ⊗ₘ (assoc Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)).hom ≫
        (assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) ≫ (braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) ≫ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ assocInv Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) X.eval) ◁ (hva_R_cellU X Y Z₁ Z₂ Z₃).eval.inv ≫ (ρ_ (assocInv X.eval Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) ≫ (braid X.eval Y.eval ⊗ₘ 𝟙 (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ assoc Y.eval X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) ≫ (𝟙 Y.eval ⊗ₘ braid X.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval)) ≫ assocInv Y.eval (Z₁.eval ⊗ Z₂.eval ⊗ Z₃.eval) X.eval)).hom := rfl

private theorem hva_R_ctx_hom :
    (ctxIso (hva_R_x X Y Z₁ Z₂ Z₃) (hexRVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃)) (hva_R_y X Y Z₁ Z₂ Z₃)).hom =
      (𝟙 X.eval ⊗ₘ (𝟙 Y.eval ⊗ₘ (assocInv Z₁.eval Z₂.eval Z₃.eval))) ◁ ((hexRVar₁ X.eval Y.eval ((Z₁.eval ⊗ Z₂.eval) ⊗ Z₃.eval)).hom ▷ ((𝟙 Y.eval ⊗ₘ (assoc Z₁.eval Z₂.eval Z₃.eval)) ⊗ₘ 𝟙 X.eval)) := rfl

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
private theorem hva_R_braids₁ :
    (Word.braid X (Y.tensor (Z₁.tensor (Z₂.tensor Z₃)))).braids =
      ((hva_R_x X Y Z₁ Z₂ Z₃).comp ((Word.braid X (Y.tensor ((Z₁.tensor Z₂).tensor Z₃))).comp (hva_R_y X Y Z₁ Z₂ Z₃))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
private theorem hva_R_braids₂ :
    ((hva_R_x X Y Z₁ Z₂ Z₃).comp ((wR₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp (hva_R_y X Y Z₁ Z₂ Z₃))).braids =
      (wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Cells

/-- **The conjugation identity** (any bicategory): for a square `N : x ⊙ bZ' ≅ bZ ⊙ y'`, a 2-cell `N'` and `R`, `R'` with the
modification law `x ◁ R' ≫ N' = N ≫ R ▷ y'`, and `u : 𝟙 ≅ y' ⊙ y`, the conjugate of `x ◁ R' ▷ y` by the unit and the two
squares is `R` (the law, one interchange, `u` cancelled). -/
private theorem hva_R_conj_eq {C : Type u} [Bicategory.{w, v} C] {P P' Q Q' : C} {x : P ⟶ P'} {bZ' TZ' : P' ⟶ Q'}
    {bZ TZ : P ⟶ Q} {y' : Q ⟶ Q'} {y : Q' ⟶ Q} (N : x ≫ bZ' ≅ bZ ≫ y') {N' : x ≫ TZ' ⟶ TZ ≫ y'} {R' : bZ' ⟶ TZ'}
    {R : bZ ⟶ TZ} (hI : x ◁ R' ≫ N' = N.hom ≫ R ▷ y') (u : 𝟙 Q ≅ y' ≫ y) :
    ((ρ_ bZ).inv ≫ bZ ◁ u.hom ≫ (α_ bZ y' y).inv ≫ N.inv ▷ y ≫ (α_ x bZ' y).hom) ≫ x ◁ (R' ▷ y) ≫
      ((α_ x TZ' y).inv ≫ N' ▷ y ≫ (α_ TZ y' y).hom ≫ TZ ◁ u.inv ≫ (ρ_ TZ).hom) = R := by
  calc _ = 𝟙 _ ⊗≫ bZ ◁ u.hom ⊗≫ (N.inv ≫ x ◁ R' ≫ N') ▷ y ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ bZ ◁ u.hom ⊗≫ (R ▷ y') ▷ y ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by rw [hI, Iso.inv_hom_id_assoc]
    _ = 𝟙 _ ⊗≫ (bZ ◁ u.hom ≫ R ▷ (y' ≫ y)) ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (R ▷ 𝟙 Q ≫ TZ ◁ u.hom) ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ R ▷ 𝟙 Q ⊗≫ (TZ ◁ u.hom ≫ TZ ◁ u.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = R := by rw [whiskerLeft_hom_inv]; bicategory

section Atom

variable (X Y Z₁ Z₂ Z₃ : Obj B)

/-- **The atom under the rebracketing**: `R₁(X,Y,Z₁⊗(Z₂⊗Z₃))` is `R₁(X,Y,(Z₁⊗Z₂)⊗Z₃)` in the context `x' ◁ _ ▷ y`, framed by
bookkeeping. `hexRVar₁_isModif (𝟙 X) (𝟙 Y) a•`, the mover square `braidNatR`, the carry cell `hva_R_cellN`, the unit cell. -/
private theorem hva_R_atom :
    hexRVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃)) =
      rebr (Word.braid X (Y.tensor (Z₁.tensor (Z₂.tensor Z₃))))
          ((hva_R_x X Y Z₁ Z₂ Z₃).comp ((Word.braid X (Y.tensor ((Z₁.tensor Z₂).tensor Z₃))).comp (hva_R_y X Y Z₁ Z₂ Z₃)))
          (hva_R_braids₁ X Y Z₁ Z₂ Z₃) ≪≫
        ctxIso (hva_R_x X Y Z₁ Z₂ Z₃) (hexRVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃)) (hva_R_y X Y Z₁ Z₂ Z₃) ≪≫
        rebr ((hva_R_x X Y Z₁ Z₂ Z₃).comp ((wR₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp (hva_R_y X Y Z₁ Z₂ Z₃)))
          (wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) (hva_R_braids₂ X Y Z₁ Z₂ Z₃) := by
  have hI := (hexRVar₁_isModif (𝟙 X.eval) (𝟙 Y.eval) (assocInv Z₁.eval Z₂.eval Z₃.eval)).eq
  ext
  rw [Iso.trans_hom, Iso.trans_hom, rebr_eq_cell (hva_R_cell₁ X Y Z₁ Z₂ Z₃), rebr_eq_cell (hva_R_cell₂ X Y Z₁ Z₂ Z₃),
    hva_R_cell₁_hom, hva_R_cell₂_hom, hva_R_ctx_hom, hva_R_cellN_eval_hom]
  exact (hva_R_conj_eq (braidNat (𝟙 X.eval) (𝟙 Y.eval ⊗ₘ assocInv Z₁.eval Z₂.eval Z₃.eval)) hI
    (hva_R_cellU X Y Z₁ Z₂ Z₃).eval).symm

end Atom

set_option linter.unusedSimpArgs false in
/-- **`hexRVar₁W` under a rebracketing of its block argument**: the HR split `⟦X ▷ (Y Z)⟧ → ⟦X▷Y⟧ ⟦X▷Z⟧` with the block `Z` written
`Z₁ ⊗ (Z₂ ⊗ Z₃)` equals the one with `Z` written `(Z₁ ⊗ Z₂) ⊗ Z₃`, as `rebrConj` factors between the same outer words (the inner
associators `a•_{Z₁,Z₂,Z₃}` under `X ◁ Y ◁ ·` before and `a_{Z₁,Z₂,Z₃}` under `Y ◁ ·` ▷ `X` after are absorbed by the stations' `rebr`s).
Naturality of the hexagon modification `R` in its third argument along `assoc Z₁ Z₂ Z₃`. -/
theorem hexRVar₁W_assoc₃ (X Y Z₁ Z₂ Z₃ : Obj B) {a b : Obj B}
    (pre : Word a (X.tensor (Y.tensor (Z₁.tensor (Z₂.tensor Z₃))))) (post : Word ((Y.tensor (Z₁.tensor (Z₂.tensor Z₃))).tensor X) b)
    {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((Word.braid X (Y.tensor (Z₁.tensor (Z₂.tensor Z₃)))).comp post)).braids)
    (h₂ : (pre.comp ((wR₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerL X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃)))).comp
      ((Word.braid X (Y.tensor ((Z₁.tensor Z₂).tensor Z₃))).comp
        ((Word.whiskerR (Word.whiskerL Y (Word.assoc Z₁ Z₂ Z₃)) X).comp post))).braids)
    (h₂' : ((pre.comp (Word.whiskerL X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃)))).comp
      ((wR₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp
        ((Word.whiskerR (Word.whiskerL Y (Word.assoc Z₁ Z₂ Z₃)) X).comp post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (hexRVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerL X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃))))
        (hexRVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃))
        ((Word.whiskerR (Word.whiskerL Y (Word.assoc Z₁ Z₂ Z₃)) X).comp post)) h₁' h₂' := by
  rw [hva_R_atom, ctxIso_trans, ctxIso_trans, ctxIso_rebr, ctxIso_rebr, rebrConj_congr_of_iso _ _ _ _ rfl,
    rebrConj_ctx_nest]

set_option linter.unusedSimpArgs false in
/-- The braid letter's naturality cell at `(U_X ⊗ U_Y, h)` is the one at `(U_{X⊗Y}, h)` between the unit constraints
(`braidNat_natural` at `ι_{X,Y}`). -/
private theorem hva_S_braidNat_conj {X Y Z Z' : B} (h : Z ⟶ Z') :
    braidNat (𝟙 (X ⊗ Y)) h =
      whiskerRightIso (tensorIdLeft X Y h).symm (braid (X ⊗ Y) Z') ≪≫ braidNat (𝟙 X ⊗ₘ 𝟙 Y) h ≪≫
        whiskerLeftIso (braid (X ⊗ Y) Z) (tensorIdRight h X Y) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  have e : (tensorIdLeft X Y h).hom ▷ braid (X ⊗ Y) Z' ≫ (braidNat (𝟙 (X ⊗ Y)) h).hom =
      (braidNat (𝟙 X ⊗ₘ 𝟙 Y) h).hom ≫ braid (X ⊗ Y) Z ◁ (tensorIdRight h X Y).hom :=
    braidNat_natural ((tensorFun B).mapId (X, Y)).hom (𝟙 h)
  rw [← e, inv_hom_whiskerRight_assoc]

/-- The bookkeeping cell carrying `(X ⊗ Y) ◁ a•_{Z₁,Z₂,Z₃}` through `wS₁Tgt X Y ((Z₁ ⊗ Z₂) ⊗ Z₃)` to
`wS₁Tgt X Y (Z₁ ⊗ (Z₂ ⊗ Z₃)) ⊙ (a• ▷ (X ⊗ Y))`: `a•` through the associators (`assocNatR`, `assocInvNatM`, `assocNatL`)
and the two inner braids (`braidNatR`, under `X ◁ ·` resp. `· ▷ Y`), with the re-bracketings. -/
private def hva_S_c₂ (X Y Z₁ Z₂ Z₃ : Obj B) :
    Cell ((Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)).comp (wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃))) ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y))) :=
  (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) (Word.assoc X Y ((Z₁.tensor Z₂).tensor Z₃)) ((Word.whiskerL X (Word.braid Y ((Z₁.tensor Z₂).tensor Z₃))).comp ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y)))))) (Cell.trans (Cell.compR (Cell.assocNatR X Y (Word.assocInv Z₁ Z₂ Z₃)) ((Word.whiskerL X (Word.braid Y ((Z₁.tensor Z₂).tensor Z₃))).comp ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compAssoc (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerL X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃))) ((Word.whiskerL X (Word.braid Y ((Z₁.tensor Z₂).tensor Z₃))).comp ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.symm (Cell.compAssoc (Word.whiskerL X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃))) (Word.whiskerL X (Word.braid Y ((Z₁.tensor Z₂).tensor Z₃))) ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y)))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compR (Cell.whiskerLComp X (Word.whiskerL Y (Word.assocInv Z₁ Z₂ Z₃)) (Word.braid Y ((Z₁.tensor Z₂).tensor Z₃))) ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compR (Cell.whiskerL X (Cell.braidNatR Y (Word.assocInv Z₁ Z₂ Z₃) rfl)) ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compR (Cell.symm (Cell.whiskerLComp X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) Y))) ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compAssoc (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Word.whiskerL X (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) Y)) ((Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y).comp ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.symm (Cell.compAssoc (Word.whiskerL X (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) Y)) (Word.assocInv X ((Z₁.tensor Z₂).tensor Z₃) Y) ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y)))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compR (Cell.assocInvNatM X (Word.assocInv Z₁ Z₂ Z₃) Y) ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compAssoc (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Word.whiskerR (Word.whiskerL X (Word.assocInv Z₁ Z₂ Z₃)) Y) ((Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y).comp (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compL (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.whiskerL X (Word.assocInv Z₁ Z₂ Z₃)) Y) (Word.whiskerR (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y) (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y)))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compL (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Cell.compR (Cell.whiskerRComp (Word.whiskerL X (Word.assocInv Z₁ Z₂ Z₃)) (Word.braid X ((Z₁.tensor Z₂).tensor Z₃)) Y) (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compL (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Cell.compR (Cell.whiskerR (Cell.braidNatR X (Word.assocInv Z₁ Z₂ Z₃) rfl) Y) (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compL (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Cell.compR (Cell.symm (Cell.whiskerRComp (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) X) Y)) (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compL (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Cell.compAssoc (Word.whiskerR (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) Y) (Word.whiskerR (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) X) Y) (Word.assoc ((Z₁.tensor Z₂).tensor Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compL (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Cell.compL (Word.whiskerR (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) Y) (Cell.assocNatL (Word.assocInv Z₁ Z₂ Z₃) X Y))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.compL (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) Y) (Word.assoc (Z₁.tensor (Z₂.tensor Z₃)) X Y) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y))))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) (Cell.symm (Cell.compAssoc (Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y) ((Word.whiskerR (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) Y).comp (Word.assoc (Z₁.tensor (Z₂.tensor Z₃)) X Y)) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)))))) (Cell.trans (Cell.compL (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) (Cell.symm (Cell.compAssoc (Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))) ((Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y).comp ((Word.whiskerR (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) Y).comp (Word.assoc (Z₁.tensor (Z₂.tensor Z₃)) X Y))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y))))) (Cell.symm (Cell.compAssoc (Word.assoc X Y (Z₁.tensor (Z₂.tensor Z₃))) ((Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor Z₃)))).comp ((Word.assocInv X (Z₁.tensor (Z₂.tensor Z₃)) Y).comp ((Word.whiskerR (Word.braid X (Z₁.tensor (Z₂.tensor Z₃))) Y).comp (Word.assoc (Z₁.tensor (Z₂.tensor Z₃)) X Y)))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y))))))))))))))))))))))))

set_option linter.unusedSimpArgs false in
/-- `hva_S_c₂` evaluates to the target naturality chain of `hexSVar₁_isModif` at `(U_X, U_Y, a•)` between the unit
constraints `ι_{X,Y}`. -/
private theorem hva_S_c₂_eval (X Y Z₁ Z₂ Z₃ : Obj B) :
    (hva_S_c₂ X Y Z₁ Z₂ Z₃).eval =
      whiskerRightIso (tensorIdLeft X.eval Y.eval (Word.assocInv Z₁ Z₂ Z₃).eval).symm (wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).eval ≪≫ (compNat (assocNat (𝟙 X.eval) (𝟙 Y.eval) (Word.assocInv Z₁ Z₂ Z₃).eval) (compNat (tlComp₂₂ X.eval (braidNat (𝟙 Y.eval) (Word.assocInv Z₁ Z₂ Z₃).eval)) (compNat (assocInvNat (𝟙 X.eval) (Word.assocInv Z₁ Z₂ Z₃).eval (𝟙 Y.eval)) (compNat (trComp₂₂ (braidNat (𝟙 X.eval) (Word.assocInv Z₁ Z₂ Z₃).eval) Y.eval) (assocNat (Word.assocInv Z₁ Z₂ Z₃).eval (𝟙 X.eval) (𝟙 Y.eval)))))) ≪≫ whiskerLeftIso (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).eval (tensorIdRight (Word.assocInv Z₁ Z₂ Z₃).eval X.eval Y.eval) := by
  ext
  dsimp only [hva_S_c₂, Cell.eval, Word.eval, Obj.eval, wS₁Tgt, compNat, tlComp₂₂, trComp₂₂, tlWhisk, trWhisk, tlIso, trIso,
    tensorIdLeft, tensorIdRight, tensorIsoL, tensorIsoR, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso,
    PrelaxFunctor.map₂Iso, Iso.prod]
  bicategory

/-- The modification axiom of `hexSVar₁` at `(U_X, U_Y, a•_{Z₁,Z₂,Z₃})`, with the two naturality squares read as the `rebr`s
of the words (`hexSVar₁_isModif`, letters conjugated by `ι_{X,Y}`). -/
private theorem hva_S_isModif (X Y Z₁ Z₂ Z₃ : Obj B) :
    IsModif (rebr ((Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)).comp (Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃))) ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).comp (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      (rebr ((Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)).comp (wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃))) ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      (hexSVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃)).hom (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))).hom := by
  rw [rebr_eq_cell (Cell.braidNatR (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃) rfl), rebr_eq_cell (hva_S_c₂ X Y Z₁ Z₂ Z₃), hva_S_c₂_eval]
  refine IsModif.congr_sq (IsModif.conj_letters (hexSVar₁_isModif (𝟙 X.eval) (𝟙 Y.eval) (Word.assocInv Z₁ Z₂ Z₃).eval)
    (tensorIdLeft X.eval Y.eval (Word.assocInv Z₁ Z₂ Z₃).eval).symm (tensorIdRight (Word.assocInv Z₁ Z₂ Z₃).eval X.eval Y.eval)) ?_ ?_
  · exact (hva_S_braidNat_conj (Word.assocInv Z₁ Z₂ Z₃).eval).symm
  · exact congrArg (fun z => (tensorIdLeft X.eval Y.eval (Word.assocInv Z₁ Z₂ Z₃).eval).symm ▷ᵢ _ ≪≫
        compNat (assocNat (𝟙 X.eval) (𝟙 Y.eval) (Word.assocInv Z₁ Z₂ Z₃).eval) z ≪≫ _ ◁ᵢ tensorIdRight (Word.assocInv Z₁ Z₂ Z₃).eval X.eval Y.eval)
      (congrArg₂ (fun a b => compNat a (compNat (assocInvNat (𝟙 X.eval) (Word.assocInv Z₁ Z₂ Z₃).eval (𝟙 Y.eval))
          (compNat b (assocNat (Word.assocInv Z₁ Z₂ Z₃).eval (𝟙 X.eval) (𝟙 Y.eval)))))
        (tlComp₂₂_eq_whiskerNatLeft X.eval (braidNat (𝟙 Y.eval) (Word.assocInv Z₁ Z₂ Z₃).eval)).symm
        (trComp₂₂_eq_whiskerNatRight (braidNat (𝟙 X.eval) (Word.assocInv Z₁ Z₂ Z₃).eval) Y.eval).symm)

/-- The bookkeeping cell inserting `a•_{Z₁,Z₂,Z₃} ▷ W` and `a_{Z₁,Z₂,Z₃} ▷ W` before `post` (the counit of `a ⊣ a•`, the unit
constraint, the tensorator). -/
private def hva_S_K (Z₁ Z₂ Z₃ W : Obj B) {b : Obj B} (post : Word ((Z₁.tensor (Z₂.tensor Z₃)).tensor W) b) :
    Cell post ((Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) W).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) W).comp post)) :=
  Cell.trans (Cell.symm (Cell.idComp post)) (Cell.trans (Cell.compR (Cell.symm (Cell.whiskerRId (Z₁.tensor (Z₂.tensor Z₃)) W)) post)
    (Cell.trans (Cell.compR (Cell.whiskerR (Cell.symm (Cell.assocCounit Z₁ Z₂ Z₃)) W) post)
      (Cell.trans (Cell.compR (Cell.symm (Cell.whiskerRComp (Word.assocInv Z₁ Z₂ Z₃) (Word.assoc Z₁ Z₂ Z₃) W)) post)
        (Cell.compAssoc (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) W) (Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) W) post))))

set_option linter.unusedSimpArgs false in
/-- **`hexSVar₁W` under a rebracketing of its block argument**: the HS split `⟦(X Y) ▷ Z⟧ → ⟦Y▷Z⟧ ⟦X▷Z⟧` with the block `Z` written
`Z₁ ⊗ (Z₂ ⊗ Z₃)` equals the one with `(Z₁ ⊗ Z₂) ⊗ Z₃`, as `rebrConj` factors between the same outer words (`(X ⊗ Y) ◁ a•_{Z₁,Z₂,Z₃}` before,
`a_{Z₁,Z₂,Z₃} ▷ (X ⊗ Y)` after). Naturality of the hexagon modification `S` in its third argument along `assoc Z₁ Z₂ Z₃`. -/
theorem hexSVar₁W_assoc₃ (X Y Z₁ Z₂ Z₃ : Obj B) {a b : Obj B}
    (pre : Word a ((X.tensor Y).tensor (Z₁.tensor (Z₂.tensor Z₃)))) (post : Word ((Z₁.tensor (Z₂.tensor Z₃)).tensor (X.tensor Y)) b)
    {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).comp post)).braids)
    (h₂ : (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃))).comp
      ((Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃)).comp
        ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))).braids)
    (h₂' : ((pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃))).comp
      ((wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp
        ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)))
        (hexSVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃))
        ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)) h₁' h₂' := by
  have hWV : (pre.comp ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).comp post)).braids = ((pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃))).comp ((Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))).braids := h₁.symm.trans h₁'
  have hV'W' : ((pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃))).comp ((wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))).braids = (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)).braids := h₂'.trans h₂.symm
  have E := (hva_S_isModif X Y Z₁ Z₂ Z₃).eq
  rw [rebr_eq_cell (Cell.braidNatR (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃) rfl), rebr_eq_cell (hva_S_c₂ X Y Z₁ Z₂ Z₃)] at E
  dsimp only [Cell.eval] at E
  have E' : ((braidNat (𝟙 (X.tensor Y).eval) (Word.assocInv Z₁ Z₂ Z₃).eval).inv ≫ (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)).eval ◁ (hexSVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃)).hom ≫ (hva_S_c₂ X Y Z₁ Z₂ Z₃).eval.hom) = (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))).hom ▷ (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).eval :=
    (Iso.inv_comp_eq _).mpr E
  ext
  simp only [rebrConj_hom]
  rw [← rebr_hom_trans A (pre.comp ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).comp post)) ((pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃))).comp ((Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) h₁ hWV, ← rebr_hom_trans ((pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃))).comp ((wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)) C hV'W' h₂,
    rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.trans (Cell.compL (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))) (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post)) (Cell.symm (Cell.compAssoc (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))))) (Cell.trans (Cell.compL pre (Cell.compR (Cell.symm (Cell.braidNatR (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃) rfl)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) (Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.symm (Cell.compAssoc pre (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) ((Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))))))) hWV, rebr_eq_cell (Cell.trans (Cell.symm (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) (wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.symm (Cell.compAssoc pre (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) ((wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)))))) (Cell.trans (Cell.compL pre (Cell.compR (hva_S_c₂ X Y Z₁ Z₂ Z₃) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.symm (Cell.compL pre (Cell.trans (Cell.compL (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post)) (Cell.symm (Cell.compAssoc (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)))))))) hV'W']
  simp only [Category.assoc]
  congr 1
  have T : (Cell.trans (Cell.compL pre (Cell.trans (Cell.compL (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))) (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post)) (Cell.symm (Cell.compAssoc (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))))) (Cell.trans (Cell.compL pre (Cell.compR (Cell.symm (Cell.braidNatR (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃) rfl)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) (Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.symm (Cell.compAssoc pre (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) ((Word.braid (X.tensor Y) ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))))))).eval.hom ≫ (ctxIso (pre.comp (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃))) (hexSVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)).hom ≫ (Cell.trans (Cell.symm (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) (wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.symm (Cell.compAssoc pre (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)) ((wS₁Tgt X Y ((Z₁.tensor Z₂).tensor Z₃)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)))))) (Cell.trans (Cell.compL pre (Cell.compR (hva_S_c₂ X Y Z₁ Z₂ Z₃) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post))) (Cell.symm (Cell.compL pre (Cell.trans (Cell.compL (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post)) (Cell.symm (Cell.compAssoc (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))) (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)) ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)))))))).eval.hom ≫ (rebr (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)) C h₂).hom = pre.eval ◁ ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.hom ≫ (α_ (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).eval (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).eval ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post).eval).inv ≫ ((braidNat (𝟙 (X.tensor Y).eval) (Word.assocInv Z₁ Z₂ Z₃).eval).inv ≫ (Word.whiskerL (X.tensor Y) (Word.assocInv Z₁ Z₂ Z₃)).eval ◁ (hexSVar₁W X Y ((Z₁.tensor Z₂).tensor Z₃)).hom ≫ (hva_S_c₂ X Y Z₁ Z₂ Z₃).eval.hom) ▷ ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post).eval ≫ (α_ (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).eval (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).eval ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post).eval).hom ≫ (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.inv) ≫ (rebr (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)) C h₂).hom := by
    dsimp only [Cell.eval, ctxIso, Word.eval, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [T, E']
  have F : pre.eval ◁ ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.hom ≫ (α_ (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).eval (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).eval ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post).eval).inv ≫ ((hexSVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))).hom ▷ (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).eval) ▷ ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post).eval ≫ (α_ (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).eval (Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).eval ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post).eval).hom ≫ (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.inv) ≫ (rebr (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)) C h₂).hom = pre.eval ◁ ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.hom ≫ (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))).hom ▷ ((Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)).eval ≫ (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.inv) ≫ (rebr (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)) C h₂).hom := by
    dsimp only [Word.eval]
    bicategory
  have G : pre.eval ◁ ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.hom ≫ (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))).hom ▷ ((Word.whiskerR (Word.assocInv Z₁ Z₂ Z₃) (X.tensor Y)).comp ((Word.whiskerR (Word.assoc Z₁ Z₂ Z₃) (X.tensor Y)).comp post)).eval ≫ (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).eval ◁ (hva_S_K Z₁ Z₂ Z₃ (X.tensor Y) post).eval.inv) ≫ (rebr (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)) C h₂).hom = (ctxIso pre (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor Z₃))) post).hom ≫ (rebr (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor Z₃))).comp post)) C h₂).hom := by
    rw [whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]
    rfl
  exact (F.trans G).symm

end BraidedMonoidalBicategory

end Cattrace
