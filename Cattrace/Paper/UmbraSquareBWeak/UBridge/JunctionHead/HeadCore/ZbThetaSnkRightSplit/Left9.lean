import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Step 3 of the slide core, letter by letter — the pasting lemma: moves 47 to 52 of its left chain

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G3 hand KT for G4, 2026-12-02; the
text is generated, by the script `lean/.sandbox/G3/g4_itemF_EZ_KT/gen/gen_ez.py`).

`zbThetaSnkRightSplit_pasting_left9` is segment 9 of the 9 segments of the left chain of the proof of the pasting lemma `zbThetaSnkRightSplit_pasting`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Pasting`), which composes the segments; the chains are cut into segments only to
keep each module short. The pasting lemma rewrites its left composite in 52 moves; this module holds the moves 47 to 52. The theorem is an equation
between two vertical composites of 2-cells, each factor ONE cell, whiskered by the letters beside it and typed by its two words, `(𝟙 _ ⊗≫ L ◁ (cell ▷
R) ⊗≫ 𝟙 _ : W ⟶ W')`: the left chain as it stands before move 47 (19 cells) and as it stands after move 52 (15 cells).

**The letters.** One letter per 1-cell and per 2-isomorphism, all free variables of the theorem (`G1`, …, `G5`, where they occur, are 2-cells not
assumed invertible). In the one application of the pasting lemma, `zbThetaSnkRightSplit`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit`), the 1-cells are 1-cells `w ⊗ U_{R'}` of a monoidal bicategory, the
cells `t…` tensorators of `− ⊗ U_{R'}`, `m3`, `m5` its unit constraints and the cells `F…` 2-cells under the tensor; the docstring of the pasting
lemma's module lists them.

**The moves.**
* move 47 — one inverse pair of adjacent cells cancels: `t34.hom ≫ t34.inv`;
* move 48 — one interchange (`whisker_exchange`): the cell `t33.inv` is moved before the cells `t40.hom`, `Fη.inv`, `m5.hom`;
* move 49 — one inverse pair of adjacent cells cancels: `t33.hom ≫ t33.inv`;
* move 50 — one interchange (`whisker_exchange`): the cell `t40.hom` is moved before the cell `t7.hom`;
* move 51 — one interchange (`whisker_exchange`): the cell `Fη.inv` is moved before the cell `t7.hom`;
* move 52 — one interchange (`whisker_exchange`): the cell `m5.hom` is moved before the cell `t7.hom`.

**The class.** Typed over a bicategory `C`; the theorem binds `[Bicategory C]` and nothing else.

**Proof.** Each move is first proved as an equation between the composites of the cells it touches — a re-bracketing by the tactic `bicategory`, ONE
rewrite, a re-bracketing — and then applied to the chain by one `rw`. An inverse pair is removed by `Iso.hom_inv_id` (Mathlib), proved first on the
two cells alone. An interchange is `whisker_exchange` (Mathlib). No fact of the library is used.

**Source.** No document states it; it is the bookkeeping of the pasting lemma.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- A segment of the pasting lemma `zbThetaSnkRightSplit_pasting` (bare bicategory): moves 47 to 52 of the left chain, each as an equation between the vertical composites of the layers it touches (an exchange, an inverse pair of tensorators, or a window rewritten by a hypothesis), used once in the chain. -/
theorem zbThetaSnkRightSplit_pasting_left9
    {P1 P2 P3 P4 P5 P6 P7 P8 : C} {A : P1 ⟶ P2} {Bv : P2 ⟶ P3} {i3 : P3 ⟶ P3} {v3 : P3 ⟶ P3} {v6 : P2 ⟶ P4} {A_ : P4 ⟶ P3} {Ap : P3 ⟶ P4}
    {v9 : P1 ⟶ P4} {v11 : P1 ⟶ P4} {bL : P1 ⟶ P5} {v13 : P5 ⟶ P4} {aL : P5 ⟶ P6} {b2 : P6 ⟶ P4} {h1 : P6 ⟶ P5} {c : P5 ⟶ P7} {d : P7 ⟶ P8}
    {e : P8 ⟶ P3} {v33 : P8 ⟶ P3} {v34 : P7 ⟶ P3} {v39 : P5 ⟶ P5} {i5 : P5 ⟶ P5} (m3 : i3 ≅ 𝟙 P3) (Fε : v3 ≅ i3) (t6 : Bv ≫ Ap ≅ v6)
    (t7 : Ap ≫ A_ ≅ v3) (t10 : A ≫ v6 ≅ v9) (FΞ : v9 ≅ v11) (t12 : bL ≫ v13 ≅ v11) (t15 : aL ≫ b2 ≅ v13) (t33 : e ≫ v3 ≅ v33) (t34 : d ≫ v33 ≅ v34)
    (t40 : aL ≫ h1 ≅ v39) (Fη : i5 ≅ v39) (m5 : i5 ≅ 𝟙 P5) (hT : b2 ≅ h1 ≫ c ≫ d ≫ e ≫ Ap) :
    (𝟙 _ ⊗≫ (A ≫ Bv) ◁ m3.inv ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv ≫ i3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ Fε.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ Bv ≫ v3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ t7.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ Bv ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ A ◁ (t6.hom ▷ A_) ⊗≫ 𝟙 _ : A ≫ Bv ≫ Ap ≫ A_ ⟶ A ≫ v6 ≫ A_) ≫
        (𝟙 _ ⊗≫ t10.hom ▷ A_ ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ v9 ≫ A_) ≫
        (𝟙 _ ⊗≫ FΞ.hom ▷ A_ ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v11 ≫ A_) ≫
        (𝟙 _ ⊗≫ t12.inv ▷ A_ ⊗≫ 𝟙 _ : v11 ≫ A_ ⟶ bL ≫ v13 ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (t15.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ v13 ≫ A_ ⟶ bL ≫ aL ≫ b2 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (hT.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ b2 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t33.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t34.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v34) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t34.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v34 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ (c ≫ d ≫ v33)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ v39 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ (c ≫ d ≫ v33)) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ v33 ⟶ bL ≫ i5 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ (c ≫ d ≫ v33)) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t33.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ Fε.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ c ≫ d ≫ e ≫ i3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ m3.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ i3 ⟶ bL ≫ c ≫ d ≫ e) =
      (𝟙 _ ⊗≫ (A ≫ Bv) ◁ m3.inv ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv ≫ i3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ Fε.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ Bv ≫ v3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ t7.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ Bv ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ A ◁ (t6.hom ▷ A_) ⊗≫ 𝟙 _ : A ≫ Bv ≫ Ap ≫ A_ ⟶ A ≫ v6 ≫ A_) ≫
        (𝟙 _ ⊗≫ t10.hom ▷ A_ ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ v9 ≫ A_) ≫
        (𝟙 _ ⊗≫ FΞ.hom ▷ A_ ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v11 ≫ A_) ≫
        (𝟙 _ ⊗≫ t12.inv ▷ A_ ⊗≫ 𝟙 _ : v11 ≫ A_ ⟶ bL ≫ v13 ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (t15.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ v13 ≫ A_ ⟶ bL ≫ aL ≫ b2 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (hT.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ b2 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ Fε.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ c ≫ d ≫ e ≫ i3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ m3.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ i3 ⟶ bL ≫ c ≫ d ≫ e) := by
  have ct34 : (𝟙 _ ⊗≫ t34.hom ⊗≫ t34.inv ⊗≫ 𝟙 _ : d ≫ v33 ⟶ d ≫ v33) = 𝟙 (d ≫ v33) := by
    calc _ = t34.hom ≫ t34.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t34
  have ct33 : (𝟙 _ ⊗≫ t33.hom ⊗≫ t33.inv ⊗≫ 𝟙 _ : e ≫ v3 ⟶ e ≫ v3) = 𝟙 (e ≫ v3) := by
    calc _ = t33.hom ≫ t33.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t33
  have e1 : (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t34.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v34) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t34.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v34 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) =
      𝟙 (bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) := by
    calc _ = (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ (𝟙 _ ⊗≫ t34.hom ⊗≫ t34.inv ⊗≫ 𝟙 _ : d ≫ v33 ⟶ d ≫ v33) ⊗≫
            𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) := by
          bicategory
      _ = (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ (𝟙 (d ≫ v33)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) := by
          rw [ct34]
      _ = _ := by
          bicategory
  rw [reassoc_of% e1]
  have e2 : (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ (c ≫ d ≫ v33)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ v39 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ (c ≫ d ≫ v33)) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ v33 ⟶ bL ≫ i5 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ (c ≫ d ≫ v33)) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t33.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) =
      (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t33.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ (c ≫ d ≫ e ≫ v3)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ (c ≫ d ≫ e ≫ v3)) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ (c ≫ d ≫ e ≫ v3)) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) := by
    calc _ = (𝟙 _ ⊗≫ bL ◁ (((𝟙 _ ⊗≫ t40.hom ⊗≫ Fη.inv ⊗≫ m5.hom ⊗≫ 𝟙 _ : aL ≫ h1 ⟶ 𝟙 _) ▷ (c ≫ d)) ▷ v33 ≫ ((𝟙 _) ≫ (c ≫ d)) ◁ t33.inv) ⊗≫
            𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) := by
          bicategory
      _ = (𝟙 _ ⊗≫ bL ◁ (((aL ≫ h1) ≫ (c ≫ d)) ◁ t33.inv ≫ ((𝟙 _ ⊗≫ t40.hom ⊗≫ Fη.inv ⊗≫ m5.hom ⊗≫ 𝟙 _ : aL ≫ h1 ⟶ 𝟙 _) ▷ (c ≫ d)) ▷ (e ≫ v3)) ⊗≫
            𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) := by
          rw [← whisker_exchange]
      _ = _ := by
          bicategory
  rw [reassoc_of% e2]
  have e3 : (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t33.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t33.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) =
      𝟙 (bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) := by
    calc _ = (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ (𝟙 _ ⊗≫ t33.hom ⊗≫ t33.inv ⊗≫ 𝟙 _ : e ≫ v3 ⟶ e ≫ v3) ⊗≫
            𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) := by
          bicategory
      _ = (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ (𝟙 (e ≫ v3)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) := by
          rw [ct33]
      _ = _ := by
          bicategory
  rw [reassoc_of% e3]
  have e4 : (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ (c ≫ d ≫ e ≫ v3)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3) =
      (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ v39 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3) := by
    calc _ = (𝟙 _ ⊗≫ bL ◁ (((aL ≫ h1) ≫ (c ≫ d ≫ e)) ◁ t7.hom ≫ (t40.hom ▷ (c ≫ d ≫ e)) ▷ v3) ⊗≫
            𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3) := by
          bicategory
      _ = (𝟙 _ ⊗≫ bL ◁ ((t40.hom ▷ (c ≫ d ≫ e)) ▷ (Ap ≫ A_) ≫ (v39 ≫ (c ≫ d ≫ e)) ◁ t7.hom) ⊗≫
            𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3) := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory
  rw [reassoc_of% e4]
  have e5 : (𝟙 _ ⊗≫ (bL ≫ v39 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ (c ≫ d ≫ e ≫ v3)) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3) =
      (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ i5 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3) := by
    calc _ = (𝟙 _ ⊗≫ bL ◁ ((v39 ≫ (c ≫ d ≫ e)) ◁ t7.hom ≫ (Fη.inv ▷ (c ≫ d ≫ e)) ▷ v3) ⊗≫
            𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3) := by
          bicategory
      _ = (𝟙 _ ⊗≫ bL ◁ ((Fη.inv ▷ (c ≫ d ≫ e)) ▷ (Ap ≫ A_) ≫ (i5 ≫ (c ≫ d ≫ e)) ◁ t7.hom) ⊗≫
            𝟙 _ : bL ≫ v39 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3) := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory
  rw [reassoc_of% e5]
  have e6 : (𝟙 _ ⊗≫ (bL ≫ i5 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ (c ≫ d ≫ e ≫ v3)) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) =
      (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e ≫ v3) := by
    calc _ = (𝟙 _ ⊗≫ bL ◁ ((i5 ≫ (c ≫ d ≫ e)) ◁ t7.hom ≫ (m5.hom ▷ (c ≫ d ≫ e)) ▷ v3) ⊗≫
            𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e ≫ v3) := by
          bicategory
      _ = (𝟙 _ ⊗≫ bL ◁ ((m5.hom ▷ (c ≫ d ≫ e)) ▷ (Ap ≫ A_) ≫ ((𝟙 P5) ≫ (c ≫ d ≫ e)) ◁ t7.hom) ⊗≫
            𝟙 _ : bL ≫ i5 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e ≫ v3) := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory
  rw [reassoc_of% e6]

end Pasting

end BraidedMonoidalBicategory

end Cattrace
