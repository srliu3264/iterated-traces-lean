import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Step 3 of the slide core, letter by letter — the pasting lemma: moves 7 to 13 of its left chain

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G3 hand KT for G4, 2026-12-02; the
text is generated, by the script `lean/.sandbox/G3/g4_itemF_EZ_KT/gen/gen_ez.py`).

`zbThetaSnkRightSplit_pasting_left3` is segment 3 of the 9 segments of the left chain of the proof of the pasting lemma `zbThetaSnkRightSplit_pasting`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Pasting`), which composes the segments; the chains are cut into segments only to
keep each module short. The pasting lemma rewrites its left composite in 52 moves; this module holds the moves 7 to 13. The theorem is an equation
between two vertical composites of 2-cells, each factor ONE cell, whiskered by the letters beside it and typed by its two words, `(𝟙 _ ⊗≫ L ◁ (cell ▷
R) ⊗≫ 𝟙 _ : W ⟶ W')`: the left chain as it stands before move 7 (95 cells) and as it stands after move 13 (81 cells).

**The letters.** One letter per 1-cell and per 2-isomorphism, all free variables of the theorem (`G1`, …, `G5`, where they occur, are 2-cells not
assumed invertible). In the one application of the pasting lemma, `zbThetaSnkRightSplit`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit`), the 1-cells are 1-cells `w ⊗ U_{R'}` of a monoidal bicategory, the
cells `t…` tensorators of `− ⊗ U_{R'}`, `m3`, `m5` its unit constraints and the cells `F…` 2-cells under the tensor; the docstring of the pasting
lemma's module lists them.

**The moves.**
* moves 7 to 13 — seven inverse pairs of adjacent cells cancel, in this order: `t1.hom ≫ t1.inv`, `t2.hom ≫ t2.inv`, `t4.hom ≫ t4.inv`, `t3.hom ≫
  t3.inv`, `t8.hom ≫ t8.inv`, `t5.hom ≫ t5.inv`, `t9.hom ≫ t9.inv`.

**The class.** Typed over a bicategory `C`; the theorem binds `[Bicategory C]` and nothing else.

**Proof.** Each move is first proved as an equation between the composites of the cells it touches — a re-bracketing by the tactic `bicategory`, ONE
rewrite, a re-bracketing — and then applied to the chain by one `rw`. An inverse pair is removed by `Iso.hom_inv_id` (Mathlib), proved first on the
two cells alone. No fact of the library is used.

**Source.** No document states it; it is the bookkeeping of the pasting lemma.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- A segment of the pasting lemma `zbThetaSnkRightSplit_pasting` (bare bicategory): moves 7 to 13 of the left chain, each as an equation between the vertical composites of the layers it touches (an exchange, an inverse pair of tensorators, or a window rewritten by a hypothesis), used once in the chain. -/
theorem zbThetaSnkRightSplit_pasting_left3
    {P1 P2 P3 P4 P5 P6 P7 P8 : C} {A : P1 ⟶ P2} {Bv : P2 ⟶ P3} {v1 : P1 ⟶ P3} {i3 : P3 ⟶ P3} {v2 : P2 ⟶ P3} {v3 : P3 ⟶ P3} {v4 : P2 ⟶ P3}
    {v5 : P1 ⟶ P3} {v6 : P2 ⟶ P4} {A_ : P4 ⟶ P3} {v7 : P2 ⟶ P3} {Ap : P3 ⟶ P4} {v8 : P1 ⟶ P3} {v9 : P1 ⟶ P4} {v10 : P1 ⟶ P3} {v11 : P1 ⟶ P4}
    {v12 : P1 ⟶ P3} {bL : P1 ⟶ P5} {v13 : P5 ⟶ P4} {v14 : P5 ⟶ P3} {v15 : P1 ⟶ P3} {aL : P5 ⟶ P6} {b2 : P6 ⟶ P4} {v16 : P6 ⟶ P3} {v17 : P5 ⟶ P3}
    {v18 : P1 ⟶ P3} {v19 : P6 ⟶ P4} {v20 : P6 ⟶ P3} {h1 : P6 ⟶ P5} {v21 : P5 ⟶ P4} {v22 : P5 ⟶ P3} {v23 : P6 ⟶ P3} {c : P5 ⟶ P7} {v24 : P7 ⟶ P4}
    {v25 : P7 ⟶ P3} {v26 : P5 ⟶ P3} {v27 : P6 ⟶ P3} {d : P7 ⟶ P8} {v28 : P8 ⟶ P4} {v29 : P8 ⟶ P3} {v30 : P7 ⟶ P3} {v31 : P5 ⟶ P3} {v32 : P6 ⟶ P3}
    {e : P8 ⟶ P3} {v33 : P8 ⟶ P3} {v34 : P7 ⟶ P3} {v35 : P5 ⟶ P3} {v36 : P6 ⟶ P3} {v37 : P5 ⟶ P3} {v38 : P1 ⟶ P3} {v39 : P5 ⟶ P5} {v40 : P5 ⟶ P3}
    {i5 : P5 ⟶ P5} {v41 : P5 ⟶ P3} {v42 : P1 ⟶ P3} {v43 : P8 ⟶ P3} {v44 : P7 ⟶ P3} {v45 : P5 ⟶ P3} {v46 : P1 ⟶ P3} (t1 : A ≫ Bv ≅ v1)
    (t2 : Bv ≫ i3 ≅ v2) (m3 : i3 ≅ 𝟙 P3) (Fε : v3 ≅ i3) (t3 : Bv ≫ v3 ≅ v4) (t4 : A ≫ v4 ≅ v5) (t5 : v6 ≫ A_ ≅ v7) (t6 : Bv ≫ Ap ≅ v6)
    (t7 : Ap ≫ A_ ≅ v3) (t8 : A ≫ v7 ≅ v8) (t9 : v9 ≫ A_ ≅ v10) (t10 : A ≫ v6 ≅ v9) (FΞ : v9 ≅ v11) (t11 : v11 ≫ A_ ≅ v12) (t12 : bL ≫ v13 ≅ v11)
    (t13 : v13 ≫ A_ ≅ v14) (t14 : bL ≫ v14 ≅ v15) (t15 : aL ≫ b2 ≅ v13) (t16 : b2 ≫ A_ ≅ v16) (t17 : aL ≫ v16 ≅ v17) (t18 : bL ≫ v17 ≅ v18)
    (t19 : v19 ≫ A_ ≅ v20) (t20 : h1 ≫ v21 ≅ v19) (t21 : v21 ≫ A_ ≅ v22) (t22 : h1 ≫ v22 ≅ v23) (t23 : c ≫ v24 ≅ v21) (t24 : v24 ≫ A_ ≅ v25)
    (t25 : c ≫ v25 ≅ v26) (t26 : h1 ≫ v26 ≅ v27) (t27 : d ≫ v28 ≅ v24) (t28 : v28 ≫ A_ ≅ v29) (t29 : d ≫ v29 ≅ v30) (t30 : c ≫ v30 ≅ v31)
    (t31 : h1 ≫ v31 ≅ v32) (t32 : e ≫ Ap ≅ v28) (t33 : e ≫ v3 ≅ v33) (t34 : d ≫ v33 ≅ v34) (t35 : c ≫ v34 ≅ v35) (t36 : h1 ≫ v35 ≅ v36)
    (t37 : aL ≫ v36 ≅ v37) (t38 : bL ≫ v37 ≅ v38) (t39 : v39 ≫ v35 ≅ v40) (t40 : aL ≫ h1 ≅ v39) (Fη : i5 ≅ v39) (t41 : i5 ≫ v35 ≅ v41)
    (m5 : i5 ≅ 𝟙 P5) (t42 : bL ≫ v35 ≅ v42) (t43 : e ≫ i3 ≅ v43) (t44 : d ≫ e ≅ v44) (t45 : c ≫ v44 ≅ v45) (t46 : bL ≫ v45 ≅ v46)
    (hT : b2 ≅ h1 ≫ c ≫ d ≫ e ≫ Ap) :
    (𝟙 _ ⊗≫ t1.hom ⊗≫ 𝟙 _ : A ≫ Bv ⟶ v1) ≫
        (𝟙 _ ⊗≫ t1.inv ⊗≫ 𝟙 _ : v1 ⟶ A ≫ Bv) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ m3.inv ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv ≫ i3) ≫
        (𝟙 _ ⊗≫ A ◁ t2.hom ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ v2) ≫
        (𝟙 _ ⊗≫ A ◁ t2.inv ⊗≫ 𝟙 _ : A ≫ v2 ⟶ A ≫ Bv ≫ i3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ Fε.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ Bv ≫ v3) ≫
        (𝟙 _ ⊗≫ A ◁ t3.hom ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ v4) ≫
        (𝟙 _ ⊗≫ t4.hom ⊗≫ 𝟙 _ : A ≫ v4 ⟶ v5) ≫
        (𝟙 _ ⊗≫ t4.inv ⊗≫ 𝟙 _ : v5 ⟶ A ≫ v4) ≫
        (𝟙 _ ⊗≫ A ◁ t3.inv ⊗≫ 𝟙 _ : A ≫ v4 ⟶ A ≫ Bv ≫ v3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ t7.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ Bv ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ A ◁ (t6.hom ▷ A_) ⊗≫ 𝟙 _ : A ≫ Bv ≫ Ap ≫ A_ ⟶ A ≫ v6 ≫ A_) ≫
        (𝟙 _ ⊗≫ A ◁ t5.hom ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ A ≫ v7) ≫
        (𝟙 _ ⊗≫ t8.hom ⊗≫ 𝟙 _ : A ≫ v7 ⟶ v8) ≫
        (𝟙 _ ⊗≫ t8.inv ⊗≫ 𝟙 _ : v8 ⟶ A ≫ v7) ≫
        (𝟙 _ ⊗≫ A ◁ t5.inv ⊗≫ 𝟙 _ : A ≫ v7 ⟶ A ≫ v6 ≫ A_) ≫
        (𝟙 _ ⊗≫ t10.hom ▷ A_ ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ v9 ≫ A_) ≫
        (𝟙 _ ⊗≫ t9.hom ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v10) ≫
        (𝟙 _ ⊗≫ t9.inv ⊗≫ 𝟙 _ : v10 ⟶ v9 ≫ A_) ≫
        (𝟙 _ ⊗≫ FΞ.hom ▷ A_ ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v11 ≫ A_) ≫
        (𝟙 _ ⊗≫ t11.hom ⊗≫ 𝟙 _ : v11 ≫ A_ ⟶ v12) ≫
        (𝟙 _ ⊗≫ t11.inv ⊗≫ 𝟙 _ : v12 ⟶ v11 ≫ A_) ≫
        (𝟙 _ ⊗≫ t12.inv ▷ A_ ⊗≫ 𝟙 _ : v11 ≫ A_ ⟶ bL ≫ v13 ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ t13.hom ⊗≫ 𝟙 _ : bL ≫ v13 ≫ A_ ⟶ bL ≫ v14) ≫
        (𝟙 _ ⊗≫ t14.hom ⊗≫ 𝟙 _ : bL ≫ v14 ⟶ v15) ≫
        (𝟙 _ ⊗≫ t14.inv ⊗≫ 𝟙 _ : v15 ⟶ bL ≫ v14) ≫
        (𝟙 _ ⊗≫ bL ◁ t13.inv ⊗≫ 𝟙 _ : bL ≫ v14 ⟶ bL ≫ v13 ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (t15.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ v13 ≫ A_ ⟶ bL ≫ aL ≫ b2 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t16.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ b2 ≫ A_ ⟶ bL ≫ aL ≫ v16) ≫
        (𝟙 _ ⊗≫ bL ◁ t17.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ v16 ⟶ bL ≫ v17) ≫
        (𝟙 _ ⊗≫ t18.hom ⊗≫ 𝟙 _ : bL ≫ v17 ⟶ v18) ≫
        (𝟙 _ ⊗≫ t18.inv ⊗≫ 𝟙 _ : v18 ⟶ bL ≫ v17) ≫
        (𝟙 _ ⊗≫ bL ◁ t17.inv ⊗≫ 𝟙 _ : bL ≫ v17 ⟶ bL ≫ aL ≫ v16) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t16.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v16 ⟶ bL ≫ aL ≫ b2 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (hT.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ b2 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ (t32.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ (t27.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ (t23.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ v21 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (t20.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v21 ≫ A_ ⟶ bL ≫ aL ≫ v19 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t19.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ v19 ≫ A_ ⟶ bL ≫ aL ≫ v20) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t19.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v20 ⟶ bL ≫ aL ≫ v19 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (t20.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ v19 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ v21 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t21.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v21 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ v22) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t22.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v22 ⟶ bL ≫ aL ≫ v23) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t22.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v23 ⟶ bL ≫ aL ≫ h1 ≫ v22) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t21.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v22 ⟶ bL ≫ aL ≫ h1 ≫ v21 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ (t23.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v21 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t24.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v25) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t25.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v25 ⟶ bL ≫ aL ≫ h1 ≫ v26) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t26.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v26 ⟶ bL ≫ aL ≫ v27) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t26.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v27 ⟶ bL ≫ aL ≫ h1 ≫ v26) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t25.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v26 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v25) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t24.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v25 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ (t27.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t28.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t29.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v30) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t30.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v30 ⟶ bL ≫ aL ≫ h1 ≫ v31) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t31.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v31 ⟶ bL ≫ aL ≫ v32) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t31.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v32 ⟶ bL ≫ aL ≫ h1 ≫ v31) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t30.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v31 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v30) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t29.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v30 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t28.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ (t32.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t33.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t34.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v34) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t35.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v34 ⟶ bL ≫ aL ≫ h1 ≫ v35) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t36.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v35 ⟶ bL ≫ aL ≫ v36) ≫
        (𝟙 _ ⊗≫ bL ◁ t37.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ v36 ⟶ bL ≫ v37) ≫
        (𝟙 _ ⊗≫ t38.hom ⊗≫ 𝟙 _ : bL ≫ v37 ⟶ v38) ≫
        (𝟙 _ ⊗≫ t38.inv ⊗≫ 𝟙 _ : v38 ⟶ bL ≫ v37) ≫
        (𝟙 _ ⊗≫ bL ◁ t37.inv ⊗≫ 𝟙 _ : bL ≫ v37 ⟶ bL ≫ aL ≫ v36) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t36.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v36 ⟶ bL ≫ aL ≫ h1 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ v35) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v35 ⟶ bL ≫ v39 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ t39.hom ⊗≫ 𝟙 _ : bL ≫ v39 ≫ v35 ⟶ bL ≫ v40) ≫
        (𝟙 _ ⊗≫ bL ◁ t39.inv ⊗≫ 𝟙 _ : bL ≫ v40 ⟶ bL ≫ v39 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ v35) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ v35 ⟶ bL ≫ i5 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ t41.hom ⊗≫ 𝟙 _ : bL ≫ i5 ≫ v35 ⟶ bL ≫ v41) ≫
        (𝟙 _ ⊗≫ bL ◁ t41.inv ⊗≫ 𝟙 _ : bL ≫ v41 ⟶ bL ≫ i5 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ v35) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ v35 ⟶ bL ≫ v35) ≫
        (𝟙 _ ⊗≫ t42.hom ⊗≫ 𝟙 _ : bL ≫ v35 ⟶ v42) ≫
        (𝟙 _ ⊗≫ t42.inv ⊗≫ 𝟙 _ : v42 ⟶ bL ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ t35.inv ⊗≫ 𝟙 _ : bL ≫ v35 ⟶ bL ≫ c ≫ v34) ≫
        (𝟙 _ ⊗≫ (bL ≫ c) ◁ t34.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ v34 ⟶ bL ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t33.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ Fε.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ c ≫ d ≫ e ≫ i3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t43.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ i3 ⟶ bL ≫ c ≫ d ≫ v43) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t43.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ v43 ⟶ bL ≫ c ≫ d ≫ e ≫ i3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ m3.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ i3 ⟶ bL ≫ c ≫ d ≫ e) ≫
        (𝟙 _ ⊗≫ (bL ≫ c) ◁ t44.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ⟶ bL ≫ c ≫ v44) ≫
        (𝟙 _ ⊗≫ bL ◁ t45.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ v44 ⟶ bL ≫ v45) ≫
        (𝟙 _ ⊗≫ t46.hom ⊗≫ 𝟙 _ : bL ≫ v45 ⟶ v46) ≫
        (𝟙 _ ⊗≫ t46.inv ⊗≫ 𝟙 _ : v46 ⟶ bL ≫ v45) ≫
        (𝟙 _ ⊗≫ bL ◁ t45.inv ⊗≫ 𝟙 _ : bL ≫ v45 ⟶ bL ≫ c ≫ v44) ≫
        (𝟙 _ ⊗≫ (bL ≫ c) ◁ t44.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ v44 ⟶ bL ≫ c ≫ d ≫ e) =
      (𝟙 _ ⊗≫ (A ≫ Bv) ◁ m3.inv ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv ≫ i3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ Fε.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ Bv ≫ v3) ≫
        (𝟙 _ ⊗≫ (A ≫ Bv) ◁ t7.inv ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ Bv ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ A ◁ (t6.hom ▷ A_) ⊗≫ 𝟙 _ : A ≫ Bv ≫ Ap ≫ A_ ⟶ A ≫ v6 ≫ A_) ≫
        (𝟙 _ ⊗≫ t10.hom ▷ A_ ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ v9 ≫ A_) ≫
        (𝟙 _ ⊗≫ FΞ.hom ▷ A_ ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v11 ≫ A_) ≫
        (𝟙 _ ⊗≫ t11.hom ⊗≫ 𝟙 _ : v11 ≫ A_ ⟶ v12) ≫
        (𝟙 _ ⊗≫ t11.inv ⊗≫ 𝟙 _ : v12 ⟶ v11 ≫ A_) ≫
        (𝟙 _ ⊗≫ t12.inv ▷ A_ ⊗≫ 𝟙 _ : v11 ≫ A_ ⟶ bL ≫ v13 ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ t13.hom ⊗≫ 𝟙 _ : bL ≫ v13 ≫ A_ ⟶ bL ≫ v14) ≫
        (𝟙 _ ⊗≫ t14.hom ⊗≫ 𝟙 _ : bL ≫ v14 ⟶ v15) ≫
        (𝟙 _ ⊗≫ t14.inv ⊗≫ 𝟙 _ : v15 ⟶ bL ≫ v14) ≫
        (𝟙 _ ⊗≫ bL ◁ t13.inv ⊗≫ 𝟙 _ : bL ≫ v14 ⟶ bL ≫ v13 ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (t15.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ v13 ≫ A_ ⟶ bL ≫ aL ≫ b2 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t16.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ b2 ≫ A_ ⟶ bL ≫ aL ≫ v16) ≫
        (𝟙 _ ⊗≫ bL ◁ t17.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ v16 ⟶ bL ≫ v17) ≫
        (𝟙 _ ⊗≫ t18.hom ⊗≫ 𝟙 _ : bL ≫ v17 ⟶ v18) ≫
        (𝟙 _ ⊗≫ t18.inv ⊗≫ 𝟙 _ : v18 ⟶ bL ≫ v17) ≫
        (𝟙 _ ⊗≫ bL ◁ t17.inv ⊗≫ 𝟙 _ : bL ≫ v17 ⟶ bL ≫ aL ≫ v16) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t16.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v16 ⟶ bL ≫ aL ≫ b2 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (hT.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ b2 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ (t32.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ (t27.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ (t23.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ v21 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (t20.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v21 ≫ A_ ⟶ bL ≫ aL ≫ v19 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t19.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ v19 ≫ A_ ⟶ bL ≫ aL ≫ v20) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t19.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v20 ⟶ bL ≫ aL ≫ v19 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (t20.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ v19 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ v21 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t21.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v21 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ v22) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t22.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v22 ⟶ bL ≫ aL ≫ v23) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t22.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v23 ⟶ bL ≫ aL ≫ h1 ≫ v22) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t21.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v22 ⟶ bL ≫ aL ≫ h1 ≫ v21 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ (t23.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v21 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t24.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v25) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t25.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v25 ⟶ bL ≫ aL ≫ h1 ≫ v26) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t26.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v26 ⟶ bL ≫ aL ≫ v27) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t26.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v27 ⟶ bL ≫ aL ≫ h1 ≫ v26) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t25.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v26 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v25) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t24.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v25 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ (t27.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v24 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t28.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t29.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v30) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t30.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v30 ⟶ bL ≫ aL ≫ h1 ≫ v31) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t31.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v31 ⟶ bL ≫ aL ≫ v32) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t31.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v32 ⟶ bL ≫ aL ≫ h1 ≫ v31) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t30.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v31 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v30) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t29.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v30 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t28.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v29 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ (t32.inv ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v28 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t33.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t34.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ v33 ⟶ bL ≫ aL ≫ h1 ≫ c ≫ v34) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL ≫ h1) ◁ t35.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ v34 ⟶ bL ≫ aL ≫ h1 ≫ v35) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t36.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v35 ⟶ bL ≫ aL ≫ v36) ≫
        (𝟙 _ ⊗≫ bL ◁ t37.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ v36 ⟶ bL ≫ v37) ≫
        (𝟙 _ ⊗≫ t38.hom ⊗≫ 𝟙 _ : bL ≫ v37 ⟶ v38) ≫
        (𝟙 _ ⊗≫ t38.inv ⊗≫ 𝟙 _ : v38 ⟶ bL ≫ v37) ≫
        (𝟙 _ ⊗≫ bL ◁ t37.inv ⊗≫ 𝟙 _ : bL ≫ v37 ⟶ bL ≫ aL ≫ v36) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ t36.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ v36 ⟶ bL ≫ aL ≫ h1 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ (t40.hom ▷ v35) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ v35 ⟶ bL ≫ v39 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ t39.hom ⊗≫ 𝟙 _ : bL ≫ v39 ≫ v35 ⟶ bL ≫ v40) ≫
        (𝟙 _ ⊗≫ bL ◁ t39.inv ⊗≫ 𝟙 _ : bL ≫ v40 ⟶ bL ≫ v39 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ (Fη.inv ▷ v35) ⊗≫ 𝟙 _ : bL ≫ v39 ≫ v35 ⟶ bL ≫ i5 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ t41.hom ⊗≫ 𝟙 _ : bL ≫ i5 ≫ v35 ⟶ bL ≫ v41) ≫
        (𝟙 _ ⊗≫ bL ◁ t41.inv ⊗≫ 𝟙 _ : bL ≫ v41 ⟶ bL ≫ i5 ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ (m5.hom ▷ v35) ⊗≫ 𝟙 _ : bL ≫ i5 ≫ v35 ⟶ bL ≫ v35) ≫
        (𝟙 _ ⊗≫ t42.hom ⊗≫ 𝟙 _ : bL ≫ v35 ⟶ v42) ≫
        (𝟙 _ ⊗≫ t42.inv ⊗≫ 𝟙 _ : v42 ⟶ bL ≫ v35) ≫
        (𝟙 _ ⊗≫ bL ◁ t35.inv ⊗≫ 𝟙 _ : bL ≫ v35 ⟶ bL ≫ c ≫ v34) ≫
        (𝟙 _ ⊗≫ (bL ≫ c) ◁ t34.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ v34 ⟶ bL ≫ c ≫ d ≫ v33) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t33.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ v33 ⟶ bL ≫ c ≫ d ≫ e ≫ v3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ Fε.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ v3 ⟶ bL ≫ c ≫ d ≫ e ≫ i3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t43.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ i3 ⟶ bL ≫ c ≫ d ≫ v43) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d) ◁ t43.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ v43 ⟶ bL ≫ c ≫ d ≫ e ≫ i3) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ m3.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ i3 ⟶ bL ≫ c ≫ d ≫ e) ≫
        (𝟙 _ ⊗≫ (bL ≫ c) ◁ t44.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ⟶ bL ≫ c ≫ v44) ≫
        (𝟙 _ ⊗≫ bL ◁ t45.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ v44 ⟶ bL ≫ v45) ≫
        (𝟙 _ ⊗≫ t46.hom ⊗≫ 𝟙 _ : bL ≫ v45 ⟶ v46) ≫
        (𝟙 _ ⊗≫ t46.inv ⊗≫ 𝟙 _ : v46 ⟶ bL ≫ v45) ≫
        (𝟙 _ ⊗≫ bL ◁ t45.inv ⊗≫ 𝟙 _ : bL ≫ v45 ⟶ bL ≫ c ≫ v44) ≫
        (𝟙 _ ⊗≫ (bL ≫ c) ◁ t44.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ v44 ⟶ bL ≫ c ≫ d ≫ e) := by
  have ct1 : (𝟙 _ ⊗≫ t1.hom ⊗≫ t1.inv ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv) = 𝟙 (A ≫ Bv) := by
    calc _ = t1.hom ≫ t1.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t1
  have ct2 : (𝟙 _ ⊗≫ t2.hom ⊗≫ t2.inv ⊗≫ 𝟙 _ : Bv ≫ i3 ⟶ Bv ≫ i3) = 𝟙 (Bv ≫ i3) := by
    calc _ = t2.hom ≫ t2.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t2
  have ct4 : (𝟙 _ ⊗≫ t4.hom ⊗≫ t4.inv ⊗≫ 𝟙 _ : A ≫ v4 ⟶ A ≫ v4) = 𝟙 (A ≫ v4) := by
    calc _ = t4.hom ≫ t4.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t4
  have ct3 : (𝟙 _ ⊗≫ t3.hom ⊗≫ t3.inv ⊗≫ 𝟙 _ : Bv ≫ v3 ⟶ Bv ≫ v3) = 𝟙 (Bv ≫ v3) := by
    calc _ = t3.hom ≫ t3.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t3
  have ct8 : (𝟙 _ ⊗≫ t8.hom ⊗≫ t8.inv ⊗≫ 𝟙 _ : A ≫ v7 ⟶ A ≫ v7) = 𝟙 (A ≫ v7) := by
    calc _ = t8.hom ≫ t8.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t8
  have ct5 : (𝟙 _ ⊗≫ t5.hom ⊗≫ t5.inv ⊗≫ 𝟙 _ : v6 ≫ A_ ⟶ v6 ≫ A_) = 𝟙 (v6 ≫ A_) := by
    calc _ = t5.hom ≫ t5.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t5
  have ct9 : (𝟙 _ ⊗≫ t9.hom ⊗≫ t9.inv ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v9 ≫ A_) = 𝟙 (v9 ≫ A_) := by
    calc _ = t9.hom ≫ t9.inv := by
          bicategory
      _ = _ := Iso.hom_inv_id t9
  have e1 : (𝟙 _ ⊗≫ t1.hom ⊗≫ 𝟙 _ : A ≫ Bv ⟶ v1) ≫
        (𝟙 _ ⊗≫ t1.inv ⊗≫ 𝟙 _ : v1 ⟶ A ≫ Bv) =
      𝟙 (A ≫ Bv) := by
    calc _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ t1.hom ⊗≫ t1.inv ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv) ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv) := by
          bicategory
      _ = (𝟙 _ ⊗≫ (𝟙 (A ≫ Bv)) ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv) := by
          rw [ct1]
      _ = _ := by
          bicategory
  rw [reassoc_of% e1]
  have e2 : (𝟙 _ ⊗≫ A ◁ t2.hom ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ v2) ≫
        (𝟙 _ ⊗≫ A ◁ t2.inv ⊗≫ 𝟙 _ : A ≫ v2 ⟶ A ≫ Bv ≫ i3) =
      𝟙 (A ≫ Bv ≫ i3) := by
    calc _ = (𝟙 _ ⊗≫ A ◁ (𝟙 _ ⊗≫ t2.hom ⊗≫ t2.inv ⊗≫ 𝟙 _ : Bv ≫ i3 ⟶ Bv ≫ i3) ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ Bv ≫ i3) := by
          bicategory
      _ = (𝟙 _ ⊗≫ A ◁ (𝟙 (Bv ≫ i3)) ⊗≫ 𝟙 _ : A ≫ Bv ≫ i3 ⟶ A ≫ Bv ≫ i3) := by
          rw [ct2]
      _ = _ := by
          bicategory
  rw [reassoc_of% e2]
  have e3 : (𝟙 _ ⊗≫ t4.hom ⊗≫ 𝟙 _ : A ≫ v4 ⟶ v5) ≫
        (𝟙 _ ⊗≫ t4.inv ⊗≫ 𝟙 _ : v5 ⟶ A ≫ v4) =
      𝟙 (A ≫ v4) := by
    calc _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ t4.hom ⊗≫ t4.inv ⊗≫ 𝟙 _ : A ≫ v4 ⟶ A ≫ v4) ⊗≫ 𝟙 _ : A ≫ v4 ⟶ A ≫ v4) := by
          bicategory
      _ = (𝟙 _ ⊗≫ (𝟙 (A ≫ v4)) ⊗≫ 𝟙 _ : A ≫ v4 ⟶ A ≫ v4) := by
          rw [ct4]
      _ = _ := by
          bicategory
  rw [reassoc_of% e3]
  have e4 : (𝟙 _ ⊗≫ A ◁ t3.hom ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ v4) ≫
        (𝟙 _ ⊗≫ A ◁ t3.inv ⊗≫ 𝟙 _ : A ≫ v4 ⟶ A ≫ Bv ≫ v3) =
      𝟙 (A ≫ Bv ≫ v3) := by
    calc _ = (𝟙 _ ⊗≫ A ◁ (𝟙 _ ⊗≫ t3.hom ⊗≫ t3.inv ⊗≫ 𝟙 _ : Bv ≫ v3 ⟶ Bv ≫ v3) ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ Bv ≫ v3) := by
          bicategory
      _ = (𝟙 _ ⊗≫ A ◁ (𝟙 (Bv ≫ v3)) ⊗≫ 𝟙 _ : A ≫ Bv ≫ v3 ⟶ A ≫ Bv ≫ v3) := by
          rw [ct3]
      _ = _ := by
          bicategory
  rw [reassoc_of% e4]
  have e5 : (𝟙 _ ⊗≫ t8.hom ⊗≫ 𝟙 _ : A ≫ v7 ⟶ v8) ≫
        (𝟙 _ ⊗≫ t8.inv ⊗≫ 𝟙 _ : v8 ⟶ A ≫ v7) =
      𝟙 (A ≫ v7) := by
    calc _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ t8.hom ⊗≫ t8.inv ⊗≫ 𝟙 _ : A ≫ v7 ⟶ A ≫ v7) ⊗≫ 𝟙 _ : A ≫ v7 ⟶ A ≫ v7) := by
          bicategory
      _ = (𝟙 _ ⊗≫ (𝟙 (A ≫ v7)) ⊗≫ 𝟙 _ : A ≫ v7 ⟶ A ≫ v7) := by
          rw [ct8]
      _ = _ := by
          bicategory
  rw [reassoc_of% e5]
  have e6 : (𝟙 _ ⊗≫ A ◁ t5.hom ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ A ≫ v7) ≫
        (𝟙 _ ⊗≫ A ◁ t5.inv ⊗≫ 𝟙 _ : A ≫ v7 ⟶ A ≫ v6 ≫ A_) =
      𝟙 (A ≫ v6 ≫ A_) := by
    calc _ = (𝟙 _ ⊗≫ A ◁ (𝟙 _ ⊗≫ t5.hom ⊗≫ t5.inv ⊗≫ 𝟙 _ : v6 ≫ A_ ⟶ v6 ≫ A_) ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ A ≫ v6 ≫ A_) := by
          bicategory
      _ = (𝟙 _ ⊗≫ A ◁ (𝟙 (v6 ≫ A_)) ⊗≫ 𝟙 _ : A ≫ v6 ≫ A_ ⟶ A ≫ v6 ≫ A_) := by
          rw [ct5]
      _ = _ := by
          bicategory
  rw [reassoc_of% e6]
  have e7 : (𝟙 _ ⊗≫ t9.hom ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v10) ≫
        (𝟙 _ ⊗≫ t9.inv ⊗≫ 𝟙 _ : v10 ⟶ v9 ≫ A_) =
      𝟙 (v9 ≫ A_) := by
    calc _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ t9.hom ⊗≫ t9.inv ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v9 ≫ A_) ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v9 ≫ A_) := by
          bicategory
      _ = (𝟙 _ ⊗≫ (𝟙 (v9 ≫ A_)) ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v9 ≫ A_) := by
          rw [ct9]
      _ = _ := by
          bicategory
  rw [reassoc_of% e7]

end Pasting

end BraidedMonoidalBicategory

end Cattrace
