import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Reassoc
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left1
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left2
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left3
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left4
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left5
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left6
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left7
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left8
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left9
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Right1

/-!
# Step 3 of the slide core, letter by letter — the pasting lemma: nine cells under `− ⊗ U_{R'}` compose to the seven cells of the split

One theorem over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G3 hand KT for G4,
2026-12-02; the text is generated, by the script `lean/.sandbox/G3/g4_itemF_EZ_KT/gen/gen_ez.py`). One letter per 1-cell and per
2-cell; the facts of the monoidal bicategory enter as hypotheses. The only application is `zbThetaSnkRightSplit`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit`).

**The letters (E-Z) and (Z3)** of the declaration docstring are the names that the statement module of the application
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`) gives its two propositions: (E-Z) is `ZbThetaSnkRightSplit`,
"the letterwise form of step 3" of the slide core — the proposition that `zbThetaSnkRightSplit` proves from this lemma; (Z3) is
`ZbThetaSnkEqXi`, the proposition that `zbThetaSnk` is `Ξ⁻¹` between an inverted counit of the associator in front and, behind, one
opened hexagon, an inverted unit and a counit of the associator; "the (Z3) chain" is that chain of five cells at `(S, S', R)`.

In the application `R`, `R'`, `S`, `S'` are 0-cells, `U = U_{R'}` is
the identity 1-cell of `R'`, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, and the letters are (read off the
types of the cells that the application passes):

* the 0-cells `P1 = (S ⊗ (S' ⊗ R)) ⊗ R'`, `P2 = ((S ⊗ S') ⊗ R) ⊗ R'`, `P3 = (R ⊗ (S ⊗ S')) ⊗ R'`, `P4 = ((R ⊗ S) ⊗ S') ⊗ R'`,
  `P5 = ((S' ⊗ R) ⊗ S) ⊗ R'`, `P6 = (S' ⊗ (R ⊗ S)) ⊗ R'`, `P7 = ((R ⊗ S') ⊗ S) ⊗ R'`, `P8 = (R ⊗ (S' ⊗ S)) ⊗ R'`;
* eleven single letters: `A = a•_{S,S',R} ⊗ U`, `Bv = b_{S⊗S',R} ⊗ U`, `Ap = a•_{R,S,S'} ⊗ U`, `A_ = a_{R,S,S'} ⊗ U`, `bL = b_{S,S'⊗R} ⊗ U`,
  `aL = a_{S',R,S} ⊗ U`, `b2 = b_{S',R⊗S} ⊗ U`, `h1 = a•_{S',R,S} ⊗ U`, `c = (b_{S',R} ⊗ U_S) ⊗ U`, `d = a_{R,S',S} ⊗ U`,
  `e = (U_R ⊗ b_{S',S}) ⊗ U`;
* `i3`, `i5` — an identity 1-cell under the tensor, `𝟙 ⊗ U`, at `R ⊗ (S ⊗ S')` and at `(S' ⊗ R) ⊗ S`;
* `v1`, …, `v46` — composites under the tensor: each `v_n` is the target of exactly one of the tensorators `t_k : x ≫ y ≅ v_n` of the
  binder list and is `(x' ≫ y') ⊗ U` when `x = x' ⊗ U`, `y = y' ⊗ U`;
* `t1`, …, `t46` — the tensorators `tensorRightComp x' y' R' : (x' ⊗ U) ≫ (y' ⊗ U) ≅ (x' ≫ y') ⊗ U`;
* `m3 : i3 ≅ 𝟙`, `m5 : i5 ≅ 𝟙` — the unit constraint of the tensor, `(tensorFun B).mapId`, at `(R ⊗ (S ⊗ S'), R')` and at `((S' ⊗ R) ⊗ S, R')`;
* `Fε : v3 ≅ i3`, `FΞ : v9 ≅ v11`, `Fh : b2 ≅ v19`, `Fη : i5 ≅ v39` — a 2-isomorphism under the tensor (`trWhisk − R'`): the counit
  `assocCounit R S S'` of `a_{R,S,S'}`, the inverse of `threeBlockXiIso R S S'`, `hexRVar₁ S' R S`, the unit `assocUnit S' R S` of `a_{S',R,S}`;
* `wε : Ap ≫ A_ ≅ 𝟙`, `wη : 𝟙 ≅ aL ≫ h1` — that counit and that unit on the letters under the tensor (`whiskerRightEquivCounit`,
  `whiskerRightEquivUnit`); `hT : b2 ≅ h1 ≫ c ≫ d ≫ e ≫ Ap` — `hexRVar₁TensorRight S' R S R'`; `c3P : A ≫ Bv ≫ Ap ≅ v9`,
  `c3L : bL ≫ aL ≫ b2 ≅ v11` — the ternary tensorators `tensorRightComp₃`;
* `G1 : v1 ⟶ v5`, `G2 : v5 ⟶ v18`, `G3 : v18 ⟶ v38`, `G4 : v38 ⟶ v42`, `G5 : v42 ⟶ v46` — five 2-cells (not assumed invertible): five
  consecutive steps of one 2-isomorphism under the tensor.

## The statement

`zbThetaSnkRightSplit_pasting`. Composition is written `;`, a cell stands for its `.hom`, `⁻¹` for its `.inv`.

* Hypotheses `hG1`, …, `hG5`: each `G_k` is a chain of whiskered tensorators and inverse tensorators around the cells `m3⁻¹`, `Fε⁻¹`
  (`hG1`, 7 cells), `FΞ` (`hG2`, 23 cells), `Fh` (`hG3`, 35 cells), `Fη⁻¹`, `m5` (`hG4`, 11 cells), `Fε`, `m3` (`hG5`, 11 cells).
* Hypothesis `nhex`: `Fh = hT ; (h1 ≫ c ≫ d) ◁ t32 ; (h1 ≫ c) ◁ t27 ; h1 ◁ t23 ; t20`.
* Hypotheses `nwεi`, `nwε`: `Bv ◁ wε⁻¹ = Bv ◁ m3⁻¹ ; Bv ◁ Fε⁻¹ ; Bv ◁ t7⁻¹` and `e ◁ wε = e ◁ t7 ; e ◁ Fε ; e ◁ m3`.
* Hypothesis `nwηi`: `bL ◁ wη⁻¹ = bL ◁ t40 ; bL ◁ Fη⁻¹ ; bL ◁ m5`.
* Hypotheses `nc3P`, `nc3Li`: `c3P = A ◁ t6 ; t10` and `c3L⁻¹ = t12⁻¹ ; bL ◁ t15⁻¹`.
* Conclusion, an equation of 2-cells `A ≫ Bv ⟶ bL ≫ c ≫ d ≫ e`, every factor between its coherence isomorphisms:
  `t1 ; G1 ; G2 ; G3 ; G4 ; G5 ; t46⁻¹ ; bL ◁ t45⁻¹ ; (bL ≫ c) ◁ t44⁻¹`
  `= (A ≫ Bv) ◁ wε⁻¹ ; c3P ▷ A_ ; FΞ ▷ A_ ; c3L⁻¹ ▷ A_ ; (bL ≫ aL) ◁ (hT ▷ A_) ; bL ◁ (wη⁻¹ ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ; (bL ≫ c ≫ d ≫ e) ◁ wε`.
  In the application the left side is the 2-cell of step 3 of the slide core without its frame (the tensorator of `A`, `Bv`, the five
  steps, the three inverse tensorators that split `bL`, `c`, `d`, `e`), the right side the seven cells of its split.

**The class.** Typed over a bicategory `C`; the theorem binds `[Bicategory C]` and nothing else.

**Proof.** The left composite is rewritten in 52 moves, the segments `zbThetaSnkRightSplit_pasting_left1`, …, `zbThetaSnkRightSplit_pasting_left9`
(the nine modules `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left1` to
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Left9`): the six hypotheses `hG1`, …, `hG5`, `nhex` open its nine cells into 95;
forty inverse pairs `t.hom ≫ t.inv` of tensorators cancel; of six interchanges, three bring the last three pairs together and three put
the cells that remain, fifteen, in the order of the right side. The right composite is rewritten in 5 moves (`zbThetaSnkRightSplit_pasting_right1`, module
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Right1`): its five hypotheses
open its seven cells into the same fifteen. This module composes the ten segments (`Eq.trans`, `Eq.symm`); it holds no tactic.

**Source.** No document states it; it is the bookkeeping of `zbThetaSnkRightSplit`, separated from the monoidal bicategory so that each
move elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The pasting lemma of (E-Z)** (bare bicategory; free letters and cells). With `U = U_{R'}`: the letters are the letters of the words of
the (Z3) chain at `(S, S', R)` under `− ⊗ U` (`A = a•_{S,S',R} ⊗ U`, `Bv = b_{S⊗S',R} ⊗ U`, `Ap = a•_{R,S,S'} ⊗ U`, `A_ = a_{R,S,S'} ⊗ U`,
`bL = b_{S,S'⊗R} ⊗ U`, `aL = a_{S',R,S} ⊗ U`, `b2 = b_{S',R⊗S} ⊗ U`, `h1 = a•_{S',R,S} ⊗ U`, `c = (b_{S',R} ⊗ U_S) ⊗ U`, `d = a_{R,S',S} ⊗ U`,
`e = (U_R ⊗ b_{S',S}) ⊗ U`), the composites of these letters under the tensor (`v…`) and two identities under the tensor (`i3`, `i5`);
the cells are the tensorators `t…` (`tensorRightComp x y R'`), the unit constraints `m3`, `m5`, the cells of the chain under the tensor
(`Fε`, `FΞ`, `Fh`, `Fη`: `trWhisk` of `ε_a(R,S,S')`, `Ξ⁻¹_{R,S,S'}`, `hexRVar₁ S' R S`, `η_a(S',R,S)`) and the cells of the right side
(`wε`, `wη` the counit and the unit of `a` under the tensor, `hT = hexRVar₁TensorRight S' R S R'`, `c3P`, `c3L` the ternary tensorators of
`Ρ_{R,S,S'}`, `Λ_{R,S,S'}`). `G₁, …, G₅` are the five steps of the explicit form of the (Z3) chain under the tensor and `hG₁, …, hG₅`
their transports (the landed transport lemmas, term by term); `nhex` is `tensorRightIso₁₁_hexRVar₁`; `nwε`, `nwεi`, `nwηi`, `nc3P`,
`nc3Li` are the definitions of the cells of the right side. Conclusion: the tensorator of `[a•, b]`, the five steps and the three
inverse tensorators of `[b, c, d, e]` — i.e. `zbThetaSnkRight S S' R R'` — are the seven cells of `zbRightPre`, `jHeadBottomXi`, `zbRightPost`
without their frame. Proof: the left chain is opened by its hypotheses (95 cells) and its tensorators cancel in forty inverse pairs
after six exchanges; the right chain is opened by its definitions; the fifteen cells left are the same. -/
theorem zbThetaSnkRightSplit_pasting
    {P1 P2 P3 P4 P5 P6 P7 P8 : C} {A : P1 ⟶ P2} {Bv : P2 ⟶ P3} {v1 : P1 ⟶ P3} {i3 : P3 ⟶ P3} {v2 : P2 ⟶ P3} {v3 : P3 ⟶ P3} {v4 : P2 ⟶ P3}
    {v5 : P1 ⟶ P3} {v6 : P2 ⟶ P4} {A_ : P4 ⟶ P3} {v7 : P2 ⟶ P3} {Ap : P3 ⟶ P4} {v8 : P1 ⟶ P3} {v9 : P1 ⟶ P4} {v10 : P1 ⟶ P3} {v11 : P1 ⟶ P4}
    {v12 : P1 ⟶ P3} {bL : P1 ⟶ P5} {v13 : P5 ⟶ P4} {v14 : P5 ⟶ P3} {v15 : P1 ⟶ P3} {aL : P5 ⟶ P6} {b2 : P6 ⟶ P4} {v16 : P6 ⟶ P3} {v17 : P5 ⟶ P3}
    {v18 : P1 ⟶ P3} {v19 : P6 ⟶ P4} {v20 : P6 ⟶ P3} {h1 : P6 ⟶ P5} {v21 : P5 ⟶ P4} {v22 : P5 ⟶ P3} {v23 : P6 ⟶ P3} {c : P5 ⟶ P7} {v24 : P7 ⟶ P4}
    {v25 : P7 ⟶ P3} {v26 : P5 ⟶ P3} {v27 : P6 ⟶ P3} {d : P7 ⟶ P8} {v28 : P8 ⟶ P4} {v29 : P8 ⟶ P3} {v30 : P7 ⟶ P3} {v31 : P5 ⟶ P3} {v32 : P6 ⟶ P3}
    {e : P8 ⟶ P3} {v33 : P8 ⟶ P3} {v34 : P7 ⟶ P3} {v35 : P5 ⟶ P3} {v36 : P6 ⟶ P3} {v37 : P5 ⟶ P3} {v38 : P1 ⟶ P3} {v39 : P5 ⟶ P5} {v40 : P5 ⟶ P3}
    {i5 : P5 ⟶ P5} {v41 : P5 ⟶ P3} {v42 : P1 ⟶ P3} {v43 : P8 ⟶ P3} {v44 : P7 ⟶ P3} {v45 : P5 ⟶ P3} {v46 : P1 ⟶ P3} (G1 : v1 ⟶ v5) (G2 : v5 ⟶ v18)
    (G3 : v18 ⟶ v38) (G4 : v38 ⟶ v42) (G5 : v42 ⟶ v46) (t1 : A ≫ Bv ≅ v1) (t2 : Bv ≫ i3 ≅ v2) (m3 : i3 ≅ 𝟙 P3) (Fε : v3 ≅ i3) (t3 : Bv ≫ v3 ≅ v4)
    (t4 : A ≫ v4 ≅ v5) (t5 : v6 ≫ A_ ≅ v7) (t6 : Bv ≫ Ap ≅ v6) (t7 : Ap ≫ A_ ≅ v3) (t8 : A ≫ v7 ≅ v8) (t9 : v9 ≫ A_ ≅ v10) (t10 : A ≫ v6 ≅ v9)
    (FΞ : v9 ≅ v11) (t11 : v11 ≫ A_ ≅ v12) (t12 : bL ≫ v13 ≅ v11) (t13 : v13 ≫ A_ ≅ v14) (t14 : bL ≫ v14 ≅ v15) (t15 : aL ≫ b2 ≅ v13)
    (t16 : b2 ≫ A_ ≅ v16) (t17 : aL ≫ v16 ≅ v17) (t18 : bL ≫ v17 ≅ v18) (Fh : b2 ≅ v19) (t19 : v19 ≫ A_ ≅ v20) (t20 : h1 ≫ v21 ≅ v19)
    (t21 : v21 ≫ A_ ≅ v22) (t22 : h1 ≫ v22 ≅ v23) (t23 : c ≫ v24 ≅ v21) (t24 : v24 ≫ A_ ≅ v25) (t25 : c ≫ v25 ≅ v26) (t26 : h1 ≫ v26 ≅ v27)
    (t27 : d ≫ v28 ≅ v24) (t28 : v28 ≫ A_ ≅ v29) (t29 : d ≫ v29 ≅ v30) (t30 : c ≫ v30 ≅ v31) (t31 : h1 ≫ v31 ≅ v32) (t32 : e ≫ Ap ≅ v28)
    (t33 : e ≫ v3 ≅ v33) (t34 : d ≫ v33 ≅ v34) (t35 : c ≫ v34 ≅ v35) (t36 : h1 ≫ v35 ≅ v36) (t37 : aL ≫ v36 ≅ v37) (t38 : bL ≫ v37 ≅ v38)
    (t39 : v39 ≫ v35 ≅ v40) (t40 : aL ≫ h1 ≅ v39) (Fη : i5 ≅ v39) (t41 : i5 ≫ v35 ≅ v41) (m5 : i5 ≅ 𝟙 P5) (t42 : bL ≫ v35 ≅ v42) (t43 : e ≫ i3 ≅ v43)
    (t44 : d ≫ e ≅ v44) (t45 : c ≫ v44 ≅ v45) (t46 : bL ≫ v45 ≅ v46) (wε : Ap ≫ A_ ≅ 𝟙 P3) (wη : 𝟙 P5 ≅ aL ≫ h1) (hT : b2 ≅ h1 ≫ c ≫ d ≫ e ≫ Ap)
    (c3P : A ≫ Bv ≫ Ap ≅ v9) (c3L : bL ≫ aL ≫ b2 ≅ v11)
    (hG1 : (𝟙 _ ⊗≫ G1 ⊗≫ 𝟙 _ : v1 ⟶ v5) =
      (𝟙 _ ⊗≫ t1.inv ⊗≫ (A ≫ Bv) ◁ m3.inv ⊗≫ A ◁ t2.hom ⊗≫ A ◁ t2.inv ⊗≫ (A ≫ Bv) ◁ Fε.inv ⊗≫ A ◁ t3.hom ⊗≫ t4.hom ⊗≫ 𝟙 _ : v1 ⟶ v5))
    (hG2 : (𝟙 _ ⊗≫ G2 ⊗≫ 𝟙 _ : v5 ⟶ v18) =
      (𝟙 _ ⊗≫ t4.inv ⊗≫ A ◁ t3.inv ⊗≫ (A ≫ Bv) ◁ t7.inv ⊗≫ A ◁ (t6.hom ▷ A_) ⊗≫ A ◁ t5.hom ⊗≫ t8.hom ⊗≫ t8.inv ⊗≫ A ◁ t5.inv ⊗≫ t10.hom ▷ A_ ⊗≫ t9.hom ⊗≫
        t9.inv ⊗≫ FΞ.hom ▷ A_ ⊗≫ t11.hom ⊗≫ t11.inv ⊗≫ t12.inv ▷ A_ ⊗≫ bL ◁ t13.hom ⊗≫ t14.hom ⊗≫ t14.inv ⊗≫ bL ◁ t13.inv ⊗≫ bL ◁ (t15.inv ▷ A_) ⊗≫
        (bL ≫ aL) ◁ t16.hom ⊗≫ bL ◁ t17.hom ⊗≫ t18.hom ⊗≫ 𝟙 _ : v5 ⟶ v18))
    (hG3 : (𝟙 _ ⊗≫ G3 ⊗≫ 𝟙 _ : v18 ⟶ v38) =
      (𝟙 _ ⊗≫ t18.inv ⊗≫ bL ◁ t17.inv ⊗≫ (bL ≫ aL) ◁ t16.inv ⊗≫ (bL ≫ aL) ◁ (Fh.hom ▷ A_) ⊗≫ (bL ≫ aL) ◁ t19.hom ⊗≫ (bL ≫ aL) ◁ t19.inv ⊗≫
        (bL ≫ aL) ◁ (t20.inv ▷ A_) ⊗≫ (bL ≫ aL ≫ h1) ◁ t21.hom ⊗≫ (bL ≫ aL) ◁ t22.hom ⊗≫ (bL ≫ aL) ◁ t22.inv ⊗≫ (bL ≫ aL ≫ h1) ◁ t21.inv ⊗≫
        (bL ≫ aL ≫ h1) ◁ (t23.inv ▷ A_) ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t24.hom ⊗≫ (bL ≫ aL ≫ h1) ◁ t25.hom ⊗≫ (bL ≫ aL) ◁ t26.hom ⊗≫ (bL ≫ aL) ◁ t26.inv ⊗≫
        (bL ≫ aL ≫ h1) ◁ t25.inv ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t24.inv ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ (t27.inv ▷ A_) ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t28.hom ⊗≫
        (bL ≫ aL ≫ h1 ≫ c) ◁ t29.hom ⊗≫ (bL ≫ aL ≫ h1) ◁ t30.hom ⊗≫ (bL ≫ aL) ◁ t31.hom ⊗≫ (bL ≫ aL) ◁ t31.inv ⊗≫ (bL ≫ aL ≫ h1) ◁ t30.inv ⊗≫
        (bL ≫ aL ≫ h1 ≫ c) ◁ t29.inv ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t28.inv ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ (t32.inv ▷ A_) ⊗≫
        (bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e) ◁ t7.hom ⊗≫ (bL ≫ aL ≫ h1 ≫ c ≫ d) ◁ t33.hom ⊗≫ (bL ≫ aL ≫ h1 ≫ c) ◁ t34.hom ⊗≫ (bL ≫ aL ≫ h1) ◁ t35.hom ⊗≫
        (bL ≫ aL) ◁ t36.hom ⊗≫ bL ◁ t37.hom ⊗≫ t38.hom ⊗≫ 𝟙 _ : v18 ⟶ v38))
    (hG4 : (𝟙 _ ⊗≫ G4 ⊗≫ 𝟙 _ : v38 ⟶ v42) =
      (𝟙 _ ⊗≫ t38.inv ⊗≫ bL ◁ t37.inv ⊗≫ (bL ≫ aL) ◁ t36.inv ⊗≫ bL ◁ (t40.hom ▷ v35) ⊗≫ bL ◁ t39.hom ⊗≫ bL ◁ t39.inv ⊗≫ bL ◁ (Fη.inv ▷ v35) ⊗≫ bL ◁ t41.hom ⊗≫
        bL ◁ t41.inv ⊗≫ bL ◁ (m5.hom ▷ v35) ⊗≫ t42.hom ⊗≫ 𝟙 _ : v38 ⟶ v42))
    (hG5 : (𝟙 _ ⊗≫ G5 ⊗≫ 𝟙 _ : v42 ⟶ v46) =
      (𝟙 _ ⊗≫ t42.inv ⊗≫ bL ◁ t35.inv ⊗≫ (bL ≫ c) ◁ t34.inv ⊗≫ (bL ≫ c ≫ d) ◁ t33.inv ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ Fε.hom ⊗≫ (bL ≫ c ≫ d) ◁ t43.hom ⊗≫
        (bL ≫ c ≫ d) ◁ t43.inv ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ m3.hom ⊗≫ (bL ≫ c) ◁ t44.hom ⊗≫ bL ◁ t45.hom ⊗≫ t46.hom ⊗≫ 𝟙 _ : v42 ⟶ v46))
    (nhex : (𝟙 _ ⊗≫ Fh.hom ⊗≫ 𝟙 _ : b2 ⟶ v19) =
      (𝟙 _ ⊗≫ hT.hom ⊗≫ (h1 ≫ c ≫ d) ◁ t32.hom ⊗≫ (h1 ≫ c) ◁ t27.hom ⊗≫ h1 ◁ t23.hom ⊗≫ t20.hom ⊗≫ 𝟙 _ : b2 ⟶ v19))
    (nwεi : (𝟙 _ ⊗≫ Bv ◁ wε.inv ⊗≫ 𝟙 _ : Bv ⟶ Bv ≫ Ap ≫ A_) =
      (𝟙 _ ⊗≫ Bv ◁ m3.inv ⊗≫ Bv ◁ Fε.inv ⊗≫ Bv ◁ t7.inv ⊗≫ 𝟙 _ : Bv ⟶ Bv ≫ Ap ≫ A_))
    (nc3P : (𝟙 _ ⊗≫ c3P.hom ⊗≫ 𝟙 _ : A ≫ Bv ≫ Ap ⟶ v9) =
      (𝟙 _ ⊗≫ A ◁ t6.hom ⊗≫ t10.hom ⊗≫ 𝟙 _ : A ≫ Bv ≫ Ap ⟶ v9))
    (nc3Li : (𝟙 _ ⊗≫ c3L.inv ⊗≫ 𝟙 _ : v11 ⟶ bL ≫ aL ≫ b2) =
      (𝟙 _ ⊗≫ t12.inv ⊗≫ bL ◁ t15.inv ⊗≫ 𝟙 _ : v11 ⟶ bL ≫ aL ≫ b2))
    (nwηi : (𝟙 _ ⊗≫ bL ◁ wη.inv ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ⟶ bL) =
      (𝟙 _ ⊗≫ bL ◁ t40.hom ⊗≫ bL ◁ Fη.inv ⊗≫ bL ◁ m5.hom ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ⟶ bL))
    (nwε : (𝟙 _ ⊗≫ e ◁ wε.hom ⊗≫ 𝟙 _ : e ≫ Ap ≫ A_ ⟶ e) =
      (𝟙 _ ⊗≫ e ◁ t7.hom ⊗≫ e ◁ Fε.hom ⊗≫ e ◁ m3.hom ⊗≫ 𝟙 _ : e ≫ Ap ≫ A_ ⟶ e)) :
    (𝟙 _ ⊗≫ t1.hom ⊗≫ 𝟙 _ : A ≫ Bv ⟶ v1) ≫
        (𝟙 _ ⊗≫ G1 ⊗≫ 𝟙 _ : v1 ⟶ v5) ≫
        (𝟙 _ ⊗≫ G2 ⊗≫ 𝟙 _ : v5 ⟶ v18) ≫
        (𝟙 _ ⊗≫ G3 ⊗≫ 𝟙 _ : v18 ⟶ v38) ≫
        (𝟙 _ ⊗≫ G4 ⊗≫ 𝟙 _ : v38 ⟶ v42) ≫
        (𝟙 _ ⊗≫ G5 ⊗≫ 𝟙 _ : v42 ⟶ v46) ≫
        (𝟙 _ ⊗≫ t46.inv ⊗≫ 𝟙 _ : v46 ⟶ bL ≫ v45) ≫
        (𝟙 _ ⊗≫ bL ◁ t45.inv ⊗≫ 𝟙 _ : bL ≫ v45 ⟶ bL ≫ c ≫ v44) ≫
        (𝟙 _ ⊗≫ (bL ≫ c) ◁ t44.inv ⊗≫ 𝟙 _ : bL ≫ c ≫ v44 ⟶ bL ≫ c ≫ d ≫ e) =
      (𝟙 _ ⊗≫ (A ≫ Bv) ◁ wε.inv ⊗≫ 𝟙 _ : A ≫ Bv ⟶ A ≫ Bv ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ c3P.hom ▷ A_ ⊗≫ 𝟙 _ : A ≫ Bv ≫ Ap ≫ A_ ⟶ v9 ≫ A_) ≫
        (𝟙 _ ⊗≫ FΞ.hom ▷ A_ ⊗≫ 𝟙 _ : v9 ≫ A_ ⟶ v11 ≫ A_) ≫
        (𝟙 _ ⊗≫ c3L.inv ▷ A_ ⊗≫ 𝟙 _ : v11 ≫ A_ ⟶ bL ≫ aL ≫ b2 ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ aL) ◁ (hT.hom ▷ A_) ⊗≫ 𝟙 _ : bL ≫ aL ≫ b2 ≫ A_ ⟶ bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ bL ◁ (wη.inv ▷ (c ≫ d ≫ e ≫ Ap ≫ A_)) ⊗≫ 𝟙 _ : bL ≫ aL ≫ h1 ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e ≫ Ap ≫ A_) ≫
        (𝟙 _ ⊗≫ (bL ≫ c ≫ d ≫ e) ◁ wε.hom ⊗≫ 𝟙 _ : bL ≫ c ≫ d ≫ e ≫ Ap ≫ A_ ⟶ bL ≫ c ≫ d ≫ e) :=
  (((((((((zbThetaSnkRightSplit_pasting_left1 G1 G2 G3 G4 G5 t1 t2 m3 Fε t3 t4 t5 t6 t7 t8 t9 t10 FΞ t11 t12 t13 t14 t15 t16 t17 t18 Fh t19 t20 t21 t22
    t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t44 t45 t46 hG1 hG2 hG3).trans (zbThetaSnkRightSplit_pasting_left2 G4 G5 t1 t2 m3 Fε t3
    t4 t5 t6 t7 t8 t9 t10 FΞ t11 t12 t13 t14 t15 t16 t17 t18 Fh t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39
    t40 Fη t41 m5 t42 t43 t44 t45 t46 hT hG4 hG5 nhex)).trans (zbThetaSnkRightSplit_pasting_left3 t1 t2 m3 Fε t3 t4 t5 t6 t7 t8 t9 t10 FΞ t11 t12 t13 t14
    t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 Fη t41 m5 t42 t43 t44 t45 t46 hT)).trans
    (zbThetaSnkRightSplit_pasting_left4 m3 Fε t6 t7 t10 FΞ t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34
    t35 t36 t37 t38 t39 t40 Fη t41 m5 t42 t43 t44 t45 t46 hT)).trans (zbThetaSnkRightSplit_pasting_left5 m3 Fε t6 t7 t10 FΞ t12 t15 t20 t21 t22 t23 t24 t25
    t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 Fη t41 m5 t42 t43 t44 t45 t46 hT)).trans (zbThetaSnkRightSplit_pasting_left6 m3 Fε t6 t7
    t10 FΞ t12 t15 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 Fη t41 m5 t42 t43 t44 t45 t46 hT)).trans (zbThetaSnkRightSplit_pasting_left7 m3
    Fε t6 t7 t10 FΞ t12 t15 t33 t34 t35 t36 t37 t39 t40 Fη t41 m5 t42 t43 t44 t45 t46 hT)).trans (zbThetaSnkRightSplit_pasting_left8 m3 Fε t6 t7 t10 FΞ t12
    t15 t33 t34 t35 t40 Fη m5 t44 t45 hT)).trans (zbThetaSnkRightSplit_pasting_left9 m3 Fε t6 t7 t10 FΞ t12 t15 t33 t34 t40 Fη m5 hT)).trans
    (zbThetaSnkRightSplit_pasting_right1 m3 Fε t6 t7 t10 FΞ t12 t15 t40 Fη m5 wε wη hT c3P c3L nwεi nc3P nc3Li nwηi nwε).symm

end Pasting

end BraidedMonoidalBicategory

end Cattrace
