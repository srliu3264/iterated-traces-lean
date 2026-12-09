import Cattrace.Bicategory.Monoidal.Dualizable
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# 2-dualizable 0-cells of a monoidal bicategory

DAG node `def_2_dualizable`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, Definition 6.16 (`defn:2_dualizable`, `literature/iterated_traces-src/iterated_traces.tex`
lines 1194-1202): "A 1-dualizable 0-cell `A` is **2-dualizable** if the witnessing 1-cells `(C, E)`
satisfy any of the following equivalent conditions: (1) `C` and `E` are left dualizable; (2) `C` is left
and right dualizable; (3) `C` and `E` are right dualizable; (4) `E` is left and right dualizable." Here
`A` is 1-dualizable with data `(A*, C, E, △_A, △_{A*})` (Definition 6.4, `Cattrace.OneDualizableData`),
`C ∈ B(I, A ⊗ A*)`, `E ∈ B(A* ⊗ A, I)`, and dualizability of a 1-cell is that of Definition 2.9
(`Cattrace`'s reading: Mathlib's `CategoryTheory.Bicategory.Adjunction`, DAG node `def_dual_pair`).
The paper adds: "This is a special case of *fully dualizable* objects in an `n`-category."

## The form taken: condition (3), with the duals as data

The proof of Theorem 6.18 and every node that uses 2-dualizability (`def_triangle_star`,
`def_penumbra_functors_B`, `def_penumbra_maps_B`, `lem_penumbra_B_P1`-`P8`, `lem_dual_shadow`,
`def_3_fold_twisting_map`, `thm_monoidal_to_umbra`, `thm_main_bzn`, `thm_lunts_1`, `thm_mate`, ...)
work with *chosen* right duals: a right dual `C* ∈ B(A ⊗ A*, I)` of `C` with coevaluation
`I_C : U_I ⇒ C ⊙ C*` and evaluation `P_C : C* ⊙ C ⇒ U_{A ⊗ A*}`, and a right dual `E* ∈ B(I, A* ⊗ A)` of
`E` with coevaluation `C_E : U_{A* ⊗ A} ⇒ E ⊙ E*` and evaluation `L_E : E* ⊙ E ⇒ U_I`, each pair
satisfying the triangle identities (the paper's Figures `fig:coeval_1_cell`, `II-dual_pair_2_cell.tex`,
and `fig:coeval_1_cell_2`, `II-dual_pair_2_cell_flip.tex`, which draw exactly these four 2-cells and
their triangle identities; the proof of Theorem 6.18, lines 1218-1264, uses them through Figures
`fig:dual_triangle_2` and `fig:penumbra_maps_B`). So the definition is stated as **data**:
`Cattrace.TwoDualizableData A` extends the 1-dualizability data by `C*`, `E*` and the two dual pairs
`(C, C*)`, `(E, E*)` of condition (3), and "`A` is 2-dualizable" is the proposition
`Cattrace.TwoDualizable A := Nonempty (TwoDualizableData A)`.

The equivalence of the four conditions (the unlabeled Lemma after Proposition 6.11, line 1136, "`C` is
left (respectively right) dualizable if and only if `E` is right (respectively left) dualizable", proof
lines 1156-1172 with Figures `fig:coeval_eval_E`, `fig:triangle_for_E`) is **not formalized**: the
targets of `GOAL.md` never use it, since every one of them takes the two right duals as given (the node's
note). A reader who has, say, condition (1) obtains condition (3) by that Lemma and then this structure.

## Main definitions

* `Cattrace.TwoDualizableData A`: the data `(A*, C, E, △_A, △_{A*}, C*, E*, (I_C, P_C), (C_E, L_E))`,
  as `OneDualizableData A` extended by `coevDual = C*`, `evDual = E*`, `adjCoev : coev ⊣ coevDual`
  (the dual pair `(C, C*)`) and `adjEv : ev ⊣ evDual` (the dual pair `(E, E*)`).
* `Cattrace.TwoDualizable A : Prop`, "`A` is 2-dualizable": `Nonempty (TwoDualizableData A)`.
* `TwoDualizableData.coevUnit`, `coevCounit`, `evUnit`, `evCounit`: the four 2-cells `I_C`, `P_C`,
  `C_E`, `L_E` under their own names, as the nodes of Section 6 use them.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Dualizable`: composition is diagrammatic, `f ≫ g` = "`f` then `g`"
(the paper's `f ⊙ g`); `X ⊗ Y` and `f ⊗ₘ g` are the tensor product of `Cattrace.Bicategory.Monoidal.Basic`;
`U_X` is `𝟙 X`, `I` is `unitObj B`. A dual pair `(M, N)` of Definition 2.9 (`η : U_C → M ⊙ N`,
`ε : N ⊙ M → U_D`, triangle identities) is Mathlib's `M ⊣ N` (`CategoryTheory.Bicategory.Adjunction M N`,
`unit = η`, `counit = ε`, `left_triangle`, `right_triangle`); the right dualizable 1-cell is the left
adjoint, the first argument (DAG node `def_dual_pair`). Hence "`C` right dualizable with right dual `C*`"
is `coev ⊣ coevDual`, with `unit = I_C : 𝟙 I ⟶ C ≫ C*` and `counit = P_C : C* ≫ C ⟶ 𝟙 (A ⊗ A*)`, and
"`E` right dualizable with right dual `E*`" is `ev ⊣ evDual`, with `unit = C_E : 𝟙 (A* ⊗ A) ⟶ E ≫ E*` and
`counit = L_E : E* ≫ E ⟶ 𝟙 I`. The letters `I_C, P_C, C_E, L_E` are the paper's (Figures 6.19, 6.20 of
the PDF; `I`, `P`, `C`, `L` for insert, pair, create, lose).

Circuit diagrams (Section 6; a 1-cell into `X ⊗ Y` has the strand of `X` below the strand of `Y`): `C`
emits `A` below `A*`, `E` consumes `A*` below `A`, `C*` consumes `A` below `A*`, and `E*` emits `A*` below
`A` (the setting paragraph of `def_penumbra_functors_B`, `def_penumbra_maps_B`, `def_triangle_star`).

Like `OneDualizableData`, the structure asks only for `Cattrace.MonoidalBicategoryStruct B` (`⊗`, `I`,
`a`, `L`, `R`), which is all its fields use; the results carry the paper's standing hypothesis that `B`
is a (symmetric) monoidal bicategory.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

open MonoidalBicategory

/-- The data exhibiting a 0-cell `A` of a monoidal bicategory as 2-dualizable (Campbell–Ponto,
Definition 6.16, `iterated_traces.tex` lines 1194-1202, in the form of its condition (3); DAG node
`def_2_dualizable`): the 1-dualizability data `(A*, C, E, △_A, △_{A*})` of Definition 6.4
(`Cattrace.OneDualizableData A`, the fields `dual`, `coev`, `ev`, `triangle`, `triangleDual`), together
with a right dual `C* ∈ B(A ⊗ A*, I)` of `C` (`coevDual`) and a right dual `E* ∈ B(I, A* ⊗ A)` of `E`
(`evDual`), i.e. the dual pairs `(C, C*)` and `(E, E*)` of Definition 2.9 as Mathlib adjunctions:
`adjCoev : coev ⊣ coevDual`, whose unit is the coevaluation `I_C : U_I ⇒ C ⊙ C*` and whose counit is the
evaluation `P_C : C* ⊙ C ⇒ U_{A ⊗ A*}` (Figure `fig:coeval_1_cell`), and `adjEv : ev ⊣ evDual`, whose
unit is the coevaluation `C_E : U_{A* ⊗ A} ⇒ E ⊙ E*` and whose counit is the evaluation
`L_E : E* ⊙ E ⇒ U_I` (Figure `fig:coeval_1_cell_2`), each satisfying the two triangle identities
(`left_triangle`, `right_triangle`). The duals and their 2-cells are data, not a mere existence
statement, because the proof of Theorem 6.18 and the nodes `def_triangle_star`, `def_penumbra_functors_B`,
`def_penumbra_maps_B` build 1-cells and 2-cells from the chosen `C*`, `E*`, `I_C`, `P_C`, `C_E`, `L_E`.
"`A` is 2-dualizable" is `Cattrace.TwoDualizable A`. The equivalence with the paper's conditions (1),
(2), (4) (the Lemma at line 1136) is not formalized, since no target uses it. Circuit-diagram
convention: `C*` consumes the strand `A` below the strand `A*`, `E*` emits `A*` below `A`. -/
structure TwoDualizableData {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]
    (A : B) extends OneDualizableData A where
  /-- The right dual `C* ∈ B(A ⊗ A*, I)` of the coevaluation `C` (condition (3) of Definition 6.16;
  Figure `fig:coeval_1_cell`); in circuit diagrams it consumes the strand `A` below the strand `A*`. -/
  coevDual : A ⊗ dual ⟶ unitObj B
  /-- The right dual `E* ∈ B(I, A* ⊗ A)` of the evaluation `E` (condition (3) of Definition 6.16;
  Figure `fig:coeval_1_cell_2`); in circuit diagrams it emits the strand `A*` below the strand `A`. -/
  evDual : unitObj B ⟶ dual ⊗ A
  /-- The dual pair `(C, C*)` of Definition 2.9 ("`C` is right dualizable with right dual `C*`"), as
  Mathlib's adjunction `C ⊣ C*`: its `unit` is the coevaluation `I_C : U_I ⇒ C ⊙ C*`, its `counit` the
  evaluation `P_C : C* ⊙ C ⇒ U_{A ⊗ A*}`, and `left_triangle`, `right_triangle` are the two triangle
  identities of Figure `fig:coeval_1_cell` (`II-dual_pair_2_cell.tex`). -/
  adjCoev : coev ⊣ coevDual
  /-- The dual pair `(E, E*)` of Definition 2.9 ("`E` is right dualizable with right dual `E*`"), as
  Mathlib's adjunction `E ⊣ E*`: its `unit` is the coevaluation `C_E : U_{A* ⊗ A} ⇒ E ⊙ E*`, its `counit`
  the evaluation `L_E : E* ⊙ E ⇒ U_I`, and `left_triangle`, `right_triangle` are the two triangle
  identities of Figure `fig:coeval_1_cell_2` (`II-dual_pair_2_cell_flip.tex`). -/
  adjEv : ev ⊣ evDual

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- "`A` is 2-dualizable" (Definition 6.16) as a proposition: some 2-dualizability data for `A` exist,
in the form of condition (3). The results of Section 6 use chosen data, `Cattrace.TwoDualizableData A`.
It implies `Cattrace.OneDualizable A` (`TwoDualizable.oneDualizable`). -/
abbrev TwoDualizable (A : B) : Prop :=
  Nonempty (TwoDualizableData A)

/-- A 2-dualizable 0-cell is 1-dualizable (Definition 6.16 is a condition on a 1-dualizable 0-cell). -/
theorem TwoDualizable.oneDualizable {A : B} (h : TwoDualizable A) : OneDualizable A :=
  h.map fun d => d.toOneDualizableData

namespace TwoDualizableData

variable {A : B} (d : TwoDualizableData A)

/-- The coevaluation `I_C : U_I ⇒ C ⊙ C*` of the dual pair `(C, C*)` (Figure `fig:coeval_1_cell`, first
subfigure), the unit of `adjCoev`; the paper's `I_C` in Figures `fig:dual_triangle_2`,
`fig:penumbra_maps_B` (`ι_⟨⟨` of the penumbra of Theorem 6.18 is built from it). -/
abbrev coevUnit : 𝟙 (unitObj B) ⟶ d.coev ≫ d.coevDual :=
  d.adjCoev.unit

/-- The evaluation `P_C : C* ⊙ C ⇒ U_{A ⊗ A*}` of the dual pair `(C, C*)` (Figure `fig:coeval_1_cell`,
second subfigure), the counit of `adjCoev`; the paper's `P_C` (the `λ` maps of the penumbra of
Theorem 6.18 are built from it). -/
abbrev coevCounit : d.coevDual ≫ d.coev ⟶ 𝟙 (A ⊗ d.dual) :=
  d.adjCoev.counit

/-- The coevaluation `C_E : U_{A* ⊗ A} ⇒ E ⊙ E*` of the dual pair `(E, E*)` (Figure `fig:coeval_1_cell_2`,
first subfigure), the unit of `adjEv`; the paper's `C_E` (the `κ` maps of the penumbra of Theorem 6.18
are built from it). -/
abbrev evUnit : 𝟙 (d.dual ⊗ A) ⟶ d.ev ≫ d.evDual :=
  d.adjEv.unit

/-- The evaluation `L_E : E* ⊙ E ⇒ U_I` of the dual pair `(E, E*)` (Figure `fig:coeval_1_cell_2`, second
subfigure), the counit of `adjEv`; the paper's `L_E` (`ι_⟩⟩` of the penumbra of Theorem 6.18 is built
from it). -/
abbrev evCounit : d.evDual ≫ d.ev ⟶ 𝟙 (unitObj B) :=
  d.adjEv.counit

end TwoDualizableData

end Cattrace
