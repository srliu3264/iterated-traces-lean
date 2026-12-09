import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Bicategory.Monoidal.TwoDualizable

/-!
# 2-dualizable 0-cells of a fully weak monoidal bicategory

DAG node `def_2_dualizable_weak`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
Definition 6.16 (`defn:2_dualizable`, `literature/iterated_traces-src/iterated_traces.tex` lines 1194-1202: "A
1-dualizable 0-cell `A` is **2-dualizable** if the witnessing 1-cells `(C, E)` satisfy any of the following
equivalent conditions: (1) `C` and `E` are left dualizable; (2) `C` is left and right dualizable; (3) `C` and `E`
are right dualizable; (4) `E` is left and right dualizable"; the equivalence is the unlabeled Lemma after
Proposition 6.11, line 1136; the dual pairs and their triangle identities are Figures `fig:coeval_1_cell`,
`fig:coeval_1_cell_2`), read over a monoidal bicategory in the **fully weak** sense of Definition 6.3 (line 963;
Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex` from line 690), that is over the class
`Cattrace.MonoidalBicategoryWeak` (node `def_monoidal_bicategory_weak`, `Cattrace.Bicategory.Monoidal.Weak.Basic`),
with `A` 1-dualizable in the weak sense (node `def_1_dualizable_weak`, `Cattrace.OneDualizableDataWeak`): the
human's direction of 2026-11-11 (`SETUP.md`) and the `_weak` rule of `dag/README.md`, under which a `_weak` twin
is the quasistrict node's statement over the weak class, carried over verbatim where the quasistrict text is
cast-free. Dualizability of a 1-cell is that of Definition 2.9, Mathlib's `CategoryTheory.Bicategory.Adjunction`
(node `def_dual_pair`), a notion of the underlying bicategory alone.

**There is no second definition here.** `Cattrace.TwoDualizableDataWeak A` is *definitionally* the quasistrict-named
generic data `Cattrace.TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`, node `def_2_dualizable`):
an `abbrev` of it, with `rfl` bridges (`twoDualizableDataWeak_eq`, `twoDualizableWeak_iff`), over data that already
bind only `Cattrace.MonoidalBicategoryStruct B` (`TwoDualizable.lean`, the structure and its section variables).
A reader who wants the fields reads that module; this one names the notion over the weak class, exactly as
`Cattrace.Bicategory.Monoidal.DualizableWeak` does for Definition 6.4 (the pattern the G4 worker set and the
maintainer's ruling of 2026-11-13 kept: land as is, no merge).

## The form taken: condition (3), with the duals as data, as in `def_2_dualizable`

In a fully weak monoidal bicategory `B` with unit `I`, let `A` be 1-dualizable with weak data
`(A*, C, E, △_A, △_{A*})`, `C : I → A ⊗ A*`, `E : A* ⊗ A → I`. `A` is 2-dualizable when `C` and `E` are right
dualizable (condition (3)), and the formalization takes the two dual pairs as **data**: a right dual
`C* : A ⊗ A* → I` of `C` with coevaluation `I_C : U_I ⇒ C ⊙ C*` and evaluation `P_C : C* ⊙ C ⇒ U_{A ⊗ A*}`, and a
right dual `E* : I → A* ⊗ A` of `E` with coevaluation `C_E : U_{A* ⊗ A} ⇒ E ⊙ E*` and evaluation
`L_E : E* ⊙ E ⇒ U_I`, each pair satisfying the two triangle identities. In Lean these are the fields of
`Cattrace.TwoDualizableData A`: `coevDual = C*`, `evDual = E*`, `adjCoev : coev ⊣ coevDual` (unit `I_C`, counit
`P_C`, `left_triangle`, `right_triangle`) and `adjEv : ev ⊣ evDual` (unit `C_E`, counit `L_E`), over the
1-dualizability data `toOneDualizableData`, which under the weak class is `Cattrace.OneDualizableDataWeak A`
(`TwoDualizableDataWeak.toOneDualizableDataWeak`). The four 2-cells have their names `coevUnit`, `coevCounit`,
`evUnit`, `evCounit` in `Cattrace.Bicategory.Monoidal.TwoDualizable`. Conditions (1), (2), (4) and the
equivalence Lemma (line 1136) are not formalized, as in `def_2_dualizable`: the targets, in their weak forms too,
take the two right duals as given (`thm_monoidal_to_umbra_weak`, `thm_main_bzn_weak`).

## The quasistrict text carries over verbatim

`Cattrace.TwoDualizableData` (landed 2026-10-25) extends `Cattrace.OneDualizableData` over
`[MonoidalBicategoryStruct B]` alone — the 1-cell data `⊗`, `I`, `a`, `L`, `R` of `Cattrace.Bicategory.Monoidal.Struct`,
which `MonoidalBicategoryWeak B extends` — and its own fields use nothing but the bicategory `B` (two 1-cells and
two Mathlib adjunctions). No cast, no `eqToIso`, no normalization field of the quasistrict class
`Cattrace.MonoidalBicategory` occurs in it, nor in anything it imports from the library (`Dualizable`, `Struct`,
`PseudonaturalAdjointEquivalence`, `Functor.Prod`): it is already Definition 6.16 over the weak structure, word
for word, and this module gives it its name over the weak class:

* `Cattrace.TwoDualizableDataWeak A`: the data `(A*, C, E, △_A, △_{A*}, C*, E*, (I_C, P_C), (C_E, L_E))` of
  Definition 6.16, condition (3), for a 0-cell `A` of a fully weak monoidal bicategory, over
  `[MonoidalBicategoryWeak B]`; by definition `TwoDualizableData A`, the 1-cell data read through the projection
  `MonoidalBicategoryWeak.toMonoidalBicategoryStruct`.
* `Cattrace.TwoDualizableWeak A : Prop`, "`A` is 2-dualizable" in the weak sense: some such data exist.
* `Cattrace.TwoDualizableDataWeak.toOneDualizableDataWeak`, `Cattrace.TwoDualizableWeak.oneDualizableWeak`: a
  2-dualizable 0-cell is 1-dualizable, with the weak names (Definition 6.16 is a condition on a 1-dualizable 0-cell).
* `Cattrace.twoDualizableDataWeak_eq`, `Cattrace.twoDualizableWeak_iff`: the bridge to the quasistrict notion. Under
  `Cattrace.MonoidalBicategory B`, which `extends MonoidalBicategoryWeak B` (`coord/changes/weak_classes.md`, option
  (P)), `TwoDualizableDataWeak A = TwoDualizableData A` by `rfl` and `TwoDualizableWeak A ↔ TwoDualizable A` by
  `Iff.rfl`: the 2-dualizability data of the quasistrict Section 6 are weak 2-dualizability data with no transport
  (the `toW` projection of the quasistrict class), and every result about `TwoDualizableDataWeak` applies to them.

Why an `abbrev` and not a second `structure`: one definition per notion (`stages/2-statements.md` §3.1); a second
structure with the same nine fields would be the same notion twice, kept in step by hand, with a non-definitional
bridge. The abbrev is reducible, so `d.dual`, `d.coev`, `d.ev`, `d.triangle`, `d.triangleDual`, `d.coevDual`,
`d.evDual`, `d.adjCoev`, `d.adjEv`, `d.coevUnit`, `d.coevCounit`, `d.evUnit`, `d.evCounit` and every lemma of
`Cattrace.Bicategory.Monoidal.TwoDualizable` apply to a `d : TwoDualizableDataWeak A` unchanged.

## Conventions

Those of `Cattrace.Bicategory.Monoidal.TwoDualizable`: composition diagrammatic, `f ≫ g` = "`f` then `g`" (the
paper's `f ⊙ g`); `X ⊗ Y`, `f ⊗ₘ g` the tensor product of `Struct`; `U_X` is `𝟙 X`, `I` is `unitObj B`; a dual pair
`(M, N)` of Definition 2.9 is Mathlib's `M ⊣ N` with the right dualizable 1-cell the left adjoint, so "`C` right
dualizable with right dual `C*`" is `coev ⊣ coevDual` and "`E` right dualizable with right dual `E*`" is
`ev ⊣ evDual`. Circuit diagrams: `C` emits `A` below `A*`, `E` consumes `A*` below `A`, `C*` consumes `A` below `A*`,
`E*` emits `A*` below `A`.
-/

universe w v u

namespace Cattrace

section Weak

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The data exhibiting a 0-cell `A` of a **fully weak** monoidal bicategory (Stay; Definition 6.3 as
`Cattrace.MonoidalBicategoryWeak`) as 2-dualizable (Campbell–Ponto, Definition 6.16, `iterated_traces.tex` lines
1194-1202, in the form of its condition (3); DAG node `def_2_dualizable_weak`): the weak 1-dualizability data
`(A*, C, E, △_A, △_{A*})` of Definition 6.4 (`Cattrace.OneDualizableDataWeak A`) together with a right dual
`C* : A ⊗ A* → I` of the coevaluation `C` and a right dual `E* : I → A* ⊗ A` of the evaluation `E`, i.e. the dual
pairs `(C, C*)` and `(E, E*)` of Definition 2.9 as Mathlib adjunctions `coev ⊣ coevDual` (unit the coevaluation
`I_C : U_I ⇒ C ⊙ C*`, counit the evaluation `P_C : C* ⊙ C ⇒ U_{A ⊗ A*}`, Figure `fig:coeval_1_cell`) and
`ev ⊣ evDual` (unit `C_E : U_{A* ⊗ A} ⇒ E ⊙ E*`, counit `L_E : E* ⊙ E ⇒ U_I`, Figure `fig:coeval_1_cell_2`), each
with its two triangle identities. By definition the quasistrict node's `Cattrace.TwoDualizableData A`, which binds
only the 1-cell data `MonoidalBicategoryStruct B` and names no normalization: Definition 6.16 differs between the two
nodes only in what "monoidal bicategory" means, and `MonoidalBicategoryWeak B` supplies the 1-cell data through its
projection. The duals and their 2-cells are data, as in the quasistrict node, because the weak forms of Theorem
6.18 and Theorem 1.1 build their 1-cells and 2-cells from the chosen `C*`, `E*`, `I_C`, `P_C`, `C_E`, `L_E`. -/
abbrev TwoDualizableDataWeak (A : B) :=
  TwoDualizableData A

/-- "`A` is 2-dualizable" in a fully weak monoidal bicategory (Definition 6.16 over `Cattrace.MonoidalBicategoryWeak`,
condition (3); DAG node `def_2_dualizable_weak`) as a proposition: some weak 2-dualizability data for `A` exist.
The results of Section 6 use chosen data, `Cattrace.TwoDualizableDataWeak A`. -/
abbrev TwoDualizableWeak (A : B) : Prop :=
  Nonempty (TwoDualizableDataWeak A)

/-- The weak 1-dualizability data `(A*, C, E, △_A, △_{A*})` underlying weak 2-dualizability data: Definition 6.16
is a condition on a 1-dualizable 0-cell. The projection `toOneDualizableData` of `TwoDualizableData`, under the weak
names. -/
abbrev TwoDualizableDataWeak.toOneDualizableDataWeak {A : B} (d : TwoDualizableDataWeak A) :
    OneDualizableDataWeak A :=
  d.toOneDualizableData

/-- A 2-dualizable 0-cell of a fully weak monoidal bicategory is 1-dualizable (the weak form of
`Cattrace.TwoDualizable.oneDualizable`). -/
theorem TwoDualizableWeak.oneDualizableWeak {A : B} (h : TwoDualizableWeak A) : OneDualizableWeak A :=
  h.map fun d => d.toOneDualizableDataWeak

end Weak

section Quasistrict

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The bridge from the quasistrict notion (node `def_2_dualizable`, the ruling of 2026-10-30) to the weak one: under
the quasistrict class `Cattrace.MonoidalBicategory B`, which `extends MonoidalBicategoryWeak B`
(`coord/changes/weak_classes.md`), the weak 2-dualizability data of `A` are its quasistrict 2-dualizability data, as
types, definitionally — a quasistrict 2-dualizable datum is a weak one with no transport. -/
theorem twoDualizableDataWeak_eq (A : B) : TwoDualizableDataWeak A = TwoDualizableData A :=
  rfl

/-- The bridge for the propositions: under the quasistrict class, "`A` is 2-dualizable" in the weak sense is
"`A` is 2-dualizable" in the quasistrict sense, definitionally. -/
theorem twoDualizableWeak_iff (A : B) : TwoDualizableWeak A ↔ TwoDualizable A :=
  Iff.rfl

end Quasistrict

end Cattrace
