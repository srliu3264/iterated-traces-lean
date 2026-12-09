import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.Dualizable

/-!
# 1-dualizable 0-cells of a fully weak monoidal bicategory

DAG node `def_1_dualizable_weak`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
Definition 6.4 (`defn:1_dualizable`, `literature/iterated_traces-src/iterated_traces.tex` lines 988-1003; the
triangle 2-cells in Figure `fig:dualizable_0_cell`, `II-dual_coeval_eval_for_0_cells.tex`), read over a monoidal
bicategory in the **fully weak** sense of Definition 6.3 (line 963; Stay, *Compact closed bicategories*,
`literature/stay-compact-closed-bicategories/src/ccb.tex` from line 690), that is over the class
`Cattrace.MonoidalBicategoryWeak` (node `def_monoidal_bicategory_weak`, `Cattrace.Bicategory.Monoidal.Weak.Basic`):
the human's direction of 2026-11-11 (`SETUP.md`) and the `_weak` rule of `dag/README.md`, under which a `_weak`
twin is the quasistrict node's statement over the weak class, carried over verbatim where the quasistrict text is
cast-free.

**There is no second definition here.** `Cattrace.OneDualizableDataWeak A` is *definitionally* the quasistrict-named
generic data `Cattrace.OneDualizableData A` (`Cattrace.Bicategory.Monoidal.Dualizable`): an `abbrev` of it, with `rfl`
bridges (`oneDualizableDataWeak_eq`, `oneDualizableWeak_iff`), over data that already bind only
`Cattrace.MonoidalBicategoryStruct B`. A reader who wants the fields of the weak notion reads that module; this one only
names the notion over the weak class (maintainer's ruling of 2026-11-13, relayed by the G4 lead: land as is, no merge).

In a monoidal bicategory `B` with unit `I`, a 0-cell `A` is *1-dualizable* if there are a 0-cell `A*` (the dual),
1-cells `C : I → A ⊗ A*` (the coevaluation) and `E : A* ⊗ A → I` (the evaluation), and invertible 2-cells
* `△_A : U_A ⇒ L_A⁻¹ ⊙ (C ⊗ U_A) ⊙ a_{A,A*,A} ⊙ (U_A ⊗ E) ⊙ R_A` in `B(A, A)`,
* `△_{A*} : U_{A*} ⇒ R_{A*}⁻¹ ⊙ (U_{A*} ⊗ C) ⊙ a⁻¹_{A*,A,A*} ⊙ (E ⊗ U_{A*}) ⊙ L_{A*}` in `B(A*, A*)`,

where `a`, `L`, `R` are the associator and unitors of the weak structure, `a⁻¹`, `L⁻¹`, `R⁻¹` their chosen adjoint
inverses, and the components the paper suppresses ("we will also suppress associativity and unit 1-cells", line
1048) are written out as the genuine 1-cells they are, not identities.

## The quasistrict text carries over verbatim

The quasistrict node `def_1_dualizable` is `Cattrace.OneDualizableData` (`Cattrace.Bicategory.Monoidal.Dualizable`,
landed 2026-10-25). It binds only `Cattrace.MonoidalBicategoryStruct B` — Stay's 1-cell data: `⊗`, `I`, and `a`,
`L`, `R` as pseudonatural adjoint equivalences — and writes the two triangle 1-cells with the genuine structure
components of `Cattrace.Bicategory.Monoidal.Struct`:
`T_A = lunitInv A ≫ (coev ⊗ₘ 𝟙 A) ≫ assoc A A* A ≫ (𝟙 A ⊗ₘ ev) ≫ runit A` and
`T_{A*} = runitInv A* ≫ (𝟙 A* ⊗ₘ coev) ≫ assocInv A* A A* ≫ (ev ⊗ₘ 𝟙 A*) ≫ lunit A*`
(`triangleOneCell`, `triangleOneCellDual`), the triangles being `𝟙 A ≅ T_A` and `𝟙 A* ≅ T_{A*}`. No cast, no
`eqToIso`, no normalization field of the quasistrict class `Cattrace.MonoidalBicategory` occurs in it: it is already
Definition 6.4 over the weak structure, word for word (checked by the node's author 2026-11-12 and again here), and
`MonoidalBicategoryWeak B extends MonoidalBicategoryStruct B`. This module gives that definition its name over the
weak class, so that the weak twin is a declaration and a module of its own (one module per node, `dag/README.md`):

* `Cattrace.OneDualizableDataWeak A`: the data `(A*, C, E, △_A, △_{A*})` of Definition 6.4 for a 0-cell `A` of a
  fully weak monoidal bicategory, over `[MonoidalBicategoryWeak B]`; by definition `OneDualizableData A`, the
  1-cell data read through the weak class's projection `MonoidalBicategoryWeak.toMonoidalBicategoryStruct`.
* `Cattrace.OneDualizableWeak A : Prop`, "`A` is 1-dualizable" in the weak sense: some such data exist.
* `Cattrace.oneDualizableDataWeak_eq`, `Cattrace.oneDualizableWeak_iff`: the bridge to the quasistrict notion.
  Under the quasistrict class `Cattrace.MonoidalBicategory B`, which `extends MonoidalBicategoryWeak B`
  (`coord/changes/weak_classes.md`, option (P)), `OneDualizableDataWeak A = OneDualizableData A` by `rfl` and
  `OneDualizableWeak A ↔ OneDualizable A` by `Iff.rfl`: the 1-dualizability data of the quasistrict Section 6 are
  weak 1-dualizability data with no transport, and every result about `OneDualizableDataWeak` applies to them.

Why an `abbrev` and not a second `structure`: one definition per notion (`stages/2-statements.md` §3.1); a second
structure with the same five fields would be the same notion twice, kept in step by hand, with a bridge that is not
definitional. The abbrev is reducible, so the fields `d.dual`, `d.coev`, `d.ev`, `d.triangle`, `d.triangleDual`,
the triangle 1-cells `d.T`, `d.TDual` and every lemma of `Cattrace.Bicategory.Monoidal.Dualizable` apply to a
`d : OneDualizableDataWeak A` unchanged. The data are part of the structure, as in the quasistrict node:
Proposition 6.11 and Theorem 6.18, in their weak forms, build their functors from the chosen `C` and `E`.
There is no `symm`: `E : A* ⊗ A → I` is not a coevaluation for `A*`; data for `A*` come with 2-dualizability
(`def_2_dualizable_weak`).

## Conventions

Those of `Cattrace.Bicategory.Monoidal.Dualizable`: composition diagrammatic, `f ≫ g` = "`f` then `g`" (the paper's
`f ⊙ g`), composites bracketed from the right; `X ⊗ Y`, `f ⊗ₘ g` the tensor product of `Struct`; `U_X` is `𝟙 X`;
circuit diagrams: `C` emits the strand `A` below `A*`, `E` consumes `A*` below `A`.
-/

universe w v u

namespace Cattrace

section Weak

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The data exhibiting a 0-cell `A` of a **fully weak** monoidal bicategory (Stay; Definition 6.3 as
`Cattrace.MonoidalBicategoryWeak`) as 1-dualizable (Campbell–Ponto, Definition 6.4, `iterated_traces.tex` lines
988-1003; Figure `fig:dualizable_0_cell`; DAG node `def_1_dualizable_weak`): a dual `A*`, a coevaluation
`C : I → A ⊗ A*`, an evaluation `E : A* ⊗ A → I`, and the two invertible triangle 2-cells
`△_A : U_A ≅ L^•_A ⊙ (C ⊗ U_A) ⊙ a_{A,A*,A} ⊙ (U_A ⊗ E) ⊙ R_A` and
`△_{A*} : U_{A*} ≅ R^•_{A*} ⊙ (U_{A*} ⊗ C) ⊙ a^•_{A*,A,A*} ⊙ (E ⊗ U_{A*}) ⊙ L_{A*}`, with the genuine associator,
unitors and their adjoint inverses of the weak structure as the 1-cells the paper suppresses. By definition the
quasistrict node's `Cattrace.OneDualizableData A`, which binds only the 1-cell data `MonoidalBicategoryStruct B`
and names no normalization: Definition 6.4 differs between the two nodes only in what "monoidal bicategory" means,
and `MonoidalBicategoryWeak B` supplies the 1-cell data through its projection. -/
abbrev OneDualizableDataWeak (A : B) :=
  OneDualizableData A

/-- "`A` is 1-dualizable" in a fully weak monoidal bicategory (Definition 6.4 over `Cattrace.MonoidalBicategoryWeak`;
DAG node `def_1_dualizable_weak`) as a proposition: some weak 1-dualizability data for `A` exist. The results of
Section 6 use chosen data, `Cattrace.OneDualizableDataWeak A`. -/
abbrev OneDualizableWeak (A : B) : Prop :=
  Nonempty (OneDualizableDataWeak A)

end Weak

section Quasistrict

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The bridge from the quasistrict notion (node `def_1_dualizable`, the ruling of 2026-10-30) to the weak one: under
the quasistrict class `Cattrace.MonoidalBicategory B`, which `extends MonoidalBicategoryWeak B`
(`coord/changes/weak_classes.md`), the weak 1-dualizability data of `A` are its quasistrict 1-dualizability data, as
types, definitionally — so the data chosen for the quasistrict Section 6 are data for the weak one with no transport. -/
theorem oneDualizableDataWeak_eq (A : B) : OneDualizableDataWeak A = OneDualizableData A :=
  rfl

/-- The bridge for the propositions: under the quasistrict class, "`A` is 1-dualizable" in the weak sense is
"`A` is 1-dualizable" in the quasistrict sense, definitionally. -/
theorem oneDualizableWeak_iff (A : B) : OneDualizableWeak A ↔ OneDualizable A :=
  Iff.rfl

end Quasistrict

end Cattrace
