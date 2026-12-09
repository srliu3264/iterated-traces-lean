import Cattrace.Bicategory.Monoidal.Basic

/-!
# 1-dualizable 0-cells of a monoidal bicategory

DAG node `def_1_dualizable`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, Definition 6.4 (`defn:1_dualizable`, `literature/iterated_traces-src/iterated_traces.tex`
lines 988-1003; the triangle 2-cells are drawn in Figure `fig:dualizable_0_cell`,
`II-dual_coeval_eval_for_0_cells.tex`; Example 6.5: a ring `A` with dual `A^op`). In a monoidal
bicategory `B` with unit `I`, a 0-cell `A` is *1-dualizable* if there are a 0-cell `A*` (the dual),
1-cells `C : I → A ⊗ A*` (the coevaluation) and `E : A* ⊗ A → I` (the evaluation), and invertible
2-cells
* `△_A : U_A ⇒ L_A⁻¹ ⊙ (C ⊗ U_A) ⊙ a_{A,A*,A} ⊙ (U_A ⊗ E) ⊙ R_A` in `B(A, A)`,
* `△_{A*} : U_{A*} ⇒ R_{A*}⁻¹ ⊙ (U_{A*} ⊗ C) ⊙ a⁻¹_{A*,A,A*} ⊙ (E ⊗ U_{A*}) ⊙ L_{A*}` in `B(A*, A*)`.

The paper writes the two composites with the associator of `⊗` suppressed ("we will also suppress
associativity and unit 1-cells", Section 6); here it is inserted where the typing requires: the
component `a_{A,A*,A} : (A ⊗ A*) ⊗ A → A ⊗ (A* ⊗ A)` of the associator between `C ⊗ U_A` and `U_A ⊗ E`
in `△_A`, and the component `a^•_{A*,A,A*} : A* ⊗ (A ⊗ A*) → (A* ⊗ A) ⊗ A*` of its adjoint inverse
between `U_{A*} ⊗ C` and `E ⊗ U_{A*}` in `△_{A*}`. The paper's `L_A⁻¹`, `R_A⁻¹` are the components
`L^•_A`, `R^•_A` of the adjoint inverses of the unitors (DAG node `def_pseudonatural_adjoint_equivalence`).

## Main definitions

* `Cattrace.OneDualizableData A`: the data `(A*, C, E, △_A, △_{A*})`. They are data, not a mere
  existence statement, because Proposition 6.11 and Theorem 6.18 build their functors from the chosen
  `C` and `E` (and `def_triangle_star`, `lem_triangle_dual_pair` use `△_A` and its target).
* `Cattrace.OneDualizable A : Prop`, "`A` is 1-dualizable": `Nonempty (OneDualizableData A)`.
* `Cattrace.MonoidalBicategory.triangleOneCell coev ev`, the target `T_A` of `△_A`, and
  `triangleOneCellDual coev ev`, the target `T_{A*}` of `△_{A*}`, as named 1-cells.
* The components `a^•`, `L^•`, `R^•` of the adjoint inverses of the associator and unitors are
  `Cattrace.MonoidalBicategory.assocInv`, `lunitInv`, `runitInv` of `Cattrace.Bicategory.Monoidal.Basic`
  (moved there from this module, `coord/changes/monoidal_basic_cells.md`).

## Conventions

Composition is diagrammatic, `f ≫ g` = "`f` then `g`" (the paper's `f ⊙ g`); composites written
without brackets are bracketed from the right, Lean's default, as agreed for Section 6. `X ⊗ Y` and
`f ⊗ₘ g` are the tensor product of `Cattrace.Bicategory.Monoidal.Basic`; `U_X` is `𝟙 X`, and the
paper's `C ⊗ U_A` is `coev ⊗ₘ 𝟙 A`. Circuit diagrams (Section 6): a 1-cell into `X ⊗ Y` has the strand
of `X` below the strand of `Y`, so `C` emits `A` below `A*` and `E` consumes `A*` below `A`. In
Figure `fig:dualizable_0_cell`, left: the strand `A` enters the upper input of `E`, `C` emits `A*`
into the lower input of `E` and emits `A` as the output strand; right: the strand `A*` enters the lower
input of `E`, `C` emits `A` into the upper input of `E` and `A*` as the output strand.

The structure asks only for `Cattrace.MonoidalBicategoryStruct B` (the 1-cell-level data: `⊗`, `I`,
`a`, `L`, `R`), which is all the definition uses; a `Cattrace.MonoidalBicategory B` instance provides it.
The paper's standing hypothesis that `B` is a monoidal bicategory is carried by the results that use
the definition. There is no `symm`: `E : A* ⊗ A → I` is not a coevaluation for `A*` (that would be a
1-cell `I → A* ⊗ A`); the paper obtains dualizability data for `A*` only under 2-dualizability
(`def_triangle_star`, `def_2_dualizable`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The target `T_A` of the triangle 2-cell `△_A` of Definition 6.4 (line 996), for a coevaluation
`C : I → A ⊗ A'` and an evaluation `E : A' ⊗ A → I`:
`T_A = L^•_A ⊙ (C ⊗ U_A) ⊙ a_{A,A',A} ⊙ (U_A ⊗ E) ⊙ R_A : A → I ⊗ A → (A ⊗ A') ⊗ A → A ⊗ (A' ⊗ A) → A ⊗ I → A`,
the paper's `L_A⁻¹ ⊙ (C ⊗ U_A) ⊙ (U_A ⊗ E) ⊙ R_A` with the associator `a_{A,A',A}` inserted between
`C ⊗ U_A` and `U_A ⊗ E` (the only place the typing requires it). Bracketed from the right. In the
circuit diagram the strand `A` enters `E` above the `A'` that `C` emits, and `C`'s lower output `A` is
the output strand. -/
abbrev triangleOneCell {A A' : B} (coev : unitObj B ⟶ A ⊗ A') (ev : A' ⊗ A ⟶ unitObj B) : A ⟶ A :=
  lunitInv A ≫ (coev ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ ev) ≫ runit A

/-- The target `T_{A'}` of the triangle 2-cell `△_{A'}` of Definition 6.4 (lines 998-1001), for a
coevaluation `C : I → A ⊗ A'` and an evaluation `E : A' ⊗ A → I`:
`T_{A'} = R^•_{A'} ⊙ (U_{A'} ⊗ C) ⊙ a^•_{A',A,A'} ⊙ (E ⊗ U_{A'}) ⊙ L_{A'} : A' → A' ⊗ I → A' ⊗ (A ⊗ A') → (A' ⊗ A) ⊗ A' → I ⊗ A' → A'`,
the paper's `R_{A'}⁻¹ ⊙ (U_{A'} ⊗ C) ⊙ (E ⊗ U_{A'}) ⊙ L_{A'}` with the adjoint inverse associator
`a^•_{A',A,A'}` inserted between `U_{A'} ⊗ C` and `E ⊗ U_{A'}` (the only place the typing requires it).
Bracketed from the right. In the circuit diagram the strand `A'` enters `E` below the `A` that `C`
emits, and `C`'s upper output `A'` is the output strand. -/
abbrev triangleOneCellDual {A A' : B} (coev : unitObj B ⟶ A ⊗ A') (ev : A' ⊗ A ⟶ unitObj B) :
    A' ⟶ A' :=
  runitInv A' ≫ (𝟙 A' ⊗ₘ coev) ≫ assocInv A' A A' ≫ (ev ⊗ₘ 𝟙 A') ≫ lunit A'

end MonoidalBicategory

open MonoidalBicategory

/-- The data exhibiting a 0-cell `A` of a monoidal bicategory as 1-dualizable (Campbell–Ponto,
Definition 6.4, `iterated_traces.tex` lines 988-1003; Figure `fig:dualizable_0_cell`; DAG node
`def_1_dualizable`): a dual `A*`, a coevaluation `C : I → A ⊗ A*`, an evaluation `E : A* ⊗ A → I`, and
the two invertible triangle 2-cells `△_A : U_A ≅ T_A` and `△_{A*} : U_{A*} ≅ T_{A*}`, where
`T_A = L^•_A ⊙ (C ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E) ⊙ R_A` and
`T_{A*} = R^•_{A*} ⊙ (U_{A*} ⊗ C) ⊙ a^• ⊙ (E ⊗ U_{A*}) ⊙ L_{A*}` (`triangleOneCell`,
`triangleOneCellDual`, with the associator inserted as described there). The data are part of the
structure, as the node says: Proposition 6.11 and Theorem 6.18 build their functors from the chosen
`C` and `E`, and `def_triangle_star` from `△_A`. "`A` is 1-dualizable" is `Cattrace.OneDualizable A`.
Circuit-diagram convention: `C` emits `A` below `A*`, `E` consumes `A*` below `A`. -/
structure OneDualizableData {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]
    (A : B) where
  /-- The dual 0-cell `A*` (the paper's `A^∨`; `A^op` for a ring `A`, Example 6.5). -/
  dual : B
  /-- The coevaluation `C ∈ B(I, A ⊗ A*)`; in circuit diagrams it emits the strand `A` below the
  strand `A*`. -/
  coev : unitObj B ⟶ A ⊗ dual
  /-- The evaluation `E ∈ B(A* ⊗ A, I)`; in circuit diagrams it consumes the strand `A*` below the
  strand `A`. -/
  ev : dual ⊗ A ⟶ unitObj B
  /-- The triangle 2-cell `△_A : U_A ⇒ L_A⁻¹ ⊙ (C ⊗ U_A) ⊙ (U_A ⊗ E) ⊙ R_A` of Definition 6.4 (line
  996; Figure `fig:dualizable_0_cell`, left), an invertible 2-cell of `B(A, A)`, with the associator
  `a_{A,A*,A}` inserted between `C ⊗ U_A` and `U_A ⊗ E` (`triangleOneCell`). -/
  triangle : 𝟙 A ≅ triangleOneCell coev ev
  /-- The triangle 2-cell `△_{A*} : U_{A*} ⇒ R_{A*}⁻¹ ⊙ (U_{A*} ⊗ C) ⊙ (E ⊗ U_{A*}) ⊙ L_{A*}` of
  Definition 6.4 (lines 998-1001; Figure `fig:dualizable_0_cell`, right), an invertible 2-cell of
  `B(A*, A*)`, with the adjoint inverse associator `a^•_{A*,A,A*}` inserted between `U_{A*} ⊗ C` and
  `E ⊗ U_{A*}` (`triangleOneCellDual`). -/
  triangleDual : 𝟙 dual ≅ triangleOneCellDual coev ev

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- "`A` is 1-dualizable" (Definition 6.4) as a proposition: some 1-dualizability data for `A`
exist. The results of Section 6 use chosen data, `Cattrace.OneDualizableData A`. -/
abbrev OneDualizable (A : B) : Prop :=
  Nonempty (OneDualizableData A)

namespace OneDualizableData

variable {A : B} (d : OneDualizableData A)

/-- The triangle 1-cell `T_A = L^•_A ⊙ (C ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E) ⊙ R_A : A → A`, the target of `△_A`
(the `T_A` of `def_triangle_star` and `lem_triangle_dual_pair`). -/
abbrev T : A ⟶ A :=
  triangleOneCell d.coev d.ev

/-- The triangle 1-cell `T_{A*} = R^•_{A*} ⊙ (U_{A*} ⊗ C) ⊙ a^• ⊙ (E ⊗ U_{A*}) ⊙ L_{A*} : A* → A*`, the
target of `△_{A*}`. -/
abbrev TDual : d.dual ⟶ d.dual :=
  triangleOneCellDual d.coev d.ev


end OneDualizableData

end Cattrace
