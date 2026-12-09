import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Sylleptic

/-!
# Symmetric monoidal bicategories

DAG node `def_symmetric_monoidal_bicategory`: Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*, Definition 6.10 (`literature/iterated_traces-src/iterated_traces.tex` lines
1052-1083, following Stay), whose last item (line 1078) is "an equation relating ν applied to A ⊗ B
and B ⊗ A"; the axiom is Stay, *Compact closed bicategories*
(`literature/stay-compact-closed-bicategories/src/ccb.tex`), lines 2088-2126: "A symmetric monoidal
bicategory is a sylleptic monoidal bicategory subject to the following axiom, where the unlabeled
green cells are identities: for all objects A and B of C, the following equation holds", followed by
the two pastings drawn below.

## The structure

`Cattrace.SymmetricMonoidalBicategory B`: a sylleptic monoidal bicategory
(`Cattrace.SyllepticMonoidalBicategory`, on top of `Cattrace.BraidedMonoidalBicategory` and
`Cattrace.MonoidalBicategory`) with one more axiom, `syllepsis_symmetry`: for all 0-cells `X, Y`,

`(ν_{X,Y} ⊙ b_{X,Y}) · λ°_{b_{X,Y}} = α_{b_{X,Y}, b_{Y,X}, b_{X,Y}} · (b_{X,Y} ⊙ ν_{Y,X}) · ρ°_{b_{X,Y}}`

as 2-cells `(b_{X,Y} ⊙ b_{Y,X}) ⊙ b_{X,Y} ⇒ b_{X,Y}` (1-cells `X ⊗ Y → Y ⊗ X`), where
`ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ⇒ 𝟙 (X ⊗ Y)` and `ν_{Y,X} : b_{Y,X} ⊙ b_{X,Y} ⇒ 𝟙 (Y ⊗ X)` are the components
of the syllepsis (`SyllepticMonoidalBicategory.syllepsis`, the form fixed by
`def_sylleptic_monoidal_bicategory`), and `λ°`, `ρ°`, `α` are the unitors and the associator of the
bicategory `B` for `⊙` (Mathlib's `λ_`, `ρ_`, `α_`). The left side is `ν_{X,Y}` whiskered on the right by
`b_{X,Y}`, then the left unitor; the right side is `ν_{Y,X}` whiskered on the left by `b_{X,Y}`, then the
right unitor, after rebracketing.

## Stay's pastings

Stay's two diagrams (lines 2093-2124) are the two pastings of the square with vertices `AB, BA, BA, AB`
whose four sides are `b_{A,B} : AB → BA` (top), `b_{A,B} : AB → BA` (left), `b_{B,A} : BA → AB` (bottom)
and `b_{A,B} : AB → BA` (right). On the left side of the equation the diagonal is the identity 1-cell
of `AB`; the triangle below it carries `v_1 = ν_{A,B}` (between `b_{A,B} ⊙ b_{B,A}` and `1_{AB}`) and
the triangle above it the identity (the unitor `1_{AB} ⊙ b_{A,B} ≅ b_{A,B}`). On the right side the
diagonal is the identity 1-cell of `BA`; the triangle below it carries `v_1 = ν_{B,A}` (between
`b_{B,A} ⊙ b_{A,B}` and `1_{BA}`) and the triangle above it the unitor `b_{A,B} ⊙ 1_{BA} ≅ b_{A,B}`.
Both pastings are 2-cells from the three-edge path `b_{A,B} ⊙ b_{B,A} ⊙ b_{A,B}` to the one-edge path
`b_{A,B}`. Since `ν` is invertible, the axiom is equivalent to the same equation with `ν⁻¹` in place
of `ν` on both sides (and the inverse unitors), so the orientation of the `⇓` arrows in Stay's figure
does not affect it. Nothing else is required (the node: a symmetric monoidal bicategory is the data of
`def_monoidal_bicategory`, `def_braided_monoidal_bicategory` with its four axioms,
`def_sylleptic_monoidal_bicategory` with its two axioms, and this axiom).

## Quasistrict (the ruling of 2026-10-30; `coord/changes/quasistrict.md`)

By the human's decision on `coord/HUMAN.md` question 1 and the maintainer's reading of it ("quasistrict
(Schommer-Pries)" is his Definition 2.28 in full, the human's confirmation of the wording pending), a symmetric monoidal
bicategory of this project is Schommer-Pries's *quasistrict symmetric monoidal 2-category*
(`literature/schommer-pries-classification-2d-etfts/src/chap2-SymBicat.tex`, Definitions 2.26-2.28, lines 2352-2409; PDF
pp. 144-145): the underlying bicategory is a strict 2-category, `⊗` is strictly associative and unital with `a`, `L`, `R`,
`π`, `λ`, `μ`, `ρ` casts and cubical tensorator, `R`, `S` and the syllepsis `ν` are casts (`b_{X,Y} ⊙ b_{Y,X} = U` as
1-cells), `b`, `b^•`, `η^b`, `ε^b` are casts at the unit and `b^•_{X,Y} = b_{Y,X}`, `b_{(f,g)}` is a cast when `f` or `g` is an
identity, and the tensorator is a cast at a component of `b`; the only non-identity structure 2-cells are `b_{(f,g)}`
with both components non-identity and the tensorator away from identities and braidings. These are `Prop` fields of
`Cattrace.MonoidalBicategory`, `Cattrace.BraidedMonoidalBicategoryHexStruct` and `Cattrace.SyllepticMonoidalBicategoryStruct`
(the σ part one separable block); Stay's axioms, including `syllepsis_symmetry` below, stay as he states them (now
consequences). This class adds no field. The five Section 6 targets, which quantify over `[SymmetricMonoidalBicategory B]`,
therefore assume the quasistrict model, including the strictness of `B`, through this class (`coord/targets-review.md`).

## Conventions

As in `Cattrace.Bicategory.Monoidal.Braided` and `Sylleptic` (node (0) of
`def_braided_monoidal_bicategory`): composition is diagrammatic (`f ≫ g` is "`f` then `g`"); `X ⊗ Y`,
`f ⊗ₘ g`; `b_{X,Y}` is `braid X Y : X ⊗ Y ⟶ Y ⊗ X`; the node's 0-cells `A, B` are `X, Y` here.

-- used by: every target that assumes "a symmetric monoidal bicategory" (`prop_shadow`,
`thm_monoidal_to_umbra`, `thm_main_bzn`, `thm_mate`), the nodes of the Theorem 6.18 split
(`lem_penumbra_B_P1`-`P8`, `lem_penumbra_maps_B_natural`, `lem_dual_shadow`,
`lem_triangle_star_invertible`, `lem_left/right_composite_eq_3_fold_twisting`,
`lem_cyclic_shift_braiding_compat`, `lem_braiding_naturality_conjugate`) and

**Layout since 2026-11-12** (`coord/changes/weak_classes.md`, option (P)): Stay's symmetry axiom is the class
`Cattrace.SymmetricMonoidalBicategoryWeak` of `Cattrace.Bicategory.Monoidal.Weak.Symmetric`; the quasistrict class below extends it (weak
twin first) and the quasistrict `Cattrace.SyllepticMonoidalBicategory`, adds no field, and keeps `syllepsis_symmetry` under its name as a copied
projection. The text that follows is the header of the landed module.
-/

universe w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory in
/-- A quasistrict symmetric monoidal bicategory (Campbell–Ponto, Definition 6.10, `iterated_traces.tex` lines 1052-1083, line 1078; Stay,
`ccb.tex` lines 2088-2126; Schommer-Pries, Definition 2.28 in full by the ruling of 2026-10-30; DAG node
`def_symmetric_monoidal_bicategory`): Stay's symmetry axiom of `Cattrace.SymmetricMonoidalBicategoryWeak` on the quasistrict
`Cattrace.SyllepticMonoidalBicategory`. No field of its own; `syllepsis_symmetry` is the parent's (a projection of this class, under its own name). This is the class the
seven targets of 2026-10-24 bind (`lean/Challenge.lean`). -/
class SymmetricMonoidalBicategory (B : Type u) [Bicategory.{w, v} B] extends
    SyllepticMonoidalBicategory B, SymmetricMonoidalBicategoryWeak B

/-! #### Instance paths (G1, 2026-11-12, measured on the smoke of the set). Each quasistrict class extends the quasistrict level
below as its subobject (the chain of projections every landed module elaborates with stays as it was) and its weak twin as a copied
parent; the projection to the weak twin is given priority 1100 so that a weak-level instance is always resolved by descending the
quasistrict chain to the goal's level and stepping to the twin there — the path a lemma stated at a lower quasistrict level carries
internally. With the default order Lean descends the weak chain instead, the two spellings of one instance meet in `rw`/`simp`, and
`whnf` paid for it (two heartbeat timeouts in ThreeBlockBraiding and Quasistrict before the attribute). -/

/-! No `export` here: with the quasistrict level below as the subobject parent and the weak twin copied, the weak fields of this
level are projections of the quasistrict class under their own names (`BraidedMonoidalBicategoryStruct.braiding`, …), so an
alias would be ambiguous (measured: "Ambiguous term" in ModificationAxioms, SyllepsisInsert, BraidingConjugate). Only
`MonoidalBicategory`, whose single parent is a subobject, carries an `export` (`Weak/Basic.lean`). -/

attribute [instance 1100] SymmetricMonoidalBicategory.toSymmetricMonoidalBicategoryWeak

end Cattrace
