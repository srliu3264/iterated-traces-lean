import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Braided

/-!
# Sylleptic monoidal bicategories

DAG node `def_sylleptic_monoidal_bicategory`: Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*, Definition 6.10 (`literature/iterated_traces-src/iterated_traces.tex` lines
1052-1083: "an invertible modification ν : b → b satisfying two equations relating ν and the
modifications R and S"), following Stay, *Compact closed bicategories*
(`literature/stay-compact-closed-bicategories/src/ccb.tex`): the syllepsis `v : b ⇒ b^•` lines
1942-1954, the axiom against the `(1,2)` braiding lines 1956-2020, the axiom against the `(2,1)`
braiding lines 2021-2085. The symmetry axiom (Stay lines 2088-2126) is `def_symmetric_monoidal_bicategory`.

## The structure

* `Cattrace.SyllepticMonoidalBicategoryStruct B` (node (1)): a braided monoidal bicategory
  (`Cattrace.BraidedMonoidalBicategory`) with the syllepsis in the form fixed by the node, an invertible
  modification `ν : b ⊙ b^{sw} ⇛ 1_⊗` given by its components
  `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)` (field `syllepsisIso`, abbreviation
  `SyllepticMonoidalBicategory.syllepsis X Y`) with the modification axiom written out
  against the naturality isomorphism `syllepsisSrcNat` of the composite transformation `b ⊙ b^{sw}`
  (whose component at `(X, Y)` is `syllepsisSrc X Y = b_{X,Y} ≫ b_{Y,X}`) and the naturality
  `ρ_ ≪≫ λ_.symm` of the identity transformation (Mathlib's `StrongTrans.id`), exactly as
  `Cattrace.BraidedMonoidalBicategoryHexStruct` does for `R`, `S`.
* `Cattrace.SyllepticMonoidalBicategory B` (node (2), (3)): Stay's two axioms, each the equation
  `R = ...`, `S = ...` between a hexagon modification and a pasting composite of the mate
  `v = syllepsisMate` of the syllepsis, the full reversal `S^•`, `R^•` (`hexSRev`, `hexRRev`, by
  `fullMate` as `pentRev` is) and `v⁻¹` whiskered by a 0-cell (`tensorRightIso₁₁`, `tensorLeftIso₁₁`).

## Quasistrict (the ruling of 2026-10-30; `coord/changes/quasistrict.md`)

The braided monoidal bicategory this structure extends is quasistrict (Schommer-Pries, Definitions 2.26-2.28; the fields
of `Cattrace.MonoidalBicategory` and `Cattrace.BraidedMonoidalBicategoryHexStruct`). Schommer-Pries's (QS.1) also makes the
syllepsis `σ` an identity; by the maintainer's ruling that "quasistrict (Schommer-Pries)" is his Definition 2.28 in full
(the human's confirmation of the wording pending), `SyllepticMonoidalBicategoryStruct` carries that as one separable
block of five `Prop` fields: `b_{X,Y} ⊙ b_{Y,X} = U` as 1-cells and `ν` the cast (`braid_braid_eq_id`, `syllepsis_eqToIso`),
and the adjoint-equivalence data of `b` trivial (`braidInv_eq_braid`, `braidUnit_hom`, `braidCounit_hom`). Stay's two
sylleptic axioms stay as he states them (now consequences). Nothing is definitional, nothing is an instance or a simp
lemma; the casts are used through `Cattrace.Bicategory.Monoidal.Quasistrict`.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Braided`: composition is diagrammatic (`f ≫ g` is "`f` then `g`");
`X ⊗ Y`, `f ⊗ₘ g`; Stay's `A f` is `𝟙 A ⊗ₘ f`; `b^•_{X,Y}` is `braidInv X Y : Y ⊗ X ⟶ X ⊗ Y`,
`a^•` is `assocInv`. The node's 0-cells `A, B, C` are `X, Y, Z` here. The syllepsis is used downstream
through `syllepsis X Y` and `SyllepticMonoidalBicategoryStruct.syllepsis_naturality` only

**Layout since 2026-11-12** (`coord/changes/weak_classes.md`, option (P)): the syllepsis and Stay's two axioms are the classes
`Cattrace.SyllepticMonoidalBicategoryStructWeak`, `Cattrace.SyllepticMonoidalBicategoryWeak` of `Cattrace.Bicategory.Monoidal.Weak.Sylleptic`,
with the helpers; the two quasistrict classes below extend them (the quasistrict level below as subobject, the weak twin copied) and carry only the σ block; the moved fields keep their
names as projections of the quasistrict classes (copied parent). The text that follows is the header of the landed module.
-/

universe w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory in
/-- The quasistrict syllepsis data (the ruling of 2026-10-30; DAG node `def_sylleptic_monoidal_bicategory`): the weak syllepsis of
`Cattrace.SyllepticMonoidalBicategoryStructWeak` on a quasistrict braided monoidal bicategory, with the σ block of the quasistrict model
(the syllepsis a cast, `b^•_{X,Y} = b_{Y,X}` with cast unit and counit; `coord/changes/quasistrict.md` §6.5). `syllepsisIso` and
`syllepsis_naturality` are the parent's fields (a projection of this class, under its own name). -/
class SyllepticMonoidalBicategoryStruct (B : Type u) [Bicategory.{w, v} B] extends
    BraidedMonoidalBicategory B, SyllepticMonoidalBicategoryStructWeak B where
  /- ### The σ block (Schommer-Pries, Definition 2.28 (QS.1): the syllepsis is an identity; the maintainer's ruling of
  2026-10-30 that "quasistrict (Schommer-Pries)" is his definition in full, the human's confirmation pending;
  `coord/changes/quasistrict.md` §1, §3, §6.5). One separable block: dropping these five fields, and nothing else, gives
  the "ν weak" variant of the record. Every field is a `Prop` about the data above; none is an instance or a simp lemma. -/
  /-- (QS.1, σ) `b_{X,Y} ⊙ b_{Y,X} = U_{X⊗Y}` as 1-cells (Schommer-Pries, Definition 2.28 (QS.1), "the modifications `R`,
  `S` and `σ` are identities"; the paper: the cyclic-shift 2-cell of Figure 6.13 is an equality of 1-cells in this
  model) ... -/
  braid_braid_eq_id (X Y : B) : braid X Y ≫ braid Y X = 𝟙 (X ⊗ Y)
  /-- (QS.1, σ) ... and the syllepsis `ν_{X,Y}` is the cast. -/
  syllepsis_eqToIso (X Y : B) : syllepsisIso X Y = eqToIso (braid_braid_eq_id X Y)
  /-- Trivial adjoint-equivalence data of `b` (Schommer-Pries, Definition 2.26 (2) read for `β`, whose inverse `b_{Y,X}`
  is by (QS.1); Gurski–Osorno's strict symmetric monoidal bicategories, `coherence.tex` lines 260-272, with `v`
  trivial): `b^•_{X,Y} = b_{Y,X}` (both `Y ⊗ X ⟶ X ⊗ Y`) ... -/
  braidInv_eq_braid (X Y : B) : braidInv X Y = braid Y X
  /-- ... the unit `η^b_{X,Y} : 𝟙 ≅ b_{X,Y} ⊙ b^•_{X,Y}` is the cast, for any proof `p` of the underlying equation (which
  holds by `braidInv_eq_braid` and `braid_braid_eq_id`) ... -/
  braidUnit_hom (X Y : B) (p : 𝟙 (X ⊗ Y) = braid X Y ≫ braidInv X Y) : (braidUnit X Y).hom = eqToHom p
  /-- ... and the counit `ε^b_{X,Y} : b^•_{X,Y} ⊙ b_{X,Y} ≅ 𝟙` is the cast. -/
  braidCounit_hom (X Y : B) (p : braidInv X Y ≫ braid X Y = 𝟙 (Y ⊗ X)) : (braidCounit X Y).hom = eqToHom p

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

attribute [instance 1100] SyllepticMonoidalBicategoryStruct.toSyllepticMonoidalBicategoryStructWeak

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory in
/-- A quasistrict sylleptic monoidal bicategory (Campbell–Ponto, Definition 6.10, `iterated_traces.tex` lines 1052-1083, following Stay,
`ccb.tex` lines 1942-2087, under the ruling of 2026-10-30; DAG node `def_sylleptic_monoidal_bicategory`): Stay's two axioms of
`Cattrace.SyllepticMonoidalBicategoryWeak` on the quasistrict `Cattrace.SyllepticMonoidalBicategoryStruct`. No field of its own;
`syllepsis_hexR`, `syllepsis_hexS` are the parent's (a projection of this class, under its own name). The symmetry axiom is not here. -/
class SyllepticMonoidalBicategory (B : Type u) [Bicategory.{w, v} B] extends
    SyllepticMonoidalBicategoryStruct B, SyllepticMonoidalBicategoryWeak B

attribute [instance 1100] SyllepticMonoidalBicategory.toSyllepticMonoidalBicategoryWeak

end Cattrace
