import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.Dualizable

/-!
# Braided monoidal bicategories

DAG node `def_braided_monoidal_bicategory`: Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*, Definition 6.10 (`literature/iterated_traces-src/iterated_traces.tex` lines
1052-1075), which lists the braiding `b`, the hexagon modifications `R`, `S` and the names of the
four equations "following Stay"; the complete definition is Stay, *Compact closed bicategories*
(`literature/stay-compact-closed-bicategories/src/ccb.tex`): conventions for adjoint equivalences and
reversed edges lines 624-688, braiding line 1119, `R` and `S` lines 1122-1180, axiom (1,3) lines
1182-1337, axiom (3,1) lines 1338-1507, axiom (2,2) lines 1508-1792, Breen axiom lines 1793-1940.
Every pasting diagram of Stay is transcribed in the node as a vertical composite of named 2-cells,
and this module states exactly those composites. Since the ruling of 2026-10-30 the structure is **quasistrict**
(Schommer-Pries): Stay's data and axioms all stay, and `Cattrace.BraidedMonoidalBicategoryHexStruct` adds the
normalizations of his Definitions 2.27 (CSS.2)(a) and 2.28 (QS.1)-(QS.3) as `Prop` fields (see "Quasistrict
normalizations" below).

## The structure

* `Cattrace.BraidedMonoidalBicategoryStruct B` (node (1)): a monoidal bicategory with the braiding
  `b`, a pseudonatural adjoint equivalence `⊗ ⇒ ⊗ ∘ swap` (`Cattrace.Pseudofunctor.AdjEquiv`), with
  components `b_{X,Y} : X ⊗ Y → Y ⊗ X`, adjoint inverse `b^•`, unit `η^b`, counit `ε^b` and
  naturality 2-isomorphisms `b_{(f,g)}`.
* `Cattrace.BraidedMonoidalBicategoryHexStruct B` (node (2)): the hexagon modifications `R` and `S`,
  given by their component 2-isomorphisms with the modification axiom written out against the
  naturality isomorphisms of their source and target transformations (`hexRSrcNat`, ...), exactly
  as `Cattrace.MonoidalBicategory` does for `π`, `λ`, `μ`, `ρ`.
* `Cattrace.BraidedMonoidalBicategory B` (node (3)-(6)): the four braided axioms, each an equation
  between two pasting composites of 2-cells, glued by `⊗≫` (which inserts only the associators and
  unitors of `B`), with every constraint cell of `⊗` written explicitly (`tensorIdLeft`,
  `tensorIdRight`, `tensorLeftIso₃₃`, `tensorRightIso₃₃`, `braidInterchange`).

## Variations and reversed edges (node, paragraph "Variations")

Stay's `a^•`, `π^•`, `R_1`, `S_1`, `π_1`, ... are mates of the structure cells along the adjoint
equivalences. The generic operators `varSrcFirst` (V1), `varTgtFirst` (V2), `varSrcLast` (V3),
`varTgtLast` (V4), the full reversal `fullMate`, the composite units and counits `compUnit₂`,
`compCounit₂`, the units and counits of the whiskered adjoint equivalences `𝟙 X ⊗ₘ s`, `s ⊗ₘ 𝟙 W`
(`whiskerLeftEquivUnit`, ...), the whiskerings `tensorLeftIso₃₃`, `tensorRightIso₃₃`, and the variations
of the pentagonator `pentRev` (`π^•`), `pentVar₁`-`pentVar₄` (`π_1`-`π_4`) use no braiding and live in
`Cattrace.Bicategory.Monoidal.Basic` (change `coord/changes/monoidal_basic_cells.md`). This module adds
the variations that mention the braiding: `hexRVar₁` (`R_1`), `hexSVarFirst` (`S'_1`), `hexSVar₁`
(`S_1`, the mirror of `R_1`), `hexSVarLast` (`S''_1`), and the interchange square `braidInterchange`; all
are the composites the node specifies, edge by edge.

## Quasistrict normalizations (the ruling of 2026-10-30; `coord/changes/quasistrict.md`)

Schommer-Pries, *The classification of two-dimensional extended topological field theories*
(`literature/schommer-pries-classification-2d-etfts/src/chap2-SymBicat.tex`), Definition 2.27 (`def:CransSemiStrict`,
lines 2371-2386; PDF p. 144) and Definition 2.28 (`def:quasistrict`, lines 2388-2409; PDF pp. 144-145): on top of a Gray
monoid (`Cattrace.MonoidalBicategory`, whose fields state Definition 2.26), (CSS.2)(a) the 1-cells `b_{I,X}`, `b_{X,I}`
are the identity of `X`, with trivial adjoint-equivalence data as Gurski's strictification makes them (`advbmb2rev.tex`
lines 1577-1579); (QS.1) the modifications `R`, `S` are identities (which implies (CSS.2)(b), (c)); (QS.2) the
pseudonaturality 2-cell `b_{(f,g)}` is an identity when `f` or `g` is an identity; (QS.3) the tensorator is an identity
when one of its arguments is a component of `b`. The σ part of (QS.1), the syllepsis an identity, is in `Sylleptic`.
All twenty fields sit in `BraidedMonoidalBicategoryHexStruct`, declared after the components `braid`, `braidInv`,
`braidNat`, `braidUnit`, `braidCounit`, so that they are stated on the library's named cells and are available to every
module that binds that class (the braided-unit leaves of the DAG do). "Identity" means an equality of 1-cells and
`eqToIso`/`eqToHom` of it (Mathlib's `Bicategory.Strict` pattern); nothing is definitional, no field is an instance or
a simp lemma: the cast calculus is `Cattrace.Bicategory.Monoidal.Quasistrict`. What stays weak: the braiding 1-cells
`b_{X,Y}`, their naturality 2-cells `b_{(f,g)}` with both `f`, `g` non-identity, and the tensorator away from identities
and braidings (the interchanger). The four braided axioms of `BraidedMonoidalBicategory` stay as Stay states them.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic`: composition is diagrammatic (`f ≫ g` is "`f` then `g`",
Stay's `g ∘ f`); `X ⊗ Y`, `f ⊗ₘ g`; Stay's `A f` is `𝟙 A ⊗ₘ f`; naturality 2-isomorphisms are in
Mathlib's direction `F f ≫ σ_Y ≅ σ_X ≫ G f`. The node's 0-cells `A, B, C, D` are `X, Y, Z, W` here.
`a^•_{X,Y,Z}` is `assocInv X Y Z` (`Cattrace.Bicategory.Monoidal.Basic`), `b^•_{X,Y}` is

**Layout since 2026-11-12** (`coord/changes/weak_classes.md`, option (P)): Stay's weak braided data and axioms are the classes
`Cattrace.BraidedMonoidalBicategoryStructWeak`, `…HexStructWeak`, `…Weak` of `Cattrace.Bicategory.Monoidal.Weak.Braided`, with the
helpers (`braid`, `braidNat`, `hexR`, …, in their namespace `Cattrace.BraidedMonoidalBicategory`); the three quasistrict classes below
extend them (the quasistrict level below as subobject, the weak twin copied; its projection at priority 1100) and carry only the twenty `Prop` normalizations; the moved fields keep
their names as projections of the quasistrict classes (copied parent). The import of `Cattrace.Bicategory.Monoidal.Dualizable` is kept: 38
modules reach `Dualizable` through this one. The text that follows is the header of the landed module.
-/

universe w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory in
/-- The quasistrict braided 1-cell data (the ruling of 2026-10-30; DAG node `def_braided_monoidal_bicategory`): the weak braiding of
`Cattrace.BraidedMonoidalBicategoryStructWeak` on a quasistrict monoidal bicategory `Cattrace.MonoidalBicategory`. No field of its own.
`BraidedMonoidalBicategoryStruct.braiding` is the parent's field (a projection of this class, under its own name). -/
class BraidedMonoidalBicategoryStruct (B : Type u) [Bicategory.{w, v} B] extends
    MonoidalBicategory B, BraidedMonoidalBicategoryStructWeak B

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

attribute [instance 1100] BraidedMonoidalBicategoryStruct.toBraidedMonoidalBicategoryStructWeak

open MonoidalBicategory BraidedMonoidalBicategory in
/-- The quasistrict braiding with its hexagon modifications (DAG node `def_braided_monoidal_bicategory`): the weak `R`, `S` of
`Cattrace.BraidedMonoidalBicategoryHexStructWeak` on the quasistrict braided data, with, since the ruling of 2026-10-30, the
normalizations of Schommer-Pries's Definitions 2.27 (CSS.2)(a) and 2.28 (QS.1)-(QS.3) as `Prop` fields (`R`, `S` casts; `b`, `b^•`,
`η^b`, `ε^b` casts at the unit; `b_{(f,g)}` a cast when `f` or `g` is an identity; the tensorator a cast at a component of `b`):
`coord/changes/quasistrict.md`. The four braided axioms are in `Cattrace.BraidedMonoidalBicategory`. -/
class BraidedMonoidalBicategoryHexStruct (B : Type u) [Bicategory.{w, v} B] extends
    BraidedMonoidalBicategoryStruct B, BraidedMonoidalBicategoryHexStructWeak B where
  /- ### Quasistrict normalizations (Schommer-Pries, Definitions 2.27 (CSS.2)(a) and 2.28 (QS.1)-(QS.3); the human's
  ruling of 2026-10-30 on `coord/HUMAN.md` question 1; `coord/changes/quasistrict.md` §3, §6.2). Every field below is a
  `Prop` about the data above; none is an instance or a simp lemma. -/
  /-- (QS.1) The hexagon modification `R` is the identity: its source and target 1-cells are equal,
  `a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ⊙ a_{Y,Z,X} = (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})` (Schommer-Pries, Definition 2.28
  (QS.1); the paper's circuit diagrams treat a crossing past two strands as two crossings) ... -/
  hexR_src_eq_tgt (X Y Z : B) : hexRSrc X Y Z = hexRTgt X Y Z
  /-- (QS.1) ... and `R_{X,Y,Z}` is the cast. -/
  hexagonR_eqToIso (X Y Z : B) : hexagonR X Y Z = eqToIso (hexR_src_eq_tgt X Y Z)
  /-- (QS.1) The hexagon modification `S` is the identity:
  `a^•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a^•_{Z,X,Y} = (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)` ... -/
  hexS_src_eq_tgt (X Y Z : B) : hexSSrc X Y Z = hexSTgt X Y Z
  /-- (QS.1) ... and `S_{X,Y,Z}` is the cast. -/
  hexagonS_eqToIso (X Y Z : B) : hexagonS X Y Z = eqToIso (hexS_src_eq_tgt X Y Z)
  /-- (CSS.2)(a) `b_{I,X}` is the identity 1-cell of `X` (Schommer-Pries, Definition 2.27 (CSS.2)(a), "the 1-morphisms
  `β_{1,x}` and `β_{x,1}` are identity morphisms on `x`"; `I ⊗ X = X = X ⊗ I` by `unit_tensorObj`, `tensorObj_unit`).
  Not derivable from the other fields: the hexagon and unit axioms give only an isomorphism `b_{I,X} ⊙ R_X ≅ L_X`
  (`Cattrace.BraidedMonoidalBicategory.braidUnitUIso`), never an equation about the 1-cell `b_{I,X}`
  (`coord/changes/quasistrict.md` §10.2 (c)). -/
  braid_unit_fst (X : B) : braid (unitObj B) X = eqToHom ((unit_tensorObj X).trans (tensorObj_unit X).symm)
  /-- (CSS.2)(a) `b_{X,I}` is the identity 1-cell of `X`. -/
  braid_unit_snd (X : B) : braid X (unitObj B) = eqToHom ((tensorObj_unit X).trans (unit_tensorObj X).symm)
  /-- (CSS.2)(a), trivial adjunction data at the unit (Gurski, *Loop spaces*, `strictbmb`, lines 1577-1579: "If either
  `X` or `Y` is the empty string, we define `R_{X,Y}` to be the identity 1-cell ... A similar definition is made for
  `R^•_{X,Y}`"): `b^•_{I,X}` is the identity 1-cell of `X` ... -/
  braidInv_unit_fst (X : B) : braidInv (unitObj B) X = eqToHom ((tensorObj_unit X).trans (unit_tensorObj X).symm)
  /-- (CSS.2)(a) ... and `b^•_{X,I}` too. -/
  braidInv_unit_snd (X : B) : braidInv X (unitObj B) = eqToHom ((unit_tensorObj X).trans (tensorObj_unit X).symm)
  /-- (CSS.2)(a), trivial adjunction data: the unit `η^b_{I,X} : 𝟙 ≅ b_{I,X} ⊙ b^•_{I,X}` is the cast, for any proof `p`
  of the underlying equation (which holds by `braid_unit_fst`, `braidInv_unit_fst` and `eqToHom_trans` in the strict
  2-category `B`; `Cattrace.Bicategory.Monoidal.Quasistrict` instantiates `p`). -/
  braidUnit_unit_fst_hom (X : B) (p : 𝟙 (unitObj B ⊗ X) = braid (unitObj B) X ≫ braidInv (unitObj B) X) :
    (braidUnit (unitObj B) X).hom = eqToHom p
  /-- (CSS.2)(a), trivial adjunction data: `η^b_{X,I}` is the cast. -/
  braidUnit_unit_snd_hom (X : B) (p : 𝟙 (X ⊗ unitObj B) = braid X (unitObj B) ≫ braidInv X (unitObj B)) :
    (braidUnit X (unitObj B)).hom = eqToHom p
  /-- (CSS.2)(a), trivial adjunction data: the counit `ε^b_{I,X} : b^•_{I,X} ⊙ b_{I,X} ≅ 𝟙` is the cast. -/
  braidCounit_unit_fst_hom (X : B) (p : braidInv (unitObj B) X ≫ braid (unitObj B) X = 𝟙 (X ⊗ unitObj B)) :
    (braidCounit (unitObj B) X).hom = eqToHom p
  /-- (CSS.2)(a), trivial adjunction data: `ε^b_{X,I}` is the cast. -/
  braidCounit_unit_snd_hom (X : B) (p : braidInv X (unitObj B) ≫ braid X (unitObj B) = 𝟙 (unitObj B ⊗ X)) :
    (braidCounit X (unitObj B)).hom = eqToHom p
  /-- (QS.2) The pseudonaturality 2-cell of `b` at `(U_X, g)` is the identity (Schommer-Pries, Definition 2.28 (QS.2),
  "`β_{(f,g)}` is the identity if either `f` or `g` is an identity morphism"; the paper's "commutes by naturality of the
  symmetry"): the 1-cell equation `(U_X ⊗ g) ⊙ b_{X,Y'} = b_{X,Y} ⊙ (g ⊗ U_X)` ... -/
  braid_natural_id_fst {X Y Y' : B} (g : Y ⟶ Y') : (𝟙 X ⊗ₘ g) ≫ braid X Y' = braid X Y ≫ (g ⊗ₘ 𝟙 X)
  /-- (QS.2) ... and `b_{(U_X,g)}` is the cast. -/
  braidNat_id_fst {X Y Y' : B} (g : Y ⟶ Y') : braidNat (𝟙 X) g = eqToIso (braid_natural_id_fst g)
  /-- (QS.2) The pseudonaturality 2-cell of `b` at `(f, U_Y)` is the identity: `(f ⊗ U_Y) ⊙ b_{X',Y} = b_{X,Y} ⊙ (U_Y ⊗ f)` ... -/
  braid_natural_id_snd {X X' Y : B} (f : X ⟶ X') : (f ⊗ₘ 𝟙 Y) ≫ braid X' Y = braid X Y ≫ (𝟙 Y ⊗ₘ f)
  /-- (QS.2) ... and `b_{(f,U_Y)}` is the cast. -/
  braidNat_id_snd {X X' Y : B} (f : X ⟶ X') : braidNat f (𝟙 Y) = eqToIso (braid_natural_id_snd f)
  /-- (QS.3) The tensorator is the identity when the later map's left component is a braiding (Schommer-Pries,
  Definition 2.28 (QS.3), "`φ^⊗_{(f,f'),(g,g')}` is an identity if either `f` or `g'` is a component of `β`"; in
  diagrammatic order `(g ⊗ g') ⊙ (b_{a,b} ⊗ f')`): the 1-cell equation `(g ⊗ g') ⊙ (b_{a,b} ⊗ f') = (g ⊙ b_{a,b}) ⊗ (g' ⊙ f')` ... -/
  tensorHom_braid_fst {X Y Y' Y'' a b : B} (g : X ⟶ a ⊗ b) (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    (tensorFun B).map ((g ×ₘ g') ≫ (braid a b ×ₘ f')) = (g ⊗ₘ g') ≫ (braid a b ⊗ₘ f')
  /-- (QS.3) ... and the tensorator at `(g, g'), (b_{a,b}, f')` is the cast. -/
  tensor_mapComp_braid_fst {X Y Y' Y'' a b : B} (g : X ⟶ a ⊗ b) (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    (tensorFun B).mapComp (g ×ₘ g') (braid a b ×ₘ f') = eqToIso (tensorHom_braid_fst g g' f')
  /-- (QS.3) The tensorator is the identity when the earlier map's right component is a braiding:
  `(g ⊗ b_{a,b}) ⊙ (f ⊗ f') = (g ⊙ f) ⊗ (b_{a,b} ⊙ f')` ... -/
  tensorHom_braid_snd {X X' X'' Y a b : B} (g : X ⟶ X') (f : X' ⟶ X'') (f' : b ⊗ a ⟶ Y) :
    (tensorFun B).map ((g ×ₘ braid a b) ≫ (f ×ₘ f')) = (g ⊗ₘ braid a b) ≫ (f ⊗ₘ f')
  /-- (QS.3) ... and the tensorator at `(g, b_{a,b}), (f, f')` is the cast. -/
  tensor_mapComp_braid_snd {X X' X'' Y a b : B} (g : X ⟶ X') (f : X' ⟶ X'') (f' : b ⊗ a ⟶ Y) :
    (tensorFun B).mapComp (g ×ₘ braid a b) (f ×ₘ f') = eqToIso (tensorHom_braid_snd g f f')

attribute [instance 1100] BraidedMonoidalBicategoryHexStruct.toBraidedMonoidalBicategoryHexStructWeak

open MonoidalBicategory BraidedMonoidalBicategory in
/-- A quasistrict braided monoidal bicategory (Campbell–Ponto, Definition 6.10, `iterated_traces.tex` lines 1052-1075, following Stay,
`ccb.tex` lines 1106-1941, under the ruling of 2026-10-30; DAG node `def_braided_monoidal_bicategory`): Stay's four axioms of
`Cattrace.BraidedMonoidalBicategoryWeak` on the quasistrict `Cattrace.BraidedMonoidalBicategoryHexStruct`. No field of its own; the
axioms `shuffle_1_3`, `shuffle_3_1`, `shuffle_2_2`, `breen` are the parent's (a projection of this class, under its own name), now consequences in part of the normalizations. -/
class BraidedMonoidalBicategory (B : Type u) [Bicategory.{w, v} B] extends
    BraidedMonoidalBicategoryHexStruct B, BraidedMonoidalBicategoryWeak B

attribute [instance 1100] BraidedMonoidalBicategory.toBraidedMonoidalBicategoryWeak

end Cattrace
