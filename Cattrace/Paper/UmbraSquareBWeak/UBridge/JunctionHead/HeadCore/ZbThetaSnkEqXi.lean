import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridgeBreen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridge
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridgeTail
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridge
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.ChainEq

/-!
# `zbThetaSnkEqXi`: the cell `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` is the inverse three-block cell `Ξ⁻¹_{X,Y,A'}`, framed

One theorem, proved, no `sorry` (proved by SHEAF G3 hand BN for G4, 2026-12-02):

`zbThetaSnkEqXi (Y A' X : B) : ZbThetaSnkEqXi Y A' X`.

**The letter (Z3).** It is the name that the statement module (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`) gives this
proposition, and the declaration docstring below uses it: (Z3) is `ZbThetaSnkEqXi`, the proposition that `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` is `Ξ⁻¹_{X,Y,A'}`
between an inverted counit of the associator in front and, behind, one opened hexagon, an inverted unit and a counit of the associator.

**The statement.** The proposition is that of the statement module, unchanged. It says, for three 0-cells: the 2-isomorphism `Cattrace.ZigzagBraided.zbThetaSnk Y A' X :`
`a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`: the pair `Y ⊗ A'` braided past `X` as one block, against `Y` braided past the block
`A' ⊗ X`, the swap of `A'` and `X`, and `A'` braided back past `Y`; its body is four cells: the hexagon variant `hexSVarLast Y A' X`, the inverse of
the syllepsis `ν_{Y,A'}` under `U_X ⊗ −`, the merged hexagon `Cattrace.ZigzagBraided.zbHexRSnk Y X A'`, the pseudonaturality cell of the braiding at `(U_Y, b_{A',X})`)
equals the composite of five cells: the counit of `a_{X,Y,A'}` inverted, `Ξ⁻¹_{X,Y,A'} ▷ a_{X,Y,A'}` with `Ξ = threeBlockXiIso`
(`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`), the hexagon variant `hexRVar₁ A' X Y` that opens `b_{A',X⊗Y}`, the unit of `a_{A',X,Y}` inverted,
the counit of `a_{X,Y,A'}`.

Notation: `a`, `a•` are the associator and its adjoint inverse (`assoc`, `assocInv`), with unit `η = assocUnit : 𝟙 ≅ a ⊙ a•` and counit
`ε = assocCounit : a• ⊙ a ≅ 𝟙`; `b` is the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell; `R = hexR` and `S = hexS` are the two
hexagons; `ν` is the syllepsis; `U_X` is the identity 1-cell of `X`; `⊙` is composition in diagrammatic order.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak B`, as the proposition and `Cattrace.ZigzagBraided.zbThetaSnk` do in their modules. Of the axioms of
the classes the proof uses ONE: Breen's axiom of `BraidedMonoidalBicategoryWeak`, through the landed `braidNat_snd_eq_viaBreen Y A' X`
(`Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror`), which reads the cell `braidNat (𝟙 Y) (braid A' X)` of the left side. Besides it: the
left triangle identity of the adjoint equivalence `a ⊣ a•` (`assocUnit_assocCounit_left`,
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`), the definitions of the cells, and coherence. No axiom of the syllepsis is
used — it occurs as the cell `ν_{Y,A'}⁻¹` under `U_X ⊗ −` once on each side, and the two cancel as an inverse pair — and none of the symmetric class.

**Proof.** Each side is rewritten as a chain of eighteen primitive cells — units and counits of `a ⊣ a•`, hexagons, the cell `b_{(b_{Y,A'},U_X)}⁻¹`,
the cell `ν_{Y,A'}⁻¹` under `U_X ⊗ −` — each acting on the head of a right-nested word of 1-cells under left whiskerings by single letters
(`headAct02`, `headAct20`, `headAct22`, `headAct33` of `Cattrace.Bicategory.HeadAction`: a cell from the empty word to two letters, from two letters
to the empty word, from two letters to two, from three to three), and the two chains are proved equal. Nine part modules:

* `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain`,
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain` — the two chains `zbThetaSnkEqXiLC1 Y A' X`,
  `zbThetaSnkEqXiRC1 Y A' X` (definitions);
* `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridgeBreen`,
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridge` — the left side is the left chain between coherence isomorphisms
  (`zbThetaSnkEqXi_path_bridge`); here the cell `braidNat (𝟙 Y) (braid A' X)` is read by Breen's axiom and the other composite cells are opened by
  their definitions;
* `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridgeTail`,
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridge` — the right side is the right chain between coherence isomorphisms
  (`zbThetaSnkEqXi_route_bridge`); here `threeBlockXiIso X Y A'` and `hexRVar₁ A' X Y` are opened by their definitions;
* `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1`,
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction2` — the left chain followed by the inverted right chain reduces to the
  identity in forty moves: 21 exchanges of two steps on disjoint letters, 16 inverse pairs, 2 zigzags of `a ⊣ a•`, 1 triangle swap
  (`zbThetaSnkEqXi_final_chain`);
* `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.ChainEq` — the right chain followed by its inverse is the identity, hence
  `zbThetaSnkEqXi_chain_eq Y A' X : zbThetaSnkEqXiLC1 Y A' X = zbThetaSnkEqXiRC1 Y A' X`.

This module identifies the two sides of the proposition with the tail definitions of the parts —
`Cattrace.ZigzagBraided.zbThetaSnk Y A' X = zbThetaSnkEqXiPathT0 Y A' X` by one coherence call (the body of `Cattrace.ZigzagBraided.zbThetaSnk` has no leading identity), the right side
with `zbThetaSnkEqXiRouteT0 Y A' X` by `rfl` — and rewrites with the two bridges and `zbThetaSnkEqXi_chain_eq`.

**Source.** No document states it. The proposition is that of its statement module; it is a formal consequence of Breen's axiom, the definitions of the cells and coherence.

**The consumer.** `zbThetaSnkRightSplit` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit`) takes the theorem at
`(S, S', R)`.

The text is generated, by the scripts `lean/.sandbox/G3/g4_itemF_BN/eng/z3.py`, `eng/xi_full.py` and `eng/z3_cut.py` (the chain engine of G3 hand
TT).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Z3), proved** (the proposition `ZbThetaSnkEqXi` of the statement module; three 0-cells; one instance of Breen's axiom): `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` is
`Ξ⁻¹_{X,Y,A'}` between the inverted counit of `a_{X,Y,A'}` and the opening `hexRVar₁ A' X Y`, the unit of `a_{A',X,Y}` inverted, the counit of
`a_{X,Y,A'}`. Proof: both chains are their top chains in Cayley normal form between coherence isomorphisms (the bridges of the parts), and
the two top chains agree (`zbThetaSnkEqXi_chain_eq`); the tail defs of the parts are the two chains, part for part. -/
theorem zbThetaSnkEqXi (Y A' X : B) : ZbThetaSnkEqXi Y A' X := by
  have hl : Cattrace.ZigzagBraided.zbThetaSnk Y A' X = zbThetaSnkEqXiPathT0 Y A' X := by
    unfold Cattrace.ZigzagBraided.zbThetaSnk zbThetaSnkEqXiPathT0 zbThetaSnkEqXiPathT1
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  unfold ZbThetaSnkEqXi
  rw [hl, zbThetaSnkEqXi_path_bridge Y A' X, zbThetaSnkEqXi_chain_eq Y A' X, ← zbThetaSnkEqXi_route_bridge Y A' X]
  unfold zbThetaSnkEqXiRouteT0 zbThetaSnkEqXiRouteT1
  rfl

end BraidedMonoidalBicategory

end Cattrace
