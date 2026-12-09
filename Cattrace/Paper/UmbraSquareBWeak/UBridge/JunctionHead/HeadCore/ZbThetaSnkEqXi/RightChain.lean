import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# `zbThetaSnkEqXi`, part b: the right side as a chain of eighteen primitive cells

Part module of the proof of `zbThetaSnkEqXi (Y A' X : B) : ZbThetaSnkEqXi Y A' X`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`, whose docstring describes the whole proof): for three 0-cells, the
2-isomorphism `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` (the LEFT side; `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) equals the composite of five cells
around the inverse three-block cell `(threeBlockXiIso X Y A')⁻¹` that the proposition `ZbThetaSnkEqXi Y A' X` writes out (the RIGHT side;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`). Both sides are 2-isomorphisms
`a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`. Proved by SHEAF G3 hand BN for G4, 2026-12-02; no `sorry`.

Notation: `a`, `a•` are the associator and its adjoint inverse (`assoc`, `assocInv`), with unit `η = assocUnit : 𝟙 ≅ a ⊙ a•` and counit
`ε = assocCounit : a• ⊙ a ≅ 𝟙`; `b` is the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell; `R = hexR` and `S = hexS` are the two
hexagons; `ν` is the syllepsis; `U_X` is the identity 1-cell of `X`; `⊙` is composition in diagrammatic order.

**This module** holds definitions and one `rfl` fact:

* `zbThetaSnkEqXiRS1 Y A' X`, …, `zbThetaSnkEqXiRS18 Y A' X` — the eighteen STEPS of the right chain. Step k is the k-th cell of the list below,
  acting on the head of a right-nested word of 1-cells (`headAct02`, `headAct20`, `headAct22`, `headAct33` of `Cattrace.Bicategory.HeadAction`: a cell
  from the empty word to two letters, from two letters to the empty word, from two letters to two, from three to three) under left whiskerings by the
  single letters in front of it: 1 `ε_{X,Y,A'}⁻¹`, 2 the inverse of `whiskerLeftEquivCounit X ν_{Y,A'}`, 3 `b_{(b_{Y,A'},U_X)}⁻¹`, 4 `ε_{X,A',Y}⁻¹`, 5
  `η_{A',Y,X}`, 6 `S_{A',Y,X}`, 7 `R_{A',X,Y}⁻¹`, 8 `ε_{A',X,Y}`, 9 `η_{X,Y,A'}⁻¹`, 10 `ε_{A',X,Y}⁻¹`, 11 `R_{Y,A',X}⁻¹`, 12 `ε_{Y,A',X}`, 13
  `η_{A',X,Y}⁻¹`, 14 `η_{X,Y,A'}`, 15 `ε_{A',X,Y}⁻¹`, 16 `R_{A',X,Y}`, 17 `η_{A',X,Y}⁻¹`, 18 `ε_{X,Y,A'}`. (Step 2:
  `whiskerLeftEquivCounit X ν_{Y,A'}`, of `Cattrace.Bicategory.Monoidal.Struct`, is the syllepsis under `U_X ⊗ −`: the tensorator, then
  `U_X ⊗ ν_{Y,A'}`, then the unit constraint.)
* `zbThetaSnkEqXiRC1 Y A' X` — THE RIGHT CHAIN: the eighteen steps composed in this order by `≪≫`, ended by an identity; a 2-isomorphism with the
  source and the target of the left chain `zbThetaSnkEqXiLC1 Y A' X` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain`: from `a•_{Y,A',X} ⊙ b_{Y⊗A',X} ⊙ 𝟙` to
  `b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y}) ⊙ 𝟙`.
* `zbThetaSnkEqXi_route_chain Y A' X` — the reflexive equation `zbThetaSnkEqXiRC1 Y A' X = zbThetaSnkEqXiRC1 Y A' X` (`rfl`), a handle of the
  generator's layout; `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.ChainEq` rewrites with it.

**Where the steps come from.** Steps 1–13 are the first two cells of the right side — `ε_{X,Y,A'}⁻¹` and `(threeBlockXiIso X Y A')⁻¹ ▷ a_{X,Y,A'}` —
with `threeBlockXiIso` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`) opened by its definition, up to coherence (proved in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridge`); steps 14–18 are its last three cells — `hexRVar₁ A' X Y`,
`η_{A',X,Y}⁻¹`, `ε_{X,Y,A'}` — with the hexagon variant opened likewise (proved in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridgeTail`).

**The class.** Every declaration binds `SymmetricMonoidalBicategoryWeak B`, the binder of the statement module and of the cells `Cattrace.ZigzagBraided.…`. The primitive
cells are typed over less: the associator equivalence over `MonoidalBicategoryStruct`, the braiding and its pseudonaturality cell over
`BraidedMonoidalBicategoryStructWeak`, the hexagons over `BraidedMonoidalBicategoryHexStructWeak`, the syllepsis over
`SyllepticMonoidalBicategoryStructWeak`.

**Facts used.** None: the module only defines, and its theorem is `rfl`.

**Source.** No document states the statements of this module; they are auxiliary, the steps of the proof that the docstring of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi` describes.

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

def zbThetaSnkEqXiRS1 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct02 ((assocCounit X Y A').symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ assocInv X Y A' ≫ assoc X Y A') (𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiRS2 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct02 ((whiskerLeftEquivCounit X (syllepsis Y A')).symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ (𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y)) (assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiRS3 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct22 ((braidNat (braid Y A') (𝟙 X)).symm : braid (Y ⊗ A') X ≫ (𝟙 X ⊗ₘ braid Y A') ≅ (braid Y A' ⊗ₘ 𝟙 X) ≫ braid (A' ⊗ Y) X) ((𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiRS4 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (braid (A' ⊗ Y) X) (headAct02 ((assocCounit X A' Y).symm : 𝟙 (X ⊗ (A' ⊗ Y)) ≅ assocInv X A' Y ≫ assoc X A' Y) ((𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiRS5 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (headAct02 (assocUnit A' Y X : 𝟙 ((A' ⊗ Y) ⊗ X) ≅ assoc A' Y X ≫ assocInv A' Y X) (braid (A' ⊗ Y) X ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiRS6 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (headAct33 (hexS A' Y X : assocInv A' Y X ≫ braid (A' ⊗ Y) X ≫ assocInv X A' Y ≅ (𝟙 A' ⊗ₘ braid Y X) ≫ assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y)) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiRS7 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (assocInv A' X Y) (headAct33 ((hexR A' X Y).symm : (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≅ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A') (assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))

def zbThetaSnkEqXiRS8 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (headAct20 (assocCounit A' X Y : assocInv A' X Y ≫ assoc A' X Y ≅ 𝟙 (A' ⊗ (X ⊗ Y))) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiRS9 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (braid A' (X ⊗ Y)) (headAct20 ((assocUnit X Y A').symm : assoc X Y A' ≫ assocInv X Y A' ≅ 𝟙 ((X ⊗ Y) ⊗ A')) (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))

def zbThetaSnkEqXiRS10 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (headAct02 ((assocCounit A' X Y).symm : 𝟙 (A' ⊗ (X ⊗ Y)) ≅ assocInv A' X Y ≫ assoc A' X Y) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiRS11 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct33 ((hexR Y A' X).symm : (braid Y A' ⊗ₘ 𝟙 X) ≫ assoc A' Y X ≫ (𝟙 A' ⊗ₘ braid Y X) ≅ assoc Y A' X ≫ braid Y (A' ⊗ X) ≫ assoc A' X Y) (assocInv A' X Y ≫ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiRS12 (Y A' X : B) :=
  headAct20 (assocCounit Y A' X : assocInv Y A' X ≫ assoc Y A' X ≅ 𝟙 (Y ⊗ (A' ⊗ X))) (braid Y (A' ⊗ X) ≫ assoc A' X Y ≫ assocInv A' X Y ≫ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiRS13 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (headAct20 ((assocUnit A' X Y).symm : assoc A' X Y ≫ assocInv A' X Y ≅ 𝟙 ((A' ⊗ X) ⊗ Y)) (assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiRS14 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (braid A' (X ⊗ Y)) (headAct02 (assocUnit X Y A' : 𝟙 ((X ⊗ Y) ⊗ A') ≅ assoc X Y A' ≫ assocInv X Y A') (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiRS15 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (headAct02 ((assocCounit A' X Y).symm : 𝟙 (A' ⊗ (X ⊗ Y)) ≅ assocInv A' X Y ≫ assoc A' X Y) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiRS16 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (headAct33 (hexR A' X Y : assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≅ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiRS17 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (headAct20 ((assocUnit A' X Y).symm : assoc A' X Y ≫ assocInv A' X Y ≅ 𝟙 ((A' ⊗ X) ⊗ Y)) ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiRS18 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso ((braid A' X ⊗ₘ 𝟙 Y)) (whiskerLeftIso (assoc X A' Y) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiRC1 (Y A' X : B) :=
  zbThetaSnkEqXiRS1 Y A' X ≪≫ zbThetaSnkEqXiRS2 Y A' X ≪≫ zbThetaSnkEqXiRS3 Y A' X ≪≫ zbThetaSnkEqXiRS4 Y A' X ≪≫ zbThetaSnkEqXiRS5 Y A' X ≪≫ zbThetaSnkEqXiRS6 Y A' X ≪≫ zbThetaSnkEqXiRS7 Y A' X ≪≫ zbThetaSnkEqXiRS8 Y A' X ≪≫ zbThetaSnkEqXiRS9 Y A' X ≪≫ zbThetaSnkEqXiRS10 Y A' X ≪≫ zbThetaSnkEqXiRS11 Y A' X ≪≫ zbThetaSnkEqXiRS12 Y A' X ≪≫ zbThetaSnkEqXiRS13 Y A' X ≪≫ zbThetaSnkEqXiRS14 Y A' X ≪≫ zbThetaSnkEqXiRS15 Y A' X ≪≫ zbThetaSnkEqXiRS16 Y A' X ≪≫ zbThetaSnkEqXiRS17 Y A' X ≪≫ zbThetaSnkEqXiRS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXi_route_chain (Y A' X : B) : zbThetaSnkEqXiRC1 Y A' X = zbThetaSnkEqXiRC1 Y A' X :=
  rfl

end BraidedMonoidalBicategory

end Cattrace
