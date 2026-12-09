import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk

/-!
# `zbThetaSnkEqXi`, part a: the left side as a chain of eighteen primitive cells

Part module of the proof of `zbThetaSnkEqXi (Y A' X : B) : ZbThetaSnkEqXi Y A' X`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`, whose docstring describes the whole proof): for three 0-cells, the
2-isomorphism `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` (the LEFT side; `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) equals the composite of five cells
around the inverse three-block cell `(threeBlockXiIso X Y A')⁻¹` that the proposition `ZbThetaSnkEqXi Y A' X` writes out (the RIGHT side;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`). Both sides are 2-isomorphisms
`a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`. Proved by SHEAF G3 hand BN for G4, 2026-12-02; no `sorry`.

Notation: `a`, `a•` are the associator and its adjoint inverse (`assoc`, `assocInv`), with unit `η = assocUnit : 𝟙 ≅ a ⊙ a•` and counit
`ε = assocCounit : a• ⊙ a ≅ 𝟙`; `b` is the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell; `R = hexR` and `S = hexS` are the two
hexagons; `ν` is the syllepsis; `U_X` is the identity 1-cell of `X`; `⊙` is composition in diagrammatic order.

**This module** holds definitions and two `rfl` facts:

* `zbThetaSnkEqXi_zbSyllepsisLeft X Y Z : Cattrace.ZigzagBraided.zbSyllepsisLeft X Y Z = whiskerLeftEquivCounit X (syllepsis Y Z)` — the cell "the syllepsis under
  `U_X ⊗ −`" is the counit `whiskerLeftEquivCounit` (`Cattrace.Bicategory.Monoidal.Struct`) at `ν_{Y,Z}`: the tensorator of `U_X ⊗ −`, then
  `U_X ⊗ ν_{Y,Z}`, then the unit constraint; by `rfl`. `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridge` rewrites with it.
* `zbThetaSnkEqXiLS1 Y A' X`, …, `zbThetaSnkEqXiLS18 Y A' X` — the eighteen STEPS of the left chain. Step k is the k-th cell of the list below,
  acting on the head of a right-nested word of 1-cells (`headAct02`, `headAct20`, `headAct22`, `headAct33` of `Cattrace.Bicategory.HeadAction`: a cell
  from the empty word to two letters, from two letters to the empty word, from two letters to two, from three to three) under left whiskerings by the
  single letters in front of it: 1 `ε_{X,Y,A'}⁻¹`, 2 `S_{Y,A',X}`, 3 the inverse of `whiskerLeftEquivCounit X ν_{Y,A'}`, 4 `ε_{X,A',Y}⁻¹`, 5
  `R_{Y,X,A'}⁻¹`, 6 `ε_{Y,X,A'}`, 7 `η_{X,A',Y}⁻¹`, 8 `η_{X,A',Y}`, 9 `ε_{Y,X,A'}⁻¹`, 10 `R_{Y,X,A'}`, 11 `S_{Y,A',X}⁻¹`, 12 `ε_{X,Y,A'}`, 13
  `b_{(b_{Y,A'},U_X)}⁻¹`, 14 `η_{A',Y,X}`, 15 `S_{A',Y,X}`, 16 `R_{Y,A',X}⁻¹`, 17 `ε_{Y,A',X}`, 18 `η_{A',X,Y}⁻¹`.
* `zbThetaSnkEqXiLC1 Y A' X` — THE LEFT CHAIN: the eighteen steps composed in this order by `≪≫`, ended by an identity; a 2-isomorphism from
  `a•_{Y,A',X} ⊙ b_{Y⊗A',X} ⊙ 𝟙` to `b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y}) ⊙ 𝟙` (right-nested; `𝟙` the identity 1-cell of
  `X ⊗ (Y ⊗ A')`).
* `zbThetaSnkEqXi_path_chain Y A' X` — the reflexive equation `zbThetaSnkEqXiLC1 Y A' X = zbThetaSnkEqXiLC1 Y A' X` (`rfl`), a handle of the
  generator's layout; `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.ChainEq` rewrites with it.

**Where the steps come from.** Steps 1–7 are the first three cells of the body of `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` — `hexSVarLast Y A' X`, the inverse of
`Cattrace.ZigzagBraided.zbSyllepsisLeft X Y A'`, `Cattrace.ZigzagBraided.zbHexRSnk Y X A'` — with the composite cells opened by their definitions, up to coherence (proved in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridge`); steps 8–18 are its fourth cell `braidNat (𝟙 Y) (braid A' X)` in the
form that Breen's axiom gives it, opened likewise (proved in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridgeBreen`).

**The class.** Every declaration binds `SymmetricMonoidalBicategoryWeak B`, the binder of the statement module and of the cells `Cattrace.ZigzagBraided.…`. The primitive
cells are typed over less: the associator equivalence over `MonoidalBicategoryStruct`, the braiding and its pseudonaturality cell over
`BraidedMonoidalBicategoryStructWeak`, the hexagons over `BraidedMonoidalBicategoryHexStructWeak`, the syllepsis over
`SyllepticMonoidalBicategoryStructWeak`.

**Facts used.** None: the module only defines, and its two theorems are `rfl`.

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

/-- `Cattrace.ZigzagBraided.zbSyllepsisLeft X Y Z` is the whiskered counit `whiskerLeftEquivCounit X (syllepsis Y Z)` (the same text: `rfl`). -/
theorem zbThetaSnkEqXi_zbSyllepsisLeft (X Y Z : B) :
    Cattrace.ZigzagBraided.zbSyllepsisLeft X Y Z = whiskerLeftEquivCounit X (syllepsis Y Z) :=
  rfl

def zbThetaSnkEqXiLS1 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct02 ((assocCounit X Y A').symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ assocInv X Y A' ≫ assoc X Y A') (𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiLS2 (Y A' X : B) :=
  headAct33 (hexS Y A' X : assocInv Y A' X ≫ braid (Y ⊗ A') X ≫ assocInv X Y A' ≅ (𝟙 Y ⊗ₘ braid A' X) ≫ assocInv Y X A' ≫ (braid Y X ⊗ₘ 𝟙 A')) (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiLS3 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (whiskerLeftIso (assocInv Y X A') (whiskerLeftIso ((braid Y X ⊗ₘ 𝟙 A')) (whiskerLeftIso (assoc X Y A') (headAct02 ((whiskerLeftEquivCounit X (syllepsis Y A')).symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ (𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y)) (𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiLS4 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (whiskerLeftIso (assocInv Y X A') (whiskerLeftIso ((braid Y X ⊗ₘ 𝟙 A')) (whiskerLeftIso (assoc X Y A') (whiskerLeftIso ((𝟙 X ⊗ₘ braid Y A')) (headAct02 ((assocCounit X A' Y).symm : 𝟙 (X ⊗ (A' ⊗ Y)) ≅ assocInv X A' Y ≫ assoc X A' Y) ((𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))

def zbThetaSnkEqXiLS5 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (whiskerLeftIso (assocInv Y X A') (headAct33 ((hexR Y X A').symm : (braid Y X ⊗ₘ 𝟙 A') ≫ assoc X Y A' ≫ (𝟙 X ⊗ₘ braid Y A') ≅ assoc Y X A' ≫ braid Y (X ⊗ A') ≫ assoc X A' Y) (assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiLS6 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (headAct20 (assocCounit Y X A' : assocInv Y X A' ≫ assoc Y X A' ≅ 𝟙 (Y ⊗ (X ⊗ A'))) (braid Y (X ⊗ A') ≫ assoc X A' Y ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiLS7 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (whiskerLeftIso (braid Y (X ⊗ A')) (headAct20 ((assocUnit X A' Y).symm : assoc X A' Y ≫ assocInv X A' Y ≅ 𝟙 ((X ⊗ A') ⊗ Y)) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiLS8 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (whiskerLeftIso (braid Y (X ⊗ A')) (headAct02 (assocUnit X A' Y : 𝟙 ((X ⊗ A') ⊗ Y) ≅ assoc X A' Y ≫ assocInv X A' Y) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiLS9 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (headAct02 ((assocCounit Y X A').symm : 𝟙 (Y ⊗ (X ⊗ A')) ≅ assocInv Y X A' ≫ assoc Y X A') (braid Y (X ⊗ A') ≫ assoc X A' Y ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiLS10 (Y A' X : B) :=
  whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X)) (whiskerLeftIso (assocInv Y X A') (headAct33 (hexR Y X A' : assoc Y X A' ≫ braid Y (X ⊗ A') ≫ assoc X A' Y ≅ (braid Y X ⊗ₘ 𝟙 A') ≫ assoc X Y A' ≫ (𝟙 X ⊗ₘ braid Y A')) (assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiLS11 (Y A' X : B) :=
  headAct33 ((hexS Y A' X).symm : (𝟙 Y ⊗ₘ braid A' X) ≫ assocInv Y X A' ≫ (braid Y X ⊗ₘ 𝟙 A') ≅ assocInv Y A' X ≫ braid (Y ⊗ A') X ≫ assocInv X Y A') (assoc X Y A' ≫ (𝟙 X ⊗ₘ braid Y A') ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiLS12 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) ((𝟙 X ⊗ₘ braid Y A') ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiLS13 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct22 ((braidNat (braid Y A') (𝟙 X)).symm : braid (Y ⊗ A') X ≫ (𝟙 X ⊗ₘ braid Y A') ≅ (braid Y A' ⊗ₘ 𝟙 X) ≫ braid (A' ⊗ Y) X) (assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiLS14 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (headAct02 (assocUnit A' Y X : 𝟙 ((A' ⊗ Y) ⊗ X) ≅ assoc A' Y X ≫ assocInv A' Y X) (braid (A' ⊗ Y) X ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiLS15 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (headAct33 (hexS A' Y X : assocInv A' Y X ≫ braid (A' ⊗ Y) X ≫ assocInv X A' Y ≅ (𝟙 A' ⊗ₘ braid Y X) ≫ assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y)) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiLS16 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct33 ((hexR Y A' X).symm : (braid Y A' ⊗ₘ 𝟙 X) ≫ assoc A' Y X ≫ (𝟙 A' ⊗ₘ braid Y X) ≅ assoc Y A' X ≫ braid Y (A' ⊗ X) ≫ assoc A' X Y) (assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiLS17 (Y A' X : B) :=
  headAct20 (assocCounit Y A' X : assocInv Y A' X ≫ assoc Y A' X ≅ 𝟙 (Y ⊗ (A' ⊗ X))) (braid Y (A' ⊗ X) ≫ assoc A' X Y ≫ assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiLS18 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (headAct20 ((assocUnit A' X Y).symm : assoc A' X Y ≫ assocInv A' X Y ≅ 𝟙 ((A' ⊗ X) ⊗ Y)) ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiLC1 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS5 Y A' X ≪≫ zbThetaSnkEqXiLS6 Y A' X ≪≫ zbThetaSnkEqXiLS7 Y A' X ≪≫ zbThetaSnkEqXiLS8 Y A' X ≪≫ zbThetaSnkEqXiLS9 Y A' X ≪≫ zbThetaSnkEqXiLS10 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiLS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXi_path_chain (Y A' X : B) : zbThetaSnkEqXiLC1 Y A' X = zbThetaSnkEqXiLC1 Y A' X :=
  rfl

end BraidedMonoidalBicategory

end Cattrace
