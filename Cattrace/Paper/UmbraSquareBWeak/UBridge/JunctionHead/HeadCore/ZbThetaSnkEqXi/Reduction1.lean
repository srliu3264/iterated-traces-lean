import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain

/-!
# `zbThetaSnkEqXi`, part g: the left chain against the inverted right chain, the first ten of eighteen cancellations

Part module of the proof of `zbThetaSnkEqXi (Y A' X : B) : ZbThetaSnkEqXi Y A' X`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`, whose docstring describes the whole proof): for three 0-cells, the
2-isomorphism `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` (the LEFT side; `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) equals the composite of five cells
around the inverse three-block cell `(threeBlockXiIso X Y A')⁻¹` that the proposition `ZbThetaSnkEqXi Y A' X` writes out (the RIGHT side;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`). Both sides are 2-isomorphisms
`a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`. Proved by SHEAF G3 hand BN for G4, 2026-12-02; no `sorry`.

Notation: `a`, `a•` are the associator and its adjoint inverse (`assoc`, `assocInv`), with unit `η = assocUnit : 𝟙 ≅ a ⊙ a•` and counit
`ε = assocCounit : a• ⊙ a ≅ 𝟙`; `b` is the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell; `R = hexR` and `S = hexS` are the two
hexagons; `ν` is the syllepsis; `U_X` is the identity 1-cell of `X`; `⊙` is composition in diagrammatic order.

**This module:**

* `zbThetaSnkEqXiFS1 Y A' X`, …, `zbThetaSnkEqXiFS18 Y A' X` and their composite `zbThetaSnkEqXiI Y A' X` — THE INVERTED RIGHT CHAIN: step k
  is the inverse of step 19 − k of the right chain of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain` (definitions here;
  the eighteen cancellations are proved in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.ChainEq`).
* `zbThetaSnkEqXiFC1 Y A' X` — the 36 steps: the left chain of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain`
  followed by the inverted right chain.
* thirty PAIR THEOREMS `zbThetaSnkEqXiFM<n> Y A' X` (thirty of the numbers n from 1 to 40), each about two consecutive steps: 19 EXCHANGES — two
  steps on disjoint letters commute, by the naturality of the shallower head action in its suffix (`headAct02_nat`, `headAct20_nat`, `headAct22_nat`,
  `headAct33_nat`) under `headAct_wl_pair`; 8 INVERSE PAIRS (`headAct02_cancel'`, `headAct20_cancel`, `headAct20_cancel'`, `headAct33_cancel`,
  `headAct33_cancel'`, under `headAct_wl_pair_refl`); 2 ZIGZAGS of the adjoint equivalence `a_{X,Y,A'} ⊣ a•_{X,Y,A'}` (`headAct_zigzag_unit_counit`,
  `headAct_zigzag_whisker_counit_symm_unit_symm` at `assocUnit X Y A'`, `assocCounit X Y A'`); 1 TRIANGLE SWAP, `zbThetaSnkEqXiFM38`
  (`headAct_swap_counit_last` at `assocUnit A' X Y`, `assocCounit A' X Y`: the counit on the last two letters of `a ⊙ a• ⊙ a` is the inverse unit on
  the first two). The steps that these moves produce are `zbThetaSnkEqXiFS19 Y A' X`, …, `zbThetaSnkEqXiFS57 Y A' X`;
  `zbThetaSnkEqXiFS58 Y A' X` is defined here for the next part.
* the chains `zbThetaSnkEqXiFC2 Y A' X`, …, `zbThetaSnkEqXiFC11 Y A' X` and ten EVENTS `zbThetaSnkEqXiFE2`, `zbThetaSnkEqXiFE4`,
  `zbThetaSnkEqXiFE6`, `zbThetaSnkEqXiFE9`, `zbThetaSnkEqXiFE12`, `zbThetaSnkEqXiFE16`, `zbThetaSnkEqXiFE20`, `zbThetaSnkEqXiFE24`,
  `zbThetaSnkEqXiFE29`, `zbThetaSnkEqXiFE37`: the k-th event is the equation `zbThetaSnkEqXiFC<k> Y A' X = zbThetaSnkEqXiFC<k+1> Y A' X` —
  a run of at most six exchanges (`headAct_trans_pair`) that brings two steps together, then their cancellation (`headAct_trans_pair_refl`), an
  inverse pair or a zigzag. Each event removes two steps: `zbThetaSnkEqXiFC11 Y A' X` has sixteen.

`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction2` continues with the remaining eight events; its first event uses the swap
`zbThetaSnkEqXiFM38` and the exchanges `zbThetaSnkEqXiFM39`, `zbThetaSnkEqXiFM40` stated here.

**Facts used.** The lemmas of `Cattrace.Bicategory.HeadAction` named above (stated for any bicategory) and, for the zigzags and the swap, the left
triangle identity of `a ⊣ a•`: `assocUnit_assocCounit_left` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`, bound over
`MonoidalBicategoryStruct`). No axiom of the braided, sylleptic or symmetric class: the hexagons, the pseudonaturality cell and the syllepsis only
pass other cells or cancel against their inverses.

**The class.** Every declaration binds `SymmetricMonoidalBicategoryWeak B`, the binder of the statement module and of the cells `Cattrace.ZigzagBraided.…`. The primitive
cells are typed over less: the associator equivalence over `MonoidalBicategoryStruct`, the braiding and its pseudonaturality cell over
`BraidedMonoidalBicategoryStructWeak`, the hexagons over `BraidedMonoidalBicategoryHexStructWeak`, the syllepsis over
`SyllepticMonoidalBicategoryStructWeak`.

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

def zbThetaSnkEqXiFS1 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso ((braid A' X ⊗ₘ 𝟙 Y)) (whiskerLeftIso (assoc X A' Y) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct02 ((assocCounit X Y A').symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ assocInv X Y A' ≫ assoc X Y A') (𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiFS2 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (headAct02 (assocUnit A' X Y : 𝟙 ((A' ⊗ X) ⊗ Y) ≅ assoc A' X Y ≫ assocInv A' X Y) ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiFS3 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (headAct33 ((hexR A' X Y).symm : (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≅ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A') (assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiFS4 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (headAct20 (assocCounit A' X Y : assocInv A' X Y ≫ assoc A' X Y ≅ 𝟙 (A' ⊗ (X ⊗ Y))) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiFS5 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (braid A' (X ⊗ Y)) (headAct20 ((assocUnit X Y A').symm : assoc X Y A' ≫ assocInv X Y A' ≅ 𝟙 ((X ⊗ Y) ⊗ A')) (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiFS6 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (headAct02 (assocUnit A' X Y : 𝟙 ((A' ⊗ X) ⊗ Y) ≅ assoc A' X Y ≫ assocInv A' X Y) (assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiFS7 (Y A' X : B) :=
  headAct02 ((assocCounit Y A' X).symm : 𝟙 (Y ⊗ (A' ⊗ X)) ≅ assocInv Y A' X ≫ assoc Y A' X) (braid Y (A' ⊗ X) ≫ assoc A' X Y ≫ assocInv A' X Y ≫ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiFS8 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct33 (hexR Y A' X : assoc Y A' X ≫ braid Y (A' ⊗ X) ≫ assoc A' X Y ≅ (braid Y A' ⊗ₘ 𝟙 X) ≫ assoc A' Y X ≫ (𝟙 A' ⊗ₘ braid Y X)) (assocInv A' X Y ≫ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiFS9 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (headAct20 (assocCounit A' X Y : assocInv A' X Y ≫ assoc A' X Y ≅ 𝟙 (A' ⊗ (X ⊗ Y))) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiFS10 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (braid A' (X ⊗ Y)) (headAct02 (assocUnit X Y A' : 𝟙 ((X ⊗ Y) ⊗ A') ≅ assoc X Y A' ≫ assocInv X Y A') (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))

def zbThetaSnkEqXiFS11 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (headAct02 ((assocCounit A' X Y).symm : 𝟙 (A' ⊗ (X ⊗ Y)) ≅ assocInv A' X Y ≫ assoc A' X Y) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiFS12 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (assocInv A' X Y) (headAct33 (hexR A' X Y : assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≅ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))

def zbThetaSnkEqXiFS13 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (headAct33 ((hexS A' Y X).symm : (𝟙 A' ⊗ₘ braid Y X) ≫ assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y) ≅ assocInv A' Y X ≫ braid (A' ⊗ Y) X ≫ assocInv X A' Y) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiFS14 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (headAct20 ((assocUnit A' Y X).symm : assoc A' Y X ≫ assocInv A' Y X ≅ 𝟙 ((A' ⊗ Y) ⊗ X)) (braid (A' ⊗ Y) X ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiFS15 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (braid (A' ⊗ Y) X) (headAct20 (assocCounit X A' Y : assocInv X A' Y ≫ assoc X A' Y ≅ 𝟙 (X ⊗ (A' ⊗ Y))) ((𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiFS16 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct22 (braidNat (braid Y A') (𝟙 X) : (braid Y A' ⊗ₘ 𝟙 X) ≫ braid (A' ⊗ Y) X ≅ braid (Y ⊗ A') X ≫ (𝟙 X ⊗ₘ braid Y A')) ((𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiFS17 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct20 (whiskerLeftEquivCounit X (syllepsis Y A') : (𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y) ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (assocInv X Y A' ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiFS18 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiFC1 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS5 Y A' X ≪≫ zbThetaSnkEqXiLS6 Y A' X ≪≫ zbThetaSnkEqXiLS7 Y A' X ≪≫ zbThetaSnkEqXiLS8 Y A' X ≪≫ zbThetaSnkEqXiLS9 Y A' X ≪≫ zbThetaSnkEqXiLS10 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiLS18 Y A' X ≪≫ zbThetaSnkEqXiFS1 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

def zbThetaSnkEqXiI (Y A' X : B) :=
  zbThetaSnkEqXiFS1 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFM1 (Y A' X : B) : zbThetaSnkEqXiLS7 Y A' X ≪≫ zbThetaSnkEqXiLS8 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel' _ _))

def zbThetaSnkEqXiFC2 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS5 Y A' X ≪≫ zbThetaSnkEqXiLS6 Y A' X ≪≫ zbThetaSnkEqXiLS9 Y A' X ≪≫ zbThetaSnkEqXiLS10 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiLS18 Y A' X ≪≫ zbThetaSnkEqXiFS1 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE2 (Y A' X : B) : zbThetaSnkEqXiFC1 Y A' X = zbThetaSnkEqXiFC2 Y A' X := by
  unfold zbThetaSnkEqXiFC1
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM1 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM3 (Y A' X : B) : zbThetaSnkEqXiLS6 Y A' X ≪≫ zbThetaSnkEqXiLS9 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct20_cancel _ _)

def zbThetaSnkEqXiFC3 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS5 Y A' X ≪≫ zbThetaSnkEqXiLS10 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiLS18 Y A' X ≪≫ zbThetaSnkEqXiFS1 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE4 (Y A' X : B) : zbThetaSnkEqXiFC2 Y A' X = zbThetaSnkEqXiFC3 Y A' X := by
  unfold zbThetaSnkEqXiFC2
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM3 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM5 (Y A' X : B) : zbThetaSnkEqXiLS5 Y A' X ≪≫ zbThetaSnkEqXiLS10 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel' _ _))

def zbThetaSnkEqXiFC4 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiLS18 Y A' X ≪≫ zbThetaSnkEqXiFS1 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE6 (Y A' X : B) : zbThetaSnkEqXiFC3 Y A' X = zbThetaSnkEqXiFC4 Y A' X := by
  unfold zbThetaSnkEqXiFC3
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM5 Y A' X)]
  rfl

def zbThetaSnkEqXiFS19 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (headAct02 (assocUnit A' X Y : 𝟙 ((A' ⊗ X) ⊗ Y) ≅ assoc A' X Y ≫ assocInv A' X Y) ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

def zbThetaSnkEqXiFS20 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (whiskerLeftIso ((braid A' X ⊗ₘ 𝟙 Y)) (whiskerLeftIso (assoc X A' Y) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct02 ((assocCounit X Y A').symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ assocInv X Y A' ≫ assoc X Y A') (𝟙 (X ⊗ (Y ⊗ A')))))))))

theorem zbThetaSnkEqXiFM7 (Y A' X : B) : zbThetaSnkEqXiFS1 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X = zbThetaSnkEqXiFS19 Y A' X ≪≫ zbThetaSnkEqXiFS20 Y A' X :=
  headAct_wl_pair _ ((headAct02_nat _ _).symm)

theorem zbThetaSnkEqXiFM8 (Y A' X : B) : zbThetaSnkEqXiLS18 Y A' X ≪≫ zbThetaSnkEqXiFS19 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct02_cancel' _ _)

def zbThetaSnkEqXiFC5 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiFS20 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE9 (Y A' X : B) : zbThetaSnkEqXiFC4 Y A' X = zbThetaSnkEqXiFC5 Y A' X := by
  unfold zbThetaSnkEqXiFC4
  rw [headAct_trans_pair (zbThetaSnkEqXiFM7 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM8 Y A' X)]
  rfl

def zbThetaSnkEqXiFS21 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (headAct02 ((assocCounit A' X Y).symm : 𝟙 (A' ⊗ (X ⊗ Y)) ≅ assocInv A' X Y ≫ assoc A' X Y) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiFS22 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (assocInv A' X Y) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (braid A' (X ⊗ Y)) (headAct02 (assocUnit X Y A' : 𝟙 ((X ⊗ Y) ⊗ A') ≅ assoc X Y A' ≫ assocInv X Y A') (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))))

theorem zbThetaSnkEqXiFM10 (Y A' X : B) : zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X = zbThetaSnkEqXiFS21 Y A' X ≪≫ zbThetaSnkEqXiFS22 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct02_nat _ _).symm))))

theorem zbThetaSnkEqXiFM11 (Y A' X : B) : zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS21 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel _ _))))

def zbThetaSnkEqXiFC6 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiFS20 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS22 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE12 (Y A' X : B) : zbThetaSnkEqXiFC5 Y A' X = zbThetaSnkEqXiFC6 Y A' X := by
  unfold zbThetaSnkEqXiFC5
  rw [headAct_trans_pair (zbThetaSnkEqXiFM10 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM11 Y A' X)]
  rfl

def zbThetaSnkEqXiFS23 (Y A' X : B) :=
  headAct33 ((hexS Y A' X).symm : (𝟙 Y ⊗ₘ braid A' X) ≫ assocInv Y X A' ≫ (braid Y X ⊗ₘ 𝟙 A') ≅ assocInv Y A' X ≫ braid (Y ⊗ A') X ≫ assocInv X Y A') (assoc X Y A' ≫ (𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiFS24 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (whiskerLeftIso (assocInv X Y A') (whiskerLeftIso (assoc X Y A') (whiskerLeftIso ((𝟙 X ⊗ₘ braid Y A')) (headAct02 ((assocCounit X A' Y).symm : 𝟙 (X ⊗ (A' ⊗ Y)) ≅ assocInv X A' Y ≫ assoc X A' Y) ((𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))

theorem zbThetaSnkEqXiFM13 (Y A' X : B) : zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X = zbThetaSnkEqXiFS23 Y A' X ≪≫ zbThetaSnkEqXiFS24 Y A' X :=
  (headAct33_nat _ _).symm

def zbThetaSnkEqXiFS25 (Y A' X : B) :=
  headAct33 ((hexS Y A' X).symm : (𝟙 Y ⊗ₘ braid A' X) ≫ assocInv Y X A' ≫ (braid Y X ⊗ₘ 𝟙 A') ≅ assocInv Y A' X ≫ braid (Y ⊗ A') X ≫ assocInv X Y A') (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiFS26 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (whiskerLeftIso (assocInv X Y A') (whiskerLeftIso (assoc X Y A') (headAct02 ((whiskerLeftEquivCounit X (syllepsis Y A')).symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ (𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y)) (𝟙 (X ⊗ (Y ⊗ A')))))))

theorem zbThetaSnkEqXiFM14 (Y A' X : B) : zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiFS23 Y A' X = zbThetaSnkEqXiFS25 Y A' X ≪≫ zbThetaSnkEqXiFS26 Y A' X :=
  (headAct33_nat _ _).symm

theorem zbThetaSnkEqXiFM15 (Y A' X : B) : zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiFS25 Y A' X = Iso.refl _ :=
  headAct33_cancel _ _

def zbThetaSnkEqXiFC7 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiFS26 Y A' X ≪≫ zbThetaSnkEqXiFS24 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiFS20 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS22 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE16 (Y A' X : B) : zbThetaSnkEqXiFC6 Y A' X = zbThetaSnkEqXiFC7 Y A' X := by
  unfold zbThetaSnkEqXiFC6
  rw [headAct_trans_pair (zbThetaSnkEqXiFM13 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM14 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM15 Y A' X)]
  rfl

def zbThetaSnkEqXiFS27 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) ((𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiFS28 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (whiskerLeftIso ((𝟙 X ⊗ₘ braid Y A')) (headAct02 ((assocCounit X A' Y).symm : 𝟙 (X ⊗ (A' ⊗ Y)) ≅ assocInv X A' Y ≫ assoc X A' Y) ((𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

theorem zbThetaSnkEqXiFM17 (Y A' X : B) : zbThetaSnkEqXiFS24 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X = zbThetaSnkEqXiFS27 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ ((headAct20_nat _ _).symm))

def zbThetaSnkEqXiFS29 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))

def zbThetaSnkEqXiFS30 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct02 ((whiskerLeftEquivCounit X (syllepsis Y A')).symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ (𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y)) (𝟙 (X ⊗ (Y ⊗ A')))))

theorem zbThetaSnkEqXiFM18 (Y A' X : B) : zbThetaSnkEqXiFS26 Y A' X ≪≫ zbThetaSnkEqXiFS27 Y A' X = zbThetaSnkEqXiFS29 Y A' X ≪≫ zbThetaSnkEqXiFS30 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ ((headAct20_nat _ _).symm))

theorem zbThetaSnkEqXiFM19 (Y A' X : B) : zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiFS29 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _))

def zbThetaSnkEqXiFC8 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiFS20 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS22 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE20 (Y A' X : B) : zbThetaSnkEqXiFC7 Y A' X = zbThetaSnkEqXiFC8 Y A' X := by
  unfold zbThetaSnkEqXiFC7
  rw [headAct_trans_pair (zbThetaSnkEqXiFM17 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM18 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM19 Y A' X)]
  rfl

def zbThetaSnkEqXiFS31 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (braid A' (X ⊗ Y)) (headAct20 ((assocUnit X Y A').symm : assoc X Y A' ≫ assocInv X Y A' ≅ 𝟙 ((X ⊗ Y) ⊗ A')) (assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))))

def zbThetaSnkEqXiFS32 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (headAct20 (assocCounit A' X Y : assocInv A' X Y ≫ assoc A' X Y ≅ 𝟙 (A' ⊗ (X ⊗ Y))) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

theorem zbThetaSnkEqXiFM21 (Y A' X : B) : zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X = zbThetaSnkEqXiFS31 Y A' X ≪≫ zbThetaSnkEqXiFS32 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct20_nat _ _))

def zbThetaSnkEqXiFS33 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (headAct33 ((hexR A' X Y).symm : (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≅ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A') (𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiFS34 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (braid A' (X ⊗ Y)) (whiskerLeftIso (assoc X Y A') (headAct02 ((assocCounit X Y A').symm : 𝟙 (X ⊗ (Y ⊗ A')) ≅ assocInv X Y A' ≫ assoc X Y A') (𝟙 (X ⊗ (Y ⊗ A')))))))))

theorem zbThetaSnkEqXiFM22 (Y A' X : B) : zbThetaSnkEqXiFS20 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X = zbThetaSnkEqXiFS33 Y A' X ≪≫ zbThetaSnkEqXiFS34 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct33_nat _ _).symm)))

theorem zbThetaSnkEqXiFM23 (Y A' X : B) : zbThetaSnkEqXiFS34 Y A' X ≪≫ zbThetaSnkEqXiFS31 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_zigzag_whisker_counit_symm_unit_symm (assocUnit X Y A') (assocCounit X Y A') (assocUnit_assocCounit_left X Y A') _)))))

def zbThetaSnkEqXiFC9 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiFS33 Y A' X ≪≫ zbThetaSnkEqXiFS32 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS22 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE24 (Y A' X : B) : zbThetaSnkEqXiFC8 Y A' X = zbThetaSnkEqXiFC9 Y A' X := by
  unfold zbThetaSnkEqXiFC8
  rw [headAct_trans_pair (zbThetaSnkEqXiFM21 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM22 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM23 Y A' X)]
  rfl

def zbThetaSnkEqXiFS35 (Y A' X : B) :=
  headAct02 ((assocCounit Y A' X).symm : 𝟙 (Y ⊗ (A' ⊗ X)) ≅ assocInv Y A' X ≫ assoc Y A' X) (braid Y (A' ⊗ X) ≫ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiFS36 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (headAct02 (assocUnit A' X Y : 𝟙 ((A' ⊗ X) ⊗ Y) ≅ assoc A' X Y ≫ assocInv A' X Y) (assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

theorem zbThetaSnkEqXiFM25 (Y A' X : B) : zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X = zbThetaSnkEqXiFS35 Y A' X ≪≫ zbThetaSnkEqXiFS36 Y A' X :=
  (headAct02_nat _ _).symm

def zbThetaSnkEqXiFS37 (Y A' X : B) :=
  headAct02 ((assocCounit Y A' X).symm : 𝟙 (Y ⊗ (A' ⊗ X)) ≅ assocInv Y A' X ≫ assoc Y A' X) (braid Y (A' ⊗ X) ≫ assoc A' X Y ≫ assocInv A' X Y ≫ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiFS38 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (headAct20 (assocCounit A' X Y : assocInv A' X Y ≫ assoc A' X Y ≅ 𝟙 (A' ⊗ (X ⊗ Y))) (braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A')))))))

theorem zbThetaSnkEqXiFM26 (Y A' X : B) : zbThetaSnkEqXiFS32 Y A' X ≪≫ zbThetaSnkEqXiFS35 Y A' X = zbThetaSnkEqXiFS37 Y A' X ≪≫ zbThetaSnkEqXiFS38 Y A' X :=
  (headAct02_nat _ _).symm

def zbThetaSnkEqXiFS39 (Y A' X : B) :=
  headAct02 ((assocCounit Y A' X).symm : 𝟙 (Y ⊗ (A' ⊗ X)) ≅ assocInv Y A' X ≫ assoc Y A' X) (braid Y (A' ⊗ X) ≫ assoc A' X Y ≫ assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))

def zbThetaSnkEqXiFS40 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (headAct33 ((hexR A' X Y).symm : (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≅ assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A') (𝟙 (X ⊗ (Y ⊗ A'))))))))

theorem zbThetaSnkEqXiFM27 (Y A' X : B) : zbThetaSnkEqXiFS33 Y A' X ≪≫ zbThetaSnkEqXiFS37 Y A' X = zbThetaSnkEqXiFS39 Y A' X ≪≫ zbThetaSnkEqXiFS40 Y A' X :=
  (headAct02_nat _ _).symm

theorem zbThetaSnkEqXiFM28 (Y A' X : B) : zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiFS39 Y A' X = Iso.refl _ :=
  headAct20_cancel _ _

def zbThetaSnkEqXiFC10 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiFS40 Y A' X ≪≫ zbThetaSnkEqXiFS38 Y A' X ≪≫ zbThetaSnkEqXiFS36 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS22 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE29 (Y A' X : B) : zbThetaSnkEqXiFC9 Y A' X = zbThetaSnkEqXiFC10 Y A' X := by
  unfold zbThetaSnkEqXiFC9
  rw [headAct_trans_pair (zbThetaSnkEqXiFM25 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM26 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM27 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM28 Y A' X)]
  rfl

def zbThetaSnkEqXiFS41 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (whiskerLeftIso ((𝟙 X ⊗ₘ braid Y A')) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiFS42 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (headAct20 (whiskerLeftEquivCounit X (syllepsis Y A') : (𝟙 X ⊗ₘ braid Y A') ≫ (𝟙 X ⊗ₘ braid A' Y) ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))

theorem zbThetaSnkEqXiFM30 (Y A' X : B) : zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X = zbThetaSnkEqXiFS41 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct20_nat _ _))

def zbThetaSnkEqXiFS43 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (braid (A' ⊗ Y) X) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))))

def zbThetaSnkEqXiFS44 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct22 (braidNat (braid Y A') (𝟙 X) : (braid Y A' ⊗ₘ 𝟙 X) ≫ braid (A' ⊗ Y) X ≅ braid (Y ⊗ A') X ≫ (𝟙 X ⊗ₘ braid Y A')) ((𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

theorem zbThetaSnkEqXiFM31 (Y A' X : B) : zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS41 Y A' X = zbThetaSnkEqXiFS43 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X :=
  headAct_wl_pair _ (headAct22_nat _ _)

def zbThetaSnkEqXiFS45 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (braid (A' ⊗ Y) X) (whiskerLeftIso (assocInv X A' Y) (whiskerLeftIso (assoc X A' Y) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))))))

def zbThetaSnkEqXiFS46 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (braid (A' ⊗ Y) X) (headAct20 (assocCounit X A' Y : assocInv X A' Y ≫ assoc X A' Y ≅ 𝟙 (X ⊗ (A' ⊗ Y))) ((𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

theorem zbThetaSnkEqXiFM32 (Y A' X : B) : zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS43 Y A' X = zbThetaSnkEqXiFS45 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct20_nat _ _)))

def zbThetaSnkEqXiFS47 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso (assocInv A' Y X) (whiskerLeftIso (braid (A' ⊗ Y) X) (whiskerLeftIso (assocInv X A' Y) (whiskerLeftIso (assoc X A' Y) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))))))))

def zbThetaSnkEqXiFS48 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (headAct20 ((assocUnit A' Y X).symm : assoc A' Y X ≫ assocInv A' Y X ≅ 𝟙 ((A' ⊗ Y) ⊗ X)) (braid (A' ⊗ Y) X ≫ assocInv X A' Y ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A')))))

theorem zbThetaSnkEqXiFM33 (Y A' X : B) : zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS45 Y A' X = zbThetaSnkEqXiFS47 Y A' X ≪≫ zbThetaSnkEqXiFS48 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct20_nat _ _))

def zbThetaSnkEqXiFS49 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (assocInv A' X Y) (whiskerLeftIso ((braid A' X ⊗ₘ 𝟙 Y)) (whiskerLeftIso (assoc X A' Y) (whiskerLeftIso ((𝟙 X ⊗ₘ braid A' Y)) (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))))))))

def zbThetaSnkEqXiFS50 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (headAct33 ((hexS A' Y X).symm : (𝟙 A' ⊗ₘ braid Y X) ≫ assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y) ≅ assocInv A' Y X ≫ braid (A' ⊗ Y) X ≫ assocInv X A' Y) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

theorem zbThetaSnkEqXiFM34 (Y A' X : B) : zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS47 Y A' X = zbThetaSnkEqXiFS49 Y A' X ≪≫ zbThetaSnkEqXiFS50 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct33_nat _ _)))

def zbThetaSnkEqXiFS51 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (assocInv A' X Y) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (braid A' (X ⊗ Y)) (whiskerLeftIso (assoc X Y A') (headAct20 (assocCounit X Y A' : assocInv X Y A' ≫ assoc X Y A' ≅ 𝟙 (X ⊗ (Y ⊗ A'))) (𝟙 (X ⊗ (Y ⊗ A')))))))))))

def zbThetaSnkEqXiFS52 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso ((braid Y A' ⊗ₘ 𝟙 X)) (whiskerLeftIso (assoc A' Y X) (whiskerLeftIso ((𝟙 A' ⊗ₘ braid Y X)) (whiskerLeftIso (assocInv A' X Y) (headAct33 (hexR A' X Y : assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≅ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (𝟙 (X ⊗ (Y ⊗ A'))))))))

theorem zbThetaSnkEqXiFM35 (Y A' X : B) : zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS49 Y A' X = zbThetaSnkEqXiFS51 Y A' X ≪≫ zbThetaSnkEqXiFS52 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct33_nat _ _)))))

theorem zbThetaSnkEqXiFM36 (Y A' X : B) : zbThetaSnkEqXiFS22 Y A' X ≪≫ zbThetaSnkEqXiFS51 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_zigzag_unit_counit (assocUnit X Y A') (assocCounit X Y A') (assocUnit_assocCounit_left X Y A') _)))))))

def zbThetaSnkEqXiFC11 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiFS40 Y A' X ≪≫ zbThetaSnkEqXiFS38 Y A' X ≪≫ zbThetaSnkEqXiFS36 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS52 Y A' X ≪≫ zbThetaSnkEqXiFS50 Y A' X ≪≫ zbThetaSnkEqXiFS48 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE37 (Y A' X : B) : zbThetaSnkEqXiFC10 Y A' X = zbThetaSnkEqXiFC11 Y A' X := by
  unfold zbThetaSnkEqXiFC10
  rw [headAct_trans_pair (zbThetaSnkEqXiFM30 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM31 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM32 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM33 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM34 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM35 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM36 Y A' X)]
  rfl

def zbThetaSnkEqXiFS53 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (headAct20 ((assocUnit A' X Y).symm : assoc A' X Y ≫ assocInv A' X Y ≅ 𝟙 ((A' ⊗ X) ⊗ Y)) (assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

theorem zbThetaSnkEqXiFM38 (Y A' X : B) : zbThetaSnkEqXiFS38 Y A' X = zbThetaSnkEqXiFS53 Y A' X :=
  congrArg (whiskerLeftIso _) (congrArg (whiskerLeftIso _) (congrArg (whiskerLeftIso _) (headAct_swap_counit_last (assocUnit A' X Y) (assocCounit A' X Y) (assocUnit_assocCounit_left A' X Y) _)))

def zbThetaSnkEqXiFS54 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (headAct33 (hexR A' X Y : assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≅ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (𝟙 (X ⊗ (Y ⊗ A'))))))))

def zbThetaSnkEqXiFS55 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct33 (hexR Y A' X : assoc Y A' X ≫ braid Y (A' ⊗ X) ≫ assoc A' X Y ≅ (braid Y A' ⊗ₘ 𝟙 X) ≫ assoc A' Y X ≫ (𝟙 A' ⊗ₘ braid Y X)) (assocInv A' X Y ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

theorem zbThetaSnkEqXiFM39 (Y A' X : B) : zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS52 Y A' X = zbThetaSnkEqXiFS54 Y A' X ≪≫ zbThetaSnkEqXiFS55 Y A' X :=
  headAct_wl_pair _ (headAct33_nat _ _)

def zbThetaSnkEqXiFS56 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (headAct33 (hexR A' X Y : assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≅ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiFS57 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (headAct02 (assocUnit A' X Y : 𝟙 ((A' ⊗ X) ⊗ Y) ≅ assoc A' X Y ≫ assocInv A' X Y) ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

theorem zbThetaSnkEqXiFM40 (Y A' X : B) : zbThetaSnkEqXiFS36 Y A' X ≪≫ zbThetaSnkEqXiFS54 Y A' X = zbThetaSnkEqXiFS56 Y A' X ≪≫ zbThetaSnkEqXiFS57 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct02_nat _ _)))

def zbThetaSnkEqXiFS58 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerLeftIso (assoc A' X Y) (whiskerLeftIso (assocInv A' X Y) (headAct33 (hexR A' X Y : assoc A' X Y ≫ braid A' (X ⊗ Y) ≫ assoc X Y A' ≅ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (𝟙 (X ⊗ (Y ⊗ A'))))))))

end BraidedMonoidalBicategory

end Cattrace
