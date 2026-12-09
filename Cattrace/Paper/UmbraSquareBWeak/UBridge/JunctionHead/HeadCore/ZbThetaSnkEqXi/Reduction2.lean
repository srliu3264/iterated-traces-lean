import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1
import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain

/-!
# `zbThetaSnkEqXi`, part h: the last eight cancellations — the left chain against the inverted right chain is the identity

Part module of the proof of `zbThetaSnkEqXi (Y A' X : B) : ZbThetaSnkEqXi Y A' X`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`, whose docstring describes the whole proof): for three 0-cells, the
2-isomorphism `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` (the LEFT side; `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) equals the composite of five cells
around the inverse three-block cell `(threeBlockXiIso X Y A')⁻¹` that the proposition `ZbThetaSnkEqXi Y A' X` writes out (the RIGHT side;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`). Both sides are 2-isomorphisms
`a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`. Proved by SHEAF G3 hand BN for G4, 2026-12-02; no `sorry`.

Notation: `a`, `a•` are the associator and its adjoint inverse (`assoc`, `assocInv`), with unit `η = assocUnit : 𝟙 ≅ a ⊙ a•` and counit
`ε = assocCounit : a• ⊙ a ≅ 𝟙`; `b` is the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell; `R = hexR` and `S = hexS` are the two
hexagons; `ν` is the syllepsis; `U_X` is the identity 1-cell of `X`; `⊙` is composition in diagrammatic order.

**This module** continues `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1` (steps, pair theorems, chains and events as
there):

* ten PAIR THEOREMS `zbThetaSnkEqXiFM<n> Y A' X` (n = 41, 42, 44, 46, 48, 50, 52, 53, 55, 57): 2 exchanges (`headAct20_nat`, `headAct22_nat` under
  `headAct_wl_pair`) and 8 inverse pairs (`headAct02_cancel`, `headAct02_cancel'`, `headAct20_cancel'`, `headAct22_cancel'`, `headAct33_cancel`,
  `headAct33_cancel'`, under `headAct_wl_pair_refl`); the steps that the exchanges produce are `zbThetaSnkEqXiFS59 Y A' X`,
  `zbThetaSnkEqXiFS60 Y A' X`, `zbThetaSnkEqXiFS61 Y A' X` and `zbThetaSnkEqXiFS58 Y A' X` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1`.
* the chains `zbThetaSnkEqXiFC12 Y A' X`, …, `zbThetaSnkEqXiFC19 Y A' X` — the last is the identity of `a•_{Y,A',X} ⊙ b_{Y⊗A',X} ⊙ 𝟙` — and
  eight EVENTS `zbThetaSnkEqXiFE43`, `zbThetaSnkEqXiFE45`, `zbThetaSnkEqXiFE47`, `zbThetaSnkEqXiFE49`, `zbThetaSnkEqXiFE51`,
  `zbThetaSnkEqXiFE54`, `zbThetaSnkEqXiFE56`, `zbThetaSnkEqXiFE58`: the equations
  `zbThetaSnkEqXiFC<k> Y A' X = zbThetaSnkEqXiFC<k+1> Y A' X` for k = 11, …, 18, each a run of exchanges (`headAct_trans_pair`) ended by the
  cancellation of an inverse pair (`headAct_trans_pair_refl`). The first begins with the triangle swap `zbThetaSnkEqXiFM38` and uses the exchanges
  `zbThetaSnkEqXiFM39`, `zbThetaSnkEqXiFM40` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1`.
* `zbThetaSnkEqXi_final_chain Y A' X : zbThetaSnkEqXiFC1 Y A' X = zbThetaSnkEqXiFC19 Y A' X` — the eighteen events of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1` and of this module composed: THE LEFT CHAIN FOLLOWED BY THE INVERTED
  RIGHT CHAIN IS THE IDENTITY. `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.ChainEq` uses it.

**Facts used.** The lemmas of `Cattrace.Bicategory.HeadAction` named above (stated for any bicategory); nothing of the classes.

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

def zbThetaSnkEqXiFS59 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (assoc Y A' X) (whiskerLeftIso (braid Y (A' ⊗ X)) (headAct20 ((assocUnit A' X Y).symm : assoc A' X Y ≫ assocInv A' X Y ≅ 𝟙 ((A' ⊗ X) ⊗ Y)) ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

theorem zbThetaSnkEqXiFM41 (Y A' X : B) : zbThetaSnkEqXiFS53 Y A' X ≪≫ zbThetaSnkEqXiFS56 Y A' X = zbThetaSnkEqXiFS58 Y A' X ≪≫ zbThetaSnkEqXiFS59 Y A' X :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct20_nat _ _)))

theorem zbThetaSnkEqXiFM42 (Y A' X : B) : zbThetaSnkEqXiFS40 Y A' X ≪≫ zbThetaSnkEqXiFS58 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel' _ _)))))

def zbThetaSnkEqXiFC12 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiFS59 Y A' X ≪≫ zbThetaSnkEqXiFS57 Y A' X ≪≫ zbThetaSnkEqXiFS55 Y A' X ≪≫ zbThetaSnkEqXiFS50 Y A' X ≪≫ zbThetaSnkEqXiFS48 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE43 (Y A' X : B) : zbThetaSnkEqXiFC11 Y A' X = zbThetaSnkEqXiFC12 Y A' X := by
  unfold zbThetaSnkEqXiFC11
  rw [zbThetaSnkEqXiFM38 Y A' X]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM39 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM40 Y A' X)]
  rw [headAct_trans_pair (zbThetaSnkEqXiFM41 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM42 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM44 (Y A' X : B) : zbThetaSnkEqXiFS59 Y A' X ≪≫ zbThetaSnkEqXiFS57 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel' _ _)))

def zbThetaSnkEqXiFC13 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiFS55 Y A' X ≪≫ zbThetaSnkEqXiFS50 Y A' X ≪≫ zbThetaSnkEqXiFS48 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE45 (Y A' X : B) : zbThetaSnkEqXiFC12 Y A' X = zbThetaSnkEqXiFC13 Y A' X := by
  unfold zbThetaSnkEqXiFC12
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM44 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM46 (Y A' X : B) : zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiFS55 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct33_cancel' _ _)

def zbThetaSnkEqXiFC14 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiFS50 Y A' X ≪≫ zbThetaSnkEqXiFS48 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE47 (Y A' X : B) : zbThetaSnkEqXiFC13 Y A' X = zbThetaSnkEqXiFC14 Y A' X := by
  unfold zbThetaSnkEqXiFC13
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM46 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM48 (Y A' X : B) : zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiFS50 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel _ _)))

def zbThetaSnkEqXiFC15 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiFS48 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE49 (Y A' X : B) : zbThetaSnkEqXiFC14 Y A' X = zbThetaSnkEqXiFC15 Y A' X := by
  unfold zbThetaSnkEqXiFC14
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM48 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM50 (Y A' X : B) : zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiFS48 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _))

def zbThetaSnkEqXiFC16 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE51 (Y A' X : B) : zbThetaSnkEqXiFC15 Y A' X = zbThetaSnkEqXiFC16 Y A' X := by
  unfold zbThetaSnkEqXiFC15
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM50 Y A' X)]
  rfl

def zbThetaSnkEqXiFS60 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (whiskerLeftIso (braid (Y ⊗ A') X) (whiskerLeftIso ((𝟙 X ⊗ₘ braid Y A')) (headAct20 (assocCounit X A' Y : assocInv X A' Y ≫ assoc X A' Y ≅ 𝟙 (X ⊗ (A' ⊗ Y))) ((𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))))

def zbThetaSnkEqXiFS61 (Y A' X : B) :=
  whiskerLeftIso (assocInv Y A' X) (headAct22 ((braidNat (braid Y A') (𝟙 X)).symm : braid (Y ⊗ A') X ≫ (𝟙 X ⊗ₘ braid Y A') ≅ (braid Y A' ⊗ₘ 𝟙 X) ≫ braid (A' ⊗ Y) X) ((𝟙 X ⊗ₘ braid A' Y) ≫ 𝟙 (X ⊗ (Y ⊗ A'))))

theorem zbThetaSnkEqXiFM52 (Y A' X : B) : zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiFS46 Y A' X = zbThetaSnkEqXiFS60 Y A' X ≪≫ zbThetaSnkEqXiFS61 Y A' X :=
  headAct_wl_pair _ (headAct22_nat _ _)

theorem zbThetaSnkEqXiFM53 (Y A' X : B) : zbThetaSnkEqXiFS28 Y A' X ≪≫ zbThetaSnkEqXiFS60 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _)))

def zbThetaSnkEqXiFC17 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS61 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE54 (Y A' X : B) : zbThetaSnkEqXiFC16 Y A' X = zbThetaSnkEqXiFC17 Y A' X := by
  unfold zbThetaSnkEqXiFC16
  rw [headAct_trans_pair (zbThetaSnkEqXiFM52 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM53 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM55 (Y A' X : B) : zbThetaSnkEqXiFS61 Y A' X ≪≫ zbThetaSnkEqXiFS44 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct22_cancel' _ _)

def zbThetaSnkEqXiFC18 (Y A' X : B) :=
  zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiFE56 (Y A' X : B) : zbThetaSnkEqXiFC17 Y A' X = zbThetaSnkEqXiFC18 Y A' X := by
  unfold zbThetaSnkEqXiFC17
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM55 Y A' X)]
  rfl

theorem zbThetaSnkEqXiFM57 (Y A' X : B) : zbThetaSnkEqXiFS30 Y A' X ≪≫ zbThetaSnkEqXiFS42 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _))

def zbThetaSnkEqXiFC19 (Y A' X : B) :=
  Iso.refl (assocInv Y A' X ≫ braid (Y ⊗ A') X ≫ 𝟙 (X ⊗ (Y ⊗ A')))

theorem zbThetaSnkEqXiFE58 (Y A' X : B) : zbThetaSnkEqXiFC18 Y A' X = zbThetaSnkEqXiFC19 Y A' X := by
  unfold zbThetaSnkEqXiFC18
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiFM57 Y A' X)]
  rfl

theorem zbThetaSnkEqXi_final_chain (Y A' X : B) : zbThetaSnkEqXiFC1 Y A' X = zbThetaSnkEqXiFC19 Y A' X := by
  rw [zbThetaSnkEqXiFE2 Y A' X, zbThetaSnkEqXiFE4 Y A' X, zbThetaSnkEqXiFE6 Y A' X, zbThetaSnkEqXiFE9 Y A' X, zbThetaSnkEqXiFE12 Y A' X, zbThetaSnkEqXiFE16 Y A' X, zbThetaSnkEqXiFE20 Y A' X, zbThetaSnkEqXiFE24 Y A' X, zbThetaSnkEqXiFE29 Y A' X, zbThetaSnkEqXiFE37 Y A' X, zbThetaSnkEqXiFE43 Y A' X, zbThetaSnkEqXiFE45 Y A' X, zbThetaSnkEqXiFE47 Y A' X, zbThetaSnkEqXiFE49 Y A' X, zbThetaSnkEqXiFE51 Y A' X, zbThetaSnkEqXiFE54 Y A' X, zbThetaSnkEqXiFE56 Y A' X, zbThetaSnkEqXiFE58 Y A' X]

end BraidedMonoidalBicategory

end Cattrace
