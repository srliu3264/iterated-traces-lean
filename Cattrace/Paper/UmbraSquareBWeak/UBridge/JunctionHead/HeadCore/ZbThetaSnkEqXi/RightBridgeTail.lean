import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain

/-!
# `zbThetaSnkEqXi`, part e: the last three cells of the right side are steps 14–18 of the right chain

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

* `zbThetaSnkEqXiRouteT1 Y A' X` — the last three cells of the right side of `ZbThetaSnkEqXi Y A' X`, literally: the hexagon variant
  `hexRVar₁ A' X Y` behind `b_{Y,A'⊗X} ⊙ a_{A',X,Y}` and in front of `a_{X,Y,A'}`, then `η_{A',X,Y}⁻¹` whiskered, then `ε_{X,Y,A'}` whiskered, and the
  identity that ends the chain.
* `zbThetaSnkEqXiRouteK1 Y A' X` — steps 14 to 18 of the right chain composed (the steps are those of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain`).
* `zbThetaSnkEqXi_route_seg1 Y A' X : zbThetaSnkEqXiRouteT1 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiRouteK1 Y A' X ≪⊗≫ Iso.refl _` — the three
  cells are the five steps between coherence isomorphisms. `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridge` rewrites with
  it.

**Proof.** The hexagon variant `hexRVar₁` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), the operators `varSrcFirst`, `varSrcLast`
(`Cattrace.Bicategory.Monoidal.Struct`) and the head actions are unfolded, and one coherence call (`bicategory`, under `maxHeartbeats 4000000`) proves
the equation of 2-cells. Read off the definitions: steps 14–16 are `hexRVar₁ A' X Y`, steps 17 and 18 the two cells behind it. No fact of the classes
is used.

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

def zbThetaSnkEqXiRouteT1 (Y A' X : B) :=
  whiskerLeftIso (braid Y (A' ⊗ X) ≫ assoc A' X Y) (whiskerRightIso (hexRVar₁ A' X Y) (assoc X Y A')) ≪⊗≫
    whiskerLeftIso (braid Y (A' ⊗ X)) (whiskerRightIso (assocUnit A' X Y).symm ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A')) ≪⊗≫
    whiskerLeftIso (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (assocCounit X Y A') ≪⊗≫
    Iso.refl (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y))

def zbThetaSnkEqXiRouteK1 (Y A' X : B) :=
  zbThetaSnkEqXiRS14 Y A' X ≪≫ zbThetaSnkEqXiRS15 Y A' X ≪≫ zbThetaSnkEqXiRS16 Y A' X ≪≫ zbThetaSnkEqXiRS17 Y A' X ≪≫ zbThetaSnkEqXiRS18 Y A' X ≪≫ Iso.refl _

set_option maxHeartbeats 4000000 in
theorem zbThetaSnkEqXi_route_seg1 (Y A' X : B) :
    zbThetaSnkEqXiRouteT1 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiRouteK1 Y A' X ≪⊗≫ Iso.refl _ := by
  unfold zbThetaSnkEqXiRouteT1 zbThetaSnkEqXiRouteK1 zbThetaSnkEqXiRS14 zbThetaSnkEqXiRS15 zbThetaSnkEqXiRS16 zbThetaSnkEqXiRS17 zbThetaSnkEqXiRS18
  ext
  simp only [headAct02, headAct20, headAct33, hexRVar₁, varSrcFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
