import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridgeTail
import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain

/-!
# `zbThetaSnkEqXi`, part f: the right side is the right chain between coherence isomorphisms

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

* `zbThetaSnkEqXiRouteT0 Y A' X :` `a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})` — the right side of
  `ZbThetaSnkEqXi Y A' X` repeated cell for cell: an identity, `ε_{X,Y,A'}⁻¹` behind `a•_{Y,A',X} ⊙ b_{Y⊗A',X}`, the inverse three-block cell
  `(threeBlockXiIso X Y A')⁻¹ ▷ a_{X,Y,A'}`, then `zbThetaSnkEqXiRouteT1 Y A' X` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightBridgeTail`.
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi` identifies the two by `rfl`.)
* `zbThetaSnkEqXiRouteK0 Y A' X` — steps 1 to 13 of the right chain (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain`)
  followed by `zbThetaSnkEqXiRouteK1 Y A' X`.
* `zbThetaSnkEqXi_route_seg0 Y A' X : zbThetaSnkEqXiRouteT0 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiRouteK0 Y A' X ≪⊗≫ Iso.refl _`.
* `zbThetaSnkEqXi_route_bridge Y A' X : zbThetaSnkEqXiRouteT0 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiRC1 Y A' X ≪⊗≫ Iso.refl _` — THE RIGHT
  BRIDGE: the right side is the right chain between coherence isomorphisms.
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi` rewrites with it.

**Proof.** For `zbThetaSnkEqXi_route_seg0`: the tail is rewritten by `zbThetaSnkEqXi_route_seg1`, `zbThetaSnkEqXiRouteK1 Y A' X` is replaced
by a variable, the three-block cell `threeBlockXiIso` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`), the hexagon variant `hexRVar₁`
(`Cattrace.Bicategory.Monoidal.Weak.Braided`), the operators `varSrcFirst`, `varSrcLast` (`Cattrace.Bicategory.Monoidal.Struct`) and the head actions
are unfolded, and one coherence call (`bicategory`, under `maxHeartbeats 4000000`) proves the equation of 2-cells. For the bridge:
`zbThetaSnkEqXiRouteK0 Y A' X` is `zbThetaSnkEqXiRC1 Y A' X` by `rfl`. No fact of the classes is used.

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

def zbThetaSnkEqXiRouteT0 (Y A' X : B) :
    assocInv Y A' X ≫ braid (Y ⊗ A') X ≅
      braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv Y A' X ≫ braid (Y ⊗ A') X) (assocCounit X Y A').symm ≪⊗≫
    whiskerRightIso (threeBlockXiIso X Y A').symm (assoc X Y A') ≪⊗≫
    zbThetaSnkEqXiRouteT1 Y A' X

def zbThetaSnkEqXiRouteK0 (Y A' X : B) :=
  zbThetaSnkEqXiRS1 Y A' X ≪≫ zbThetaSnkEqXiRS2 Y A' X ≪≫ zbThetaSnkEqXiRS3 Y A' X ≪≫ zbThetaSnkEqXiRS4 Y A' X ≪≫ zbThetaSnkEqXiRS5 Y A' X ≪≫ zbThetaSnkEqXiRS6 Y A' X ≪≫ zbThetaSnkEqXiRS7 Y A' X ≪≫ zbThetaSnkEqXiRS8 Y A' X ≪≫ zbThetaSnkEqXiRS9 Y A' X ≪≫ zbThetaSnkEqXiRS10 Y A' X ≪≫ zbThetaSnkEqXiRS11 Y A' X ≪≫ zbThetaSnkEqXiRS12 Y A' X ≪≫ zbThetaSnkEqXiRS13 Y A' X ≪≫ zbThetaSnkEqXiRouteK1 Y A' X

set_option maxHeartbeats 4000000 in
theorem zbThetaSnkEqXi_route_seg0 (Y A' X : B) :
    zbThetaSnkEqXiRouteT0 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiRouteK0 Y A' X ≪⊗≫ Iso.refl _ := by
  unfold zbThetaSnkEqXiRouteT0 zbThetaSnkEqXiRouteK0 zbThetaSnkEqXiRS1 zbThetaSnkEqXiRS2 zbThetaSnkEqXiRS3 zbThetaSnkEqXiRS4 zbThetaSnkEqXiRS5 zbThetaSnkEqXiRS6 zbThetaSnkEqXiRS7 zbThetaSnkEqXiRS8 zbThetaSnkEqXiRS9 zbThetaSnkEqXiRS10 zbThetaSnkEqXiRS11 zbThetaSnkEqXiRS12 zbThetaSnkEqXiRS13
  rw [zbThetaSnkEqXi_route_seg1 Y A' X]
  generalize zbThetaSnkEqXiRouteK1 Y A' X = X
  ext
  simp only [headAct02, headAct20, headAct22, headAct33, threeBlockXiIso, hexRVar₁, varSrcFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp]
  bicategory

theorem zbThetaSnkEqXi_route_bridge (Y A' X : B) :
    zbThetaSnkEqXiRouteT0 Y A' X =
      (Iso.refl _ ≪⊗≫ zbThetaSnkEqXiRC1 Y A' X ≪⊗≫ Iso.refl _ :
        assocInv Y A' X ≫ braid (Y ⊗ A') X ≅
          braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) := by
  have h₁ : zbThetaSnkEqXiRouteK0 Y A' X = zbThetaSnkEqXiRC1 Y A' X := by
    unfold zbThetaSnkEqXiRouteK0 zbThetaSnkEqXiRouteK1 zbThetaSnkEqXiRC1
    rfl
  rw [zbThetaSnkEqXi_route_seg0 Y A' X, h₁]

end BraidedMonoidalBicategory

end Cattrace
