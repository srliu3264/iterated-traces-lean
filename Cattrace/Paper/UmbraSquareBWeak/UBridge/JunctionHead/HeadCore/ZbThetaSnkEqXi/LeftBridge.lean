import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridgeBreen
import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk

/-!
# `zbThetaSnkEqXi`, part d: the left side is the left chain between coherence isomorphisms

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

* `zbThetaSnkEqXiPathT0 Y A' X :` `a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})` — the body of
  `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` repeated cell for cell behind an identity: `hexSVarLast Y A' X`, the inverse of `Cattrace.ZigzagBraided.zbSyllepsisLeft X Y A'` whiskered on
  the left, `Cattrace.ZigzagBraided.zbHexRSnk Y X A'` whiskered on both sides, then `zbThetaSnkEqXiPathT1 Y A' X` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridgeBreen`.
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi` proves `Cattrace.ZigzagBraided.zbThetaSnk Y A' X = zbThetaSnkEqXiPathT0 Y A' X`.)
* `zbThetaSnkEqXiPathK0 Y A' X` — steps 1 to 7 of the left chain (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain`)
  followed by `zbThetaSnkEqXiPathK1 Y A' X`.
* `zbThetaSnkEqXi_path_seg0 Y A' X : zbThetaSnkEqXiPathT0 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiPathK0 Y A' X ≪⊗≫ Iso.refl _`.
* `zbThetaSnkEqXi_path_bridge Y A' X : zbThetaSnkEqXiPathT0 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiLC1 Y A' X ≪⊗≫ Iso.refl _` — THE LEFT
  BRIDGE: the left side is the left chain between coherence isomorphisms. `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`
  rewrites with it.

**Proof.** For `zbThetaSnkEqXi_path_seg0`: the tail is rewritten by `zbThetaSnkEqXi_path_seg1`, `zbThetaSnkEqXiPathK1 Y A' X` is replaced by
a variable, the hexagon variants `hexSVarLast`, `hexRVar₁` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), the cell `Cattrace.ZigzagBraided.zbHexRSnk`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`), the operators `varSrcFirst`, `varSrcLast` (`Cattrace.Bicategory.Monoidal.Struct`) and
the head actions are unfolded, `Cattrace.ZigzagBraided.zbSyllepsisLeft` is read by `zbThetaSnkEqXi_zbSyllepsisLeft`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain`), and one coherence call (`bicategory`, under `maxHeartbeats 4000000`)
proves the equation of 2-cells. For the bridge: `zbThetaSnkEqXiPathK0 Y A' X` is `zbThetaSnkEqXiLC1 Y A' X` by `rfl`. No fact of the classes is
used.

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

def zbThetaSnkEqXiPathT0 (Y A' X : B) :
    assocInv Y A' X ≫ braid (Y ⊗ A') X ≅
      braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) :=
  Iso.refl _ ≪⊗≫
    hexSVarLast Y A' X ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ braid A' X) ≫ assocInv Y X A' ≫ (braid Y X ⊗ₘ 𝟙 A') ≫ assoc X Y A') (Cattrace.ZigzagBraided.zbSyllepsisLeft X Y A').symm ≪⊗≫
    whiskerLeftIso (𝟙 Y ⊗ₘ braid A' X) (whiskerRightIso (Cattrace.ZigzagBraided.zbHexRSnk Y X A') (𝟙 X ⊗ₘ braid A' Y)) ≪⊗≫
    zbThetaSnkEqXiPathT1 Y A' X

def zbThetaSnkEqXiPathK0 (Y A' X : B) :=
  zbThetaSnkEqXiLS1 Y A' X ≪≫ zbThetaSnkEqXiLS2 Y A' X ≪≫ zbThetaSnkEqXiLS3 Y A' X ≪≫ zbThetaSnkEqXiLS4 Y A' X ≪≫ zbThetaSnkEqXiLS5 Y A' X ≪≫ zbThetaSnkEqXiLS6 Y A' X ≪≫ zbThetaSnkEqXiLS7 Y A' X ≪≫ zbThetaSnkEqXiPathK1 Y A' X

set_option maxHeartbeats 4000000 in
theorem zbThetaSnkEqXi_path_seg0 (Y A' X : B) :
    zbThetaSnkEqXiPathT0 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiPathK0 Y A' X ≪⊗≫ Iso.refl _ := by
  unfold zbThetaSnkEqXiPathT0 zbThetaSnkEqXiPathK0 zbThetaSnkEqXiLS1 zbThetaSnkEqXiLS2 zbThetaSnkEqXiLS3 zbThetaSnkEqXiLS4 zbThetaSnkEqXiLS5 zbThetaSnkEqXiLS6 zbThetaSnkEqXiLS7
  rw [zbThetaSnkEqXi_path_seg1 Y A' X]
  generalize zbThetaSnkEqXiPathK1 Y A' X = X
  ext
  simp only [headAct02, headAct20, headAct33, hexSVarLast, hexRVar₁, zbThetaSnkEqXi_zbSyllepsisLeft, Cattrace.ZigzagBraided.zbHexRSnk, varSrcFirst, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp]
  bicategory

theorem zbThetaSnkEqXi_path_bridge (Y A' X : B) :
    zbThetaSnkEqXiPathT0 Y A' X =
      (Iso.refl _ ≪⊗≫ zbThetaSnkEqXiLC1 Y A' X ≪⊗≫ Iso.refl _ :
        assocInv Y A' X ≫ braid (Y ⊗ A') X ≅
          braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) := by
  have h₁ : zbThetaSnkEqXiPathK0 Y A' X = zbThetaSnkEqXiLC1 Y A' X := by
    unfold zbThetaSnkEqXiPathK0 zbThetaSnkEqXiPathK1 zbThetaSnkEqXiLC1
    rfl
  rw [zbThetaSnkEqXi_path_seg0 Y A' X, h₁]

end BraidedMonoidalBicategory

end Cattrace
