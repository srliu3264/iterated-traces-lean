import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain

/-!
# `zbThetaSnkEqXi`, part c: the pseudonaturality cell of the left side, read by Breen's axiom, is steps 8–18 of the left chain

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

* `zbThetaSnkEqXiPathT1 Y A' X` — the fourth and last cell of the body of `Cattrace.ZigzagBraided.zbThetaSnk Y A' X`, literally: `braidNat (𝟙 Y) (braid A' X)`, the
  pseudonaturality cell of the braiding at `(U_Y, b_{A',X})`, whiskered on the right by `a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`, followed by the identity that
  ends the body.
* `zbThetaSnkEqXiPathK1 Y A' X` — steps 8 to 18 of the left chain composed,
  `zbThetaSnkEqXiLS8 Y A' X ≪≫ … ≪≫ zbThetaSnkEqXiLS18 Y A' X ≪≫ Iso.refl _` (the steps are those of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain`).
* `zbThetaSnkEqXi_path_seg1 Y A' X : zbThetaSnkEqXiPathT1 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiPathK1 Y A' X ≪⊗≫ Iso.refl _` — the cell is
  the eleven steps between coherence isomorphisms. `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftBridge` rewrites with it.

**Proof.** The ONE braided fact of the proof of `zbThetaSnkEqXi` enters here: the landed
`braidNat_snd_eq_viaBreen Y A' X : braidNat (𝟙 Y) (braid A' X) = braidNatSndViaBreen Y A' X`
(`Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror`; it binds `BraidedMonoidalBicategoryWeak` and is Breen's axiom `breen` of that class
solved for this cell). Then `braidNatSndViaBreen`, `breenFramedIsoMirror` (same module), the hexagon variants `hexRVar₁`, `hexSVarLast`,
`hexSVarFirst` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), the operators `varSrcFirst`, `varSrcLast` (`Cattrace.Bicategory.Monoidal.Struct`) and
the head actions are unfolded, and one coherence call (`bicategory`, under `maxHeartbeats 4000000`) proves the equation of 2-cells. Read off these
definitions: steps 8–10 are `hexRVar₁ Y X A'`, steps 11 and 12 `(hexSVarLast Y A' X)⁻¹`, step 13 the first-slot cell `braidNat (braid Y A') (𝟙 X)`
inverted, steps 14 and 15 `hexSVarFirst A' Y X`, steps 16–18 `(hexRVar₁ Y A' X)⁻¹`.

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

def zbThetaSnkEqXiPathT1 (Y A' X : B) :=
  whiskerRightIso (braidNat (𝟙 Y) (braid A' X)) (assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) ≪⊗≫
    Iso.refl (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y))

def zbThetaSnkEqXiPathK1 (Y A' X : B) :=
  zbThetaSnkEqXiLS8 Y A' X ≪≫ zbThetaSnkEqXiLS9 Y A' X ≪≫ zbThetaSnkEqXiLS10 Y A' X ≪≫ zbThetaSnkEqXiLS11 Y A' X ≪≫ zbThetaSnkEqXiLS12 Y A' X ≪≫ zbThetaSnkEqXiLS13 Y A' X ≪≫ zbThetaSnkEqXiLS14 Y A' X ≪≫ zbThetaSnkEqXiLS15 Y A' X ≪≫ zbThetaSnkEqXiLS16 Y A' X ≪≫ zbThetaSnkEqXiLS17 Y A' X ≪≫ zbThetaSnkEqXiLS18 Y A' X ≪≫ Iso.refl _

set_option maxHeartbeats 4000000 in
theorem zbThetaSnkEqXi_path_seg1 (Y A' X : B) :
    zbThetaSnkEqXiPathT1 Y A' X = Iso.refl _ ≪⊗≫ zbThetaSnkEqXiPathK1 Y A' X ≪⊗≫ Iso.refl _ := by
  unfold zbThetaSnkEqXiPathT1 zbThetaSnkEqXiPathK1 zbThetaSnkEqXiLS8 zbThetaSnkEqXiLS9 zbThetaSnkEqXiLS10 zbThetaSnkEqXiLS11 zbThetaSnkEqXiLS12 zbThetaSnkEqXiLS13 zbThetaSnkEqXiLS14 zbThetaSnkEqXiLS15 zbThetaSnkEqXiLS16 zbThetaSnkEqXiLS17 zbThetaSnkEqXiLS18
  ext
  simp only [headAct02, headAct20, headAct22, headAct33, hexSVarLast, hexSVarFirst, hexRVar₁, breenFramedIsoMirror, braidNatSndViaBreen, varSrcFirst, varSrcLast, braidNat_snd_eq_viaBreen, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
