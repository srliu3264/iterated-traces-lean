import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# Cells of the partial openings `ω°` of the three-block necklace (upper side, on the mirror functor)

DAG node `def_shadow_three_block_necklace_upper`, paragraph PARTIAL OPENINGS: the building blocks of
`ω°^{top}_j : Ψ°^{top}_j ⇒ Φ°_3^{[j]}` and `ω°^{bot}_j : Ψ°^{bot}_j ⇒ Φ°_3^{[j]}`, which
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper` glues: the lower module
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` read through the mirror dictionary of
`def_shadow_functor_either_side` (every tensor product reversed, `a ↔ a⁻¹` at reversed arguments, `L ↔ R`,
`λ ↔ ρ`, `b_{X,Y} ↔ b_{Y,X}`, each pseudonaturality 2-cell replaced by that of its mirror), declaration by
declaration and cell by cell. As there, the cells are stated once, for a block `M ⊙ (T_Y ⊙ N)` with `M : X → Y`,
`N : Y → Z` (the output 0-cell `Z` free) and a passive strand `X'`, so that both `ω°^{top}` and `ω°^{bot}` are
instances. Upper data: `C'_X : I → X' ⊗ X`, `E'_X : X ⊗ X' → I`,
`T_X = R•_X ⊙ (U_X ⊗ C'_X) ⊙ a•_{X,X',X} ⊙ (E'_X ⊗ U_X) ⊙ L_X`.

* `innerOpenMirror dX dY M N` ((w1°)-(w3°)): `C'_X ⊙ (1 ⊗ (M ⊙ (T_Y ⊙ N))) ≅ R•_I ⊙ (C'_X ⊗ C'_Y) ⊙ ((1_X ⊗ M) ⊗
  (1_Y ⊗ N)) ⊙ a_{X',Y,Y'⊗Z} ⊙ (1 ⊗ f°)` with `f° = blockCloseMirror dY Z = a•_{Y,Y',Z} ⊙ (E'_Y ⊗ U_Z) ⊙ L_Z`: the
  cells (k1°)-(k13°) of `ShadowRearrangementUpper` (`k2Mirror`, `k3Mirror`, `runitInvTensor`, `k5Mirror`,
  `k6Mirror`, `blockUnitMerge`, `k8Mirror` verbatim; `w1Mirror`, `w9Mirror`-`w12Mirror` restated with the output
  0-cell `Z`), then `tensorLeftComp₃` merging the three closing factors. Mirror of `innerOpen`.
* `closeOpenMirror dZ dY` ((w4°) at the evaluations): `(f° ⊗ U_{Z'}) ⊙ E'_Z ≅ a_{Y,Y'⊗Z,Z'} ⊙ (U_Y ⊗ a_{Y',Z,Z'}) ⊙
  a•_{Y,Y',Z⊗Z'} ⊙ (E'_Y ⊗ E'_Z) ⊙ R_I`: the cells (k14b°)-(k20°) of `ShadowRearrangementUpper`
  (`pentagonInvPairMirror`, `k16Mirror`, `leftTwoUnitorAssocInv`, `k18Mirror`, `blockUnitMerge`,
  `unitorsAgreeIso`). Mirror of `closeOpen`.
* `strandShiftSecondMirror f`, `strandShiftFirstMirror f` ((w4°) at the braiding, (w5°)): the pseudonaturality of
  the mirrored two-block cyclic shift `P^{mir}` (`cyclicShiftMirror`) in the strand of its second, resp. first,
  block (`assocNat`, `braidNat`, `assocInvNat`, `blockInterchange`, the unit constraints). Mirrors of
  `strandShiftSecond`, `strandShiftFirst`.
* The tensorator cells `compTensorLeftId`, `tensorIdCompLeft`, `compTensorRightId`, `tensorIdCompRight` of the
  lower module are side-free and are imported, not restated: the mirror dictionary exchanges
  `compTensorLeftId ↔ compTensorRightId` and `tensorIdCompLeft ↔ tensorIdCompRight`.

Conventions as in `ShadowThreeBlockNecklaceUpper`; `≪⊗≫` inserts the associators and unitors of `B` for `⊙`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section InnerOpen

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {X Y Z : B}
  (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z)

/-- The mirrored closing word `f° = a•_{Y,Y',Z} ⊙ (E'_Y ⊗ U_Z) ⊙ L_Z : Y ⊗ (Y' ⊗ Z) → Z` of an opened block: what
remains of `T_Y` after `C'_Y` has moved to the front (the factor the node's (w3°), (w4°) carry to the end).
Mirror of `blockClose dY Z = a_{Z,Y',Y} ⊙ (U_Z ⊗ E'_Y) ⊙ R_Z`. -/
abbrev blockCloseMirror (dY : ShadowDatum .upper Y) (Z : B) : Y ⊗ (dY.dual ⊗ Z) ⟶ Z :=
  assocInv Y dY.dual Z ≫ (dY.ev ⊗ₘ 𝟙 Z) ≫ lunit Z

/-- (w1°), the upper module's (k1°) with the output 0-cell `Z`: the tensorators splitting
`1 ⊗ (M ⊙ T_Y ⊙ N)` into the seven whiskered factors. Mirror of `w1`. -/
def w1Mirror :
    𝟙 dX.dual ⊗ₘ (M ≫ (dY.T ≫ N)) ≅
      (𝟙 dX.dual ⊗ₘ M) ≫ (𝟙 dX.dual ⊗ₘ runitInv Y) ≫ (𝟙 dX.dual ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ≫
        (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫
        (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N) :=
  ((tensorLeftComp dX.dual M (dY.T ≫ N)).symm ≪≫
    whiskerLeftIso (𝟙 dX.dual ⊗ₘ M)
      ((tensorLeftComp dX.dual dY.T N).symm ≪≫
        whiskerRightIso
          ((tensorLeftComp dX.dual (runitInv Y)
              ((𝟙 Y ⊗ₘ dY.coev) ≫ (assocInv Y dY.dual Y ≫ ((dY.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)))).symm ≪≫
            whiskerLeftIso (𝟙 dX.dual ⊗ₘ runitInv Y)
              ((tensorLeftComp dX.dual (𝟙 Y ⊗ₘ dY.coev)
                  (assocInv Y dY.dual Y ≫ ((dY.ev ⊗ₘ 𝟙 Y) ≫ lunit Y))).symm ≪≫
                whiskerLeftIso (𝟙 dX.dual ⊗ₘ (𝟙 Y ⊗ₘ dY.coev))
                  ((tensorLeftComp dX.dual (assocInv Y dY.dual Y) ((dY.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)).symm ≪≫
                    whiskerLeftIso (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y)
                      (tensorLeftComp dX.dual (dY.ev ⊗ₘ 𝟙 Y) (lunit Y)).symm)))
          (𝟙 dX.dual ⊗ₘ N))) ≪⊗≫
    Iso.refl _

/-- (w3°), the upper module's (k9°) with the output 0-cell `Z`: `(1 ⊗ L_Y) ⊙ (1 ⊗ N) ≅ (1 ⊗ (U_I ⊗ N)) ⊙ (1 ⊗ L_Z)`,
the naturality of `L` at `N` under `1 ⊗ −`. Mirror of `w9`. -/
def w9Mirror :
    (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N) ≅
      (𝟙 dX.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ (𝟙 dX.dual ⊗ₘ lunit Z) :=
  tensorLeftComp dX.dual _ _ ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dX.dual)) (lunitNat N).symm) ≪≫
    (tensorLeftComp dX.dual _ _).symm

/-- (w3°), the upper module's (k10°) with `Z`: `(1 ⊗ (E'_Y ⊗ U_Y)) ⊙ (1 ⊗ (U_I ⊗ N)) ≅ (1 ⊗ (U_{Y⊗Y'} ⊗ N)) ⊙
(1 ⊗ (E'_Y ⊗ U_Z))`, the interchange of the blocks `E'_Y` and `N` under `1 ⊗ −`. Mirror of `w10`
(`(blockInterchange E'_Y N).symm` mirrors `blockInterchange N E'_Y`). -/
def w10Mirror :
    (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 dX.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≅
      (𝟙 dX.dual ⊗ₘ (𝟙 (Y ⊗ dY.dual) ⊗ₘ N)) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) :=
  tensorLeftComp dX.dual _ _ ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dX.dual)) (blockInterchange dY.ev N).symm) ≪≫
    (tensorLeftComp dX.dual _ _).symm

/-- (w3°), the upper module's (k11°) with `Z`: `(1 ⊗ a•_{Y,Y',Y}) ⊙ (1 ⊗ (U_{Y⊗Y'} ⊗ N)) ≅ (1 ⊗ (U_Y ⊗ (U_{Y'} ⊗ N))) ⊙
(1 ⊗ a•_{Y,Y',Z})`: the unit constraint and the naturality of `a•` at `(U_Y, U_{Y'}, N)`, under `1 ⊗ −`.
Mirror of `w11`. -/
def w11Mirror :
    (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 dX.dual ⊗ₘ (𝟙 (Y ⊗ dY.dual) ⊗ₘ N)) ≅
      (𝟙 dX.dual ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 dY.dual ⊗ₘ N))) ≫ (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Z) :=
  tensorLeftComp dX.dual _ _ ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod (Iso.refl (𝟙 dX.dual))
        (whiskerLeftIso _ (tensorIdLeft Y dY.dual N).symm ≪≫ (assocInvNat (𝟙 Y) (𝟙 dY.dual) N).symm)) ≪≫
    (tensorLeftComp dX.dual _ _).symm

/-- (w5°-ii), the upper module's (k12°) with `Z`: `a_{X',Y,Y'⊗Y} ⊙ (U_{X'} ⊗ (U_Y ⊗ (U_{Y'} ⊗ N))) ≅
(U_{X'⊗Y} ⊗ (U_{Y'} ⊗ N)) ⊙ a_{X',Y,Y'⊗Z}`, the naturality of `a` at `(U_{X'}, U_Y, U_{Y'} ⊗ N)` and the unit
constraint. Mirror of `w12`. -/
def w12Mirror :
    assoc dX.dual Y (dY.dual ⊗ Y) ≫ (𝟙 dX.dual ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 dY.dual ⊗ₘ N))) ≅
      (𝟙 (dX.dual ⊗ Y) ⊗ₘ (𝟙 dY.dual ⊗ₘ N)) ≫ assoc dX.dual Y (dY.dual ⊗ Z) :=
  (assocNat (𝟙 dX.dual) (𝟙 Y) (𝟙 dY.dual ⊗ₘ N)).symm ≪≫
    whiskerRightIso (tensorIdLeft dX.dual Y (𝟙 dY.dual ⊗ₘ N)) _

/-- The mirrored inner opening ((w1°)-(w3°) of the node): `C'_X ⊙ (1 ⊗ (M ⊙ (T_Y ⊙ N))) ≅ R•_I ⊙ (C'_X ⊗ C'_Y) ⊙
((1_X ⊗ M) ⊗ (1_Y ⊗ N)) ⊙ a_{X',Y,Y'⊗Z} ⊙ (1 ⊗ f°)`, `f° = blockCloseMirror dY Z`: the pair `Y` inside the block
`M ⊙ T_Y ⊙ N : X → Z` is opened and its coevaluation `C'_Y` brought to the front beside `C'_X`, by the cells
(k1°)-(k13°) of the upper module in their order (`w1Mirror`, `k2Mirror`, `k3Mirror`, `runitInvTensor`, `k5Mirror`,
`k6Mirror`, `blockUnitMerge`, `k8Mirror`, `w9Mirror`, `w10Mirror`, `w11Mirror`, `w12Mirror`, `blockUnitMerge`),
then `tensorLeftComp₃` merging the three closing factors. Mirror of `innerOpen`, cell by cell. -/
def innerOpenMirror :
    dX.coev ≫ (𝟙 dX.dual ⊗ₘ (M ≫ (dY.T ≫ N))) ≅
      runitInv (unitObj B) ≫ (dX.coev ⊗ₘ dY.coev) ≫ ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ (𝟙 dY.dual ⊗ₘ N)) ≫
        assoc dX.dual Y (dY.dual ⊗ Z) ≫ (𝟙 dX.dual ⊗ₘ blockCloseMirror dY Z) :=
  whiskerLeftIso dX.coev (w1Mirror dX dY M N) ≪⊗≫
    whiskerLeftIso dX.coev (whiskerRightIso (k2Mirror dX M)
      ((𝟙 dX.dual ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ≫ (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫
        (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N))) ≪⊗≫
    whiskerLeftIso dX.coev (whiskerLeftIso (𝟙 dX.dual ⊗ₘ runitInv X) (whiskerRightIso (k3Mirror dX dY M)
      ((𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫
        (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N)))) ≪⊗≫
    whiskerLeftIso dX.coev (whiskerRightIso (runitInvTensor dX.dual X)
      ((𝟙 dX.dual ⊗ₘ (𝟙 X ⊗ₘ dY.coev)) ≫ (𝟙 dX.dual ⊗ₘ (M ⊗ₘ 𝟙 (dY.dual ⊗ Y))) ≫
        (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫
        (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N))) ≪⊗≫
    whiskerRightIso (k5Mirror dX)
      (assoc dX.dual X (unitObj B) ≫ (𝟙 dX.dual ⊗ₘ (𝟙 X ⊗ₘ dY.coev)) ≫
        (𝟙 dX.dual ⊗ₘ (M ⊗ₘ 𝟙 (dY.dual ⊗ Y))) ≫ (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫
        (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (k6Mirror dX dY)
        ((𝟙 dX.dual ⊗ₘ (M ⊗ₘ 𝟙 (dY.dual ⊗ Y))) ≫ (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫
          (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dX.coev dY.coev)
      (assoc dX.dual X (dY.dual ⊗ Y) ≫ (𝟙 dX.dual ⊗ₘ (M ⊗ₘ 𝟙 (dY.dual ⊗ Y))) ≫
        (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫
        (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev)
      (whiskerRightIso (k8Mirror dX dY M)
        ((𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫
          (𝟙 dX.dual ⊗ₘ lunit Y) ≫ (𝟙 dX.dual ⊗ₘ N)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev)
      (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y))
        (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Y))
          (whiskerLeftIso (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y)
            (whiskerLeftIso (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) (w9Mirror dX N)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev)
      (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y))
        (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Y))
          (whiskerLeftIso (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Y)
            (whiskerRightIso (w10Mirror dX dY N) (𝟙 dX.dual ⊗ₘ lunit Z)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev)
      (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y))
        (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Y))
          (whiskerRightIso (w11Mirror dX dY N)
            ((𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫ (𝟙 dX.dual ⊗ₘ lunit Z)))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev)
      (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ 𝟙 (dY.dual ⊗ Y))
        (whiskerRightIso (w12Mirror dX dY N)
          ((𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Z) ≫ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫
            (𝟙 dX.dual ⊗ₘ lunit Z))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev)
      (whiskerRightIso (blockUnitMerge (𝟙 dX.dual ⊗ₘ M) (𝟙 dY.dual ⊗ₘ N))
        (assoc dX.dual Y (dY.dual ⊗ Z) ≫ (𝟙 dX.dual ⊗ₘ assocInv Y dY.dual Z) ≫
          (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫ (𝟙 dX.dual ⊗ₘ lunit Z)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dX.coev ⊗ₘ dY.coev)
      (whiskerLeftIso ((𝟙 dX.dual ⊗ₘ M) ⊗ₘ (𝟙 dY.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dX.dual Y (dY.dual ⊗ Z))
          (tensorLeftComp₃ dX.dual (assocInv Y dY.dual Z) (dY.ev ⊗ₘ 𝟙 Z) (lunit Z))))) ≪⊗≫
    Iso.refl _

end InnerOpen

section CloseOpen

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {Y Z : B}
  (dZ : ShadowDatum .upper Z) (dY : ShadowDatum .upper Y)

/-- The mirrored closing of an opened block at the evaluations ((w4°) of the node, the cells (k14b°)-(k20°) of the
upper module): `(f° ⊗ U_{Z'}) ⊙ E'_Z ≅ a_{Y,Y'⊗Z,Z'} ⊙ (U_Y ⊗ a_{Y',Z,Z'}) ⊙ a•_{Y,Y',Z⊗Z'} ⊙ (E'_Y ⊗ E'_Z) ⊙ R_I` for
`f° = blockCloseMirror dY Z`: split `f° ⊗ U_{Z'}` (`tensorRightComp₃`), the pentagonator
(`pentagonInvPairMirror Y Y' Z Z'`), the naturality of `a•` at `(E'_Y, U_Z, U_{Z'})` (`k16Mirror`), Stay's
`λ_{Z,Z'}` (`leftTwoUnitorAssocInv`), the naturality of `L` at `E'_Z` (`k18Mirror`), `blockUnitMerge`, `υ_I`
(`unitorsAgreeIso`). Mirror of `closeOpen`, cell by cell. -/
def closeOpenMirror :
    (blockCloseMirror dY Z ⊗ₘ 𝟙 dZ.dual) ≫ dZ.ev ≅
      assoc Y (dY.dual ⊗ Z) dZ.dual ≫ (𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual) ≫
        assocInv Y dY.dual (Z ⊗ dZ.dual) ≫ (dY.ev ⊗ₘ dZ.ev) ≫ runit (unitObj B) :=
  whiskerRightIso (tensorRightComp₃ (assocInv Y dY.dual Z) (dY.ev ⊗ₘ 𝟙 Z) (lunit Z) dZ.dual).symm dZ.ev ≪⊗≫
    whiskerRightIso (pentagonInvPairMirror Y dY.dual Z dZ.dual)
      (((dY.ev ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 dZ.dual) ≫ (lunit Z ⊗ₘ 𝟙 dZ.dual) ≫ dZ.ev) ≪⊗≫
    whiskerLeftIso (assoc Y (dY.dual ⊗ Z) dZ.dual)
      (whiskerLeftIso (𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual)
        (whiskerLeftIso (assocInv Y dY.dual (Z ⊗ dZ.dual))
          (whiskerRightIso (k16Mirror dZ dY) ((lunit Z ⊗ₘ 𝟙 dZ.dual) ≫ dZ.ev)))) ≪⊗≫
    whiskerLeftIso (assoc Y (dY.dual ⊗ Z) dZ.dual)
      (whiskerLeftIso (𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual)
        (whiskerLeftIso (assocInv Y dY.dual (Z ⊗ dZ.dual))
          (whiskerLeftIso (dY.ev ⊗ₘ 𝟙 (Z ⊗ dZ.dual))
            (whiskerRightIso (leftTwoUnitorAssocInv Z dZ.dual) dZ.ev)))) ≪⊗≫
    whiskerLeftIso (assoc Y (dY.dual ⊗ Z) dZ.dual)
      (whiskerLeftIso (𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual)
        (whiskerLeftIso (assocInv Y dY.dual (Z ⊗ dZ.dual))
          (whiskerLeftIso (dY.ev ⊗ₘ 𝟙 (Z ⊗ dZ.dual)) (k18Mirror dZ)))) ≪⊗≫
    whiskerLeftIso (assoc Y (dY.dual ⊗ Z) dZ.dual)
      (whiskerLeftIso (𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual)
        (whiskerLeftIso (assocInv Y dY.dual (Z ⊗ dZ.dual))
          (whiskerRightIso (blockUnitMerge dY.ev dZ.ev) (lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (assoc Y (dY.dual ⊗ Z) dZ.dual)
      (whiskerLeftIso (𝟙 Y ⊗ₘ assoc dY.dual Z dZ.dual)
        (whiskerLeftIso (assocInv Y dY.dual (Z ⊗ dZ.dual))
          (whiskerLeftIso (dY.ev ⊗ₘ dZ.ev) unitorsAgreeIso))) ≪⊗≫
    Iso.refl _

end CloseOpen

section StrandShift

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The pseudonaturality of the mirrored two-block cyclic shift in the strand of its second block ((w4°), (w5°) of
the node for `ω°^{top}`): for `f : Z → Y`, `((U_{X'} ⊗ f) ⊗ U_{Y'⊗X}) ⊙ P^{mir}_{X,Y} ≅ P^{mir(Y')}_{X,Z} ⊙
((f ⊗ U_{Y'}) ⊗ U_{X⊗X'})`, where `P^{mir(Y')}_{X,Z} = cyclicShiftMirror X X' Z Y'` is the shift with the strand `Y`
replaced by `Z`. The five factors of `P^{mir}` are crossed by `assocNat`, `braidNat`, `assocNat`,
`blockInterchange`, `assocInvNat`, with the unit constraints `tensorIdRight`. Mirror of `strandShiftSecond`. -/
def strandShiftSecondMirror (X X' Y Y' Z : B) (f : Z ⟶ Y) :
    ((𝟙 X' ⊗ₘ f) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ cyclicShiftMirror X X' Y Y' ≅
      cyclicShiftMirror X X' Z Y' ≫ ((f ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 X') f (𝟙 (Y' ⊗ X)))
      (braid X' (Y ⊗ (Y' ⊗ X)) ≫ assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫
        assocInv Y Y' (X ⊗ X')) ≪⊗≫
    whiskerLeftIso (assoc X' Z (Y' ⊗ X))
      (whiskerRightIso (braidNat (𝟙 X') (f ⊗ₘ 𝟙 (Y' ⊗ X)))
        (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≪⊗≫
    whiskerLeftIso (assoc X' Z (Y' ⊗ X))
      (whiskerLeftIso (braid X' (Z ⊗ (Y' ⊗ X)))
        (whiskerRightIso
          (assocNat f (𝟙 (Y' ⊗ X)) (𝟙 X') ≪≫
            whiskerLeftIso (assoc Z (Y' ⊗ X) X') (tensorIdRight f (Y' ⊗ X) X'))
          ((𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X')))) ≪⊗≫
    whiskerLeftIso (assoc X' Z (Y' ⊗ X))
      (whiskerLeftIso (braid X' (Z ⊗ (Y' ⊗ X)))
        (whiskerLeftIso (assoc Z (Y' ⊗ X) X')
          (whiskerRightIso (blockInterchange f (assoc Y' X X')).symm (assocInv Y Y' (X ⊗ X'))))) ≪⊗≫
    whiskerLeftIso (assoc X' Z (Y' ⊗ X))
      (whiskerLeftIso (braid X' (Z ⊗ (Y' ⊗ X)))
        (whiskerLeftIso (assoc Z (Y' ⊗ X) X')
          (whiskerLeftIso (𝟙 Z ⊗ₘ assoc Y' X X')
            (whiskerRightIso (tensorIdRight f Y' (X ⊗ X')).symm (assocInv Y Y' (X ⊗ X')) ≪≫
              assocInvNat f (𝟙 Y') (𝟙 (X ⊗ X')))))) ≪⊗≫
    Iso.refl _

/-- The pseudonaturality of the mirrored two-block cyclic shift in the strand of its first block ((w4°), (w5°) of
the node for `ω°^{bot}`): for `f : Z → X`, `(U_{X'⊗Y} ⊗ (U_{Y'} ⊗ f)) ⊙ P^{mir}_{X,Y} ≅ P^{mir(X')}_{Z,Y} ⊙
(U_{Y⊗Y'} ⊗ (f ⊗ U_{X'}))`, where `P^{mir(X')}_{Z,Y} = cyclicShiftMirror Z X' Y Y'` is the shift with the strand `X`
replaced by `Z`. The five factors of `P^{mir}` are crossed by `assocNat`, `braidNat`, `assocNat`, `assocNat` under
`U_Y ⊗ −`, `assocInvNat`, with the unit constraints `tensorIdLeft`. Mirror of `strandShiftFirst`. -/
def strandShiftFirstMirror (X X' Y Y' Z : B) (f : Z ⟶ X) :
    (𝟙 (X' ⊗ Y) ⊗ₘ (𝟙 Y' ⊗ₘ f)) ≫ cyclicShiftMirror X X' Y Y' ≅
      cyclicShiftMirror Z X' Y Y' ≫ (𝟙 (Y ⊗ Y') ⊗ₘ (f ⊗ₘ 𝟙 X')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorIdLeft X' Y (𝟙 Y' ⊗ₘ f)).symm (assoc X' Y (Y' ⊗ X)) ≪≫
        assocNat (𝟙 X') (𝟙 Y) (𝟙 Y' ⊗ₘ f))
      (braid X' (Y ⊗ (Y' ⊗ X)) ≫ assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫
        assocInv Y Y' (X ⊗ X')) ≪⊗≫
    whiskerLeftIso (assoc X' Y (Y' ⊗ Z))
      (whiskerRightIso (braidNat (𝟙 X') (𝟙 Y ⊗ₘ (𝟙 Y' ⊗ₘ f)))
        (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ≪⊗≫
    whiskerLeftIso (assoc X' Y (Y' ⊗ Z))
      (whiskerLeftIso (braid X' (Y ⊗ (Y' ⊗ Z)))
        (whiskerRightIso (assocNat (𝟙 Y) (𝟙 Y' ⊗ₘ f) (𝟙 X'))
          ((𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X')))) ≪⊗≫
    whiskerLeftIso (assoc X' Y (Y' ⊗ Z))
      (whiskerLeftIso (braid X' (Y ⊗ (Y' ⊗ Z)))
        (whiskerLeftIso (assoc Y (Y' ⊗ Z) X')
          (whiskerRightIso
            (tensorLeftComp Y _ _ ≪≫
              (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (assocNat (𝟙 Y') f (𝟙 X'))) ≪≫
              (tensorLeftComp Y _ _).symm)
            (assocInv Y Y' (X ⊗ X'))))) ≪⊗≫
    whiskerLeftIso (assoc X' Y (Y' ⊗ Z))
      (whiskerLeftIso (braid X' (Y ⊗ (Y' ⊗ Z)))
        (whiskerLeftIso (assoc Y (Y' ⊗ Z) X')
          (whiskerLeftIso (𝟙 Y ⊗ₘ assoc Y' Z X')
            (assocInvNat (𝟙 Y) (𝟙 Y') (f ⊗ₘ 𝟙 X') ≪≫
              whiskerLeftIso (assocInv Y Y' (Z ⊗ X')) (tensorIdLeft Y Y' (f ⊗ₘ 𝟙 X')))))) ≪⊗≫
    Iso.refl _

end StrandShift

end ShadowDatum

end Cattrace
