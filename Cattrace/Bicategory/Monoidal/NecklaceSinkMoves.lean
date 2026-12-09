import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words

/-!
# Sink moves of necklace words: the bricks of stage (4) of `def_3_fold_twisting_gamma1`

Written by `dag/generators/three_fold_twisting/mk_sink_moves.py` (the proofs are hand-written there; the crossing
words and the coherence words of the bookkeeping `rebr` come from `words.py`, the same `block_cross` as the stage
generators use). The sink events and crossings are in the necklace forms of `NecklaceMoves`: a sink `F : y₁ ⊗ y₂ → I`
at the bottom of the sub-stacking `[y₁, y₂] ++ R` is `a•_{y₁,y₂,R} ⊙ (F ⊗ U_R) ⊙ L_R`, a top pair above `x` is
`(U_x ⊗ F) ⊙ R_x`, and a block crossing `⟦Z ▷ W⟧` with the rest `T` above is the word of `block_cross`
(associators from the right-bracketed stacking to `(Z ⊗ W) ⊗ T`, `b_{Z,W} ⊗ U_T`, associators back).

* `sinkTopEmptyPast`: the last two sinks of a word interchanged (the mirror of `srcEmptyPast`).
* `sinkRegroup`: a sink with the rest `r ⊗ T` above it acts on the block `y₁ ⊗ (y₂ ⊗ r)` alone, up to the
  pentagon and Stay's `λ` (`leftTwoUnitorAssocInv`); `sinkUnregroup` is its inverse form; `enclosedBlock` the same
  for a pair `(x, w)` enclosing a sink `(y₁, y₂)` (the block `(7 2 3 4)` of slide (s4)).
* The sink slides (B5) of the node, (s1)-(s8): `slideOverT` (the pair at the bottom slides over one strand `Z`,
  rest `T`: (s2), (s3), (s6), (s8)), `slideOver₂T` (over a bundle of two strands: (s7)), `slideUnder₂T` (the pair
  above a bundle of two strands slides under it: (s1)), `slideUnderTop` (the top pair slides under the strand
  below it: (s5)), `enclosedSlideOverT` (the block of a pair enclosing a sink slides over one strand: (s4)). Each is
  `sinkSlideUp`/`sinkSlideDown` of `NecklaceMoves` (the pseudonaturality of `b` at `(F, U)` with `b_{I,Z}` removed by
  the unit cells of `lem_braiding_unit`) with the regrouping above and the bookkeeping `rebr` between the two
  presentations of the crossing word.
* The sink `C*_7` across the crossings of `G2` ((4-b) of the node, `G2 ⇒ G2⁺`): `sinkAcrossCrossBottom` (the pair at
  the bottom of the braided bundle `W`), `sinkAcrossCrossAbove` (one strand `w` of `W` below the pair): the
  pseudonaturality of the crossing word in the 1-cell on the bundle (`Word.transport` with `W` as the hole), with the
  regrouping and `rebr`.
Every `rebr` is a cell of `threeFoldBraid_quasistrictBookkeeping` (lem_3_fold_braid_compat's blocked bookkeeping
theorem); the words compared have the same positioned braiding.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A sink on `(y₁, y₂)` with the rest `r ⊗ T` above regrouped onto the block `y₁ ⊗ (y₂ ⊗ r)`:
`a• ⊙ (F ⊗ U_{r⊗T}) ⊙ L_{r⊗T} ≅ (U ⊗ a•) ⊙ a• ⊙ ((a• ⊙ (F ⊗ U_r) ⊙ L_r) ⊗ U_T)` (the pentagon `pentRev`, the naturality
of `a•` at `(F, U, U)`, the unit constraint, Stay's `λ_{r,T}` as `leftTwoUnitorAssocInv`). -/
def sinkRegroup {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B) :
    assocInv y₁ y₂ (r ⊗ T) ≫ (F ⊗ₘ 𝟙 (r ⊗ T)) ≫ lunit (r ⊗ T) ≅
      ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T) ≫
        ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T) :=
  (whiskerLeftIso ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)
      (tensorRightComp₃ (assocInv y₁ y₂ r) (F ⊗ₘ 𝟙 r) (lunit r) T).symm ≪⊗≫
    whiskerRightIso (pentRev y₁ y₂ r T) (((F ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T) ≫ (lunit r ⊗ₘ 𝟙 T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (r ⊗ T))
      (whiskerRightIso (assocInvNat F (𝟙 r) (𝟙 T)).symm (lunit r ⊗ₘ 𝟙 T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (r ⊗ T))
      (whiskerRightIso (tensorIdRight F r T) (assocInv (unitObj B) r T ≫ (lunit r ⊗ₘ 𝟙 T))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (r ⊗ T))
      (whiskerLeftIso (F ⊗ₘ 𝟙 (r ⊗ T)) (leftTwoUnitorAssocInv r T)) ≪⊗≫ Iso.refl _).symm

/-- A pair `(x, w)` enclosing the pair `(y₁, y₂)`, both sinks with the rest `U` above, as one sink
`G = (U_x ⊗ (a• ⊙ (F₁ ⊗ U_w) ⊙ L_w)) ⊙ F₂` on the block `x ⊗ (y₁ ⊗ (y₂ ⊗ w))`: `sinkRegroup` under `U_x ⊗ −`, the
naturality of `a•` at `(U, G₁, U)`, the tensorator. -/
def enclosedBlock {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (F₂ : x ⊗ w ⟶ unitObj B) (U : B) :
    (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ U) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ U)) ≫ lunit (w ⊗ U))) ≫
        (assocInv x w U ≫ (F₂ ⊗ₘ 𝟙 U) ≫ lunit U) ≅
      ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
        ((((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ≫ F₂) ⊗ₘ 𝟙 U) ≫ lunit U) :=
  whiskerRightIso (tlWhisk x (sinkRegroup F₁ w U) ≪≫ (tensorLeftComp x _ _).symm)
      (assocInv x w U ≫ (F₂ ⊗ₘ 𝟙 U) ≫ lunit U) ≪⊗≫
    whiskerLeftIso (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U))
      (whiskerRightIso (assocInvNat (𝟙 x) (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w) (𝟙 U))
        ((F₂ ⊗ₘ 𝟙 U) ≫ lunit U)) ≪⊗≫
    whiskerLeftIso (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U))
      (whiskerLeftIso (assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
        (whiskerRightIso
          (tensorRightComp (𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) F₂ U) (lunit U))) ≪⊗≫
    Iso.refl _

/-- The two unitors at the unit 0-cell agree, `L_I ≅ R_I` (`Swallowtail.lunitInvIsoRunitInv` solved along the unit
equivalences). -/
def lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B) :=
  fullMate (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).symm
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm Swallowtail.lunitInvIsoRunitInv

/-- Stay's `ρ_{X,Y}` solved along `a`: `a•_{X,Y,I} ⊙ R_{X⊗Y} ≅ U_X ⊗ R_Y`. -/
def rightTwoUnitorAssocInv (X Y : B) : assocInv X Y (unitObj B) ≫ runit (X ⊗ Y) ≅ 𝟙 X ⊗ₘ runit Y :=
  varTgtFirst (assocCounit X Y (unitObj B)) (rightTwoUnitor X Y)

/-- The last two sinks interchanged: a top pair `E` above the pair `(y₁, y₂)` and then the sink `F` on the pair alone,
against `F` with the rest `R` above and then `E` alone (the mirror of `srcEmptyPast`: the naturality of `L` at `E`,
`blockInterchange`, the naturality of `a•` at `(U, U, E)`, `L_I ≅ R_I`, the naturality of `R` at `F`, Stay's `ρ`). -/
def sinkTopEmptyPast {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ F ≅ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ E :=
  (Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (F ⊗ₘ 𝟙 R) (lunitNat E).symm) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange F E).symm (lunit (unitObj B))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E).symm ≪≫
        (assocInvNat (𝟙 y₁) (𝟙 y₂) E).symm) ((F ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (whiskerLeftIso (assocInv y₁ y₂ (unitObj B))
      (whiskerLeftIso (F ⊗ₘ 𝟙 (unitObj B)) lunitIsoRunitUnit)) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (whiskerLeftIso (assocInv y₁ y₂ (unitObj B)) (runitNat F)) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (whiskerRightIso (rightTwoUnitorAssocInv y₁ y₂) F) ≪⊗≫
    whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)) F ≪⊗≫ Iso.refl _).symm

/-- `tlComp₂₂` when the second events are top pairs above the strand `X`: `(U_X ⊗ a) ⊙ ((U_X ⊗ b) ⊙ R_X) ≅ (U_X ⊗ a') ⊙ ((U_X ⊗ b') ⊙ R_X)`. -/
def tlComp₂₂Top (X : B) {Y Z Z' : B} {a : Y ⟶ Z} {b : Z ⟶ unitObj B} {a' : Y ⟶ Z'} {b' : Z' ⟶ unitObj B}
    (h : a ≫ b ≅ a' ≫ b') :
    (𝟙 X ⊗ₘ a) ≫ ((𝟙 X ⊗ₘ b) ≫ runit X) ≅ (𝟙 X ⊗ₘ a') ≫ ((𝟙 X ⊗ₘ b') ≫ runit X) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ X h) (runit X) ≪≫ α_ _ _ _

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The associators regrouping `y₁ ⊗ (y₂ ⊗ (r ⊗ T))` onto the block `(y₁ ⊗ (y₂ ⊗ r)) ⊗ T` and back compose to the
identity (bookkeeping `rebr`, no braiding). -/
noncomputable def regroupCancel (y₁ y₂ r T : B) :
    (((assoc y₁ (y₂ ⊗ r) T) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ r T))) ≫ ((𝟙 y₁ ⊗ₘ (assocInv y₂ r T)) ≫ (assocInv y₁ (y₂ ⊗ r) T))) ≅ 𝟙 ((y₁ ⊗ (y₂ ⊗ r)) ⊗ T) :=
  rebr (Word.comp (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.atom T)))) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.id (Obj.tensor (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T)))

/-- `sinkRegroup` read backwards: the block sink whiskered by `U_U` is the necklace sink with the rest `r ⊗ U`, after
the associators back to the right-bracketed stacking. -/
noncomputable def sinkUnregroup {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r U : B) :
    (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 U ≅
      (assoc y₁ (y₂ ⊗ r) U ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r U)) ≫
        (assocInv y₁ y₂ (r ⊗ U) ≫ (F ⊗ₘ 𝟙 (r ⊗ U)) ≫ lunit (r ⊗ U)) :=
  (λ_ _).symm ≪≫ whiskerRightIso (regroupCancel y₁ y₂ r U).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (sinkRegroup F r U).symm

/-- `sinkSlideUpT` for a sink on a block `Y`: `(F ⊗ U_{Z⊗T}) ⊙ L_{Z⊗T} ≅ (a• ⊙ (b_{Y,Z} ⊗ U_T) ⊙ a) ⊙ (U_Z ⊗ ((F ⊗ U_T) ⊙ L_T))`. -/
def sinkSlideUpBlockT {Y : B} (F : Y ⟶ unitObj B) (Z T : B) :
    (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T) ≅
      (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ≫ (𝟙 Z ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) :=
  whiskerRightIso
      ((tensorIdRight F Z T).symm ≪≫
        varSrcLast (assocCounit (unitObj B) Z T).symm (assocInvNat F (𝟙 Z) (𝟙 T)))
      (lunit (Z ⊗ T)) ≪⊗≫
    whiskerLeftIso (assocInv Y Z T) (whiskerLeftIso ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) (leftTwoUnitor Z T).symm) ≪⊗≫
    whiskerLeftIso (assocInv Y Z T) (trComp₂₃ (sinkSlideUp F Z) T) ≪⊗≫
    whiskerLeftIso (assocInv Y Z T) (whiskerLeftIso (braid Y Z ⊗ₘ 𝟙 T)
      (whiskerLeftIso ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) (middleTwoUnitor Z T))) ≪⊗≫
    whiskerLeftIso (assocInv Y Z T) (whiskerLeftIso (braid Y Z ⊗ₘ 𝟙 T)
      (whiskerRightIso (assocNat (𝟙 Z) F (𝟙 T)) (𝟙 Z ⊗ₘ lunit T))) ≪⊗≫
    whiskerLeftIso (assocInv Y Z T) (whiskerLeftIso (braid Y Z ⊗ₘ 𝟙 T)
      (whiskerLeftIso (assoc Z Y T) (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)))) ≪⊗≫
    Iso.refl _

/-- (s2), (s3), (s6), (s8): the sink at the bottom of the stacking slides over the strand `Z` above it, rest `T`:
`a• ⊙ (F ⊗ U_{Z⊗T}) ⊙ L_{Z⊗T} ≅ ⟦(y₁ y₂) ▷ Z⟧ ⊙ (U_Z ⊗ (a• ⊙ (F ⊗ U_T) ⊙ L_T))` (`sinkSlideUpT`, the unit of `a`). -/
def slideOverT {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    (assocInv y₁ y₂ (Z ⊗ T) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T)) ≅
      ((((assocInv y₁ y₂ (Z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) Z T)) ≫ ((braid (y₁ ⊗ y₂) Z) ⊗ₘ 𝟙 T)) ≫ ((assoc Z (y₁ ⊗ y₂) T) ≫ (𝟙 Z ⊗ₘ (assoc y₁ y₂ T)))) ≫ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) :=
  sinkSlideUpT F Z T ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T)
      (tlComp₁₂ Z ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫
        whiskerRightIso (assocUnit y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ α_ _ _ _)) ≪⊗≫ Iso.refl _

/-- (s5): the top pair slides under the strand `Z` below it: `(U_Z ⊗ F) ⊙ R_Z ≅ ⟦Z ▷ (y₁ y₂)⟧ ⊙ (a• ⊙ (F ⊗ U_Z) ⊙ L_Z)`
(`sinkSlideDown`, the unit of `a`). -/
def slideUnderTop {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) :
    (𝟙 Z ⊗ₘ F) ≫ runit Z ≅ ((braid Z (y₁ ⊗ y₂)) ≫ (assoc y₁ y₂ Z)) ≫ (assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) :=
  sinkSlideDown F Z ≪⊗≫
    whiskerLeftIso (braid Z (y₁ ⊗ y₂)) ((λ_ ((F ⊗ₘ 𝟙 Z) ≫ lunit Z)).symm ≪≫
      whiskerRightIso (assocUnit y₁ y₂ Z) ((F ⊗ₘ 𝟙 Z) ≫ lunit Z)) ≪⊗≫ Iso.refl _

/-- The bookkeeping of `slideOver₂T`: the crossing `⟦(y₁ y₂) ▷ (z₁ ⊗ z₂)⟧` of `slideOverT` conjugated by the
associators of the bundle is the block crossing `⟦(y₁ y₂) ▷ (z₁ z₂)⟧`. -/
noncomputable def slideOver₂TRebr (y₁ y₂ z₁ z₂ T : B) :
    ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assocInv z₁ z₂ T))) ≫ (((((assocInv y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)) ≫ ((braid (y₁ ⊗ y₂) (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ (assoc y₁ y₂ T)))) ≫ (assoc z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))))) ≅
      (((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assocInv z₁ z₂ T))) ≫ (assocInv y₁ y₂ ((z₁ ⊗ z₂) ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)) ≫ ((braid (y₁ ⊗ y₂) (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) ≫ ((assoc z₁ z₂ ((y₁ ⊗ y₂) ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assoc y₁ y₂ T)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T)))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T))) (Word.assocInv (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T)) (Word.whiskerL (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T))))) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom T))))))
    (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T)))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T)))) (Word.assocInv (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T)) (Word.comp (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.tensor (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T))) (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))))))

/-- (s7): the sink at the bottom slides over the bundle `(z₁ z₂)` above it, rest `T`: `slideOverT` at the 0-cell
`z₁ ⊗ z₂`, the naturality of the sink in the rest (`sinkBottomPast` at `a•`), the naturality of `a` at `(U, U, F)`,
the unit constraint, the bookkeeping `rebr`. -/
noncomputable def slideOver₂T {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (z₁ z₂ T : B) :
    (assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ lunit (z₁ ⊗ (z₂ ⊗ T))) ≅
      (((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assocInv z₁ z₂ T))) ≫ (assocInv y₁ y₂ ((z₁ ⊗ z₂) ⊗ T))) ≫ (assocInv (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)) ≫ ((braid (y₁ ⊗ y₂) (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) ≫ ((assoc z₁ z₂ ((y₁ ⊗ y₂) ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assoc y₁ y₂ T)))))) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) :=
  ((ρ_ _).symm ≪≫ whiskerLeftIso _ (assocCounit z₁ z₂ T).symm) ≪⊗≫
    whiskerRightIso (sinkBottomPast F (assocInv z₁ z₂ T)).symm (assoc z₁ z₂ T) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assocInv z₁ z₂ T))
      (whiskerRightIso (slideOverT F (z₁ ⊗ z₂) T) (assoc z₁ z₂ T)) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assocInv z₁ z₂ T)) (whiskerLeftIso ((((assocInv y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)) ≫ ((braid (y₁ ⊗ y₂) (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ (assoc y₁ y₂ T))))
      (whiskerRightIso (tensorIdLeft z₁ z₂ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).symm (assoc z₁ z₂ T) ≪≫
        assocNat (𝟙 z₁) (𝟙 z₂) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≪⊗≫
    whiskerRightIso (slideOver₂TRebr y₁ y₂ z₁ z₂ T) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≪⊗≫ Iso.refl _

/-- The bookkeeping of `slideUnder₂T`. -/
noncomputable def slideUnder₂TRebr (y₁ y₂ z₁ z₂ T : B) :
    ((assocInv z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))) ≫ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ (assocInv y₁ y₂ T)) ≫ ((assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) ≫ (((braid (z₁ ⊗ z₂) (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)))) ≫ ((assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assoc z₁ z₂ T)))))) ≅
      (((((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv y₁ y₂ T))) ≫ (assocInv z₁ z₂ ((y₁ ⊗ y₂) ⊗ T))) ≫ (assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T)) ≫ ((braid (z₁ ⊗ z₂) (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T) ≫ ((assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assoc z₁ z₂ T)))))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom T)))) (Word.comp (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂))) (Obj.atom T)) (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T))))) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T)))))))
    (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.tensor (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T)))) (Word.assocInv (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T)) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T)))))))

/-- (s1): the pair above the bundle `(z₁ z₂)` slides under it, rest `T`: `sinkSlideDownT` at the 0-cell `z₁ ⊗ z₂`, the
naturality of `a` at `(U, U, F)` and of the sink in the rest, the unit constraints, the bookkeeping `rebr`. -/
noncomputable def slideUnder₂T {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (z₁ z₂ T : B) :
    𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≅
      (((((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv y₁ y₂ T))) ≫ (assocInv z₁ z₂ ((y₁ ⊗ y₂) ⊗ T))) ≫ (assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T)) ≫ ((braid (z₁ ⊗ z₂) (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T) ≫ ((assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assoc z₁ z₂ T)))))) ≫ (assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ lunit (z₁ ⊗ (z₂ ⊗ T))) :=
  ((λ_ _).symm ≪≫ whiskerRightIso (assocCounit z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assocInv z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)))
        ((assocNat (𝟙 z₁) (𝟙 z₂) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫
          whiskerRightIso (tensorIdLeft z₁ z₂ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) (assoc z₁ z₂ T))) ≪⊗≫
    whiskerLeftIso (assocInv z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)))
      (whiskerRightIso (sinkSlideDownT F (z₁ ⊗ z₂) T) (assoc z₁ z₂ T)) ≪⊗≫
    whiskerLeftIso (assocInv z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))) (whiskerLeftIso ((𝟙 (z₁ ⊗ z₂) ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T ≫ (braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)
      (whiskerRightIso ((λ_ ((F ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ T)) ≫ lunit ((z₁ ⊗ z₂) ⊗ T))).symm ≪≫
        whiskerRightIso (assocUnit y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) _ ≪≫ α_ _ _ _) (assoc z₁ z₂ T))) ≪⊗≫
    whiskerLeftIso (assocInv z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))) (whiskerLeftIso ((𝟙 (z₁ ⊗ z₂) ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T ≫ (braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)
      (whiskerLeftIso (assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) (sinkBottomPast F (assoc z₁ z₂ T)).symm)) ≪⊗≫
    whiskerRightIso (slideUnder₂TRebr y₁ y₂ z₁ z₂ T) (assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ lunit (z₁ ⊗ (z₂ ⊗ T))) ≪⊗≫ Iso.refl _

/-- The associators of the block `x ⊗ (y₁ ⊗ (y₂ ⊗ w))` with the rest `T`, back and forth (bookkeeping `rebr`). -/
noncomputable def enclosedCancel (x y₁ y₂ w T : B) :
    (((assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (𝟙 x ⊗ₘ ((assoc y₁ (y₂ ⊗ w) T) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ w T))))) ≫ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ w T)) ≫ (assocInv y₁ (y₂ ⊗ w) T))) ≫ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T))) ≅ 𝟙 ((x ⊗ (y₁ ⊗ (y₂ ⊗ w))) ⊗ T) :=
  rebr (Word.comp (Word.comp (Word.assoc (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w))) (Obj.atom T)) (Word.whiskerL (Obj.atom x) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)) (Obj.atom T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom w) (Obj.atom T)))))) (Word.comp (Word.whiskerL (Obj.atom x) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom w) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)) (Obj.atom T)))) (Word.assocInv (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w))) (Obj.atom T))))
    (Word.id (Obj.tensor (Obj.tensor (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)))) (Obj.atom T)))

/-- The bookkeeping of `enclosedSlideOverT`. -/
noncomputable def enclosedSlideOverTRebr (x y₁ y₂ w Z T : B) :
    (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ w (Z ⊗ T))) ≫ (assocInv y₁ (y₂ ⊗ w) (Z ⊗ T)))) ≫ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T))) ≫ (((assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T) ≫ (((braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z) ⊗ₘ 𝟙 T) ≫ (assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T))) ≫ (𝟙 Z ⊗ₘ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (𝟙 x ⊗ₘ ((assoc y₁ (y₂ ⊗ w) T) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ w T)))))))) ≅
      (((((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ w (Z ⊗ T))) ≫ (assocInv y₁ (y₂ ⊗ w) (Z ⊗ T)))) ≫ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T))) ≫ (assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T)) ≫ ((braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z) ⊗ₘ 𝟙 T)) ≫ ((assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T) ≫ (𝟙 Z ⊗ₘ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (𝟙 x ⊗ₘ ((assoc y₁ (y₂ ⊗ w) T) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ w T)))))))) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom x) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom w) (Obj.tensor (Obj.atom Z) (Obj.atom T)))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)) (Obj.tensor (Obj.atom Z) (Obj.atom T))))) (Word.assocInv (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w))) (Obj.tensor (Obj.atom Z) (Obj.atom T)))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)))) (Obj.atom Z) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)))) (Obj.atom Z)) (Obj.atom T)) (Word.assoc (Obj.atom Z) (Obj.tensor (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)))) (Obj.atom T)))) (Word.whiskerL (Obj.atom Z) (Word.comp (Word.assoc (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w))) (Obj.atom T)) (Word.whiskerL (Obj.atom x) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)) (Obj.atom T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom w) (Obj.atom T)))))))))
    (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom x) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom w) (Obj.tensor (Obj.atom Z) (Obj.atom T)))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)) (Obj.tensor (Obj.atom Z) (Obj.atom T))))) (Word.assocInv (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w))) (Obj.tensor (Obj.atom Z) (Obj.atom T)))) (Word.assocInv (Obj.tensor (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)))) (Obj.atom Z) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)))) (Obj.atom Z)) (Obj.atom T))) (Word.comp (Word.assoc (Obj.atom Z) (Obj.tensor (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)))) (Obj.atom T)) (Word.whiskerL (Obj.atom Z) (Word.comp (Word.assoc (Obj.atom x) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w))) (Obj.atom T)) (Word.whiskerL (Obj.atom x) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom w)) (Obj.atom T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom w) (Obj.atom T)))))))))

/-- (s4): the block of the pair `(x, w)` enclosing the sink on `(y₁, y₂)` slides over the strand `Z` above it, rest
`T`, both sinks firing after the crossing: `enclosedBlock` on both sides, `sinkSlideUpBlockT` at the composite sink,
the tensorator, the bookkeeping `rebr`. -/
noncomputable def enclosedSlideOverT {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (F₂ : x ⊗ w ⟶ unitObj B) (Z T : B) :
    (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ (Z ⊗ T)) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ (Z ⊗ T))) ≫ lunit (w ⊗ (Z ⊗ T)))) ≫ (assocInv x w (Z ⊗ T) ≫ (F₂ ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T)) ≅
      (((((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ w (Z ⊗ T))) ≫ (assocInv y₁ (y₂ ⊗ w) (Z ⊗ T)))) ≫ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T))) ≫ (assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T)) ≫ ((braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z) ⊗ₘ 𝟙 T)) ≫ ((assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T) ≫ (𝟙 Z ⊗ₘ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (𝟙 x ⊗ₘ ((assoc y₁ (y₂ ⊗ w) T) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ w T)))))))) ≫ (𝟙 Z ⊗ₘ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ T) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ T)) ≫ lunit (w ⊗ T)))) ≫ (𝟙 Z ⊗ₘ (assocInv x w T ≫ (F₂ ⊗ₘ 𝟙 T) ≫ lunit T)) :=
  enclosedBlock F₁ F₂ (Z ⊗ T) ≪⊗≫
    whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w (Z ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ w) (Z ⊗ T))) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T)) (sinkSlideUpBlockT ((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ≫ F₂) Z T) ≪⊗≫
    whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w (Z ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ w) (Z ⊗ T))) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T)) (whiskerLeftIso ((assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T) ≫ (((braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z) ⊗ₘ 𝟙 T) ≫ (assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T)))
      (tlWhisk Z ((λ_ ((((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ≫ F₂) ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫
          whiskerRightIso (enclosedCancel x y₁ y₂ w T).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) (enclosedBlock F₁ F₂ T).symm) ≪≫
        (tensorLeftComp₃ Z (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))) (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ T) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ T)) ≫ lunit (w ⊗ T))) (assocInv x w T ≫ (F₂ ⊗ₘ 𝟙 T) ≫ lunit T)).symm)) ≪⊗≫
    whiskerRightIso (enclosedSlideOverTRebr x y₁ y₂ w Z T)
      ((𝟙 Z ⊗ₘ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ T) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ T)) ≫ lunit (w ⊗ T)))) ≫ (𝟙 Z ⊗ₘ (assocInv x w T ≫ (F₂ ⊗ₘ 𝟙 T) ≫ lunit T))) ≪⊗≫ Iso.refl _

/-- The pseudonaturality of the block crossing `⟦z ▷ W⟧`, rest `T`, in the 1-cell on the bundle `W`: the block sink
`a• ⊙ (F ⊗ U_r) ⊙ L_r : y₁ ⊗ (y₂ ⊗ r) → r` (`Word.transport`, the bundle as the hole). -/
noncomputable def sinkAcrossCrossBottomTr {y₁ y₂ : B} (z : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B) :
    (𝟙 z ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)) ≫ (assocInv z r T ≫ (braid z r ⊗ₘ 𝟙 T) ≫ assoc r z T) ≅
      (assocInv z (y₁ ⊗ (y₂ ⊗ r)) T ≫ (braid z (y₁ ⊗ (y₂ ⊗ r)) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ (y₂ ⊗ r)) z T) ≫
        ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) :=
  Word.transport (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)
    (Word.comp (Word.assocInv (Obj.atom (some z)) (Obj.atom (none : Option B)) (Obj.atom (some T))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some z)) (Obj.atom (none : Option B))) (Obj.atom (some T))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some z)) (Obj.atom (some T)))))

/-- The bookkeeping of `sinkAcrossCrossBottom`: the block crossing with the regrouping associators is `⟦z ▷ (y₁ y₂ r)⟧`. -/
noncomputable def sinkAcrossCrossBottomRebr (z y₁ y₂ r T : B) :
    ((𝟙 z ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ r T)) ≫ (assocInv y₁ (y₂ ⊗ r) T))) ≫ (((assocInv z (y₁ ⊗ (y₂ ⊗ r)) T) ≫ (((braid z (y₁ ⊗ (y₂ ⊗ r))) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) z T))) ≫ ((assoc y₁ (y₂ ⊗ r) (z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ r (z ⊗ T)))))) ≅
      ((((𝟙 z ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ r T)) ≫ (assocInv y₁ (y₂ ⊗ r) T))) ≫ (assocInv z (y₁ ⊗ (y₂ ⊗ r)) T)) ≫ ((braid z (y₁ ⊗ (y₂ ⊗ r))) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ (y₂ ⊗ r)) z T) ≫ ((assoc y₁ (y₂ ⊗ r) (z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ r (z ⊗ T)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom z) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T)) (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom z) (Obj.atom T)))) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T)))))))
    (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom z) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom z) (Obj.atom T)) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T)))))))

/-- (4-b), `C*_7` across `⟦4 ▷ 7⟧`: a sink on the two strands at the bottom of the braided bundle `W = (y₁ y₂ r)`, firing
before the crossing `⟦z ▷ r⟧`, fires after the crossing `⟦z ▷ (y₁ y₂ r)⟧` instead (the (B5) cell `b_{(U_z, F ⊗ U_r)}`):
`sinkRegroup`, `Word.transport`, `sinkUnregroup`, the bookkeeping `rebr`. -/
noncomputable def sinkAcrossCrossBottom {y₁ y₂ : B} (z : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B) :
    (𝟙 z ⊗ₘ (assocInv y₁ y₂ (r ⊗ T) ≫ (F ⊗ₘ 𝟙 (r ⊗ T)) ≫ lunit (r ⊗ T))) ≫ (((assocInv z r T) ≫ ((braid z r) ⊗ₘ 𝟙 T)) ≫ (assoc r z T)) ≅
      ((((𝟙 z ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ r T)) ≫ (assocInv y₁ (y₂ ⊗ r) T))) ≫ (assocInv z (y₁ ⊗ (y₂ ⊗ r)) T)) ≫ ((braid z (y₁ ⊗ (y₂ ⊗ r))) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ (y₂ ⊗ r)) z T) ≫ ((assoc y₁ (y₂ ⊗ r) (z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ r (z ⊗ T)))))) ≫ (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T))) :=
  whiskerRightIso (tlWhisk z (sinkRegroup F r T) ≪≫ (tensorLeftComp z ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)).symm)
      (((assocInv z r T) ≫ ((braid z r) ⊗ₘ 𝟙 T)) ≫ (assoc r z T)) ≪⊗≫
    whiskerLeftIso (𝟙 z ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) (sinkAcrossCrossBottomTr z F r T) ≪⊗≫
    whiskerLeftIso (𝟙 z ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) (whiskerLeftIso ((assocInv z (y₁ ⊗ (y₂ ⊗ r)) T) ≫ (((braid z (y₁ ⊗ (y₂ ⊗ r))) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ (y₂ ⊗ r)) z T)))
      (tensorIdRight (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) z T ≪≫ sinkUnregroup F r (z ⊗ T))) ≪⊗≫
    whiskerRightIso (sinkAcrossCrossBottomRebr z y₁ y₂ r T) (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T))) ≪⊗≫ Iso.refl _

/-- The pseudonaturality of `⟦z ▷ (w ⊗ W)⟧`, rest `T`, in the 1-cell on the bundle `W` above the strand `w`
(`Word.transport`). -/
noncomputable def sinkAcrossCrossAboveTr {y₁ y₂ : B} (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B) :
    (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T))) ≫
        ((𝟙 z ⊗ₘ assocInv w r T) ≫ assocInv z (w ⊗ r) T ≫ (braid z (w ⊗ r) ⊗ₘ 𝟙 T) ≫ assoc (w ⊗ r) z T ≫
          assoc w r (z ⊗ T)) ≅
      ((𝟙 z ⊗ₘ assocInv w (y₁ ⊗ (y₂ ⊗ r)) T) ≫ assocInv z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T ≫
          (braid z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) ⊗ₘ 𝟙 T) ≫ assoc (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) z T ≫
          assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T)) ≫
        (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T))) :=
  Word.transport (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)
    (Word.comp (Word.whiskerL (Obj.atom (some z)) (Word.assocInv (Obj.atom (some w)) (Obj.atom (none : Option B)) (Obj.atom (some T)))) (Word.comp (Word.assocInv (Obj.atom (some z)) (Obj.tensor (Obj.atom (some w)) (Obj.atom (none : Option B))) (Obj.atom (some T))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some z)) (Obj.tensor (Obj.atom (some w)) (Obj.atom (none : Option B)))) (Obj.atom (some T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some w)) (Obj.atom (none : Option B))) (Obj.atom (some z)) (Obj.atom (some T))) (Word.assoc (Obj.atom (some w)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some z)) (Obj.atom (some T))))))))

/-- The bookkeeping of `sinkAcrossCrossAbove`. -/
noncomputable def sinkAcrossCrossAboveRebr (z w y₁ y₂ r T : B) :
    ((𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ r T)) ≫ (assocInv y₁ (y₂ ⊗ r) T)))) ≫ (((𝟙 z ⊗ₘ (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)) ≫ ((assocInv z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ≫ (((braid z (w ⊗ (y₁ ⊗ (y₂ ⊗ r)))) ⊗ₘ 𝟙 T) ≫ ((assoc (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) z T) ≫ (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T)))))) ≫ (𝟙 w ⊗ₘ ((assoc y₁ (y₂ ⊗ r) (z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ r (z ⊗ T))))))) ≅
      ((((𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ r T)) ≫ (assocInv y₁ (y₂ ⊗ r) T))) ≫ (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T))) ≫ (assocInv z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T)) ≫ ((braid z (w ⊗ (y₁ ⊗ (y₂ ⊗ r)))) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) z T) ≫ ((assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T)) ≫ (𝟙 w ⊗ₘ ((assoc y₁ (y₂ ⊗ r) (z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ r (z ⊗ T)))))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom z) (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom z) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T))))))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T))))))))
    (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T)))) (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.comp (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T)))))))))

/-- (4-b), `C*_7` across `⟦3 ▷ (4 7)⟧`: a sink on the two strands above the strand `w` of the braided bundle
`W = (w y₁ y₂ r)`, firing before the crossing `⟦z ▷ (w r)⟧`, fires after `⟦z ▷ (w y₁ y₂ r)⟧` instead (the (B5) cell
`b_{(U_z, U_w ⊗ F ⊗ U_r)}`). -/
noncomputable def sinkAcrossCrossAbove {y₁ y₂ : B} (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B) :
    (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ T) ≫ (F ⊗ₘ 𝟙 (r ⊗ T)) ≫ lunit (r ⊗ T)))) ≫ ((((𝟙 z ⊗ₘ (assocInv w r T)) ≫ (assocInv z (w ⊗ r) T)) ≫ ((braid z (w ⊗ r)) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ r) z T) ≫ (assoc w r (z ⊗ T)))) ≅
      ((((𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ r T)) ≫ (assocInv y₁ (y₂ ⊗ r) T))) ≫ (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T))) ≫ (assocInv z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T)) ≫ ((braid z (w ⊗ (y₁ ⊗ (y₂ ⊗ r)))) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) z T) ≫ ((assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T)) ≫ (𝟙 w ⊗ₘ ((assoc y₁ (y₂ ⊗ r) (z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ r (z ⊗ T)))))))) ≫ (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))) :=
  whiskerRightIso (tlWhisk z (tlWhisk w (sinkRegroup F r T) ≪≫ (tensorLeftComp w ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)).symm) ≪≫
      (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T))).symm)
      ((((𝟙 z ⊗ₘ (assocInv w r T)) ≫ (assocInv z (w ⊗ r) T)) ≫ ((braid z (w ⊗ r)) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ r) z T) ≫ (assoc w r (z ⊗ T)))) ≪⊗≫
    whiskerLeftIso (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))) (sinkAcrossCrossAboveTr z w F r T) ≪⊗≫
    whiskerLeftIso (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))) (whiskerLeftIso ((𝟙 z ⊗ₘ (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)) ≫ ((assocInv z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ≫ (((braid z (w ⊗ (y₁ ⊗ (y₂ ⊗ r)))) ⊗ₘ 𝟙 T) ≫ ((assoc (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) z T) ≫ (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T))))))
      (tlWhisk w (tensorIdRight (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) z T ≪≫ sinkUnregroup F r (z ⊗ T)) ≪≫
        (tensorLeftComp w (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T))) (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))).symm)) ≪⊗≫
    whiskerRightIso (sinkAcrossCrossAboveRebr z w y₁ y₂ r T) (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))) ≪⊗≫ Iso.refl _

end BraidedMonoidalBicategory

end Cattrace
