import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The local carriers of a scalar at the inner source of the mirrored necklace cell

Six definitions of 2-isomorphisms, no theorem (typed by SHEAF G4 hand N3B, 2026-12-02). The first four are generic and typed over
`MonoidalBicategoryWeak`; the last two take raw events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) and are typed over `SymmetricMonoidalBicategoryWeak`.

A SCALAR is `s : I ⟶ I`; `[s] = scalarBox s` is its scalar box (`Cattrace.Bicategory.Monoidal.ScalarBox`), `R•_A = runitInv A`,
`U_A` the identity 1-cell, `C'` the source event (`coev`), `A'` the 0-cell `dual` of the events. Each cell takes the scalar head of
a source `s ≫ x` out of a prefix of a word, to its LEFT end.

* `toBoxHead A x s : R•_A ≫ (U_A ⊗ (s ≫ x)) ≅ [s] ≫ (R•_A ≫ (U_A ⊗ x))` — the split by the inverse of the tensorator
  `tensorLeftComp A s x`, then `boxOfRunitInv A s` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`): the scalar head read
  as a scalar box in front of `R•_A`.
* `toBoxHeadL W A x s` — `toBoxHead A x s` under `U_W ⊗ −`, between the tensorators `tensorLeftComp W`.
* `boxNatHeadL W f s : (U_W ⊗ f) ≫ (U_W ⊗ [s]) ≅ (U_W ⊗ [s]) ≫ (U_W ⊗ f)` — the inverse of `scalarBoxNat f s`
  (`Cattrace.Bicategory.Monoidal.ScalarBox`) under `U_W ⊗ −`: the box passes `U_W ⊗ f` to the left.
* `sourceHeadSndSplit c g s : R•_I ≫ ((c ⊗ U_I) ≫ (U_X ⊗ (s ≫ g))) ≅ s ≫ (R•_I ≫ ((c ⊗ U_I) ≫ (U_X ⊗ g)))` — the split by the
  inverse of `tensorLeftComp X s g`, the inverse of the interchange `blockInterchange c s` of the blocks `c` and `s`
  (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), then `scalarRunitInvSnd s` (`…ScalarTail.Upper.Cells`).
* `innerHead₄ dR dS s : C'_R ≫ (U_{R'} ⊗ R•_R) ≫ (U_{R'} ⊗ (U_R ⊗ (s ≫ C'_S))) ≅ s ≫ (C'_R ≫ (U_{R'} ⊗ R•_R) ≫ (U_{R'} ⊗ (U_R ⊗ C'_S)))`
  — `toBoxHeadL R' R C'_S s` puts the box in front of `U_{R'} ⊗ R•_R`, then `boxExitHead dR s`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage`) takes it past the source `C'_R`.
* `innerHead₂ dR dS s M` — the same on the word `C'_R ≫ (U_{R'} ⊗ M) ≫ (U_{R'} ⊗ R•_S) ≫ (U_{R'} ⊗ (U_S ⊗ (s ≫ C'_S)))`:
  `toBoxHeadL R' S C'_S s`, the box passes `U_{R'} ⊗ M` by `boxNatHeadL R' M s`, then `boxExitHead dR s`.

`tensorLeftComp` is the tensorator of `U_W ⊗ −` (`Cattrace.Bicategory.Monoidal.Struct`).

**The consumer.** `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaInner`: there these cells are the carriers of the scalar
along the source words of the cell `kappaMirror` at a scalar-headed inner source (the square (C°) of the upper scalar-tail ladder,
called N3° in the declaration docstrings).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- The scalar head of a source behind `R•_A ≫ (U_A ⊗ −)`, read as a scalar box in front of `R•_A`:
`R•_A ≫ (U_A ⊗ (s ≫ x)) ≅ [s] ≫ (R•_A ≫ (U_A ⊗ x))` — the tensorator `tensorLeftComp A s x`, then `boxOfRunitInv A s`. (The cell
`zigScalarUp` is this cell whiskered by the tail of the upper zigzag.) -/
def toBoxHead (A : B) (x : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    runitInv A ≫ (𝟙 A ⊗ₘ (s ≫ x)) ≅ scalarBox s ≫ (runitInv A ≫ (𝟙 A ⊗ₘ x)) :=
  whiskerLeftIso (runitInv A) (tensorLeftComp A s x).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (boxOfRunitInv A s) (𝟙 A ⊗ₘ x) ≪≫ α_ _ _ _

/-- `toBoxHead` under `U_W ⊗ −`. -/
def toBoxHeadL (W A : B) (x : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (𝟙 W ⊗ₘ runitInv A) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ (s ≫ x))) ≅
      (𝟙 W ⊗ₘ scalarBox (X := A) s) ≫ ((𝟙 W ⊗ₘ runitInv A) ≫ (𝟙 W ⊗ₘ (𝟙 A ⊗ₘ x))) :=
  tensorLeftComp W (runitInv A) (𝟙 A ⊗ₘ (s ≫ x)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (toBoxHead A x s)) ≪≫
    (tensorLeftComp W (scalarBox s) (runitInv A ≫ (𝟙 A ⊗ₘ x))).symm ≪≫
    whiskerLeftIso (𝟙 W ⊗ₘ scalarBox s) (tensorLeftComp W (runitInv A) (𝟙 A ⊗ₘ x)).symm

/-- `Cattrace.ScalarBox.scalarBoxNat f s`, inverted, under `U_W ⊗ −`: the box `U_W ⊗ [s]` passes `U_W ⊗ f` to the left. -/
def boxNatHeadL (W : B) {A A' : B} (f : A ⟶ A') (s : unitObj B ⟶ unitObj B) :
    (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ scalarBox (X := A') s) ≅ (𝟙 W ⊗ₘ scalarBox (X := A) s) ≫ (𝟙 W ⊗ₘ f) :=
  tensorLeftComp W f (scalarBox s) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (scalarBoxNat f s).symm) ≪≫
    (tensorLeftComp W (scalarBox s) f).symm

/-- The scalar head of the second source before the block-unit merge, taken out to the left: the split `tensorLeftComp X s g`, the
interchange of the blocks `c` and `s`, then `scalarRunitInvSnd s`. -/
def sourceHeadSndSplit (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ≫ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ (s ≫ g))) ≅
      s ≫ (runitInv (unitObj B) ≫ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (c ⊗ₘ 𝟙 (unitObj B)) (tensorLeftComp X s g).symm) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockInterchange c s).symm (𝟙 X ⊗ₘ g)) ≪⊗≫
    whiskerRightIso (scalarRunitInvSnd s) ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g)) ≪⊗≫
    Iso.refl _

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S)

/-- The local carrier at the fourth source word of `κ°`: the box in front of `U ⊗ R•_R`, then `boxExitHead`. -/
def innerHead₄ :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (s ≫ dS.coev))) ≅
      s ≫ (dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (toBoxHeadL dR.dual R dS.coev s) ≪⊗≫
    whiskerRightIso (boxExitHead dR s) ((𝟙 dR.dual ⊗ₘ runitInv R) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))) ≪⊗≫
    Iso.refl _

/-- The local carrier at the second source word of `κ°`: the box in front of `U ⊗ R•_S`, it passes `U ⊗ M`, then `boxExitHead`. -/
def innerHead₂ :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (s ≫ dS.coev))) ≅
      s ≫ (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ M) (toBoxHeadL dR.dual S dS.coev s)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (boxNatHeadL dR.dual M s)
      ((𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)))) ≪⊗≫
    whiskerRightIso (boxExitHead dR s)
      ((𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))) ≪⊗≫
    Iso.refl _

end Cattrace.ShadowEventsUpper
