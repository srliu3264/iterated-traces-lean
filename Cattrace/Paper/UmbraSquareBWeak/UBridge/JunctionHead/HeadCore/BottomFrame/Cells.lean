import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.StrandBlockTwoOpenings
import Cattrace.Bicategory.Monoidal.Weak.BlockStrandTwoOpenings
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport

/-!
# The bottom frame of the bottom square of the junction's head core, as flat chains

Thirteen definitions, no theorem
(typed by SHEAF G4 hand UK, 2026-12-02; the text is generated, by the script `lean/.sandbox/G4/u_jhead_UF/eng/q3stub.py`).
Four free 0-cells `R R' S S'` of a weak symmetric monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`: no event, no
unit object, no triangle 2-cell.

The bottom frame `JHeadBottomBottomFrame R R' S S'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly`) is an
equation between two composites of named cells. Here each side is written in SEGMENTS. A segment is a flat chain: a 2-isomorphism
between two words of 1-cells written out letter by letter, the composite (by `≪⊗≫`) of one whiskered cell of the definitions per
step. The flat form is the one on which the equality of the two sides is proved (`jHeadBottomFrame_chain_eq`,
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain`).

* The left side, nine segments `jHeadBottomFrameL1`, …, `jHeadBottomFrameL9`:
  L1, L2 — the change of frame `jHeadBottomFrame R R' S S' (threeBlockSrc R S S')` inverted: the cells of `jHeadBottomFrameSuf`, then those of
  `jHeadBottomFramePre`, inverted (4 + 5 steps);
  L3, L4, L5 — the source frame of the back peel inverted, in its three parts `xiBackSrcC`, `xiBackSrcB`, `xiBackSrcA`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackSrc`; 14 + 13 + 9 steps);
  L6 — the rest of the lower route of the associativity square of the three-block braiding cell: `xiBotGlue₁`, the cell
  `threeBlockXiIso (S' ⊗ R) R' S`, `xiBotGlue₂` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain`; 7 steps);
  L7 — `xiTgtFrame R R' S S'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`; 4 steps);
  L8, L9 — the steps of `cyclicShiftMirrorAsBraided S S' R R'` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`)
  behind the block crossing `b_{R'⊗S,S'⊗R}` (9 + 12 steps).
* The right side, four segments `jHeadBottomFrameR1`, …, `jHeadBottomFrameR4`:
  R1 — `zbRightPost R R' S S'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`; 4 steps);
  R2, R3, R4 — the steps 4, 5, 6 of the slide core (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`; 6 + 3 + 5
  steps).

The module proves nothing. That each segment is the named cell up to coherence, and that the equality of the two flat composites
gives `JHeadBottomBottomFrame R R' S S'`, is proved in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.ChainBridge`.

**Source.** No document states it; it is the bookkeeping of one brick of the bottom square of the junction's head core, a step of
the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

def jHeadBottomFrameL1 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (hexSVar₁ R (S ⊗ S') R') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S'))) (whiskerRightIso ((assocUnit R' R (S ⊗ S')).symm) ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S')) (whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL2 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso ((whiskerLeftEquivCounit R' (assocCounit S S' R)).symm) (braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (braidNat (𝟙 R') (assoc S S' R)) (((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ (assoc S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (S' ⊗ R) R') (((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R') (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit S' R R')) (assocInv S (S' ⊗ R) R' ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R)) (whiskerRightIso (pentagonator S S' R R') ((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL3 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') (whiskerRightIso ((tensorRightComp₃ (braid S (S' ⊗ R)) (assoc S' R S) (braid S' (R ⊗ S)) R').symm) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightIso₁₁ (hexRVar₁ S' R S).symm R').symm) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightComp₃ (assocInv S' R S) (braid S' R ⊗ₘ 𝟙 S) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') R').symm) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightComp₃ (assoc R S' S) (𝟙 R ⊗ₘ braid S' S) (assocInv R S S') R').symm) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R S) R').symm) (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S' S R')) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S' S R') ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (tensorLeftComp R (braid S' S ⊗ₘ 𝟙 R') (braid (S ⊗ S') R')) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso ((tensorLeftIso₁₁ R (braidNat (braid S' S) (𝟙 R')).symm).symm) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso ((tensorLeftComp R (braid (S' ⊗ S) R') (𝟙 R' ⊗ₘ braid S' S)).symm) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S)) (whiskerRightIso (tensorIdLeft R R' (braid S' S)) (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL4 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) (assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R')) (whiskerRightIso ((tensorLeftIso₃₃ R (hexS S' S R').symm).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) (whiskerRightIso ((pentagonCell R R' S' S).symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (whiskerRightIso (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R'))) (whiskerRightIso ((pentagonCell' R S' R' S).symm) (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S') (braid S R')) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) (whiskerRightIso (tensorIdLeft R S' (braid S R')) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid S' R) (𝟙 S) (𝟙 R')) ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (tensorIdRight (braid S' R) S R') ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (braidInterchange S' S R R') (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R')) (whiskerRightIso ((tensorIdRight (braid S' R) R' S).symm) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R')) (whiskerRightIso (assocInvNat (braid S' R) (𝟙 R') (𝟙 S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL5 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ braid S (S' ⊗ (R ⊗ R')) ≫ assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerRightEquivUnit (assocUnit S' R R') S) (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightComp₃ (assoc R S' R') (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S') S) (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightComp₃ (assocInv S' R R') (braid S' R ⊗ₘ 𝟙 R') (assoc R S' R' ≫ (𝟙 R ⊗ₘ braid S' R') ≫ assocInv R R' S') S) (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₁₁ (hexRVar₁ S' R R') S).symm) (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit S' (R ⊗ R') S) ((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((hexRVar₁ S' (R ⊗ R') S).symm) (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) (whiskerRightIso ((hexRVar₁ S (S' ⊗ R) R').symm) ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) (whiskerRightIso ((braidNat (𝟙 S) (assoc S' R R')).symm) (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit S' R R')) (braid S (S' ⊗ (R ⊗ R')) ≫ assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL6 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ braid S (S' ⊗ (R ⊗ R')) ≫ assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ braid R' ((S ⊗ S') ⊗ R)) (whiskerRightIso ((pentagonator S S' R R').symm) (braid S (S' ⊗ (R ⊗ R')) ≫ assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso ((braidNat (𝟙 R') (assoc S S' R)).symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ braid S (S' ⊗ (R ⊗ R')) ≫ assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R') (whiskerRightIso (braidNat (𝟙 S) (assoc S' R R')) (assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (threeBlockXiIso (S' ⊗ R) R' S) ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ braid (R' ⊗ S) (S' ⊗ R)) (whiskerRightIso ((pentVar₂ S' R R' S).symm) (braid S' ((R ⊗ R') ⊗ S) ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S)) (whiskerRightIso (braidNat (𝟙 S') (assocInv R R' S)) (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso ((pentagonCell R' S S' R).symm) (braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL7 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (pentagonCell R' S S' R) (braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S S' R)) (assocInv R' S (S' ⊗ R) ≫ braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso ((assocUnit R' S (S' ⊗ R)).symm) (braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S))) (cyclicShiftMirrorPentR0 R R' S S') ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL8 (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ assoc S' R (R' ⊗ S) ≫ braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockOpenNested S' R R' S) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (whiskerRightIso ((assocInvNat (braid S' R) (𝟙 R') (𝟙 S)).symm) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (whiskerRightIso (tensorIdRight (braid S' R) R' S) (assocInv (R ⊗ S') R' S ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftPentR3 R' S' R S) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso ((whiskerLeftEquivCounit (R ⊗ S') (syllepsis R' S)).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S)) (whiskerRightIso ((tensorIdLeft R S' (braid S R')).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S') (braid S R')) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameL9 (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (whiskerRightIso (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) (tensorIdLeft R R' (braid S' S)) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftPentR0 S S' R' R) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((whiskerRightEquivCounit (syllepsis R R') (S' ⊗ S)).symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (blockUnitMerge (braid R' R) (braid S' S)) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((tensorIdRight (braid R R') S' S).symm) ((braid R' R ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocNat (braid R R') (𝟙 S') (𝟙 S)).symm) ((braid R' R ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R')) (whiskerRightIso ((blockStrandOpenNested R S' S R').symm) (assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S)) (whiskerRightIso ((cyclicShiftFramedLast R R' S S').symm) ((braid R' R ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameR1 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) (whiskerRightIso ((tensorRightComp₃ (braid S (S' ⊗ R)) (assoc S' R S) (braid S' (R ⊗ S)) R').symm) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (hexRVar₁TensorRight S' R S R') ((assoc R S S' ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R S) R').symm) (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameR2 (R R' S S' : B) :
    assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerRightIso ((braidNat (𝟙 R') (braid S (S' ⊗ R))).symm) (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ braid S (S' ⊗ R))) (whiskerRightIso (hexRVar₁ R' (S' ⊗ R) S) (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso ((hexSVar₁ R' S (S' ⊗ R)).symm) ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S)) (whiskerRightIso ((assocInvNat (braid S' R) (𝟙 S) (𝟙 R')).symm) ((assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S)) (whiskerRightIso (tensorIdRight (braid S' R) S R') (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (whiskerRightIso (unitBlockMerge (braid S' R) (braid R' S)) (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameR3 (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R') (whiskerRightIso (tensorRightComp (assoc R S' S) (𝟙 R ⊗ₘ braid S' S) R') (braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R') (whiskerRightIso (braidNat (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) (𝟙 R')) (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') (whiskerRightIso ((tensorLeftComp R' (assoc R S' S) (𝟙 R ⊗ₘ braid S' S)).symm) (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

def jHeadBottomFrameR4 (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R') (whiskerRightIso (pentagonInvPair R' R S' S) ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso ((assocNat (𝟙 R') (𝟙 R) (braid S' S)).symm) (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (tensorIdLeft R' R (braid S' S)) (assoc R' R (S ⊗ S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S)) (whiskerRightIso ((assocUnit R' R (S ⊗ S')).symm) ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ assocInv (R ⊗ S') S R' ≫ braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (unitBlockMerge (braid R' R) (braid S' S)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory

end Cattrace
