import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Cells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackSrc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackFlat
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.StrandBlockTwoOpenings
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# From the flat chains to the bottom frame of the bottom square of the junction's head core

Fourteen theorems, proved, no `sorry`
(proved by SHEAF G4 hand UK, 2026-12-02; the text is generated, by the script `lean/.sandbox/G4/u_jhead_UF/eng/q3stub.py`).
Four free 0-cells `R R' S S'` of a weak symmetric monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`, the class the
theorems bind: no event, no unit object, no triangle 2-cell.

The two sides of the bottom frame `JHeadBottomBottomFrame R R' S S'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly`) are written as flat chains in thirteen segments in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Cells`. This module connects the segments with the named cells.

* `jHeadBottomFrameL1_eq`, …, `jHeadBottomFrameL9_eq`, `jHeadBottomFrameR1_eq`, …, `jHeadBottomFrameR4_eq` — one lemma per segment:
  the named cell is the flat segment between two coherence isomorphisms (`Iso.refl _ ≪⊗≫ segment ≪⊗≫ Iso.refl _`). The named cells:
  L1 `jHeadBottomFrameSuf R R' S S'` inverted and L2 `jHeadBottomFramePre R R' S S'` inverted, each whiskered into its place in the change of frame
  (`jHeadBottomFrame`, in the statement module); L3, L4, L5 the three parts `xiBackSrcC`, `xiBackSrcB`, `xiBackSrcA` of the source frame of
  the back peel (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackSrc`), inverted, inside `xiBotFrame₁Iso` and behind
  `headLetters`; L6 `xiBotGlue₁`, the cell `threeBlockXiIso (S' ⊗ R) R' S` inside `xiBotFrame₂Iso`, `xiBotGlue₂`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain`), behind `headLetters`; L7 `xiTgtFrame R R' S S'`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`); L8, L9 the steps of
  `cyclicShiftMirrorAsBraided S S' R R'` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`) behind `b_{R'⊗S,S'⊗R}`;
  R1 `zbRightPost R R' S S'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`); R2, R3, R4
  `slideCoreStep₄`, `slideCoreStep₅`, `slideCoreStep₆` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`). Each proof
  unfolds the definitions; the rest is coherence.
* `jHeadBottomBottomFrame_of_chain : (L1 ≪≫ L2 ≪≫ … ≪≫ L9 = R1 ≪≫ R2 ≪≫ R3 ≪≫ R4) → JHeadBottomBottomFrame R R' S S'`, where `Ln`, `Rn` stand for
  `jHeadBottomFrameLn R R' S S'`, `jHeadBottomFrameRn R R' S S'` — the equality of the two flat composites gives the bottom frame. From
  the segment lemmas, with `jHeadBottomBeta` and `cyclicShiftMirrorAsBraided` unfolded; the source frame `q3BackSrcFlat R S S' R'` of the back
  peel is cut into its three parts by the landed `xiBackSrc_eq_q3Flat`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackFlat`) and `xiBotFrame₁Iso_trans`.

The hypothesis of the last theorem is the theorem `jHeadBottomFrame_chain_eq` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain`; the bottom frame is closed as `jHeadBottomBottomFrame` in
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.HeadCoreClosed`.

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

/-- Segment `jHeadBottomFrameL1` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL1_eq (R R' S S' : B) :
    (whiskerLeftIso (jHeadBottomPre R R' S S') (whiskerLeftIso ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') (jHeadBottomFrameSuf R R' S S'))).symm =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL1 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL1, jHeadBottomFrameSuf, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL2` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL2_eq (R R' S S' : B) :
    (whiskerRightIso (jHeadBottomFramePre R R' S S') (((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ jHeadBottomSufG R R' S S')).symm =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL2 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL2, jHeadBottomFramePre, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL3` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL3_eq (R R' S S' : B) :
    whiskerLeftIso (headLetters R R' S S') (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcC R S S' R').symm) =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL3 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL3, xiBotFrame₁Iso, xiBackSrcC, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL4` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL4_eq (R R' S S' : B) :
    whiskerLeftIso (headLetters R R' S S') (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcB R S S' R').symm) =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL4 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL4, xiBotFrame₁Iso, xiBackSrcB, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL5` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL5_eq (R R' S S' : B) :
    whiskerLeftIso (headLetters R R' S S') (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcA R S S' R').symm) =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL5 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL5, xiBotFrame₁Iso, xiBackSrcA, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL6` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL6_eq (R R' S S' : B) :
    whiskerLeftIso (headLetters R R' S S') (xiBotGlue₁ R' S S' R ≪≫ xiBotFrame₂Iso (A := R') (B₁ := S) (C := S') (D := R) (threeBlockXiIso (S' ⊗ R) R' S) ≪≫ xiBotGlue₂ R' S S' R) =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL6 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL6, xiBotGlue₁, xiBotGlue₂, xiBotFrame₂Iso, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL7` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL7_eq (R R' S S' : B) :
    xiTgtFrame R R' S S' =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL7 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL7, xiTgtFrame, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL8` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL8_eq (R R' S S' : B) :
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R' ≪≫ whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockOpenNested S' R R' S) (assocInv R R' (S ⊗ S'))) ≪≫ cyclicShiftMirrorPiStep₁ S S' R R' ≪≫ cyclicShiftMirrorPiStep₂ S S' R R') =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL8 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL8, cyclicShiftMirrorPiStep₁, cyclicShiftMirrorPiStep₂, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameL9` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameL9_eq (R R' S S' : B) :
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorPiStep₃ S S' R R' ≪≫ cyclicShiftMirrorPiStep₄ S S' R R' ≪≫ cyclicShiftMirrorPiStep₅ S S' R R' ≪≫ cyclicShiftMirrorPiClose S S' R R') =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameL9 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameL9, cyclicShiftMirrorPiStep₃, cyclicShiftMirrorPiStep₄, cyclicShiftMirrorPiStep₅, cyclicShiftMirrorPiClose, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameR1` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameR1_eq (R R' S S' : B) :
    zbRightPost R R' S S' =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameR1 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameR1, zbRightPost, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameR2` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameR2_eq (R R' S S' : B) :
    slideCoreStep₄ R R' S S' =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameR2 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameR2, slideCoreStep₄, delta4BHead, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameR3` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameR3_eq (R R' S S' : B) :
    slideCoreStep₅ R R' S S' =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameR3 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameR3, slideCoreStep₅, braidUnsplit, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Segment `jHeadBottomFrameR4` is its named side (the definitions unfolded; coherence). -/
theorem jHeadBottomFrameR4_eq (R R' S S' : B) :
    slideCoreStep₆ R R' S S' =
      (Iso.refl _ ≪⊗≫ jHeadBottomFrameR4 R R' S S' ≪⊗≫ Iso.refl _) := by
  apply Iso.ext
  simp only [jHeadBottomFrameR4, slideCoreStep₆, slideTail, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **The bottom frame of the bottom square from the flat equality**: the nine left segments compose to the four right segments. -/
theorem jHeadBottomBottomFrame_of_chain {R R' S S' : B}
    (h : jHeadBottomFrameL1 R R' S S' ≪≫ jHeadBottomFrameL2 R R' S S' ≪≫ jHeadBottomFrameL3 R R' S S' ≪≫ jHeadBottomFrameL4 R R' S S' ≪≫ jHeadBottomFrameL5 R R' S S' ≪≫ jHeadBottomFrameL6 R R' S S' ≪≫ jHeadBottomFrameL7 R R' S S' ≪≫ jHeadBottomFrameL8 R R' S S' ≪≫ jHeadBottomFrameL9 R R' S S' =
      jHeadBottomFrameR1 R R' S S' ≪≫ jHeadBottomFrameR2 R R' S S' ≪≫ jHeadBottomFrameR3 R R' S S' ≪≫ jHeadBottomFrameR4 R R' S S') :
    JHeadBottomBottomFrame R R' S S' := by
  unfold JHeadBottomBottomFrame
  have hF : (jHeadBottomFrame R R' S S' (threeBlockSrc R S S')).symm =
      (Iso.refl _ ≪⊗≫ (jHeadBottomFrameL1 R R' S S' ≪≫ jHeadBottomFrameL2 R R' S S') ≪⊗≫ Iso.refl _) := by
    apply Iso.ext
    simp only [jHeadBottomFrame, jHeadBottomFrameL1, jHeadBottomFrameL2, jHeadBottomFramePre, jHeadBottomFrameSuf, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  have hS : xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (q3BackSrcFlat R S S' R').symm =
      xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcC R S S' R').symm ≪≫ xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcB R S S' R').symm ≪≫
        xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcA R S S' R').symm := by
    rw [← xiBackSrc_eq_q3Flat, ← xiBotFrame₁Iso_trans, ← xiBotFrame₁Iso_trans]
    congr 1
    apply Iso.ext
    simp only [xiBackSrc, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  have hL : (jHeadBottomFrame R R' S S' (threeBlockSrc R S S')).symm ≪≫ jHeadBottomBeta R R' S S' =
      (Iso.refl _ ≪⊗≫ (jHeadBottomFrameL1 R R' S S' ≪≫ jHeadBottomFrameL2 R R' S S' ≪≫ jHeadBottomFrameL3 R R' S S' ≪≫ jHeadBottomFrameL4 R R' S S' ≪≫ jHeadBottomFrameL5 R R' S S' ≪≫ jHeadBottomFrameL6 R R' S S' ≪≫ jHeadBottomFrameL7 R R' S S' ≪≫ jHeadBottomFrameL8 R R' S S' ≪≫ jHeadBottomFrameL9 R R' S S') ≪⊗≫ Iso.refl _) := by
    have e3 := jHeadBottomFrameL3_eq R R' S S'
    have e4 := jHeadBottomFrameL4_eq R R' S S'
    have e5 := jHeadBottomFrameL5_eq R R' S S'
    have e6 := jHeadBottomFrameL6_eq R R' S S'
    have e7 := jHeadBottomFrameL7_eq R R' S S'
    have e8 := jHeadBottomFrameL8_eq R R' S S'
    have e9 := jHeadBottomFrameL9_eq R R' S S'
    have hB : jHeadBottomBeta R R' S S' =
        whiskerLeftIso (headLetters R R' S S') (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcC R S S' R').symm) ≪≫
          whiskerLeftIso (headLetters R R' S S') (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcB R S S' R').symm) ≪≫
          whiskerLeftIso (headLetters R R' S S') (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackSrcA R S S' R').symm) ≪≫
          whiskerLeftIso (headLetters R R' S S') (xiBotGlue₁ R' S S' R ≪≫ xiBotFrame₂Iso (A := R') (B₁ := S) (C := S') (D := R) (threeBlockXiIso (S' ⊗ R) R' S) ≪≫ xiBotGlue₂ R' S S' R) ≪≫
          xiTgtFrame R R' S S' ≪≫
          whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R' ≪≫ whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockOpenNested S' R R' S) (assocInv R R' (S ⊗ S'))) ≪≫ cyclicShiftMirrorPiStep₁ S S' R R' ≪≫ cyclicShiftMirrorPiStep₂ S S' R R') ≪≫
          whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorPiStep₃ S S' R R' ≪≫ cyclicShiftMirrorPiStep₄ S S' R R' ≪≫ cyclicShiftMirrorPiStep₅ S S' R R' ≪≫ cyclicShiftMirrorPiClose S S' R R') := by
      apply Iso.ext
      simp only [jHeadBottomBeta, cyclicShiftMirrorAsBraided, hS, Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [hB, hF, e3, e4, e5, e6, e7, e8, e9]
    apply Iso.ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
    bicategory
  have hR : zbRightPost R R' S S' ≪≫ slideCoreStep₄ R R' S S' ≪≫ slideCoreStep₅ R R' S S' ≪≫ slideCoreStep₆ R R' S S' =
      (Iso.refl _ ≪⊗≫ (jHeadBottomFrameR1 R R' S S' ≪≫ jHeadBottomFrameR2 R R' S S' ≪≫ jHeadBottomFrameR3 R R' S S' ≪≫ jHeadBottomFrameR4 R R' S S') ≪⊗≫ Iso.refl _) := by
    rw [jHeadBottomFrameR1_eq R R' S S', jHeadBottomFrameR2_eq R R' S S', jHeadBottomFrameR3_eq R R' S S', jHeadBottomFrameR4_eq R R' S S']
    apply Iso.ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
    bicategory
  rw [hL, hR, h]

end BraidedMonoidalBicategory

end Cattrace
