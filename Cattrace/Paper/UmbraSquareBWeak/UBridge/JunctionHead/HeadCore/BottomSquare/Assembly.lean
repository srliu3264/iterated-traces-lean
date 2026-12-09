import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackFlat
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The bottom square of the junction's head core from three bricks

A statement module with proved reductions (typed by SHEAF G4 hand UK, 2026-12-02): eight definitions, two propositions, four
theorems, no `sorry`. One theorem is over an ARBITRARY bicategory; the rest is on four free 0-cells `R R' S S'` of a weak symmetric
monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind: no event, no unit object, no
triangle 2-cell. Letters: `V = S ⊗ S'`, `W = R ⊗ R'`, `Z = R' ⊗ S`, `Y = S' ⊗ R`; `U_X` the identity 1-cell, `b` the braiding, `a`, `a•` the
associator and its adjoint inverse, `ν` the syllepsis; `Ξ_{R,S,S'} = threeBlockXiIso R S S'` the three-block braiding cell, between the
words `threeBlockSrc R S S'` and `threeBlockTgt R S S'` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`).

The bottom square of the head core, `JHeadBottomSquare R R' S S'`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`), says that the lower route `xiAssocBot R' S S' R` of the
associativity square of the three-block braiding cell (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs`) behind
`headLetters`, then `xiTgtFrame`, then `cyclicShiftMirrorAsBraided S S' R R'` behind `b_{Z,Y}`, compose to `headChi` followed by the steps
3–6 of the slide core. The lower route begins with `Ξ⁻¹_{W,S,S'}`, a three-block cell at the block `W`. The landed back peel
`q3_threeBlockXiIso_symm_peelBack_flat R S S' R'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackFlat`) writes that cell
as `Ξ⁻¹_{R,S,S'}` between two frames, and step 3 of the slide core holds the same cell `Ξ⁻¹_{R,S,S'}` under `− ⊗ U_{R'}`
(`ZbThetaSnkRightSplit`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`). This module cuts both sides of
the bottom square at that closed cell and reduces the square to three bricks.

## Definitions

* `jHeadBottomPreG R R' S S'`, `jHeadBottomSufG R R' S S'` — the letters in front of and behind a letter `w ⊗ U_{R'}` in the frame of the lower route with
  the frame of the back peel inside it (`xiBotFrame₁`, `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain`; `xiBack`,
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack`), behind `headLetters`.
* `jHeadBottomFramePre R R' S S' : jHeadBottomPreG ≅ jHeadBottomPre` — the change of frame in front of the letter: the pentagonator `pentagonator S S' R R'`
  inverted, two cancellations of `a` (the unit of `a_{S',R,R'}` under `U_S ⊗ −` and the unit of `a_{S,S'⊗R,R'}`, both inverted), the
  pseudonaturality square of `b` at `(U_{R'}, a_{S,S',R})` inverted, the counit of `a_{S,S',R}` under `U_{R'} ⊗ −`.
* `jHeadBottomFrameSuf R R' S S' : jHeadBottomSufG ≅ jHeadBottomSuf` — the change of frame behind the letter: the counit of `a_{W,S,S'}`, `ν_{R,R'}⁻¹ ⊗ U_V`, the unit
  of `a_{R',R,V}`, `(hexSVar₁ R V R')⁻¹`. One syllepsis, `ν_{R,R'}⁻¹`.
* `jHeadBottomFrame R R' S S' x : headLetters ⊙ xiBotFrame₁ R' S S' R (xiBack R S S' R' x) ≅ jHeadBottomWord R R' S S' x` — the change of frame around a
  letter `x ⊗ U_{R'}`, to the slide frame `jHeadBottomWord x` of the bricks module: `jHeadBottomFramePre` and `jHeadBottomFrameSuf` in place.
* `jHeadBottomAlpha R R' S S'` — the left side of the bottom square before the closed cell: the frame `xiBotFr R' S S' R` of the lower route and
  the target frame `q3BackTgtFlat R S S' R'` of the back peel, behind `headLetters`.
* `jHeadBottomKL R R' S S'` — the closed cell `Ξ⁻¹_{R,S,S'} ⊗ U_{R'}` in the frames of the lower route and of the back peel, behind `headLetters`.
* `jHeadBottomBeta R R' S S'` — the left side behind the closed cell: the source frame `q3BackSrcFlat R S S' R'` of the back peel inverted, the
  rest of the lower route (`xiBotGlue₁`, the cell `Ξ_{Y,R',S}`, `xiBotGlue₂`), then `xiTgtFrame` and
  `cyclicShiftMirrorAsBraided S S' R R'` behind `b_{Z,Y}`.

## Statements

* `FrameNatAbstract.frame_nat` (any bicategory, proved): a 2-cell in the middle of a word commutes with 2-cells on the letters in
  front of it and behind it — the interchange law, twice.
* `jHeadBottomLeft_split R R' S S'` (proved): the left side of the bottom square is `jHeadBottomAlpha ≪≫ jHeadBottomKL ≪≫ jHeadBottomBeta`. From the landed cut of
  the lower route `xiAssocBot_eq_pieces` and `xiBotFrame₁Iso_trans` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain`)
  and the landed back peel, inverted.
* `jHeadBottomFrame_natural R R' S S'` (proved): `jHeadBottomKL ≪≫ jHeadBottomFrame (threeBlockSrc R S S') = jHeadBottomFrame (threeBlockTgt R S S') ≪≫ jHeadBottomXi` — the
  closed cell commutes with the change of frame; `frame_nat` and coherence.
* `JHeadBottomTopFrame R R' S S' : Prop := jHeadBottomAlpha ≪≫ jHeadBottomFrame (threeBlockTgt R S S') = headChi ≪≫ zbRightPre` — the top frame: the left
  side before the closed cell, carried to the slide frame, is `headChi` followed by `zbRightPre`. Proved as `jHeadBottomTopFrame` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.TopFrame`.
* `JHeadBottomBottomFrame R R' S S' : Prop := (jHeadBottomFrame (threeBlockSrc R S S'))⁻¹ ≪≫ jHeadBottomBeta = zbRightPost ≪≫ (steps 4, 5, 6 of the slide core)` —
  the bottom frame: the left side behind the closed cell, seen from the slide frame, is `zbRightPost` followed by the steps 4–6 of
  the slide core. Proved as `jHeadBottomBottomFrame` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.HeadCoreClosed`.
* `jHeadBottomSquare_of_bricks : ZbThetaSnkRightSplit R R' S S' → JHeadBottomTopFrame R R' S S' → JHeadBottomBottomFrame R R' S S' →
  JHeadBottomSquare R R' S S'` (proved): `jHeadBottomLeft_split`, `jHeadBottomFrame_natural` and the three hypotheses; algebra of isomorphisms.

**Source.** No document states it; it is a cut of the bottom square of the junction's head core, a step of the direct route for the
weak big square.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace FrameNatAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- A 2-cell in the middle of a word commutes with 2-cells on the letters in front of it and behind it (the interchange law, twice). -/
theorem frame_nat {a b c d : C} {p p' : a ⟶ b} {x x' : b ⟶ c} {s s' : c ⟶ d} (fp : p ⟶ p') (θ : x ⟶ x') (fs : s ⟶ s') :
    p ◁ (θ ▷ s) ≫ fp ▷ (x' ≫ s) ≫ p' ◁ (x' ◁ fs) = fp ▷ (x ≫ s) ≫ p' ◁ (x ◁ fs) ≫ p' ◁ (θ ▷ s') := by
  calc p ◁ (θ ▷ s) ≫ fp ▷ (x' ≫ s) ≫ p' ◁ (x' ◁ fs)
      = (p ◁ (θ ▷ s) ≫ fp ▷ (x' ≫ s)) ≫ p' ◁ (x' ◁ fs) := by rw [Category.assoc]
    _ = (fp ▷ (x ≫ s) ≫ p' ◁ (θ ▷ s)) ≫ p' ◁ (x' ◁ fs) := by rw [whisker_exchange fp (θ ▷ s)]
    _ = fp ▷ (x ≫ s) ≫ p' ◁ (θ ▷ s ≫ x' ◁ fs) := by rw [Category.assoc, whiskerLeft_comp]
    _ = fp ▷ (x ≫ s) ≫ p' ◁ (x ◁ fs ≫ θ ▷ s') := by rw [← whisker_exchange θ fs]
    _ = fp ▷ (x ≫ s) ≫ p' ◁ (x ◁ fs) ≫ p' ◁ (θ ▷ s') := by rw [whiskerLeft_comp]

end FrameNatAbstract

open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letters in front of `w ⊗ U_{R'}` in the frames of the lower route and of the back peel, behind `headLetters`. -/
abbrev jHeadBottomPreG (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ (S' ⊗ R)) ⊗ R' :=
  headLetters R R' S S' ≫ braid R' ((S ⊗ S') ⊗ R) ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫
    assocInv S (S' ⊗ R) R'

/-- The letters behind `w ⊗ U_{R'}` in the frames of the lower route and of the back peel. -/
abbrev jHeadBottomSufG (R R' S S' : B) : ((R ⊗ S) ⊗ S') ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫
    assoc (R ⊗ R') S S'

/-- The change of frame in front of the letter: `π⁻¹_{S,S',R,R'}`, two cancellations of `a`, the cell of `b` at `(U_{R'}, a_{S,S',R})`
inverted, the counit of `a_{S,S',R}` under `U_{R'} ⊗ −`. Structure and one pseudonaturality cell of `b` at an associator. -/
def jHeadBottomFramePre (R R' S S' : B) : jHeadBottomPreG R R' S S' ≅ jHeadBottomPre R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (headLetters R R' S S' ≫ braid R' ((S ⊗ S') ⊗ R))
      (whiskerRightIso (pentagonator S S' R R').symm ((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (headLetters R R' S S' ≫ braid R' ((S ⊗ S') ⊗ R) ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R')
      (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit S' R R')).symm (assocInv S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (headLetters R R' S S' ≫ braid R' ((S ⊗ S') ⊗ R) ≫ (assoc S S' R ⊗ₘ 𝟙 R'))
      (assocUnit S (S' ⊗ R) R').symm ≪⊗≫
    whiskerLeftIso (headLetters R R' S S') (braidNat (𝟙 R') (assoc S S' R)).symm ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S S' R)) (braid R' (S ⊗ (S' ⊗ R)))) ≪⊗≫
    Iso.refl _

/-- The change of frame behind the letter: the counit of `a_{W,S,S'}`, `ν_{R,R'}⁻¹ ⊗ U_V`, the unit of `a_{R',R,V}`, `(hexSVar₁ R V R')⁻¹`
(the cells of `χ(V,R,R')` after its first one). Syllepsis `ν_{R,R'}⁻¹`. -/
def jHeadBottomFrameSuf (R R' S S' : B) : jHeadBottomSufG R R' S S' ≅ jHeadBottomSuf R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))
      (assocCounit (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))
      (whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫
        (braid R R' ⊗ₘ 𝟙 (S ⊗ S')))
      (whiskerRightIso (assocUnit R' R (S ⊗ S')) (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assoc R S S' ⊗ₘ 𝟙 R')
      (whiskerRightIso (hexSVar₁ R (S ⊗ S') R').symm (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

/-- The change of frame around a letter `w ⊗ U_{R'}`: from `headLetters` and the frames of the lower route and of the back peel
(`xiBotFrame₁` with `xiBack` inside) to the slide frame `jHeadBottomWord w`. -/
def jHeadBottomFrame (R R' S S' : B) (x : S ⊗ (S' ⊗ R) ⟶ (R ⊗ S) ⊗ S') :
    headLetters R R' S S' ≫ xiBotFrame₁ R' S S' R (xiBack R S S' R' x) ≅ jHeadBottomWord R R' S S' x :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (jHeadBottomFramePre R R' S S') ((x ⊗ₘ 𝟙 R') ≫ jHeadBottomSufG R R' S S') ≪⊗≫
    whiskerLeftIso (jHeadBottomPre R R' S S') (whiskerLeftIso (x ⊗ₘ 𝟙 R') (jHeadBottomFrameSuf R R' S S')) ≪⊗≫
    Iso.refl _

/-- The left side of the bottom square before the closed cell: the frame of the lower route and the target frame of the back peel, behind
`headLetters`. -/
def jHeadBottomAlpha (R R' S S' : B) :
    headLetters R R' S S' ≫ xiAssocSrc R' S S' R ≅
      headLetters R R' S S' ≫ xiBotFrame₁ R' S S' R (xiBack R S S' R' (threeBlockTgt R S S')) :=
  whiskerLeftIso (headLetters R R' S S')
    (xiBotFr R' S S' R ≪≫ xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (q3BackTgtFlat R S S' R'))

/-- The closed cell `Ξ⁻¹_{R,S,S'} ⊗ U_{R'}` in the frames of the lower route and of the back peel, behind `headLetters`. -/
def jHeadBottomKL (R R' S S' : B) :
    headLetters R R' S S' ≫ xiBotFrame₁ R' S S' R (xiBack R S S' R' (threeBlockTgt R S S')) ≅
      headLetters R R' S S' ≫ xiBotFrame₁ R' S S' R (xiBack R S S' R' (threeBlockSrc R S S')) :=
  whiskerLeftIso (headLetters R R' S S')
    (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (xiBackIso R' (threeBlockXiIso R S S').symm))

/-- The left side of the bottom square behind the closed cell: the source frame of the back peel inverted, the glue of the lower route with
`Ξ_{Y,R',S}`, then `xiTgtFrame` and `π_{S,R}` behind `b_{Z,Y}`. -/
def jHeadBottomBeta (R R' S S' : B) :
    headLetters R R' S S' ≫ xiBotFrame₁ R' S S' R (xiBack R S S' R' (threeBlockSrc R S S')) ≅
      braid (R' ⊗ S) (S' ⊗ R) ≫ (braid S' R ⊗ₘ braid R' S) ≫ cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S) :=
  whiskerLeftIso (headLetters R R' S S')
      (xiBotFrame₁Iso (A := R') (B₁ := S) (C := S') (D := R) (q3BackSrcFlat R S S' R').symm ≪≫ xiBotGlue₁ R' S S' R ≪≫
        xiBotFrame₂Iso (A := R') (B₁ := S) (C := S') (D := R) (threeBlockXiIso (S' ⊗ R) R' S) ≪≫ xiBotGlue₂ R' S S' R) ≪≫
    xiTgtFrame R R' S S' ≪≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorAsBraided S S' R R')

/-- The left side of the bottom square cut at the closed cell: the cut `xiAssocBot_eq_pieces` of the lower route, the landed inverted
back peel at `(R, S, S', R')`, functoriality of the frames. -/
theorem jHeadBottomLeft_split (R R' S S' : B) :
    whiskerLeftIso (headLetters R R' S S') (xiAssocBot R' S S' R) ≪≫ xiTgtFrame R R' S S' ≪≫
        whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorAsBraided S S' R R') =
      jHeadBottomAlpha R R' S S' ≪≫ jHeadBottomKL R R' S S' ≪≫ jHeadBottomBeta R R' S S' := by
  have hP : (threeBlockXiIso (R ⊗ R') S S').symm =
      q3BackTgtFlat R S S' R' ≪≫ xiBackIso R' (threeBlockXiIso R S S').symm ≪≫ (q3BackSrcFlat R S S' R').symm := by
    rw [← Iso.trans_assoc, ← q3_threeBlockXiIso_symm_peelBack_flat R S S' R', Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [xiAssocBot_eq_pieces, hP, xiBotFrame₁Iso_trans, xiBotFrame₁Iso_trans]
  apply Iso.ext
  simp only [jHeadBottomAlpha, jHeadBottomKL, jHeadBottomBeta, Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]

/-- The closed cell commutes with the change of frame (the interchange law). -/
theorem jHeadBottomFrame_natural (R R' S S' : B) :
    jHeadBottomKL R R' S S' ≪≫ jHeadBottomFrame R R' S S' (threeBlockSrc R S S') =
      jHeadBottomFrame R R' S S' (threeBlockTgt R S S') ≪≫ jHeadBottomXi R R' S S' := by
  have key := FrameNatAbstract.frame_nat (jHeadBottomFramePre R R' S S').hom (tensorRightIso₁₁ (threeBlockXiIso R S S').symm R').hom
    (jHeadBottomFrameSuf R R' S S').hom
  apply Iso.ext
  simp only [jHeadBottomKL, jHeadBottomFrame, jHeadBottomXi, xiBotFrame₁Iso, xiBackIso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  have key' := congrArg (fun m => 𝟙 (headLetters R R' S S' ≫ xiBotFrame₁ R' S S' R (xiBack R S S' R' (threeBlockTgt R S S'))) ⊗≫ m ⊗≫
    𝟙 (jHeadBottomWord R R' S S' (threeBlockSrc R S S'))) key
  beta_reduce at key'
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- **The top frame of the bottom square** (a proposition; NOT proved here): the left side of the bottom square before the
closed cell, carried to the slide frame, is `headChi` followed by `zbRightPre`. -/
def JHeadBottomTopFrame (R R' S S' : B) : Prop :=
  jHeadBottomAlpha R R' S S' ≪≫ jHeadBottomFrame R R' S S' (threeBlockTgt R S S') = headChi R R' S S' ≪≫ zbRightPre R R' S S'

/-- **The bottom frame of the bottom square** (a proposition; NOT proved here): the left side of the bottom square behind the closed cell, seen from
the slide frame, is `zbRightPost` followed by the steps 4–6 of the slide core. -/
def JHeadBottomBottomFrame (R R' S S' : B) : Prop :=
  (jHeadBottomFrame R R' S S' (threeBlockSrc R S S')).symm ≪≫ jHeadBottomBeta R R' S S' =
    zbRightPost R R' S S' ≪≫ slideCoreStep₄ R R' S S' ≪≫ slideCoreStep₅ R R' S S' ≪≫ slideCoreStep₆ R R' S S'

/-- **The bottom square of the head core from its bricks**: the letterwise form of step 3 around the closed cell `Ξ⁻¹_{R,S,S'} ⊗ U_{R'}`
(`ZbThetaSnkRightSplit`), the top frame, the bottom frame; the back peel (`q3_threeBlockXiIso_symm_peelBack_flat R S S' R'`) is cited
in `jHeadBottomLeft_split`. Algebra of isomorphisms. -/
theorem jHeadBottomSquare_of_bricks {R R' S S' : B} (hZ : ZbThetaSnkRightSplit R R' S S') (hT : JHeadBottomTopFrame R R' S S')
    (hB : JHeadBottomBottomFrame R R' S S') : JHeadBottomSquare R R' S S' := by
  unfold JHeadBottomSquare
  unfold ZbThetaSnkRightSplit at hZ
  unfold JHeadBottomTopFrame at hT
  unfold JHeadBottomBottomFrame at hB
  have hK : jHeadBottomKL R R' S S' =
      jHeadBottomFrame R R' S S' (threeBlockTgt R S S') ≪≫ jHeadBottomXi R R' S S' ≪≫ (jHeadBottomFrame R R' S S' (threeBlockSrc R S S')).symm := by
    rw [← Iso.trans_assoc, ← jHeadBottomFrame_natural, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [jHeadBottomLeft_split, hK, hZ]
  calc jHeadBottomAlpha R R' S S' ≪≫ (jHeadBottomFrame R R' S S' (threeBlockTgt R S S') ≪≫ jHeadBottomXi R R' S S' ≪≫
          (jHeadBottomFrame R R' S S' (threeBlockSrc R S S')).symm) ≪≫ jHeadBottomBeta R R' S S'
      = (jHeadBottomAlpha R R' S S' ≪≫ jHeadBottomFrame R R' S S' (threeBlockTgt R S S')) ≪≫ jHeadBottomXi R R' S S' ≪≫
          ((jHeadBottomFrame R R' S S' (threeBlockSrc R S S')).symm ≪≫ jHeadBottomBeta R R' S S') := by
        simp only [Iso.trans_assoc]
    _ = headChi R R' S S' ≪≫ (zbRightPre R R' S S' ≪≫ jHeadBottomXi R R' S S' ≪≫ zbRightPost R R' S S') ≪≫ slideCoreStep₄ R R' S S' ≪≫
          slideCoreStep₅ R R' S S' ≪≫ slideCoreStep₆ R R' S S' := by
        rw [hT, hB]
        simp only [Iso.trans_assoc]

end BraidedMonoidalBicategory

end Cattrace
