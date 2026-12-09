import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# Two bricks of the bottom square of the junction's head core: step 3 of the slide core through the three-block braiding cell

A statement module (typed by SHEAF G4 hand UK, 2026-12-02): six definitions and two propositions, no theorem. Free 0-cells of a weak
symmetric monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`: no event, no unit object, no triangle 2-cell.
Letters: `V = S ⊗ S'`; `U_X` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `ν` the syllepsis.
The three-block braiding cell is `Ξ_{R,S,S'} = threeBlockXiIso R S S' : Λ_{R,S,S'} ≅ Ρ_{R,S,S'}` between the words
`Λ_{R,S,S'} = threeBlockSrc R S S' = b_{S,S'⊗R} ⊙ a_{S',R,S} ⊙ b_{S',R⊗S}` and
`Ρ_{R,S,S'} = threeBlockTgt R S S' = a•_{S,S',R} ⊙ b_{V,R} ⊙ a•_{R,S,S'}` (`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`).

Step 3 of the slide core of the junction (`slideCoreStep₃`,
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`) is the cell `Cattrace.ZigzagBraided.zbThetaSnk S S' R`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) under `− ⊗ U_{R'}`: it splits the block `V` behind `R`. The bottom square
of the head core (`JHeadBottomSquare`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`) compares it with the lower
route of the associativity square of the three-block braiding cell. The two propositions of this module write that step through
`Ξ⁻¹_{R,S,S'}`.

## On three 0-cells

* `ZbThetaSnkEqXi Y A' X : Prop` — the cell
  `Cattrace.ZigzagBraided.zbThetaSnk Y A' X : a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})` is the composite of five cells:
  the counit of `a_{X,Y,A'}` inverted; `Ξ⁻¹_{X,Y,A'}` before `a_{X,Y,A'}`; `hexRVar₁ A' X Y`, which opens `b_{A',X⊗Y}`; the unit of
  `a_{A',X,Y}` inverted; the counit of `a_{X,Y,A'}`. Each side holds the syllepsis of the pair `(Y, A')` once. Proved as `zbThetaSnkEqXi` in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`.

## On four 0-cells, in the slide frame

* `jHeadBottomPre R R' S S' = a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)}`, `jHeadBottomSuf R R' S S' = (a_{R,S,S'} ⊗ U_{R'}) ⊙ slideRest R R' S S'`, and
  `jHeadBottomWord R R' S S' w = jHeadBottomPre ⊙ (w ⊗ U_{R'}) ⊙ jHeadBottomSuf` — the slide frame around a letter `w ⊗ U_{R'}`, for a 1-cell
  `w : S ⊗ (S' ⊗ R) ⟶ (R ⊗ S) ⊗ S'`.
* `jHeadBottomXi R R' S S' : jHeadBottomWord Ρ_{R,S,S'} ≅ jHeadBottomWord Λ_{R,S,S'}` — the closed cell: `Ξ⁻¹_{R,S,S'}` under `− ⊗ U_{R'}` (`tensorRightIso₁₁`,
  `Cattrace.Bicategory.Monoidal.Weak.Sylleptic`) in the slide frame.
* `zbRightPre R R' S S' : slideHead ⊙ (b_{V,R} ⊗ U_{R'}) ⊙ slideRest ≅ jHeadBottomWord Ρ_{R,S,S'}` — the counit of `a_{R,S,S'}` under `− ⊗ U_{R'}`
  inverted, then the tensorator `tensorRightComp₃` that merges the three letters `a•_{S,S',R} ⊗ U_{R'}`, `b_{V,R} ⊗ U_{R'}`,
  `a•_{R,S,S'} ⊗ U_{R'}` into `Ρ_{R,S,S'} ⊗ U_{R'}`. Structure only.
* `zbRightPost R R' S S' : jHeadBottomWord Λ_{R,S,S'} ≅ delta4Src R R' S S' ⊙ slideJoin ⊙ slideRest` — the tensorator that splits `Λ_{R,S,S'} ⊗ U_{R'}`
  into its three letters; `hexRVar₁TensorRight S' R S R'`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport`), the cell `hexRVar₁ S' R S` under `− ⊗ U_{R'}`
  letter by letter; the unit of `a_{S',R,S}` inverted and the counit of `a_{R,S,S'}`, both under `− ⊗ U_{R'}`. No syllepsis.
* `ZbThetaSnkRightSplit R R' S S' : Prop := slideCoreStep₃ R R' S S' = zbRightPre R R' S S' ≪≫ jHeadBottomXi R R' S S' ≪≫ zbRightPost R R' S S'` — the
  letterwise form of step 3: `zbThetaSnk S S' R ⊗ U_{R'}` between its tensorators is `zbRightPre`, the closed cell, `zbRightPost`.
  Proved as `zbThetaSnkRightSplit` in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit`.

The module proves nothing. The two propositions are used by `jHeadBottomSquare_of_bricks`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly`).

**Source.** No document states it; these are steps of the proof of the bottom square of the junction's head core, in the direct route
for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The cell `zbThetaSnk` through the three-block cell** (a proposition; NOT proved here; three 0-cells): `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` is
`Ξ⁻¹_{X,Y,A'}` between the inverted counit of `a_{X,Y,A'}` and the opening `hexRVar₁ A' X Y`, the unit of `a_{A',X,Y}` inverted, the
counit of `a_{X,Y,A'}`. Syllepsis `ν_{Y,A'}⁻¹` on both sides (the same cell). -/
def ZbThetaSnkEqXi (Y A' X : B) : Prop :=
  Cattrace.ZigzagBraided.zbThetaSnk Y A' X =
    (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv Y A' X ≫ braid (Y ⊗ A') X) (assocCounit X Y A').symm ≪⊗≫
      whiskerRightIso (threeBlockXiIso X Y A').symm (assoc X Y A') ≪⊗≫
      whiskerLeftIso (braid Y (A' ⊗ X) ≫ assoc A' X Y) (whiskerRightIso (hexRVar₁ A' X Y) (assoc X Y A')) ≪⊗≫
      whiskerLeftIso (braid Y (A' ⊗ X))
        (whiskerRightIso (assocUnit A' X Y).symm
          ((braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y) ≫ assocInv X Y A' ≫ assoc X Y A')) ≪⊗≫
      whiskerLeftIso (braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y)) (assocCounit X Y A') ≪⊗≫
      Iso.refl _ :
    assocInv Y A' X ≫ braid (Y ⊗ A') X ≅ braid Y (A' ⊗ X) ≫ (braid A' X ⊗ₘ 𝟙 Y) ≫ assoc X A' Y ≫ (𝟙 X ⊗ₘ braid A' Y))

/-- The slide frame in front of a letter `w ⊗ U_{R'}`: `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)}`. -/
abbrev jHeadBottomPre (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ (S' ⊗ R)) ⊗ R' :=
  assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))

/-- The slide frame behind a letter `w ⊗ U_{R'}`: `(a_{R,S,S'} ⊗ U_{R'}) ⊙ slideRest`. -/
abbrev jHeadBottomSuf (R R' S S' : B) : ((R ⊗ S) ⊗ S') ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (assoc R S S' ⊗ₘ 𝟙 R') ≫ slideRest R R' S S'

/-- The slide frame around a letter `w ⊗ U_{R'}`, `w` a 1-cell of the word `S S' R`. -/
abbrev jHeadBottomWord (R R' S S' : B) (w : S ⊗ (S' ⊗ R) ⟶ (R ⊗ S) ⊗ S') : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  jHeadBottomPre R R' S S' ≫ (w ⊗ₘ 𝟙 R') ≫ jHeadBottomSuf R R' S S'

/-- The closed cell of the bottom square of the head core: `Ξ⁻¹_{R,S,S'} ⊗ U_{R'}` in the slide frame. Syllepsis `ν_{S,S'}⁻¹`. -/
def jHeadBottomXi (R R' S S' : B) :
    jHeadBottomWord R R' S S' (threeBlockTgt R S S') ≅ jHeadBottomWord R R' S S' (threeBlockSrc R S S') :=
  whiskerLeftIso (jHeadBottomPre R R' S S') (whiskerRightIso (tensorRightIso₁₁ (threeBlockXiIso R S S').symm R') (jHeadBottomSuf R R' S S'))

/-- Step 3 of the slide core before the closed cell: the counit of `a_{R,S,S'}` under `− ⊗ U_{R'}` inverted, then the tensorator that
merges `(a•_{S,S',R} ⊗ U) ⊙ (b_{V,R} ⊗ U) ⊙ (a•_{R,S,S'} ⊗ U)` into `Ρ_{R,S,S'} ⊗ U_{R'}`. Structure only. -/
def zbRightPre (R R' S S' : B) :
    slideHead R R' S S' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ slideRest R R' S S' ≅ jHeadBottomWord R R' S S' (threeBlockTgt R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (jHeadBottomPre R R' S S' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R'))
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R').symm (slideRest R R' S S')) ≪⊗≫
    whiskerLeftIso (jHeadBottomPre R R' S S')
      (whiskerRightIso (tensorRightComp₃ (assocInv S S' R) (braid (S ⊗ S') R) (assocInv R S S') R') (jHeadBottomSuf R R' S S')) ≪⊗≫
    Iso.refl _

/-- Step 3 of the slide core behind the closed cell: the tensorator that splits `Λ_{R,S,S'} ⊗ U_{R'}` into its three letters,
`hexRVar₁ S' R S` under `− ⊗ U_{R'}` letter by letter, the unit of `a_{S',R,S}` inverted, the counit of `a_{R,S,S'}` (both under
`− ⊗ U_{R'}`). No syllepsis. -/
def zbRightPost (R R' S S' : B) :
    jHeadBottomWord R R' S S' (threeBlockSrc R S S') ≅ delta4Src R R' S S' ≫ slideJoin R R' S S' ≫ slideRest R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (jHeadBottomPre R R' S S')
      (whiskerRightIso (tensorRightComp₃ (braid S (S' ⊗ R)) (assoc S' R S) (braid S' (R ⊗ S)) R').symm (jHeadBottomSuf R R' S S')) ≪⊗≫
    whiskerLeftIso (jHeadBottomPre R R' S S' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R'))
      (whiskerRightIso (hexRVar₁TensorRight S' R S R') (jHeadBottomSuf R R' S S')) ≪⊗≫
    whiskerLeftIso (jHeadBottomPre R R' S S' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R'))
      (whiskerRightIso (whiskerRightEquivUnit (assocUnit S' R S) R').symm
        (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫
          jHeadBottomSuf R R' S S')) ≪⊗≫
    whiskerLeftIso (jHeadBottomPre R R' S S' ≫ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫
        ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R'))
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (slideRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- **The letterwise form of step 3 of the slide core** (a proposition; NOT proved here): `zbThetaSnk S S' R ⊗ U_{R'}` between its
tensorators is `zbRightPre`, the closed cell `Ξ⁻¹_{R,S,S'} ⊗ U_{R'}`, `zbRightPost`. From `ZbThetaSnkEqXi S S' R` and the functoriality of
`− ⊗ U_{R'}`. -/
def ZbThetaSnkRightSplit (R R' S S' : B) : Prop :=
  slideCoreStep₃ R R' S S' = zbRightPre R R' S S' ≪≫ jHeadBottomXi R R' S S' ≪≫ zbRightPost R R' S S'

end BraidedMonoidalBicategory

end Cattrace
