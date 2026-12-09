import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.TopFrameAbstract
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs

/-!
# The top frame of the bottom square of the junction's head core, proved

One theorem, `jHeadBottomTopFrame R R' S S' : JHeadBottomTopFrame R R' S S'`, proved, no `sorry` (proved by SHEAF G2 hand tx for G4,
2026-12-02). The proposition is stated in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly`:
`jHeadBottomAlpha R R' S S' ≪≫ jHeadBottomFrame R R' S S' (threeBlockTgt R S S') = headChi R R' S S' ≪≫ zbRightPre R R' S S'`, an equation of
2-isomorphisms on four free 0-cells `R, R', S, S'`. The module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the binder of the
statement; the two facts the proof cites are stated over `MonoidalBicategoryWeak` and `BraidedMonoidalBicategoryStructWeak`, and no
braided, sylleptic or symmetry axiom is used. The proposition is one of the three bricks from which `jHeadBottomSquare_of_bricks` (the
statement's module) derives the bottom square of the junction's head core.

## In words

`U_W` is the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse with unit `η_a` and counit `ε_a`, `ν` the
syllepsis, `V = S ⊗ S'`, `W = R ⊗ R'`. Both sides are 2-isomorphisms from
`a_{R',S,S'⊗R} ⊙ (U_{R'} ⊗ a•_{S,S',R}) ⊙ b_{R',V⊗R} ⊙ a_{V,R,R'} ⊙ b_{V,W}` (`headLetters R R' S S'` followed by `xiAssocSrc R' S S' R`, the source
word of the two routes of the associativity square of the three-block braiding cell) to
`a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ ((a•_{S,S',R} ⊙ b_{V,R} ⊙ a•_{R,S,S'}) ⊗ U_{R'}) ⊙ (a_{R,S,S'} ⊗ U_{R'}) ⊙ b_{R⊗V,R'} ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V)`
(`jHeadBottomWord R R' S S' (threeBlockTgt R S S')`).

* LEFT, fifteen cells. `xiBotFr R' S S' R`: the unit `η_a(S,S',W)` in front of `b_{V,W}` and the inverse counit `ε_a(W,S,S')⁻¹` behind it.
  `q3BackTgtFlat R S S' R'`, the target frame of the back peel of the three-block cell: `hexRVar₁ V R R'` opens `b_{V,W}` into
  `a•_{V,R,R'} ⊙ (b_{V,R} ⊗ U_{R'}) ⊙ a_{R,V,R'} ⊙ (U_R ⊗ b_{V,R'}) ⊙ a•_{R,R',V}`; `(pentRev S S' R R')⁻¹`; `(ε_a(R,S,S') ⊗ U_{R'})⁻¹`; the
  tensorator `tensorRightComp₃`. `jHeadBottomFramePre R R' S S'`: `(pentagonator S S' R R')⁻¹`, `(U_S ⊗ η_a(S',R,R'))⁻¹`, `η_a(S,S'⊗R,R')⁻¹`, the
  pseudonaturality square of `b` at `(U_{R'}, a_{S,S',R})` inverted, `U_{R'} ⊗ ε_a(S,S',R)`. `jHeadBottomFrameSuf R R' S S'`: `ε_a(W,S,S')`,
  `ν_{R,R'}⁻¹ ⊗ U_V`, `η_a(R',R,V)`, `(hexSVar₁ R V R')⁻¹`.
* RIGHT, eight cells. `headChi R R' S S'`: `hexRVar₁ V R R'`, `ν_{R,R'}⁻¹ ⊗ U_V`, `η_a(R',R,V)`, `(hexSVar₁ R V R')⁻¹`, `η_a(V,R,R')⁻¹`, then the
  pseudonaturality square of `b` at `(U_{R'}, a•_{S,S',R})`. `zbRightPre R R' S S'`: `(ε_a(R,S,S') ⊗ U_{R'})⁻¹`, the tensorator.

## The proof

The word has three zones (`jHeadBottomTop_frame_abs`,
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.TopFrameAbstract`). Behind the opened crossing both sides carry the same
three cells (`ν_{R,R'}⁻¹ ⊗ U_V`, `η_a(R',R,V)`, `(hexSVar₁ R V R')⁻¹`), and the left side inserts `a•_{W,S,S'} ⊙ a_{W,S,S'}` behind them and
removes it again. On the middle letter `b_{V,R} ⊗ U_{R'}` both sides carry the same two cells. In front, the seven cells of the left side
equal the two of the right side (`jHeadBottomTop_core_abs`, same module) by two landed facts:

* `pentRev_demate S S' R R'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevDemate`): the reversed pentagonator is the de-mate
  of the inverse pentagonator along the units of `a`;
* `braidNat_inv_eq_vmate_weak R' (assocUnit S S' R) (assocCounit S S' R) (assocUnit_assocCounit_left S S' R)`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t`; the triangle identity is in
  `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`), unfolded by `vmate_hom` (`Cattrace.Bicategory.VerticalMate`):
  the pseudonaturality square of `b` at the adjoint inverse `a•_{S,S',R}` is the vertical mate of its square at `a_{S,S',R}`.

The landed frames the left side names are `xiBotFr`, `xiBotFrame₁Iso` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain`) and
`q3BackTgtFlat` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBackFlat`). That each side is the corresponding abstract route at
these letters is coherence of the bicategory (the definitions unfolded, `bicategory`). Four interchanges; `ν_{R,R'}⁻¹` occurs once on each
side and is never moved against another cell on its letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The top frame of the bottom square of the junction's head core, proved**: the frame of `xiAssocBot`, the target frame of the back
peel and the change of frame are `headChi` followed by `zbRightPre` (module docstring). -/
theorem jHeadBottomTopFrame (R R' S S' : B) : JHeadBottomTopFrame R R' S S' := by
  unfold JHeadBottomTopFrame
  ext
  have hε : (assocCounit (R ⊗ R') S S').inv ≫ (assocCounit (R ⊗ R') S S').hom = 𝟙 _ := Iso.inv_hom_id _
  refine Eq.trans ?_ ((congrArg
    (fun t => (𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ : headLetters R R' S S' ≫ xiAssocSrc R' S S' R ⟶ jHeadBottomWord R R' S S' (threeBlockTgt R S S')))
    (BottomTopFrameAbstract.jHeadBottomTop_frame_abs
      (h := headLetters R R' S S' ≫ braid R' ((S ⊗ S') ⊗ R)) (aV := assoc (S ⊗ S') R R') (X := braid (S ⊗ S') (R ⊗ R'))
      (aV' := assocInv (S ⊗ S') R R') (m := braid (S ⊗ S') R ⊗ₘ 𝟙 R')
      (R2 := assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))
      (g := assoc S S' (R ⊗ R')) (g' := assocInv S S' (R ⊗ R'))
      (pp := (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') (c := assocInv S S' R ⊗ₘ 𝟙 R')
      (k' := assocInv (R ⊗ R') S S') (k := assoc (R ⊗ R') S S') (pre := jHeadBottomPre R R' S S')
      (Pp := threeBlockTgt R S S' ⊗ₘ 𝟙 R') (d' := assoc R S S' ⊗ₘ 𝟙 R') (CT := slideRest R R' S S')
      (assocUnit S S' (R ⊗ R')).hom (assocCounit (R ⊗ R') S S').inv (assocCounit (R ⊗ R') S S').hom
      (hexRVar₁ (S ⊗ S') R R').hom
      (𝟙 _ ⊗≫ (pentRev S S' R R').inv ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R')) ◁ (whiskerRightEquivCounit (assocCounit R S S') R').inv ⊗≫
        (tensorRightComp₃ (assocInv S S' R) (braid (S ⊗ S') R) (assocInv R S S') R').hom ▷ (assoc R S S' ⊗ₘ 𝟙 R') ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ (jHeadBottomFramePre R R' S S').hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫
        (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S')) ◁
          (whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).inv ⊗≫
        (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S'))) ◁
          (assocUnit R' R (S ⊗ S')).hom ▷ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ⊗≫
        (hexSVar₁ R (S ⊗ S') R').inv ▷ (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ⊗≫ 𝟙 _)
      (assocUnit (S ⊗ S') R R').inv
      (𝟙 _ ⊗≫ assoc R' S (S' ⊗ R) ◁ (braidNat (𝟙 R') (assocInv S S' R)).hom ⊗≫ 𝟙 _)
      hε ?_)).trans ?_)
  · -- the left side is the left route: the same cells in the same order
    simp only [jHeadBottomAlpha, jHeadBottomFrame, jHeadBottomFrameSuf, xiBotFr, xiBotFrame₁Iso, q3BackTgtFlat, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · -- the left zone: `pentRev_demate` and the vertical mate of `braidNat`
    refine Eq.trans ?_ ((congrArg
      (fun t => (𝟙 _ ⊗≫ assoc R' S (S' ⊗ R) ◁ t ⊗≫ 𝟙 _ :
        (headLetters R R' S S' ≫ braid R' ((S ⊗ S') ⊗ R)) ≫ assoc (S ⊗ S') R R' ≫ assocInv (S ⊗ S') R R' ⟶
          jHeadBottomPre R R' S S' ≫ (assocInv S S' R ⊗ₘ 𝟙 R')))
      (BottomTopFrameAbstract.jHeadBottomTop_core_abs
        (hB := 𝟙 R' ⊗ₘ assocInv S S' R) (bq := braid R' ((S ⊗ S') ⊗ R)) (aV := assoc (S ⊗ S') R R')
        (aV' := assocInv (S ⊗ S') R R') (g := assoc S S' (R ⊗ R')) (g' := assocInv S S' (R ⊗ R'))
        (pp := (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') (c := assocInv S S' R ⊗ₘ 𝟙 R')
        (c' := assoc S S' R ⊗ₘ 𝟙 R') (qq := assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R'))
        (c'' := 𝟙 R' ⊗ₘ assoc S S' R) (bq' := braid R' (S ⊗ (S' ⊗ R)))
        (assocUnit S S' (R ⊗ R'))
        (α_ (𝟙 S ⊗ₘ assocInv S' R R') (assocInv S (S' ⊗ R) R') (assocInv S S' R ⊗ₘ 𝟙 R') ≪≫ pentRev S S' R R')
        (𝟙 _ ⊗≫ (pentagonator S S' R R').inv ⊗≫ 𝟙 _)
        (𝟙 _ ⊗≫ assoc S (S' ⊗ R) R' ◁ (whiskerLeftEquivUnit S (assocUnit S' R R')).inv ▷ assocInv S (S' ⊗ R) R' ⊗≫
          (assocUnit S (S' ⊗ R) R').inv ⊗≫ 𝟙 _)
        (assocUnit (S ⊗ S') R R') (whiskerRightEquivUnit (assocUnit S S' R) R')
        (braidNat (𝟙 R') (assoc S S' R)).inv (whiskerLeftEquivCounit R' (assocCounit S S' R)).hom
        (braidNat (𝟙 R') (assocInv S S' R)).hom ?_ ?_)).trans ?_)
    · simp only [jHeadBottomFramePre, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        bicategoricalIsoComp]
      bicategory
    · -- `pentRev` is the de-mate of `π⁻¹`
      have hd := pentRev_demate S S' R R'
      refine Eq.trans ?_ ((congrArg
        (fun t => (𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ :
          (assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') ≫
            (assocInv S S' R ⊗ₘ 𝟙 R') ⟶ 𝟙 _)) hd).trans ?_) <;>
      · simp only [compUnit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    · -- the cell of `b` at `a•_{S,S',R}` is the vertical mate of its cell at `a_{S,S',R}`
      rw [braidNat_inv_eq_vmate_weak R' (assocUnit S S' R) (assocCounit S S' R) (assocUnit_assocCounit_left S S' R), vmate_hom]
      bicategory
    · bicategory
  · -- the right side is the right route: the same cells in the same order
    simp only [headChi, chiStep, chiBlock, zbRightPre, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
