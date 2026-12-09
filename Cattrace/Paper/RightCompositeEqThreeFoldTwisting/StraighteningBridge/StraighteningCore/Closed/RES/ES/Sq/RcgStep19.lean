import Cattrace.Paper.CompareThreeShadowsPentagonRightBraid
import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Frames
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.E
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R10
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R11
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R12
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R13
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R14
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R15
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R16
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R17
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R18
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R19
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R20
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R21
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R22
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R23
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R24
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R25
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R26
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R27
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R28
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R3
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R5
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R6
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R7
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R8
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R9
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Words
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.WholeCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P35
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcrRES: the κ-square of the Σ step `rcgStep19` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR40` (κ of the word before) and `kR41` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The Σ-sequences differ: κ(w) [('C2', 'E6'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')], the side [('N', 'M'), ('C2', 'E6'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')]. -/
@[reassoc]
theorem kapSq_rcgStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep19 d M N P).hom ≫ (RcrRES.kR41C d M N P).hom = (RcrRES.kR40C d M N P).hom := by
  -- REORDER (hand J, MEET shape): the step's swap `M` past `N` (depth 8) is κ(w)'s third cell; the two cells before it (the pair `C2` carried
  -- after `b`, `E6` past `C2`, depths 12/13) act on the rest below the swap, so one far commutation (`sigma_far_comm`, the two deep cells
  -- merged into its `θ`) moves the swap to the front, where it MEETS the side's step; the tails are the same cells under the other run's
  -- names (`rfl`), as is the bookkeeping cell `kR41Aux1 = kR40Aux1` inside the first cell.
  have eA : RcrRES.kR41Aux1 d M N P = RcrRES.kR40Aux1 d M N P := rfl
  have far : (rcgStep19 d M N P).hom ≫ ((RcrRES.kR41Step1 d M N P).hom ≫ (RcrRES.kR41Step2 d M N P).hom) =
      ((RcrRES.kR40Step1 d M N P).hom ≫ (RcrRES.kR40Step2 d M N P).hom) ≫ (RcrRES.kR40Step3 d M N P).hom := by
    simp only [rcgStep19, RcrRES.kR41Step1, RcrRES.kR41Step2, RcrRES.kR40Step1, RcrRES.kR40Step2, RcrRES.kR40Step3, eA,
      Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    iterate 8 (refine congrArg (Bicategory.whiskerLeft _) ?_)
    exact sigma_far_comm _ _
  have e3 : (RcrRES.kR41Step3 d M N P).hom = (RcrRES.kR40Step4 d M N P).hom := rfl
  have e4 : (RcrRES.kR41Step4 d M N P).hom = (RcrRES.kR40Step5 d M N P).hom := rfl
  have e5 : (RcrRES.kR41Step5 d M N P).hom = (RcrRES.kR40Step6 d M N P).hom := rfl
  have e6 : (RcrRES.kR41Step6 d M N P).hom = (RcrRES.kR40Step7 d M N P).hom := rfl
  have e7 : (RcrRES.kR41Step7 d M N P).hom = (RcrRES.kR40Step8 d M N P).hom := rfl
  have e8 : (RcrRES.kR41Step8 d M N P).hom = (RcrRES.kR40Step9 d M N P).hom := rfl
  have e9 : (RcrRES.kR41Step9 d M N P).hom = (RcrRES.kR40Step10 d M N P).hom := rfl
  have e10 : (RcrRES.kR41Step10 d M N P).hom = (RcrRES.kR40Step11 d M N P).hom := rfl
  have e11 : (RcrRES.kR41Step11 d M N P).hom = (RcrRES.kR40Step12 d M N P).hom := rfl
  have e12 : (RcrRES.kR41Step12 d M N P).hom = (RcrRES.kR40Step13 d M N P).hom := rfl
  have e13 : (RcrRES.kR41Step13 d M N P).hom = (RcrRES.kR40Step14 d M N P).hom := rfl
  have e14 : (RcrRES.kR41Step14 d M N P).hom = (RcrRES.kR40Step15 d M N P).hom := rfl
  have e15 : (RcrRES.kR41Step15 d M N P).hom = (RcrRES.kR40Step16 d M N P).hom := rfl
  have e16 : (RcrRES.kR41Step16 d M N P).hom = (RcrRES.kR40Step17 d M N P).hom := rfl
  have e17 : (RcrRES.kR41Step17 d M N P).hom = (RcrRES.kR40Step18 d M N P).hom := rfl
  simp only [RcrRES.kR40C, RcrRES.kR41C, Iso.trans_hom]
  rw [reassoc_of% far, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]


end

end RcrRES

end TwoDualizableData

end Cattrace
