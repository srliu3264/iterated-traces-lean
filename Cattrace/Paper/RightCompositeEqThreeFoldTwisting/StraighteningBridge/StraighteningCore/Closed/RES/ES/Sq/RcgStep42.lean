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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper

/-!
# rcrRES: the κ-square of the Σ step `rcgStep42` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR63` (κ of the word before) and `kR64` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- A spliced swap followed by its inverse under the same letter cancels (the associators and the whiskered pair `X.inv ▷ r ≫ X.hom ▷ r`). -/
private theorem rcgStep42_aux_cancel {C : Type*} [Bicategory C] {a b c c' e z : C} (u : a ⟶ b) {f₁ : b ⟶ c} {f₂ : c ⟶ e}
    {g₁ : b ⟶ c'} {g₂ : c' ⟶ e} (X : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (r : e ⟶ z) {W : a ⟶ z} (h : u ≫ g₁ ≫ g₂ ≫ r ⟶ W) :
    u ◁ ((α_ g₁ g₂ r).inv ≫ X.inv ▷ r ≫ (α_ f₁ f₂ r).hom) ≫ u ◁ ((α_ f₁ f₂ r).inv ≫ X.hom ▷ r ≫ (α_ g₁ g₂ r).hom) ≫ h = h := by
  rw [← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp]

/-- The Σ-sequences differ: κ(w) [('Ca', 'E6'), ('Ca', 'Ed')], the side [('E6', 'Ed'), ('Ca', 'Ed'), ('Ca', 'E6'), ('Ed', 'E6')]. -/
@[reassoc]
theorem kapSq_rcgStep42 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep42 d M N P).hom ≫ (RcrRES.kR64C d M N P).hom = (RcrRES.kR63C d M N P).hom := by
  -- the sink hexagon one strand down (SortProper): `E6 = d.ev` passes the two events `Ca`-letter and `Ed`-letter in either order, the
  -- events' swap `Ed` past `Ca` carried under its strands before, acting below after; the step is the inverse of the row's first side cell
  have H := sigma_hexagon_sink_under₁ A d.ev ((sinkBottomPast d.coevDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).symm) d.coevDual
  simp only [RcrRES.kR63C, RcrRES.kR64C, Iso.trans_hom]
  unfold rcgStep42 RcrRES.kR63Step1 RcrRES.kR63Step2 RcrRES.kR64Step1 RcrRES.kR64Step2 RcrRES.kR64Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 13 (refine congrArg (whiskerLeft _) ?_)
  rw [MonoidalBicategory.tlComp₂₂_symm, Iso.symm_hom]
  simp only [Category.assoc]
  refine Eq.trans (congrArg (fun z => _ ≫ z) H) ?_
  exact rcgStep42_aux_cancel _ _ _ _


end

end RcrRES

end TwoDualizableData

end Cattrace
