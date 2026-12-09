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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper2
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcrRES: the κ-square of the Σ step `rcgStep89` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR110` (κ of the word before) and `kR111` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The Σ-sequences differ: κ(w) [('E6', 'Ed'), ('E6', 'Ca'), ('Ed', 'Ca')], the side [('Ed', 'Ca'), ('E6', 'Ca'), ('E6', 'Ed')]. -/
@[reassoc]
theorem kapSq_rcgStep89 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep89 d M N P).hom ≫ (RcrRES.kR111C d M N P).hom = (RcrRES.kR110C d M N P).hom := by
  -- SEQ-DIFF (a REORDER = the Yang–Baxter relation of the three sinks `E6`, `Ed`, `Ca` ending the word): κ(w) spells the swaps
  -- Ed∘E6 (under Ca's strands), Ca∘E6, Ca∘Ed; the side spells the step Ed∘Ca, then Ca∘E6, Ed∘E6. Both are one instance of the designer's
  -- top-sink hexagon `sigma_hexagon_sink_top_inv F G H` (NecklaceSigma.SortProper2) with F = Ca's sink `d.coevDual`, G = E6's `d.ev`,
  -- H = Ed's `d.ev` (strands A D | D A | D A), read from the row's word [H, G, F] = κ(w)'s word after its first step: the row says
  -- `k2 ≫ k3 ≫ s2⁻¹ = k1⁻¹ ≫ step ≫ s1` at depth 11; whiskering it by `k1` on the left and by `s2` on the right and cancelling gives the
  -- square, under the eleven common prefix letters (`whiskerLeft_comp` merges them, `congrArg` peels them).
  have H := sigma_hexagon_sink_top_inv d.coevDual d.ev d.ev
  have H1 := congrArg (fun z => ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂Top d.dual (sinkTopEmptyPast d.ev d.ev).symm)).hom ▷ d.coevDual ≫ (α_ _ _ _).hom) ≫ z) H
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Bicategory.hom_inv_whiskerRight_assoc] at H1
  have H2 := congrArg (fun z => z ≫ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ◁ (sinkTopEmptyPast d.ev d.ev).inv) H1
  simp only [Category.assoc, Bicategory.whiskerLeft_hom_inv, Category.comp_id] at H2
  simp only [RcrRES.kR110C, RcrRES.kR111C, rcgStep89, RcrRES.kR110Step1, RcrRES.kR110Step2, RcrRES.kR110Step3, RcrRES.kR111Step1, RcrRES.kR111Step2, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  try simp only [← Bicategory.whiskerLeft_comp]
  try simp only [Category.assoc]
  iterate 11 (refine congrArg (Bicategory.whiskerLeft _) ?_)
  exact H2.symm


end

end RcrRES

end TwoDualizableData

end Cattrace
