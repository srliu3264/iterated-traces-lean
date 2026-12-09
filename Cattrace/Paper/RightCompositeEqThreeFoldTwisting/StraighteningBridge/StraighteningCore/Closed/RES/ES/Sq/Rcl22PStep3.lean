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
# rcrRES: the κ-square of the Σ step `rcl22PStep3` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL29` (κ of the word before) and `kL30` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The side run's auxiliary cell `kL30Aux1` is κ(w)'s `kL29Aux1` (the same type and body texts in K: `Word.transport M` along `b_{D,•}`). -/
private theorem rcl22PStep3_aux_eA1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL30Aux1 d M N P = RcrRES.kL29Aux1 d M N P := rfl

/-- The Σ-step `rcl22PStep3` (`P` past `Tn`, the brick `tlComp₂₂ d.dual (blockInterchange P …)` at depth 4) carried to the word `kL29Word1`: the
connecting cell after the common cell 1 (the cell acts on letters disjoint from `Tn` (the triangle on `D`, letter 4) and `P` (letter 5), which keep their places). -/
private noncomputable def rcl22PStep3_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL29Word1 d M N P ≅ RcrRES.kL30Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ d.T))) _ ≪≫ α_ _ _ _)))))

/-- The Σ-step `rcl22PStep3` (`P` past `Tn`, the brick `tlComp₂₂ d.dual (blockInterchange P …)` at depth 4) carried to the word `kL29Word2`: the
connecting cell after the common cell 2 (the cell acts on letters disjoint from `Tn` (the triangle on `D`, letter 4) and `P` (letter 5), which keep their places). -/
private noncomputable def rcl22PStep3_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL29Word2 d M N P ≅ RcrRES.kL30Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ d.T))) _ ≪≫ α_ _ _ _)))))

/-- The Σ-step `rcl22PStep3` (`P` past `Tn`, the brick `tlComp₂₂ d.dual (blockInterchange P …)` at depth 4) carried to the word `kL29Word3`: the
connecting cell after the common cell 3 (the cell acts on letters disjoint from `Tn` (the triangle on `D`, letter 4) and `P` (letter 5), which keep their places). -/
private noncomputable def rcl22PStep3_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL29Word3 d M N P ≅ RcrRES.kL30Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ d.T))) _ ≪≫ α_ _ _ _)))))

/-- Move 1: the far commutation of the common cell 1 (`Ey` past `E8` at the top, `srcEmptyPast`) with the carried brick of `rcl22PStep3` (depth 4, in
the cell's rest). -/
private theorem rcl22PStep3_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl22PStep3 d M N P).hom ≫ (RcrRES.kL30Step1 d M N P).hom = (RcrRES.kL29Step1 d M N P).hom ≫ (rcl22PStep3_aux_C1 d M N P).hom := by
  unfold rcl22PStep3 rcl22PStep3_aux_C1 RcrRES.kL29Step1 RcrRES.kL30Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact (sigma_far_comm (srcEmptyPast d.evDual d.evDual) _).symm

/-- Move 2: the far commutation of the common cell 2 (the box `M` past the braid `b_{D,A}`, the cast `Aux1` read back, depth 7) with the
carried brick (depth 4, before it): the `kL30Aux1` renamed to `kL29Aux1`, the 4 common layers peeled, `sigma_far_comm` with the brick as the swap. -/
private theorem rcl22PStep3_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl22PStep3_aux_C1 d M N P).hom ≫ (RcrRES.kL30Step2 d M N P).hom = (RcrRES.kL29Step2 d M N P).hom ≫ (rcl22PStep3_aux_C2 d M N P).hom := by
  unfold rcl22PStep3_aux_C1 rcl22PStep3_aux_C2 RcrRES.kL29Step2 RcrRES.kL30Step2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  rw [rcl22PStep3_aux_eA1 d M N P]
  iterate 4 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ d.T))) _

/-- Move 3: the far commutation of the common cell 3 (`C2` past `M`, `sinkBottomPast d.coevDual M` read back under `D`, depth 6) with the carried
brick (depth 4, before it). -/
private theorem rcl22PStep3_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl22PStep3_aux_C2 d M N P).hom ≫ (RcrRES.kL30Step3 d M N P).hom = (RcrRES.kL29Step3 d M N P).hom ≫ (rcl22PStep3_aux_C3 d M N P).hom := by
  unfold rcl22PStep3_aux_C2 rcl22PStep3_aux_C3 RcrRES.kL29Step3 RcrRES.kL30Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 4 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ d.T))) _

/-- The carried brick meets the side run's extra cell `kL30Step4` (`P` past `Tn` read back: the same `tlComp₂₂ d.dual (blockInterchange P …)` as
`.symm`, at the same depth 4) and cancels (`tlComp₂₂_symm`, `Iso.hom_inv_id_assoc`). -/
private theorem rcl22PStep3_aux_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) {Z : unitObj B ⟶ unitObj B} (h : RcrRES.kL30Word4 d M N P ⟶ Z) :
    (rcl22PStep3_aux_C3 d M N P).hom ≫ (RcrRES.kL30Step4 d M N P).hom ≫ h = h := by
  have e : (RcrRES.kL30Step4 d M N P).hom = (rcl22PStep3_aux_C3 d M N P).inv := by
    unfold rcl22PStep3_aux_C3 RcrRES.kL30Step4
    simp only [tlComp₂₂_symm, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc]
  rw [e, Iso.hom_inv_id_assoc]

/-- Tail: the side run's `kL30Step5` is κ(w)'s `kL29Step4` (`P` past `M` under `D`): the same cell on the same words (the K texts identical). -/
private theorem rcl22PStep3_aux_t5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL30Step5 d M N P = RcrRES.kL29Step4 d M N P := rfl

/-- The Σ-sequences differ: κ(w) [('Ey', 'E8'), ('C2', 'M'), ('P', 'M')], the side [('Tn', 'P'), ('Ey', 'E8'), ('C2', 'M'), ('P', 'Tn'), ('P', 'M')]. -/
@[reassoc]
theorem kapSq_rcl22PStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl22PStep3 d M N P).hom ≫ (RcrRES.kL30C d M N P).hom = (RcrRES.kL29C d M N P).hom := by
  -- SEQ-DIFF: the side run κ(w′) = `kL30` is κ(w)'s run `kL29` with one extra cell, `kL30Step4` (`P` past `Tn` read back, the step's own brick inverted),
  -- after the three common cells (`Ey` past `E8`, `M` past the braid, `C2` past `M`), all on letters disjoint from the step's two; the step's brick is
  -- carried through those cells by far commutation (`rcl22PStep3_aux_m1..3`, the connecting cells `rcl22PStep3_aux_C1..3`), cancels against `kL30Step4`
  -- (`rcl22PStep3_aux_cancel`), and the tails coincide (`rcl22PStep3_aux_t5`, `rfl`).
  simp only [RcrRES.kL29C, RcrRES.kL30C, Iso.trans_hom]
  rw [reassoc_of% (rcl22PStep3_aux_m1 d M N P), reassoc_of% (rcl22PStep3_aux_m2 d M N P), reassoc_of% (rcl22PStep3_aux_m3 d M N P), rcl22PStep3_aux_cancel d M N P, rcl22PStep3_aux_t5 d M N P]


end

end RcrRES

end TwoDualizableData

end Cattrace
