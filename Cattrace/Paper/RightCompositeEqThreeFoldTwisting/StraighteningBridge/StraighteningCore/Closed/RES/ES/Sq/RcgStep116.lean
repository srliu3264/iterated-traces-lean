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
# rcrRES: the κ-square of the Σ step `rcgStep116` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR137` (κ of the word before) and `kR138` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-!
### `kapSq_rcgStep116` — the SEQ-DIFF proof (a698)
The Σ-step `rcgStep116` swaps the pair `N`, `P`; κ(w)'s run `kR137` (9 steps) and the side run `kR138` (10 steps) are the same erase+sort moves
except that `Cc` and then `M` pass the pair in the other order (two hexagons) and that the side run ends with the pair swapped back (its last step, the
step's own brick read backwards). The step's brick is carried along κ(w)'s run (connecting cells `rcgStep116_aux_C<k> : kR137Word k ≅ kR138Word k`, the brick
at the pair's position): far commutation (`sigma_far_comm`/`sigma_far_comm_inv`) where a step acts on other letters, the hexagon rows
(`sigma_hexagon_under_rest` / `sigma_hexagon_sink_under₁`, read from their middle vertex) where `Cc`/`M` pass the pair, and the carried brick cancels
against the side run's last swap (`rcgStep116_aux_cancel`); the remaining side steps are κ(w)'s (`rfl`). All helpers are private. -/

/-- The step's brick carried to the words after move 1 (depth 2). -/
private noncomputable def rcgStep116_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR137Word1 d M N P ≅ RcrRES.kR138Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ N))) _ ≪≫ α_ _ _ _)))

/-- Move 1: the far commutation of `kR137Step1`/`kR138Step1` (Step 1: `Cc` (inserted above the pair of `Ca`) past `Ca`; depth 5) with the carried brick (depth 2; the carried brick before the step). -/
private theorem rcgStep116_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116 d M N P).hom ≫ (RcrRES.kR138Step1 d M N P).hom = (RcrRES.kR137Step1 d M N P).hom ≫ (rcgStep116_aux_C1 d M N P).hom := by
  unfold rcgStep116 rcgStep116_aux_C1 kR137Step1 kR138Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 2 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ N))) _

/-- The step's brick carried to the words after move 2 (depth 2). -/
private noncomputable def rcgStep116_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR137Word2 d M N P ≅ RcrRES.kR138Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ N))) _ ≪≫ α_ _ _ _)))

/-- Move 2: the far commutation of `kR137Step2`/`kR138Step2` (Step 2: `Cc` past `Tstar`; depth 4) with the carried brick (depth 2; the carried brick before the step). -/
private theorem rcgStep116_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116_aux_C1 d M N P).hom ≫ (RcrRES.kR138Step2 d M N P).hom = (RcrRES.kR137Step2 d M N P).hom ≫ (rcgStep116_aux_C2 d M N P).hom := by
  unfold rcgStep116_aux_C1 rcgStep116_aux_C2 kR137Step2 kR138Step2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 2 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ N))) _

/-- The step's brick carried to the words after move 4 (depth 3: the pair sits one letter further on, behind `Cc`). -/
private noncomputable def rcgStep116_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR137Word4 d M N P ≅ RcrRES.kR138Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _ ≪≫ α_ _ _ _))))

/-- Hexagon 1: `kR137Step3`/`kR137Step4` (Step 3: `Cc` past `P`; Step 4: `Cc` past `N`) against the side run's
`kR138Step3`/`kR138Step4` (the same two passes in the other order), with the carried brick before (depth 2) and after (depth 3): the Σ-hexagon
`sigma_hexagon_under_rest` read from its middle vertex (the row's two inverted cells moved across). -/
private theorem rcgStep116_aux_h3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116_aux_C2 d M N P).hom ≫ (RcrRES.kR138Step3 d M N P).hom ≫ (RcrRES.kR138Step4 d M N P).hom =
      (RcrRES.kR137Step3 d M N P).hom ≫ (RcrRES.kR137Step4 d M N P).hom ≫ (rcgStep116_aux_C4 d M N P).hom := by
  have h : (kR137Step4 d M N P).hom ≫ (rcgStep116_aux_C4 d M N P).hom ≫ (kR138Step4 d M N P).inv =
      (kR137Step3 d M N P).inv ≫ (rcgStep116_aux_C2 d M N P).hom ≫ (kR138Step3 d M N P).hom := by
    unfold rcgStep116_aux_C2 rcgStep116_aux_C4 kR137Step3 kR137Step4 kR138Step3 kR138Step4
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, tlComp₂₂_symm_inv, Category.assoc, ← Bicategory.whiskerLeft_comp]
    iterate 2 (refine congrArg (whiskerLeft _) ?_)
    exact sigma_hexagon_under_rest d.dual P _ _
  rw [Iso.eq_inv_comp] at h
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The step's brick carried to the words after move 5 (depth 3). -/
private noncomputable def rcgStep116_aux_C5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR137Word5 d M N P ≅ RcrRES.kR138Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _ ≪≫ α_ _ _ _))))

/-- Move 5: the far commutation of `kR137Step5`/`kR138Step5` (Step 5: the top box `M` past the top pair `Ed` above its strand (`runitNat`, `blockInterchange`); depth 7) with the carried brick (depth 3; the carried brick before the step). -/
private theorem rcgStep116_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116_aux_C4 d M N P).hom ≫ (RcrRES.kR138Step5 d M N P).hom = (RcrRES.kR137Step5 d M N P).hom ≫ (rcgStep116_aux_C5 d M N P).hom := by
  unfold rcgStep116_aux_C4 rcgStep116_aux_C5 kR137Step5 kR138Step5
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _

/-- The step's brick carried to the words after move 6 (depth 3). -/
private noncomputable def rcgStep116_aux_C6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR137Word6 d M N P ≅ RcrRES.kR138Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _ ≪≫ α_ _ _ _))))

/-- Move 6: the far commutation of `kR137Step6`/`kR138Step6` (Step 6: `M` past `Ca`; depth 6) with the carried brick (depth 3; the carried brick before the step). -/
private theorem rcgStep116_aux_m6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116_aux_C5 d M N P).hom ≫ (RcrRES.kR138Step6 d M N P).hom = (RcrRES.kR137Step6 d M N P).hom ≫ (rcgStep116_aux_C6 d M N P).hom := by
  unfold rcgStep116_aux_C5 rcgStep116_aux_C6 kR137Step6 kR138Step6
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _

/-- The step's brick carried to the words after move 7 (depth 3). -/
private noncomputable def rcgStep116_aux_C7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR137Word7 d M N P ≅ RcrRES.kR138Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _ ≪≫ α_ _ _ _))))

/-- Move 7: the far commutation of `kR137Step7`/`kR138Step7` (Step 7: `M` past `Tstar`; depth 5) with the carried brick (depth 3; the carried brick before the step). -/
private theorem rcgStep116_aux_m7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116_aux_C6 d M N P).hom ≫ (RcrRES.kR138Step7 d M N P).hom = (RcrRES.kR137Step7 d M N P).hom ≫ (rcgStep116_aux_C7 d M N P).hom := by
  unfold rcgStep116_aux_C6 rcgStep116_aux_C7 kR137Step7 kR138Step7
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _

/-- The step's brick carried to the words after move 9 (depth 4: the pair sits one letter further on, behind `M`). -/
private noncomputable def rcgStep116_aux_C9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR137Word9 d M N P ≅ RcrRES.kR138Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) _ ≪≫ α_ _ _ _)))))

/-- Hexagon 2: `kR137Step8`/`kR137Step9` (Step 8: `M` past `P`; Step 9: `M` past `N`) against the side run's
`kR138Step8`/`kR138Step9` (the same two passes in the other order), with the carried brick before (depth 3) and after (depth 4): the Σ-hexagon
`sigma_hexagon_under_rest` read from its middle vertex (the row's two inverted cells moved across). -/
private theorem rcgStep116_aux_h8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116_aux_C7 d M N P).hom ≫ (RcrRES.kR138Step8 d M N P).hom ≫ (RcrRES.kR138Step9 d M N P).hom =
      (RcrRES.kR137Step8 d M N P).hom ≫ (RcrRES.kR137Step9 d M N P).hom ≫ (rcgStep116_aux_C9 d M N P).hom := by
  have h : (kR137Step9 d M N P).hom ≫ (rcgStep116_aux_C9 d M N P).hom ≫ (kR138Step9 d M N P).inv =
      (kR137Step8 d M N P).inv ≫ (rcgStep116_aux_C7 d M N P).hom ≫ (kR138Step8 d M N P).hom := by
    unfold rcgStep116_aux_C7 rcgStep116_aux_C9 kR137Step8 kR137Step9 kR138Step8 kR138Step9
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, tlComp₂₂_symm_inv, Category.assoc, ← Bicategory.whiskerLeft_comp]
    iterate 3 (refine congrArg (whiskerLeft _) ?_)
    exact sigma_hexagon_under_rest d.dual P _ _
  rw [Iso.eq_inv_comp] at h
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The carried brick meets the side run's last step `kR138Step10` (Step 10: `N` past `P`): the step's own brick read backwards at the same depth; they cancel. -/
private theorem rcgStep116_aux_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116_aux_C9 d M N P).hom ≫ (RcrRES.kR138Step10 d M N P).hom = 𝟙 _ := by
  have e : (rcgStep116_aux_C9 d M N P).hom = (kR138Step10 d M N P).inv := by
    unfold rcgStep116_aux_C9 kR138Step10
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, tlComp₂₂_symm_inv, Category.assoc]
  rw [e, Iso.inv_hom_id]

/-- The Σ-sequences differ: κ(w) [('Ca', 'Cc'), ('Tstar', 'Cc'), ('P', 'Cc'), ('N', 'Cc'), ('Ed', 'M'), ('Ca', 'M'), ('Tstar', 'M'), ('P', 'M'), ('N', 'M')], the side [('N', 'P'), ('Ca', 'Cc'), ('Tstar', 'Cc'), ('N', 'Cc'), ('P', 'Cc'), ('Ed', 'M'), ('Ca', 'M'), ('Tstar', 'M'), ('N', 'M'), ('P', 'M'), ('P', 'N')]. -/
@[reassoc]
theorem kapSq_rcgStep116 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep116 d M N P).hom ≫ (RcrRES.kR138C d M N P).hom = (RcrRES.kR137C d M N P).hom := by
  -- SEQ-DIFF (CANCEL with two hexagons): carry the step's brick along κ(w)'s run (`rcgStep116_aux_m<k>` far moves, `rcgStep116_aux_h<k>` hexagons,
  -- connecting cells `rcgStep116_aux_C<k>`), cancel it against the side run's swap back (`rcgStep116_aux_cancel`).
  simp only [RcrRES.kR137C, RcrRES.kR138C, Iso.trans_hom]
  rw [reassoc_of% (rcgStep116_aux_m1 d M N P), reassoc_of% (rcgStep116_aux_m2 d M N P), reassoc_of% (rcgStep116_aux_h3 d M N P), reassoc_of% (rcgStep116_aux_m5 d M N P), reassoc_of% (rcgStep116_aux_m6 d M N P), reassoc_of% (rcgStep116_aux_m7 d M N P), reassoc_of% (rcgStep116_aux_h8 d M N P),
    rcgStep116_aux_cancel d M N P, Category.comp_id]


end

end RcrRES

end TwoDualizableData

end Cattrace
