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
# rcrRES: the κ-square of the Σ step `rcgStep118` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR139` (κ of the word before) and `kR140` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
### `kapSq_rcgStep118` — the SEQ-DIFF proof (a698)
The Σ-step `rcgStep118` swaps the pair `N`, `Ca`; κ(w)'s run `kR139` (11 steps) and the side run `kR140` (12 steps) are the same erase+sort moves
except that `Cc` and then `M` pass the pair in the other order (two hexagons) and that the side run ends with the pair swapped back (its last step, the
step's own brick read backwards). The step's brick is carried along κ(w)'s run (connecting cells `rcgStep118_aux_C<k> : kR139Word k ≅ kR140Word k`, the brick
at the pair's position): far commutation (`sigma_far_comm`/`sigma_far_comm_inv`) where a step acts on other letters, the hexagon rows
(`sigma_hexagon_under_rest` / `sigma_hexagon_sink_under₁`, read from their middle vertex) where `Cc`/`M` pass the pair, and the carried brick cancels
against the side run's last swap (`rcgStep118_aux_cancel`); the remaining side steps are κ(w)'s (`rfl`). All helpers are private. -/

/-- The step's brick carried to the words after move 2 (depth 5: the pair sits one letter further on, behind `Cc`). -/
private noncomputable def rcgStep118_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR139Word2 d M N P ≅ RcrRES.kR140Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _ ≪≫ α_ _ _ _))))))

/-- Hexagon 1: `kR139Step1`/`kR139Step2` (Step 1: `Cc` (inserted above the pair of `Ca`) past `Ca`; Step 2: `Cc` past `N`) against the side run's
`kR140Step1`/`kR140Step2` (the same two passes in the other order), with the carried brick before (depth 4) and after (depth 5): the Σ-hexagon
`sigma_hexagon_sink_under₁` read from its middle vertex (the row's two inverted cells moved across). -/
private theorem rcgStep118_aux_h1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118 d M N P).hom ≫ (RcrRES.kR140Step1 d M N P).hom ≫ (RcrRES.kR140Step2 d M N P).hom =
      (RcrRES.kR139Step1 d M N P).hom ≫ (RcrRES.kR139Step2 d M N P).hom ≫ (rcgStep118_aux_C2 d M N P).hom := by
  have h : (kR139Step2 d M N P).hom ≫ (rcgStep118_aux_C2 d M N P).hom ≫ (kR140Step2 d M N P).inv =
      (kR139Step1 d M N P).inv ≫ (rcgStep118 d M N P).hom ≫ (kR140Step1 d M N P).hom := by
    unfold rcgStep118 rcgStep118_aux_C2 kR139Step1 kR139Step2 kR140Step1 kR140Step2
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, tlComp₂₂_symm_inv, Category.assoc, ← Bicategory.whiskerLeft_comp]
    iterate 4 (refine congrArg (whiskerLeft _) ?_)
    exact sigma_hexagon_sink_under₁ d.dual d.coevDual _ _
  rw [Iso.eq_inv_comp] at h
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The step's brick carried to the words after move 3 (depth 5). -/
private noncomputable def rcgStep118_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR139Word3 d M N P ≅ RcrRES.kR140Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _ ≪≫ α_ _ _ _))))))

/-- Move 3: the far commutation of `kR139Step3`/`kR140Step3` (Step 3: `Cc` past `Tstar`; depth 3) with the carried brick (depth 5; the step before the carried brick). -/
private theorem rcgStep118_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118_aux_C2 d M N P).hom ≫ (RcrRES.kR140Step3 d M N P).hom = (RcrRES.kR139Step3 d M N P).hom ≫ (rcgStep118_aux_C3 d M N P).hom := by
  unfold rcgStep118_aux_C2 rcgStep118_aux_C3 kR139Step3 kR140Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (refine congrArg (whiskerLeft _) ?_)
  exact (sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange d.TStar (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A))).symm)) _).symm

/-- The step's brick carried to the words after move 4 (depth 5). -/
private noncomputable def rcgStep118_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR139Word4 d M N P ≅ RcrRES.kR140Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _ ≪≫ α_ _ _ _))))))

/-- Move 4: the far commutation of `kR139Step4`/`kR140Step4` (Step 4: `Cc` past `P`; depth 2) with the carried brick (depth 5; the step before the carried brick). -/
private theorem rcgStep118_aux_m4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118_aux_C3 d M N P).hom ≫ (RcrRES.kR140Step4 d M N P).hom = (RcrRES.kR139Step4 d M N P).hom ≫ (rcgStep118_aux_C4 d M N P).hom := by
  unfold rcgStep118_aux_C3 rcgStep118_aux_C4 kR139Step4 kR140Step4
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 2 (refine congrArg (whiskerLeft _) ?_)
  exact (sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A))).symm)) _).symm

/-- The step's brick carried to the words after move 5 (depth 5). -/
private noncomputable def rcgStep118_aux_C5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR139Word5 d M N P ≅ RcrRES.kR140Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _ ≪≫ α_ _ _ _))))))

/-- Move 5: the far commutation of `kR139Step5`/`kR140Step5` (Step 5: the top box `M` past the top pair `Ed` above its strand (`runitNat`, `blockInterchange`); depth 7) with the carried brick (depth 5; the carried brick before the step). -/
private theorem rcgStep118_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118_aux_C4 d M N P).hom ≫ (RcrRES.kR140Step5 d M N P).hom = (RcrRES.kR139Step5 d M N P).hom ≫ (rcgStep118_aux_C5 d M N P).hom := by
  unfold rcgStep118_aux_C4 rcgStep118_aux_C5 kR139Step5 kR140Step5
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 5 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _

/-- The step's brick carried to the words after move 7 (depth 6: the pair sits one letter further on, behind `M`). -/
private noncomputable def rcgStep118_aux_C7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR139Word7 d M N P ≅ RcrRES.kR140Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _ ≪≫ α_ _ _ _)))))))

/-- Hexagon 2: `kR139Step6`/`kR139Step7` (Step 6: `M` past `Ca`; Step 7: `M` past `N`) against the side run's
`kR140Step6`/`kR140Step7` (the same two passes in the other order), with the carried brick before (depth 5) and after (depth 6): the Σ-hexagon
`sigma_hexagon_sink_under₁` read from its middle vertex (the row's two inverted cells moved across). -/
private theorem rcgStep118_aux_h6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118_aux_C5 d M N P).hom ≫ (RcrRES.kR140Step6 d M N P).hom ≫ (RcrRES.kR140Step7 d M N P).hom =
      (RcrRES.kR139Step6 d M N P).hom ≫ (RcrRES.kR139Step7 d M N P).hom ≫ (rcgStep118_aux_C7 d M N P).hom := by
  have h : (kR139Step7 d M N P).hom ≫ (rcgStep118_aux_C7 d M N P).hom ≫ (kR140Step7 d M N P).inv =
      (kR139Step6 d M N P).inv ≫ (rcgStep118_aux_C5 d M N P).hom ≫ (kR140Step6 d M N P).hom := by
    unfold rcgStep118_aux_C5 rcgStep118_aux_C7 kR139Step6 kR139Step7 kR140Step6 kR140Step7
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, tlComp₂₂_symm_inv, Category.assoc, ← Bicategory.whiskerLeft_comp]
    iterate 5 (refine congrArg (whiskerLeft _) ?_)
    exact sigma_hexagon_sink_under₁ d.dual d.coevDual _ _
  rw [Iso.eq_inv_comp] at h
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The step's brick carried to the words after move 8 (depth 6). -/
private noncomputable def rcgStep118_aux_C8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR139Word8 d M N P ≅ RcrRES.kR140Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _ ≪≫ α_ _ _ _)))))))

/-- Move 8: the far commutation of `kR139Step8`/`kR140Step8` (Step 8: `M` past `Tstar`; depth 4) with the carried brick (depth 6; the step before the carried brick). -/
private theorem rcgStep118_aux_m8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118_aux_C7 d M N P).hom ≫ (RcrRES.kR140Step8 d M N P).hom = (RcrRES.kR139Step8 d M N P).hom ≫ (rcgStep118_aux_C8 d M N P).hom := by
  unfold rcgStep118_aux_C7 rcgStep118_aux_C8 kR139Step8 kR140Step8
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 4 (refine congrArg (whiskerLeft _) ?_)
  exact (sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange d.TStar (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A)))).symm)) _).symm

/-- The step's brick carried to the words after move 9 (depth 6). -/
private noncomputable def rcgStep118_aux_C9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR139Word9 d M N P ≅ RcrRES.kR140Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) _ ≪≫ α_ _ _ _)))))))

/-- Move 9: the far commutation of `kR139Step9`/`kR140Step9` (Step 9: `M` past `P`; depth 3) with the carried brick (depth 6; the step before the carried brick). -/
private theorem rcgStep118_aux_m9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118_aux_C8 d M N P).hom ≫ (RcrRES.kR140Step9 d M N P).hom = (RcrRES.kR139Step9 d M N P).hom ≫ (rcgStep118_aux_C9 d M N P).hom := by
  unfold rcgStep118_aux_C8 rcgStep118_aux_C9 kR139Step9 kR140Step9
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (refine congrArg (whiskerLeft _) ?_)
  exact (sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ A)))).symm)) _).symm

/-- The carried brick meets the side run's `kR140Step10` (Step 10: `N` past `Ca`): the step's own brick read backwards at the same depth; they cancel. -/
private theorem rcgStep118_aux_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) {Z : unitObj B ⟶ unitObj B} (h : RcrRES.kR140Word10 d M N P ⟶ Z) :
    (rcgStep118_aux_C9 d M N P).hom ≫ (RcrRES.kR140Step10 d M N P).hom ≫ h = h := by
  have e : (rcgStep118_aux_C9 d M N P).hom = (kR140Step10 d M N P).inv := by
    unfold rcgStep118_aux_C9 kR140Step10
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, tlComp₂₂_symm_inv, Category.assoc]
  rw [e, Iso.inv_hom_id_assoc]

/-- Tail: the side run's `kR140Step11` is κ(w)'s `kR139Step10` (Step 10: `N` past `Tstar`): the same cell on the same words (K texts identical). -/
private theorem rcgStep118_aux_t11 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR140Step11 d M N P = RcrRES.kR139Step10 d M N P := rfl

/-- Tail: the side run's `kR140Step12` is κ(w)'s `kR139Step11` (Step 11: `N` past `P`): the same cell on the same words (K texts identical). -/
private theorem rcgStep118_aux_t12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR140Step12 d M N P = RcrRES.kR139Step11 d M N P := rfl

/-- The Σ-sequences differ: κ(w) [('Ca', 'Cc'), ('N', 'Cc'), ('Tstar', 'Cc'), ('P', 'Cc'), ('Ed', 'M'), ('Ca', 'M'), ('N', 'M'), ('Tstar', 'M'), ('P', 'M'), ('Tstar', 'N'), ('P', 'N')], the side [('N', 'Ca'), ('N', 'Cc'), ('Ca', 'Cc'), ('Tstar', 'Cc'), ('P', 'Cc'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Tstar', 'M'), ('P', 'M'), ('Ca', 'N'), ('Tstar', 'N'), ('P', 'N')]. -/
@[reassoc]
theorem kapSq_rcgStep118 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep118 d M N P).hom ≫ (RcrRES.kR140C d M N P).hom = (RcrRES.kR139C d M N P).hom := by
  -- SEQ-DIFF (CANCEL with two hexagons): carry the step's brick along κ(w)'s run (`rcgStep118_aux_m<k>` far moves, `rcgStep118_aux_h<k>` hexagons,
  -- connecting cells `rcgStep118_aux_C<k>`), cancel it against the side run's swap back (`rcgStep118_aux_cancel`), the rest of the side run is κ(w)'s (`rcgStep118_aux_t<j>`).
  simp only [RcrRES.kR139C, RcrRES.kR140C, Iso.trans_hom]
  rw [reassoc_of% (rcgStep118_aux_h1 d M N P), reassoc_of% (rcgStep118_aux_m3 d M N P), reassoc_of% (rcgStep118_aux_m4 d M N P), reassoc_of% (rcgStep118_aux_m5 d M N P), reassoc_of% (rcgStep118_aux_h6 d M N P), reassoc_of% (rcgStep118_aux_m8 d M N P), reassoc_of% (rcgStep118_aux_m9 d M N P),
    rcgStep118_aux_cancel d M N P, rcgStep118_aux_t11 d M N P, rcgStep118_aux_t12 d M N P]


end

end RcrRES

end TwoDualizableData

end Cattrace
