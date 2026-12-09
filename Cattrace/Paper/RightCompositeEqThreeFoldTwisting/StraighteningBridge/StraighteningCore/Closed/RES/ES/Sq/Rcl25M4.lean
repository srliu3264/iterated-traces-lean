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
# rcrRES: the κ-square of the Σ step `rcl25M4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL42` (κ of the word before) and `kL43` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The side run's auxiliary cell `kL43Aux1` is κ(w)'s `kL42Aux1` (the same signature and body in K: `M` across `bp`, `Word.transport`). -/
private theorem rcl25M4_aux_eA1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Aux1 d M N P = RcrRES.kL42Aux1 d M N P := rfl

/-- The step `rcl25M4` (the top box `P` past the inserted `Ey`, the brick `(tlComp₂₂ d.dual …).symm` on letters 2–3) carried to the word
`kL42Word1`: the connecting cell after move 1 (the move acts on later letters, so the brick keeps its place and depth 1). -/
private noncomputable def rcl25M4_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL42Word1 d M N P ≅ RcrRES.kL43Word1 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- Move 1: the far commutation of `kL42Step1`/`kL43Step1` (Step 1: `M` across `bp` (its strand braided); depth 9, under the carried pair) with the
brick of `rcl25M4` (depth 1): `sigma_far_comm_inv` with the brick as `σ.symm` and the move as the 2-cell on the rest. -/
private theorem rcl25M4_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl25M4 d M N P).hom ≫ (RcrRES.kL43Step1 d M N P).hom = (RcrRES.kL42Step1 d M N P).hom ≫ (rcl25M4_aux_C1 d M N P).hom := by
  unfold rcl25M4 rcl25M4_aux_C1 RcrRES.kL42Step1 RcrRES.kL43Step1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  rw [rcl25M4_aux_eA1 d M N P]
  refine congrArg (whiskerLeft _) ?_
  exact sigma_far_comm_inv (tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)) _

/-- The step `rcl25M4` (the top box `P` past the inserted `Ey`, the brick `(tlComp₂₂ d.dual …).symm` on letters 2–3) carried to the word
`kL42Word2`: the connecting cell after move 2 (the move acts on later letters, so the brick keeps its place and depth 1). -/
private noncomputable def rcl25M4_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL42Word2 d M N P ≅ RcrRES.kL43Word2 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- Move 2: the far commutation of `kL42Step2`/`kL43Step2` (Step 2: `Cc` past `N`; depth 6, under the carried pair) with the
brick of `rcl25M4` (depth 1): `sigma_far_comm_inv` with the brick as `σ.symm` and the move as the 2-cell on the rest. -/
private theorem rcl25M4_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl25M4_aux_C1 d M N P).hom ≫ (RcrRES.kL43Step2 d M N P).hom = (RcrRES.kL42Step2 d M N P).hom ≫ (rcl25M4_aux_C2 d M N P).hom := by
  unfold rcl25M4_aux_C1 rcl25M4_aux_C2 RcrRES.kL42Step2 RcrRES.kL43Step2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  refine congrArg (whiskerLeft _) ?_
  exact sigma_far_comm_inv (tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)) _

/-- The step `rcl25M4` (the top box `P` past the inserted `Ey`, the brick `(tlComp₂₂ d.dual …).symm` on letters 2–3) carried to the word
`kL42Word3`: the connecting cell after move 3 (the move acts on later letters, so the brick keeps its place and depth 1). -/
private noncomputable def rcl25M4_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL42Word3 d M N P ≅ RcrRES.kL43Word3 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- Move 3: the far commutation of `kL42Step3`/`kL43Step3` (Step 3: `Cc` (inserted above the pair of `Ca`) past `Ca`; depth 5, under the carried pair) with the
brick of `rcl25M4` (depth 1): `sigma_far_comm_inv` with the brick as `σ.symm` and the move as the 2-cell on the rest. -/
private theorem rcl25M4_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl25M4_aux_C2 d M N P).hom ≫ (RcrRES.kL43Step3 d M N P).hom = (RcrRES.kL42Step3 d M N P).hom ≫ (rcl25M4_aux_C3 d M N P).hom := by
  unfold rcl25M4_aux_C2 rcl25M4_aux_C3 RcrRES.kL42Step3 RcrRES.kL43Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  refine congrArg (whiskerLeft _) ?_
  exact sigma_far_comm_inv (tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)) _

/-- The carried brick meets the side run's extra step `kL43Step4` (Step 4: `Ey` (inserted above the top strand `pA`) past the top box `P` (`runitInvNaturality`, `blockInterchange`): the same `tlComp₂₂ d.dual …` read
forwards) and cancels. -/
private theorem rcl25M4_aux_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) {Z : unitObj B ⟶ unitObj B} (h : RcrRES.kL43Word4 d M N P ⟶ Z) :
    (rcl25M4_aux_C3 d M N P).hom ≫ (RcrRES.kL43Step4 d M N P).hom ≫ h = h := by
  have e : (RcrRES.kL43Step4 d M N P).hom = (rcl25M4_aux_C3 d M N P).inv := by
    unfold rcl25M4_aux_C3 RcrRES.kL43Step4
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc]
  rw [e, Iso.hom_inv_id_assoc]

/-- Tail: the side run's `kL43Step5` is κ(w)'s `kL42Step4` (Step 4: `Eb` past `C2`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step5 d M N P = RcrRES.kL42Step4 d M N P := rfl

/-- Tail: the side run's `kL43Step6` is κ(w)'s `kL42Step5` (Step 5: `Eb` past `P`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step6 d M N P = RcrRES.kL42Step5 d M N P := rfl

/-- Tail: the side run's `kL43Step7` is κ(w)'s `kL42Step6` (Step 6: the top box `M` past the top pair `Ed` above its strand (`runitNat`, `blockInterchange`)): the same cell text on the same words. -/
private theorem rcl25M4_aux_t7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step7 d M N P = RcrRES.kL42Step6 d M N P := rfl

/-- Tail: the side run's `kL43Step8` is κ(w)'s `kL42Step7` (Step 7: `M` past `N`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step8 d M N P = RcrRES.kL42Step7 d M N P := rfl

/-- Tail: the side run's `kL43Step9` is κ(w)'s `kL42Step8` (Step 8: `M` past `Ca`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step9 d M N P = RcrRES.kL42Step8 d M N P := rfl

/-- Tail: the side run's `kL43Step10` is κ(w)'s `kL42Step9` (Step 9: `N` past `Ca`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step10 d M N P = RcrRES.kL42Step9 d M N P := rfl

/-- Tail: the side run's `kL43Step11` is κ(w)'s `kL42Step10` (Step 10: `Ed` past `Ca`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t11 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step11 d M N P = RcrRES.kL42Step10 d M N P := rfl

/-- Tail: the side run's `kL43Step12` is κ(w)'s `kL42Step11` (Step 11: `Cc` past `C2`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step12 d M N P = RcrRES.kL42Step11 d M N P := rfl

/-- Tail: the side run's `kL43Step13` is κ(w)'s `kL42Step12` (Step 12: `M` past `C2`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t13 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step13 d M N P = RcrRES.kL42Step12 d M N P := rfl

/-- Tail: the side run's `kL43Step14` is κ(w)'s `kL42Step13` (Step 13: `N` past `C2`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t14 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step14 d M N P = RcrRES.kL42Step13 d M N P := rfl

/-- Tail: the side run's `kL43Step15` is κ(w)'s `kL42Step14` (Step 14: `Ed` past `C2`): the same cell text on the same words. -/
private theorem rcl25M4_aux_t15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL43Step15 d M N P = RcrRES.kL42Step14 d M N P := rfl

/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('C2', 'Eb'), ('P', 'Eb'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ca', 'Ed'), ('C2', 'Cc'), ('C2', 'M'), ('C2', 'N'), ('C2', 'Ed')], the side [('Ey', 'P'), ('N', 'Cc'), ('Ca', 'Cc'), ('P', 'Ey'), ('C2', 'Eb'), ('P', 'Eb'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ca', 'Ed'), ('C2', 'Cc'), ('C2', 'M'), ('C2', 'N'), ('C2', 'Ed')]. -/
@[reassoc]
theorem kapSq_rcl25M4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl25M4 d M N P).hom ≫ (RcrRES.kL43C d M N P).hom = (RcrRES.kL42C d M N P).hom := by
  -- SEQ-DIFF: the side run `kL43` = κ(w)'s run `kL42` with one extra step, `kL43Step4` (`Ey` back past `P`, the step's brick read forwards), after
  -- the 3 common steps, which act on letters after the pair; the brick is carried through them by far commutation (`rcl25M4_aux_m<k>`, connecting
  -- cells `rcl25M4_aux_C<k>`), cancels against `kL43Step4` (`rcl25M4_aux_cancel`), and the tails coincide cell by cell (`rcl25M4_aux_t<j>`, `rfl`).
  simp only [RcrRES.kL42C, RcrRES.kL43C, Iso.trans_hom]
  rw [reassoc_of% (rcl25M4_aux_m1 d M N P), reassoc_of% (rcl25M4_aux_m2 d M N P), reassoc_of% (rcl25M4_aux_m3 d M N P),
    rcl25M4_aux_cancel d M N P, rcl25M4_aux_t5 d M N P, rcl25M4_aux_t6 d M N P, rcl25M4_aux_t7 d M N P, rcl25M4_aux_t8 d M N P, rcl25M4_aux_t9 d M N P, rcl25M4_aux_t10 d M N P, rcl25M4_aux_t11 d M N P, rcl25M4_aux_t12 d M N P, rcl25M4_aux_t13 d M N P, rcl25M4_aux_t14 d M N P, rcl25M4_aux_t15 d M N P]


end

end RcrRES

end TwoDualizableData

end Cattrace
