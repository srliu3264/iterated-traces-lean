import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRA46p3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRB16
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part2
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part3
import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRT1Open
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.KC.P20
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step31` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL30` (κ of the word before) and `kL31` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- Hand-class aux (G1 hand I): a letter equation of this step's κ-words, used by its heads and end bridge. -/
theorem g1eRACarry46Step31_aux1 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual)) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual)) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))))))) := by
  simp only [braid_hex_fst d.dual (A ⊗ d.dual) (d.dual ⊗ A), assoc_eqToHom, assocInv_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]


/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step31` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-- The end bridge failed: braid legs of 112 cells (> 40): part modules pending (the lead's ruling: legs > ~20 cells go to part modules); minbridge:  -/
theorem castEnd_g1eRACarry46Step31 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL30Word10 d M N P = XrsFrameTransport.kL31Word10 d M N P := by
  have e := g1eRACarry46Step31_aux1 d
  simp only [Category.assoc] at e
  simp only [XrsFrameTransport.kL30Word10, XrsFrameTransport.kL31Word10, Category.assoc]
  rw [reassoc_of% e]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'E8', 'C1', 'C5', 'beta1', 'beta4', 'M', 'Eb', 'N', 'P', 'jEb', 'E6', 'Ca', 'Ed', 'C7', '; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_g1eRACarry46Step31_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL30Step1 d M N P).hom (XrsFrameTransport.kL31Step1 d M N P).hom := by
  unfold kL30Step1 kL31Step1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_
  have e := g1eRACarry46Step31_aux1 d
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not the same events', ['Cc', 'E8', 'C1', 'C5', 'Eb', 'beta1', 'beta4', 'M', 'N', 'P', 'jEb', 'E6', 'Ca', 'Ed', 'C7', '; two-leg: two-leg bridge impossible either way: no engine jump creates the cros). -/
theorem castSq_g1eRACarry46Step31_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL30Step4 d M N P).hom (XrsFrameTransport.kL31Step4 d M N P).hom := by
  unfold kL30Step4 kL31Step4
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_
  have e := g1eRACarry46Step31_aux1 d
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- **κ-square of the cast step `g1eRACarry46Step31`** (engine kind `None`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step31 d M N P).hom ≫ (XrsFrameTransport.kL31C d M N P).hom = (XrsFrameTransport.kL30C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step31 d M N P) := by
  simp only [kL30C, kL31C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL30C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step31 d M N P) (CastConj.comp (castSq_g1eRACarry46Step31_head1 d M N P) (CastConj.cast_left (kL30Step2_isCast d M N P) (CastConj.cast_left (kL30Step3_isCast d M N P) (CastConj.comp_left (kL31Step2_isCast d M N P) (CastConj.comp_left (kL31Step3_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_g1eRACarry46Step31_head2 d M N P) (IsCast.comp (kL31Step5_isCast d M N P) (IsCast.comp (kL31Step6_isCast d M N P) (IsCast.comp (kL31Step7_isCast d M N P) (IsCast.comp (kL31Step8_isCast d M N P) (IsCast.comp (kL31Step9_isCast d M N P) (kL31Step10_isCast d M N P))))))) (IsCast.comp (kL30Step5_isCast d M N P) (IsCast.comp (kL30Step6_isCast d M N P) (IsCast.comp (kL30Step7_isCast d M N P) (IsCast.comp (kL30Step8_isCast d M N P) (IsCast.comp (kL30Step9_isCast d M N P) (kL30Step10_isCast d M N P))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
