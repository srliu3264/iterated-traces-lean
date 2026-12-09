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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# xrs_frame_transport: the κ-square of the cast step `g1eRACarry46Step30` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL29` (κ of the word before) and `kL30` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem g1eRACarry46Step30_aux1 (d : TwoDualizableData A) :
    (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) ≫ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual))) = ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
  have nat := braid_natural_id_snd (Y := d.dual ⊗ A) d.ev
  obtain ⟨hb, eb⟩ := IsCastHom.braid_unit_fst (d.dual ⊗ A)
  rw [eb] at nat
  have hre : braid (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) = eqToHom (congrArg (· ⊗ (d.dual ⊗ A)) (tensorObj_assoc d.dual A d.dual).symm) ≫
      braid ((d.dual ⊗ A) ⊗ d.dual) (d.dual ⊗ A) ≫ eqToHom (congrArg ((d.dual ⊗ A) ⊗ ·) (tensorObj_assoc d.dual A d.dual)) := by
    have h := braid_natural_id_snd (Y := d.dual ⊗ A) (eqToHom (tensorObj_assoc d.dual A d.dual).symm)
    rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom] at h
    rw [← Category.assoc, h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have nat' := congrArg (fun f => (f ⊗ₘ 𝟙 d.dual) ≫
    eqToHom (by simp only [tensorObj_assoc] : (((d.dual ⊗ A) ⊗ unitObj B) ⊗ d.dual) = d.dual ⊗ (A ⊗ (unitObj B ⊗ d.dual)))) nat
  simp only [comp_tensorHom_id, id_tensorHom_comp, tensorHom_id_id_assoc, id_tensorHom_id_assoc, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq, eqToHom_refl, Category.comp_id] at nat'
  rw [hre, braid_hex_fst (d.dual ⊗ A) d.dual (d.dual ⊗ A)]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq, lunit_eqToHom, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% nat'.symm, DualPair.tensorHom_id_cast d.ev (tensorObj_assoc d.dual A d.dual)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Hand-class aux (G1 hand I): a letter equation of this step's κ-words, used by its heads and end bridge. -/
theorem g1eRACarry46Step30_aux2 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) := by
  simp only [← id_tensorHom_comp, g1eRACarry46Step30_aux1 d]


/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step30` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsL): cited, not restated. -/

/-- The end bridge failed: replayed=False; transpose: the end words agree by names but not by texts (a braid-block difference); minbridge: genuine blocks differ after un-jumping: [((1, 2), (5, 6, 7, 8)), ((3, 4), (5, 6, 7, 8)), (; two-leg: two-leg bridge impossible either way: no engine jump creates the crossings [('jEb', ((4 -/
theorem castEnd_g1eRACarry46Step30 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kL29Word11 d M N P = XrsFrameTransport.kL30Word10 d M N P := by
  have e := g1eRACarry46Step30_aux2 d
  simp only [Category.assoc] at e
  simp only [XrsFrameTransport.kL29Word11, XrsFrameTransport.kL30Word10, Category.assoc]
  rw [reassoc_of% e]

/-- Σ_1: EQUAL head — the engine could not spell the region transpositions (different words but no region transposition found). -/
theorem castSq_g1eRACarry46Step30_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL29Step2 d M N P).hom (XrsFrameTransport.kL30Step1 d M N P).hom := by
  unfold kL29Step2 kL30Step1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_
  have e := g1eRACarry46Step30_aux2 d
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (different words but no region transposition found). -/
theorem castSq_g1eRACarry46Step30_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kL29Step5 d M N P).hom (XrsFrameTransport.kL30Step4 d M N P).hom := by
  unfold kL29Step5 kL30Step4
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_
  have e := g1eRACarry46Step30_aux2 d
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e]

/-- **κ-square of the cast step `g1eRACarry46Step30`** (engine kind `None`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_g1eRACarry46Step30 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step30 d M N P).hom ≫ (XrsFrameTransport.kL30C d M N P).hom = (XrsFrameTransport.kL29C d M N P).hom ≫ eqToHom (castEnd_g1eRACarry46Step30 d M N P) := by
  simp only [kL29C, kL30C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL29C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.xrs_isCast_g1eRACarry46Step30 d M N P) (CastConj.cast_left (kL29Step1_isCast d M N P) (CastConj.comp (castSq_g1eRACarry46Step30_head1 d M N P) (CastConj.cast_left (kL29Step3_isCast d M N P) (CastConj.cast_left (kL29Step4_isCast d M N P) (CastConj.comp_left (kL30Step2_isCast d M N P) (CastConj.comp_left (kL30Step3_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_g1eRACarry46Step30_head2 d M N P) (IsCast.comp (kL30Step5_isCast d M N P) (IsCast.comp (kL30Step6_isCast d M N P) (IsCast.comp (kL30Step7_isCast d M N P) (IsCast.comp (kL30Step8_isCast d M N P) (IsCast.comp (kL30Step9_isCast d M N P) (kL30Step10_isCast d M N P))))))) (IsCast.comp (kL29Step6_isCast d M N P) (IsCast.comp (kL29Step7_isCast d M N P) (IsCast.comp (kL29Step8_isCast d M N P) (IsCast.comp (kL29Step9_isCast d M N P) (IsCast.comp (kL29Step10_isCast d M N P) (kL29Step11_isCast d M N P)))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
