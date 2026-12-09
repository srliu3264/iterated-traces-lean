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
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsRLetters
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# xrs_frame_transport: the κ-square of the cast step `gamma1S4Step45` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR37` (κ of the word before) and `kR38` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.xrs_isCast_gamma1S4Step45` (Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsRLetters): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_gamma1S4Step45 (d : TwoDualizableData A) (M N P : A ⟶ A) : XrsFrameTransport.kR37Word6 d M N P = XrsFrameTransport.kR38Word5 d M N P := rfl

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpGamma1S4Step45R1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))) ≅ (((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual))))))) :=
  Word.transport ((assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.atom (some A)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B))) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))))

syntax "cc_gamma1S4Step45" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_gamma1S4Step45) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_gamma1S4Step45)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_gamma1S4Step45)
      | (apply Cattrace.CastConj.merge_θ; cc_gamma1S4Step45)
      | (apply Cattrace.CastConj.merge_W; cc_gamma1S4Step45)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_gamma1S4Step45; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_gamma1S4Step45; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_gamma1S4Step45; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_gamma1S4Step45; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_gamma1S4Step45)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_gamma1S4Step45)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_gamma1S4Step45)
      | (apply Cattrace.CastConj.comp_right; cc_gamma1S4Step45))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ed', 'Ca')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 17 common layers peeled, the prefix region of 2/2 letters merged). -/
theorem castSq_gamma1S4Step45_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (XrsFrameTransport.kR37Step1 d M N P).hom (XrsFrameTransport.kR38Step1 d M N P).hom := by
  have bR11 : IsCastIso ((tpGamma1S4Step45R1Aux1 d M N P)) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) = ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) := by
    rw [bR11.choose]
  simp only [kR37Step1, kR38Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 17 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_gamma1S4Step45
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `gamma1S4Step45`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_gamma1S4Step45 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (gamma1S4Step45 d M N P).hom ≫ (XrsFrameTransport.kR38C d M N P).hom = (XrsFrameTransport.kR37C d M N P).hom ≫ eqToHom (castEnd_gamma1S4Step45 d M N P) := by
  simp only [kR37C, kR38C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR37C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.xrs_isCast_gamma1S4Step45 d M N P) (CastConj.comp (castSq_gamma1S4Step45_head1 d M N P) (CastConj.cast_left (kR37Step2_isCast d M N P) (CastConj.cast_left (kR37Step3_isCast d M N P) (CastConj.comp_left (kR38Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
