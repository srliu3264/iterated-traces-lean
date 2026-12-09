import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep2` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR1` (κ of the word before) and `kR2` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLg1sBOpStep2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sBOpStep2 d M N P) := by
  unfold rcLg1sBOpStep2
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLg1sBOpStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR1Word48 d M N P = RcLSideBLeaf.kR2Word47 d M N P := rfl

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLg1sBOpStep2R1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ≫ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≅ ((((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual)) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) :=
  Word.transport ((runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))))

syntax "cc_rcLg1sBOpStep2" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sBOpStep2) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sBOpStep2)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep2)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep2)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sBOpStep2)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sBOpStep2; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sBOpStep2; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sBOpStep2; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sBOpStep2; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sBOpStep2)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sBOpStep2)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sBOpStep2)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sBOpStep2))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ex', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 4 common layers peeled). -/
theorem castSq_rcLg1sBOpStep2_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR1Step1 d M N P).hom (RcLSideBLeaf.kR2Step1 d M N P).hom := by
  have bR11 : IsCastIso (tpRcLg1sBOpStep2R1Aux1 d M N P) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (bR11.choose)).symm)]
  simp only [kR1Step1, kR2Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sBOpStep2
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLg1sBOpStep2`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep2 d M N P).hom ≫ (RcLSideBLeaf.kR2C d M N P).hom = (RcLSideBLeaf.kR1C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep2 d M N P) := by
  simp only [kR1C, kR2C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR1C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sBOpStep2_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep2_head1 d M N P) (CastConj.cast_left (kR1Step2_isCast d M N P) (CastConj.cast_left (kR1Step3_isCast d M N P) (CastConj.cast_left (kR1Step4_isCast d M N P) (CastConj.cast_left (kR1Step5_isCast d M N P) (CastConj.comp_left (kR2Step2_isCast d M N P) (CastConj.comp_left (kR2Step3_isCast d M N P) (CastConj.comp_left (kR2Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR1Step7_isCast d M N P) (CastConj.cast_left (kR1Step8_isCast d M N P) (CastConj.comp_left (kR2Step6_isCast d M N P) (CastConj.comp_left (kR2Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR1Step13_isCast d M N P) (CastConj.cast_left (kR1Step14_isCast d M N P) (CastConj.cast_left (kR1Step15_isCast d M N P) (CastConj.comp_left (kR2Step12_isCast d M N P) (CastConj.comp_left (kR2Step13_isCast d M N P) (CastConj.comp_left (kR2Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR1Step17_isCast d M N P) (CastConj.cast_left (kR1Step18_isCast d M N P) (CastConj.comp_left (kR2Step16_isCast d M N P) (CastConj.comp_left (kR2Step17_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR1Step20_isCast d M N P) (CastConj.cast_left (kR1Step21_isCast d M N P) (CastConj.cast_left (kR1Step22_isCast d M N P) (CastConj.cast_left (kR1Step23_isCast d M N P) (CastConj.comp_left (kR2Step19_isCast d M N P) (CastConj.comp_left (kR2Step20_isCast d M N P) (CastConj.comp_left (kR2Step21_isCast d M N P) (CastConj.comp_left (kR2Step22_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR1Step25_isCast d M N P) (CastConj.cast_left (kR1Step26_isCast d M N P) (CastConj.cast_left (kR1Step27_isCast d M N P) (CastConj.cast_left (kR1Step28_isCast d M N P) (CastConj.cast_left (kR1Step29_isCast d M N P) (CastConj.cast_left (kR1Step30_isCast d M N P) (CastConj.cast_left (kR1Step31_isCast d M N P) (CastConj.comp_left (kR2Step24_isCast d M N P) (CastConj.comp_left (kR2Step25_isCast d M N P) (CastConj.comp_left (kR2Step26_isCast d M N P) (CastConj.comp_left (kR2Step27_isCast d M N P) (CastConj.comp_left (kR2Step28_isCast d M N P) (CastConj.comp_left (kR2Step29_isCast d M N P) (CastConj.comp_left (kR2Step30_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR1Step33_isCast d M N P) (CastConj.cast_left (kR1Step34_isCast d M N P) (CastConj.comp_left (kR2Step32_isCast d M N P) (CastConj.comp_left (kR2Step33_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR1Step36_isCast d M N P) (CastConj.cast_left (kR1Step37_isCast d M N P) (CastConj.cast_left (kR1Step38_isCast d M N P) (CastConj.cast_left (kR1Step39_isCast d M N P) (CastConj.cast_left (kR1Step40_isCast d M N P) (CastConj.comp_left (kR2Step35_isCast d M N P) (CastConj.comp_left (kR2Step36_isCast d M N P) (CastConj.comp_left (kR2Step37_isCast d M N P) (CastConj.comp_left (kR2Step38_isCast d M N P) (CastConj.comp_left (kR2Step39_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR2Step41_isCast d M N P) (IsCast.comp (kR2Step42_isCast d M N P) (IsCast.comp (kR2Step43_isCast d M N P) (IsCast.comp (kR2Step44_isCast d M N P) (IsCast.comp (kR2Step45_isCast d M N P) (IsCast.comp (kR2Step46_isCast d M N P) (kR2Step47_isCast d M N P)))))))) (IsCast.comp (kR1Step42_isCast d M N P) (IsCast.comp (kR1Step43_isCast d M N P) (IsCast.comp (kR1Step44_isCast d M N P) (IsCast.comp (kR1Step45_isCast d M N P) (IsCast.comp (kR1Step46_isCast d M N P) (IsCast.comp (kR1Step47_isCast d M N P) (kR1Step48_isCast d M N P))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
