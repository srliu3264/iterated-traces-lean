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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SrcPastStraddle
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep6` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR5` (κ of the word before) and `kR6` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLg1sBOpStep6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sBOpStep6 d M N P) := by
  unfold rcLg1sBOpStep6
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLg1sBOpStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR5Word46 d M N P = RcLSideBLeaf.kR6Word45 d M N P := rfl

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLg1sBOpStep6R1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ≫ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) ≅ ((((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual)) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) :=
  Word.transport ((runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))))

syntax "cc_rcLg1sBOpStep6" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sBOpStep6) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sBOpStep6)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep6)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep6)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sBOpStep6)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sBOpStep6; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sBOpStep6; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sBOpStep6; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sBOpStep6; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sBOpStep6)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sBOpStep6)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sBOpStep6)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sBOpStep6))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ex', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled, the prefix region of 2/2 letters merged). -/
theorem castSq_rcLg1sBOpStep6_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR5Step1 d M N P).hom (RcLSideBLeaf.kR6Step1 d M N P).hom := by
  have bR11 : IsCastIso (tpRcLg1sBOpStep6R1Aux1 d M N P) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) = (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
    rw [(CastConj.tlComp₂₂_src_eq_tgt A (bR11.choose)).symm]
    try simp only [Category.assoc]
  simp only [kR5Step1, kR6Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sBOpStep6
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('a transposition straddles the pair', 'tpRcLg1sBOpStep6R2', 0, 3, 4); class C: class C: a swap not of the source: Eb b). -/
theorem castSq_rcLg1sBOpStep6_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR5Step2 d M N P).hom (RcLSideBLeaf.kR6Step3 d M N P).hom := by
  -- class C ("a transposition straddles the pair"): κ(w) has the crossing before the partner's letter, the side carries it after the pair
  -- under the two new strands. hfar = the crossing's naturality in its rest (`Word.transport_isCast` with the whole rest as the hole), the
  -- carries past the crossings are casts (kit_closure); the landed core `CastConj.srcBottomPast_straddle_core` (SrcPastStraddle), lifted through the nest
  -- ['A'] by `CastConj.tlComp₂₂_whisker` and spliced into the word by `splice_cross`.
  have hT := (Word.transport_isCast (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))))).choose
  simp only [Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom] at hT
  have hfar : (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ≫ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) := hT.symm
  have hXr : IsCastIso (srcBottomPast d.evDual (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))) := by
    kit_closure
  have hXt : IsCastIso (srcBottomPast d.evDual (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ A))))) := by
    kit_closure
  have core := CastConj.srcBottomPast_straddle_core d.evDual hfar hXr hXt
  unfold RcLSideBLeaf.kR5Step2 RcLSideBLeaf.kR6Step3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact splice_cross _ _ _ (CastConj.tlComp₂₂_whisker A core)

/-- **κ-square of the cast step `rcLg1sBOpStep6`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep6 d M N P).hom ≫ (RcLSideBLeaf.kR6C d M N P).hom = (RcLSideBLeaf.kR5C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep6 d M N P) := by
  simp only [kR5C, kR6C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR5C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sBOpStep6_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep6_head1 d M N P) (CastConj.comp_left (kR6Step2_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep6_head2 d M N P) (CastConj.cast_left (kR5Step3_isCast d M N P) (CastConj.cast_left (kR5Step4_isCast d M N P) (CastConj.cast_left (kR5Step5_isCast d M N P) (CastConj.cast_left (kR5Step6_isCast d M N P) (CastConj.comp_left (kR6Step4_isCast d M N P) (CastConj.comp_left (kR6Step5_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR5Step11_isCast d M N P) (CastConj.cast_left (kR5Step12_isCast d M N P) (CastConj.cast_left (kR5Step13_isCast d M N P) (CastConj.comp_left (kR6Step10_isCast d M N P) (CastConj.comp_left (kR6Step11_isCast d M N P) (CastConj.comp_left (kR6Step12_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR5Step15_isCast d M N P) (CastConj.cast_left (kR5Step16_isCast d M N P) (CastConj.comp_left (kR6Step14_isCast d M N P) (CastConj.comp_left (kR6Step15_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR5Step18_isCast d M N P) (CastConj.cast_left (kR5Step19_isCast d M N P) (CastConj.cast_left (kR5Step20_isCast d M N P) (CastConj.cast_left (kR5Step21_isCast d M N P) (CastConj.comp_left (kR6Step17_isCast d M N P) (CastConj.comp_left (kR6Step18_isCast d M N P) (CastConj.comp_left (kR6Step19_isCast d M N P) (CastConj.comp_left (kR6Step20_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR5Step23_isCast d M N P) (CastConj.cast_left (kR5Step24_isCast d M N P) (CastConj.cast_left (kR5Step25_isCast d M N P) (CastConj.cast_left (kR5Step26_isCast d M N P) (CastConj.cast_left (kR5Step27_isCast d M N P) (CastConj.cast_left (kR5Step28_isCast d M N P) (CastConj.cast_left (kR5Step29_isCast d M N P) (CastConj.comp_left (kR6Step22_isCast d M N P) (CastConj.comp_left (kR6Step23_isCast d M N P) (CastConj.comp_left (kR6Step24_isCast d M N P) (CastConj.comp_left (kR6Step25_isCast d M N P) (CastConj.comp_left (kR6Step26_isCast d M N P) (CastConj.comp_left (kR6Step27_isCast d M N P) (CastConj.comp_left (kR6Step28_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR5Step31_isCast d M N P) (CastConj.cast_left (kR5Step32_isCast d M N P) (CastConj.comp_left (kR6Step30_isCast d M N P) (CastConj.comp_left (kR6Step31_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR5Step34_isCast d M N P) (CastConj.cast_left (kR5Step35_isCast d M N P) (CastConj.cast_left (kR5Step36_isCast d M N P) (CastConj.cast_left (kR5Step37_isCast d M N P) (CastConj.cast_left (kR5Step38_isCast d M N P) (CastConj.comp_left (kR6Step33_isCast d M N P) (CastConj.comp_left (kR6Step34_isCast d M N P) (CastConj.comp_left (kR6Step35_isCast d M N P) (CastConj.comp_left (kR6Step36_isCast d M N P) (CastConj.comp_left (kR6Step37_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR6Step39_isCast d M N P) (IsCast.comp (kR6Step40_isCast d M N P) (IsCast.comp (kR6Step41_isCast d M N P) (IsCast.comp (kR6Step42_isCast d M N P) (IsCast.comp (kR6Step43_isCast d M N P) (IsCast.comp (kR6Step44_isCast d M N P) (kR6Step45_isCast d M N P)))))))) (IsCast.comp (kR5Step40_isCast d M N P) (IsCast.comp (kR5Step41_isCast d M N P) (IsCast.comp (kR5Step42_isCast d M N P) (IsCast.comp (kR5Step43_isCast d M N P) (IsCast.comp (kR5Step44_isCast d M N P) (IsCast.comp (kR5Step45_isCast d M N P) (kR5Step46_isCast d M N P))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
