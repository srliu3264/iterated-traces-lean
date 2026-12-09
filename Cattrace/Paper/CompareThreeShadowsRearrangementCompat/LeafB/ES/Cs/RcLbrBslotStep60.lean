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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts8
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep60` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR131` (κ of the word before) and `kR132` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep60` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts8): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep60 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR131Word6 d M N P = RcLSideBLeaf.kR132Word5 d M N P := rfl

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLbrBslotStep60R1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))))) ≫ (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≅ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A))))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLbrBslotStep60R1Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))))) ≫ (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≅ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A))))))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A))))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcLbrBslotStep60R2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))))) ≫ (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≅ ((((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A))))))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A))))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))

syntax "cc_rcLbrBslotStep60" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLbrBslotStep60) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLbrBslotStep60)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLbrBslotStep60)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLbrBslotStep60)
      | (apply Cattrace.CastConj.merge_W; cc_rcLbrBslotStep60)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLbrBslotStep60; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLbrBslotStep60; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLbrBslotStep60; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLbrBslotStep60; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLbrBslotStep60)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLbrBslotStep60)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLbrBslotStep60)
      | (apply Cattrace.CastConj.comp_right; cc_rcLbrBslotStep60))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ed', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 24 common layers peeled, the prefix region of 3/3 letters merged). -/
theorem castSq_rcLbrBslotStep60_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR131Step2 d M N P).hom (RcLSideBLeaf.kR132Step3 d M N P).hom := by
  have bR11 : IsCastIso ((tpRcLbrBslotStep60R1Aux1 d M N P)) := by
    kit_closure
  have bR12 : IsCastIso ((tpRcLbrBslotStep60R1Aux2 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))))) ≫ (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) = (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))))) := by
    rw [bR11.choose, CastConj.comp_comp_congr_tail (bR12.choose)]
    try simp only [Category.assoc]
  simp only [kR131Step2, kR132Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 24 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLbrBslotStep60
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ca', 'Ex')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 24 common layers peeled, the prefix region of 2/2 letters merged). -/
theorem castSq_rcLbrBslotStep60_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR131Step4 d M N P).hom (RcLSideBLeaf.kR132Step4 d M N P).hom := by
  have bR21 : IsCastIso ((tpRcLbrBslotStep60R2Aux1 d M N P)) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))))) ≫ (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) = (((assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))))) := by
    rw [bR21.choose]
    try simp only [Category.assoc]
  simp only [kR131Step4, kR132Step4, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 24 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLbrBslotStep60
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLbrBslotStep60`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep60 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep60 d M N P).hom ≫ (RcLSideBLeaf.kR132C d M N P).hom = (RcLSideBLeaf.kR131C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep60 d M N P) := by
  simp only [kR131C, kR132C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR131C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep60 d M N P) (CastConj.cast_left (kR131Step1_isCast d M N P) (CastConj.comp_left (kR132Step1_isCast d M N P) (CastConj.comp_left (kR132Step2_isCast d M N P) (CastConj.comp (castSq_rcLbrBslotStep60_head1 d M N P) (CastConj.cast_left (kR131Step3_isCast d M N P) (CastConj.comp (castSq_rcLbrBslotStep60_head2 d M N P) (CastConj.cast_left (kR131Step5_isCast d M N P) (CastConj.refl _))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
