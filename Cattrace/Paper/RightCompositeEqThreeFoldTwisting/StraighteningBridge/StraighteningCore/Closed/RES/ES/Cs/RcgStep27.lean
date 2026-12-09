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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcrRES: the κ-square of the cast step `rcgStep27` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR48` (κ of the word before) and `kR49` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcgStep27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcgStep27 d M N P) := by
  unfold rcgStep27
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcgStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR48Word10 d M N P = RcrRES.kR49Word9 d M N P := rfl

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcgStep27R1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) ≫ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))) ≅ (((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ N)) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assocInv (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B))))))

syntax "cc_rcgStep27" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcgStep27) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcgStep27)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcgStep27)
      | (apply Cattrace.CastConj.merge_θ; cc_rcgStep27)
      | (apply Cattrace.CastConj.merge_W; cc_rcgStep27)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcgStep27; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcgStep27; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcgStep27; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcgStep27; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcgStep27)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcgStep27)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcgStep27)
      | (apply Cattrace.CastConj.comp_right; cc_rcgStep27))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('C2', 'E6')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 5 common layers peeled, the prefix region of 8/8 letters merged). -/
theorem castSq_rcgStep27_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcrRES.kR48Step2 d M N P).hom (RcrRES.kR49Step2 d M N P).hom := by
  have bR11 : IsCastIso (tpRcgStep27R1Aux1 d M N P) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) := by
    rw [CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR11.choose)))).symm)]
    try simp only [Category.assoc]
  simp only [kR48Step2, kR49Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  iterate 7 (apply CastConj.merge_W)
  iterate 7 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcgStep27
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcgStep27`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcgStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep27 d M N P).hom ≫ (RcrRES.kR49C d M N P).hom = (RcrRES.kR48C d M N P).hom ≫ eqToHom (castEnd_rcgStep27 d M N P) := by
  simp only [kR48C, kR49C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR48C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcgStep27_isCast d M N P) (CastConj.cast_left (kR48Step1_isCast d M N P) (CastConj.comp_left (kR49Step1_isCast d M N P) (CastConj.comp (castSq_rcgStep27_head1 d M N P) (CastConj.cast_left (kR48Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR48Step6_isCast d M N P) (CastConj.cast_left (kR48Step7_isCast d M N P) (CastConj.cast_left (kR48Step8_isCast d M N P) (CastConj.cast_left (kR48Step9_isCast d M N P) (CastConj.comp_left (kR49Step5_isCast d M N P) (CastConj.comp_left (kR49Step6_isCast d M N P) (CastConj.comp_left (kR49Step7_isCast d M N P) (CastConj.comp_left (kR49Step8_isCast d M N P) (CastConj.refl _)))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcrRES

end TwoDualizableData

end Cattrace
