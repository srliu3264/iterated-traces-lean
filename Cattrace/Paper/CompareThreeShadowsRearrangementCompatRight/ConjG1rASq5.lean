import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageA3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR5
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# `ConjG1rASq5`: the slot-pass square of `rcR_conjG1rA` at step 22 (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

Step 22 inserts the source `E*_y` at the top of the bare content `pentRZ0 d` under four strands (`slotTopInsert`); the replay
(steps 28–31) carries it past the four events `b'`, `E*_y`, `E_6`, `b` (two cast crossings, `srcEmptyPast`, `srcTopPast`), the middle
two spelled in the unit forms one strand up. The square is the composite law of the Σ-pass (`rcR_cj_sig_star`, three times) at the slot,
lifted through the four strands (`rcR_cj_star_tl4`), spliced into the word (`rcR_cj_splice_star`), and the two unit-form spellings
identified (`rcR_cj_srcTopPast`, `rcR_cj_runit_wrap`). Neither `slotTopInsert_four` nor any other named sorry is used.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The brick of step 28 of the replay: the inserted source past the crossing `b'` (a cast). -/
noncomputable abbrev rcR_cjA_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  whiskerLeftIso (braid d.dual A) (topInsertUnnest A d.dual d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid d.dual A)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ A)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid d.dual A) d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) (rcRg1rAOpAux4 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual A d.evDual).symm (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))

/-- The brick of step 31 of the replay: the inserted source past the crossing `b` (a cast). -/
noncomputable abbrev rcR_cjA_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  whiskerLeftIso (braid A d.dual) (topInsertUnnest d.dual A d.evDual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (braid A d.dual)) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ d.dual)) ((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.evDual).symm (assoc d.dual A (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) (rcRg1rAOpAux5 d M N P) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A d.dual d.evDual).symm (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))

/-- Step 28's brick is a cast. -/
theorem rcR_cjA_isCast_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_cjA_e28 d M N P) := by
  unfold rcR_cjA_e28 rcRg1rAOpAux4; kit_closure

/-- Step 31's brick is a cast. -/
theorem rcR_cjA_isCast_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcR_cjA_e31 d M N P) := by
  unfold rcR_cjA_e31 rcRg1rAOpAux5; kit_closure

/-- The Σ-form of step 28's brick (both sides casts). -/
theorem rcR_cjA_sig_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (runitInv (d.dual ⊗ A) ◁ ((blockInterchange (braid d.dual A) d.evDual).inv ▷ assoc A d.dual (d.dual ⊗ A)))
      (rcR_cjA_e28 d M N P).hom := by
  have h1 := (xqs_isCast_runitInvNaturality (braid d.dual A)).choose
  have h2 := (isCast_topInsertUnnest A d.dual d.evDual).choose
  refine rcR_cj_of_casts (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _).inv _))
    (rcR_cjA_isCast_e28 d M N P) ?_
  rw [h2]; simp only [← Category.assoc]; rw [h1]

/-- The Σ-form of step 31's brick (both sides casts). -/
theorem rcR_cjA_sig_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (runitInv (A ⊗ d.dual) ◁ ((blockInterchange (braid A d.dual) d.evDual).inv ▷ assoc d.dual A (d.dual ⊗ A)))
      (rcR_cjA_e31 d M N P).hom := by
  have h1 := (xqs_isCast_runitInvNaturality (braid A d.dual)).choose
  have h2 := (isCast_topInsertUnnest d.dual A d.evDual).choose
  refine rcR_cj_of_casts (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _).inv _))
    (rcR_cjA_isCast_e31 d M N P) ?_
  rw [h2]; simp only [← Category.assoc]; rw [h1]

/-- The Σ-form of the inverse `srcEmptyPast` at the two sources, with the dressing `R•_𝟙` (the two unit casts agree). -/
theorem rcR_cjA_srcEmptyPast_inv (d : TwoDualizableData A) :
    CastConj (runitInv (unitObj B) ◁ ((blockInterchange d.evDual d.evDual).inv ▷ assoc d.dual A (d.dual ⊗ A)))
      (srcEmptyPast d.evDual d.evDual).inv :=
  CastConj.trans (rcR_cj_srcEmptyPast_inv d.evDual d.evDual)
    (CastConj.whiskerLeft_congr (by rw [runitInv_eqToHom, lunitInv_eqToHom]) (CastConj.refl _))

/-- A letter `L` is `R• ≫ (L ⊗ 𝟙_𝟙) ≫ R`. -/
theorem rcR_cjA_runit_letter {X X' : B} (f : X ⟶ X') : f = runitInv X ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ≫ runit X') := by
  rw [tensorHom_id_comp_runit, ← Category.assoc, runitInv_comp_runit, Category.id_comp]

/-- **The top insertion at the content, as the star of the four passes** (the brick of step 22 against the bricks of steps 28–31). -/
theorem rcR_cjA_slot22_core (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (slotTopInsert (pentRZ0 d) d.evDual).hom
      (rcR_star (rcR_cjA_e31 d M N P) (rcR_star (srcTopPastCore d.ev d.evDual).symm
        (rcR_star (srcEmptyPast d.evDual d.evDual).symm (rcR_cjA_e28 d M N P)))).hom := by
  refine CastConj.trans ?_ (rcR_cj_slotTopInsert_sigma (pentRZ0 d) d.evDual).symm
  show CastConj (runitInv (A ⊗ d.dual) ◁ ((blockInterchange
    (braid A d.dual ≫ (d.ev ≫ (d.evDual ≫ braid d.dual A))) d.evDual).inv ▷ assoc A d.dual (d.dual ⊗ A))) _
  refine rcR_cj_sig_star _ _ _ _ _ (runit (d.dual ⊗ A)) (runitInv (d.dual ⊗ A)) (runit_comp_runitInv _)
    (assoc d.dual A (d.dual ⊗ A)) (assocInv d.dual A (d.dual ⊗ A)) (assoc_comp_assocInv _ _ _)
    (rcR_cjA_runit_letter _) ?_ (rcR_cjA_sig_e31 d M N P) ?_
  · simp only [comp_tensorHom_id, Category.assoc, lunit_eqToHom, lunitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine rcR_cj_sig_star _ _ _ _ _ (runit (unitObj B)) (runitInv (unitObj B)) (runit_comp_runitInv _)
    (lunit (d.dual ⊗ A)) (lunitInv (d.dual ⊗ A)) (lunit_comp_lunitInv _) (rcR_cjA_runit_letter _) ?_
    (rcR_cj_srcTopPastCore_inv d.ev d.evDual) ?_
  · simp only [comp_tensorHom_id, Category.assoc, lunit_eqToHom, lunitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact rcR_cj_sig_star _ _ _ _ _ (runit (d.dual ⊗ A)) (runitInv (d.dual ⊗ A)) (runit_comp_runitInv _)
    (assoc d.dual A (d.dual ⊗ A)) (assocInv d.dual A (d.dual ⊗ A)) (assoc_comp_assocInv _ _ _)
    (rcR_cjA_runit_letter _) (by simp only [Category.assoc]) (rcR_cjA_srcEmptyPast_inv d) (rcR_cjA_sig_e28 d M N P)

/-- The star of the four passes lifted through the strands `A, d*, A, d*` is the lift of the star. -/
theorem rcR_cjA_star22_tl (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (rcR_star (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (rcR_cjA_e31 d M N P)))))
        (rcR_star (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (srcTopPastCore d.ev d.evDual).symm))))
          (rcR_star (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (srcEmptyPast d.evDual d.evDual).symm))))
            (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (rcR_cjA_e28 d M N P)))))))).hom
      (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (rcR_star (rcR_cjA_e31 d M N P)
        (rcR_star (srcTopPastCore d.ev d.evDual).symm
          (rcR_star (srcEmptyPast d.evDual d.evDual).symm (rcR_cjA_e28 d M N P)))))))).hom := by
  have h34 := rcR_cj_star_tl4 A d.dual A d.dual (srcEmptyPast d.evDual d.evDual).symm (rcR_cjA_e28 d M N P)
  have h234 := CastConj.trans (rcR_cj_star_tl4 A d.dual A d.dual (srcTopPastCore d.ev d.evDual).symm _)
    (rcR_cj_star_congr (CastConj.refl _) h34 rfl (by simp only [id_tensorHom_comp]))
  exact CastConj.trans (rcR_cj_star_tl4 A d.dual A d.dual (rcR_cjA_e31 d M N P) _)
    (rcR_cj_star_congr (CastConj.refl _) h234 rfl (by simp only [id_tensorHom_comp]))

set_option maxHeartbeats 4000000 in
/-- Step 22 of `g1rA` (the top insertion of `E*_y` at the content under four strands) against steps 28–31 of the replay. -/
theorem rcR_cjA_sq22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep22 d M N P (pentRZ0 d)).hom
      ((((rcRg1rAOpStep28 d M N P).hom ≫ (rcRg1rAOpStep29 d M N P).hom) ≫ (rcRg1rAOpStep30 d M N P).hom) ≫
        (rcRg1rAOpStep31 d M N P).hom) := by
  unfold g1rAStep22 rcRg1rAOpStep28 rcRg1rAOpStep29 rcRg1rAOpStep30 rcRg1rAOpStep31
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 5 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine CastConj.whiskerLeft _ ?_)
  refine CastConj.trans ?_ (rcR_cj_splice_cj (CastConj.tlComp₂₂_congr A (CastConj.tlComp₂₂_congr d.dual
    (CastConj.tlComp₂₂_congr A (CastConj.tlComp₂₂_congr d.dual (rcR_cjA_slot22_core d M N P))))) _)
  refine CastConj.trans ?_ (rcR_cj_splice_cj (rcR_cjA_star22_tl d M N P).symm _)
  refine CastConj.trans ?_ (rcR_cj_splice_star _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [Category.assoc]))
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_splice_star _ _ _).symm
  refine CastConj.comp ?_ ?_
  · -- the passes past `E*_y` and `b'`, under the sink's letter in its unit form
    rw [← whiskerLeft_comp]
    refine CastConj.trans (CastConj.whiskerLeft_congr (by simp only [id_tensorHom_comp]) (CastConj.refl _))
      (CastConj.trans (CastConj.whiskerLeft_whiskerLeft (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.ev))))
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ runit d.dual))) _).symm (CastConj.whiskerLeft _ ?_))
    rw [whiskerLeft_comp]
    refine CastConj.trans ?_ (rcR_cj_splice_star _ _ _).symm
    refine CastConj.comp ?_ ?_
    · exact CastConj.trans (CastConj.whiskerLeft_whiskerLeft _ _ _) (CastConj.whiskerLeft_congr (by simp only
        [id_tensorHom_comp, Category.assoc, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) (CastConj.refl _))
    · refine CastConj.trans (rcR_cj_splice_whiskerLeft _ _ _) ?_
      refine CastConj.trans (rcR_cj_splice_cj (rcR_cj_tl3_whiskerLeft A d.dual A (runit d.dual) _).symm _) ?_
      exact rcR_cj_splice_cj (CastConj.tlComp₂₂_congr A (CastConj.tlComp₂₂_congr d.dual (CastConj.tlComp₂₂_congr A
        (rcR_cj_runit_wrap d.dual (srcEmptyPast d.evDual d.evDual))))) _
  · -- the pass past `E_6` in its unit form
    exact CastConj.trans (rcR_cj_splice_cj (CastConj.tlComp₂₂_congr A (CastConj.tlComp₂₂_congr d.dual
      (CastConj.tlComp₂₂_congr A (rcR_cj_srcTopPast d.dual d.ev d.evDual)))) _) (rcR_cj_splice _ (by simp only [Category.assoc]))

end TwoDualizableData

end Cattrace
