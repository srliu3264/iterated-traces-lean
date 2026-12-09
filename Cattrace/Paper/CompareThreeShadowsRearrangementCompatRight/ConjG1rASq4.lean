import Cattrace.Paper.ThreeFoldTwistingGamma1SlotR.StageA3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR4
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# `ConjG1rASq4`: the slot-pass square of `rcR_conjG1rA` at step 28 (G3 RESIDUE_R, 2026-10-31; SCOPE_CONJ.md §3–4)

Step 28 carries `N` (as `𝟙 d* ⊗ₘ N`) leftwards past the F-form content `slot(pentRZ0 d)` under four strands; the replay (steps 37–40)
carries it past the four events `b'`, `E*_y`, `E_6`, `b` (two cast crossings `rcRg1rAOpAux9/10`, the inverse source and sink carries).
The square is the composite law of the Σ-pass (`rcR_cj_sig_star`, three times) at the slot, lifted through the four strands
(`rcR_cj_star_tl4`) and spliced into the word (`rcR_cj_splice_star`). Neither `slotPast_four` nor any other named sorry is used.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The crossing pass `rcRg1rAOpAux9` (a `Word.transport`) is a cast. -/
theorem rcR_cjA_isCast_aux9 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rAOpAux9 d M N P) := by
  unfold rcRg1rAOpAux9; exact Word.transport_isCast _ _

/-- The crossing pass `rcRg1rAOpAux10` (a `Word.transport`) is a cast. -/
theorem rcR_cjA_isCast_aux10 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rAOpAux10 d M N P) := by
  unfold rcRg1rAOpAux10; exact Word.transport_isCast _ _

/-- The Σ-form of the crossing pass at `b'` (both sides casts). -/
theorem rcR_cjA_sig_aux9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (assocInv d.dual A (d.dual ⊗ A) ◁
        ((blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ N)).inv ▷ assoc A d.dual (d.dual ⊗ A)))
      (rcRg1rAOpAux9 d M N P).symm.hom := by
  have hk := (show IsCastIso (slotKappa A d.dual (𝟙 d.dual ⊗ₘ N)) by unfold slotKappa; kit_closure).choose
  refine rcR_cj_of_casts (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _).inv _))
    (rcR_cjA_isCast_aux9 d M N P).inv ?_
  simp only [Category.assoc, hk]

/-- The Σ-form of the crossing pass at `b` (both sides casts). -/
theorem rcR_cjA_sig_aux10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (assocInv A d.dual (d.dual ⊗ A) ◁
        ((blockInterchange (braid A d.dual) (𝟙 d.dual ⊗ₘ N)).inv ▷ assoc d.dual A (d.dual ⊗ A)))
      (rcRg1rAOpAux10 d M N P).symm.hom := by
  have hk := (show IsCastIso (slotKappa d.dual A (𝟙 d.dual ⊗ₘ N)) by unfold slotKappa; kit_closure).choose
  refine rcR_cj_of_casts (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _).inv _))
    (rcR_cjA_isCast_aux10 d M N P).inv ?_
  simp only [Category.assoc, hk]

/-- **The slot pass at the content, as the star of the four passes** (the brick of step 28 against the bricks of steps 37–40). -/
theorem rcR_cjA_slot28_core (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (slotPast (pentRZ0 d) (𝟙 d.dual ⊗ₘ N)).inv
      (rcR_star (rcRg1rAOpAux10 d M N P).symm (rcR_star (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ N)).symm
        (rcR_star (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ N)).symm (rcRg1rAOpAux9 d M N P).symm))).hom := by
  refine CastConj.trans ?_ (rcR_cj_slotPast_inv (pentRZ0 d) (𝟙 d.dual ⊗ₘ N)).symm
  show CastConj (assocInv A d.dual (d.dual ⊗ A) ◁ ((blockInterchange
    (braid A d.dual ≫ (d.ev ≫ (d.evDual ≫ braid d.dual A))) (𝟙 d.dual ⊗ₘ N)).inv ▷ assoc A d.dual (d.dual ⊗ A))) _
  refine rcR_cj_sig_star _ _ _ _ _ (assoc d.dual A (d.dual ⊗ A)) (assocInv d.dual A (d.dual ⊗ A)) (assoc_comp_assocInv _ _ _)
    (assoc d.dual A (d.dual ⊗ A)) (assocInv d.dual A (d.dual ⊗ A)) (assoc_comp_assocInv _ _ _)
    (by simp only [Category.assoc]) ?_ (rcR_cjA_sig_aux10 d M N P) ?_
  · simp only [comp_tensorHom_id, Category.assoc, lunit_eqToHom, lunitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine rcR_cj_sig_star _ _ _ _ _ (lunit (d.dual ⊗ A)) (lunitInv (d.dual ⊗ A)) (lunit_comp_lunitInv _)
    (lunit (d.dual ⊗ A)) (lunitInv (d.dual ⊗ A)) (lunit_comp_lunitInv _) rfl ?_
    (rcR_cj_sinkBottomPast_inv d.ev (𝟙 d.dual ⊗ₘ N)) ?_
  · simp only [comp_tensorHom_id, Category.assoc, lunit_eqToHom, lunitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact rcR_cj_sig_star _ _ _ _ _ (assoc d.dual A (d.dual ⊗ A)) (assocInv d.dual A (d.dual ⊗ A)) (assoc_comp_assocInv _ _ _)
    (assoc d.dual A (d.dual ⊗ A)) (assocInv d.dual A (d.dual ⊗ A)) (assoc_comp_assocInv _ _ _) rfl
    (by simp only [Category.assoc]) (rcR_cj_srcBottomPast_inv d.evDual (𝟙 d.dual ⊗ₘ N)) (rcR_cjA_sig_aux9 d M N P)

/-- The star of the four passes lifted through the strands `A, d*, A, d*` is the lift of the star. -/
theorem rcR_cjA_star28_tl (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (rcR_star (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (rcRg1rAOpAux10 d M N P).symm))))
        (rcR_star (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ N)).symm))))
          (rcR_star (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ N)).symm))))
            (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (rcRg1rAOpAux9 d M N P).symm))))))).hom
      (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (rcR_star (rcRg1rAOpAux10 d M N P).symm
        (rcR_star (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ N)).symm
          (rcR_star (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ N)).symm (rcRg1rAOpAux9 d M N P).symm))))))).hom := by
  have h34 := rcR_cj_star_tl4 A d.dual A d.dual (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ N)).symm (rcRg1rAOpAux9 d M N P).symm
  have h234 := CastConj.trans (rcR_cj_star_tl4 A d.dual A d.dual (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ N)).symm _)
    (rcR_cj_star_congr (CastConj.refl _) h34 rfl (by simp only [id_tensorHom_comp]))
  exact CastConj.trans (rcR_cj_star_tl4 A d.dual A d.dual (rcRg1rAOpAux10 d M N P).symm _)
    (rcR_cj_star_congr (CastConj.refl _) h234 rfl (by simp only [id_tensorHom_comp]))

set_option maxHeartbeats 4000000 in
/-- Step 28 of `g1rA` (`N` past the F-form content under four strands) against steps 37–40 of the replay. -/
theorem rcR_cjA_sq28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (g1rAStep28 d M N P (pentRZ0 d)).hom
      ((((rcRg1rAOpStep37 d M N P).hom ≫ (rcRg1rAOpStep38 d M N P).hom) ≫ (rcRg1rAOpStep39 d M N P).hom) ≫
        (rcRg1rAOpStep40 d M N P).hom) := by
  unfold g1rAStep28 rcRg1rAOpStep37 rcRg1rAOpStep38 rcRg1rAOpStep39 rcRg1rAOpStep40
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine CastConj.whiskerLeft _ ?_)
  refine CastConj.trans ?_ (rcR_cj_splice_cj (CastConj.tlComp₂₂_congr A (CastConj.tlComp₂₂_congr d.dual
    (CastConj.tlComp₂₂_congr A (CastConj.tlComp₂₂_congr d.dual (rcR_cjA_slot28_core d M N P))))) _)
  refine CastConj.trans ?_ (rcR_cj_splice_cj (rcR_cjA_star28_tl d M N P).symm _)
  refine CastConj.trans ?_ (rcR_cj_splice_star _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [Category.assoc]))
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_splice_star _ _ _).symm
  refine CastConj.comp ?_ (rcR_cj_splice _ (by simp only [Category.assoc]))
  rw [← whiskerLeft_comp]
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.trans ?_ (rcR_cj_splice_star _ _ _).symm
  exact CastConj.comp (CastConj.whiskerLeft _ (rcR_cj_splice _ rfl)) (rcR_cj_splice _ (by simp only [Category.assoc]))

end TwoDualizableData

end Cattrace
