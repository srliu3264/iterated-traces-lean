import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCrossTwoTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarFar
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarExchange
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarRenest
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkPastSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep37` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR36` (κ of the word before) and `kR37` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The `_fst` twin of JumpCross's `star_top_box`: the box `N` on the pair's LOWER strand `z₁` (with `z₂` and the jumped strand `w` carried in
the partner), `star_core_g` with the slot `N ⊗ 𝟙 (z₂ ⊗ w)` / `N ⊗ 𝟙 z₂` under `[w]`, the restless crossing `a• ≫ b_{(z₁ z₂), w}` on both sides
(its slide by `Word.transport`), `braidSlide_rows_of_partner` with the inert strands absorbed into the partner. -/
theorem rcLblockSwapOpStep37_star_top_box_fst {z₁ : B} (N : z₁ ⟶ z₁) (z₂ w : B) {T T' : B} (E : T ⟶ T') :
    CastConj ((assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ◁ (tlComp₂₂ w (blockInterchange N (𝟙 z₂ ⊗ₘ E))).hom)
      ((blockInterchange N (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ E))).hom ▷ (assocInv z₁ z₂ (w ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w T' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T') ≫ assoc w (z₁ ⊗ z₂) T' ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T'))) := by
  have hslide : (N ⊗ₘ 𝟙 (z₂ ⊗ w)) ≫ (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) =
      (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ≫ (𝟙 w ⊗ₘ (N ⊗ₘ 𝟙 z₂)) := by
    have h := (Word.transport_isCast N (.comp (.assocInv (.atom none) (.atom (some z₂)) (.atom (some w)))
      (.braid (.tensor (.atom none) (.atom (some z₂))) (.atom (some w))))).choose
    simpa only [Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] using h
  have hc : IsCastIso (blockInterchange (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) E) :=
    isCast_blockInterchange_comp_fst _ _ E (isCast_blockInterchange_assocInv_fst z₁ z₂ w E) (isCast_blockInterchange_braid_fst E)
  have hcross : ∀ R : B, HEq (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R)) ((assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ⊗ₘ 𝟙 R) := by
    intro R
    rw [comp_tensorHom_id, assocInv_eqToHom, assocInv_eqToHom, assocInv_eqToHom, assoc_eqToHom, assoc_eqToHom, id_tensorHom_eqToHom,
      eqToHom_tensorHom_id]
    simp only [eqToHom_trans, eqToHom_trans_assoc]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans (eqToHom_comp_heq _ _).symm
  have rows₁ := braidSlide_rows_of_partner N E (M := z₂ ⊗ w) (R := z₂ ⊗ (w ⊗ T)) (R' := z₂ ⊗ (w ⊗ T')) (tensorObj_assoc z₂ w T).symm
    (tensorObj_assoc z₂ w T').symm (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ E)) (heq_id_id_tensorHom z₂ w E).symm
  have rows₂ := braidSlide_rows_of_partner N E (M := z₂) (R := z₂ ⊗ T) (R' := z₂ ⊗ T') rfl rfl (𝟙 z₂ ⊗ₘ E) HEq.rfl
  have star := star_core_g (B := B) [] [] [w] (N ⊗ₘ 𝟙 (z₂ ⊗ w)) (N ⊗ₘ 𝟙 z₂) E (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w)
    (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) (by simpa only [nestHom] using hslide) hc hc
    (blockInterchange N (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ E))).symm (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) rows₁.2.1 rows₁.2.2 rows₁.1
    (blockInterchange N (𝟙 z₂ ⊗ₘ E)).symm (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) rows₂.2.1 rows₂.2.2 rows₂.1
    _ (hcross T) _ (hcross T')
  simp only [nestComp₂₂, nestHom, Iso.symm_hom, tlComp₂₂_symm] at star
  exact CastConj.symm (CastConj.inv (W := whiskerRightIso (blockInterchange N (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ E))).symm _)
    (e := whiskerLeftIso _ (tlComp₂₂ w (blockInterchange N (𝟙 z₂ ⊗ₘ E))).symm) star)

/-- The `_fst` twin of JumpCross's `star_top_box_two`: the box `N` on the pair's lower strand past two strands `w₁ w₂` (the one-strand row
twice, the inner one lifted under `w₁` by `tlComp₂₂_whisker`). -/
theorem rcLblockSwapOpStep37_star_top_box_two_fst {z₁ : B} (N : z₁ ⟶ z₁) (z₂ w₁ w₂ : B) {T T' : B} (E : T ⟶ T') :
    CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        (tlComp₂₂ w₁ (tlComp₂₂ w₂ (blockInterchange N (𝟙 z₂ ⊗ₘ E)))).hom)
      (((blockInterchange N (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E)))).hom ▷ (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T')))) ▷
        (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T')))) := by
  have s2 := CastConj.tlComp₂₂_whisker w₁ (rcLblockSwapOpStep37_star_top_box_fst N z₂ w₂ E)
  have s3 := rcLblockSwapOpStep37_star_top_box_fst N z₂ w₁ (𝟙 w₂ ⊗ₘ E)
  have t1 := CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _) (CastConj.whiskerLeft (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) s2)
  have t2 := CastConj.trans (CastConj.whiskerRight s3 (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T')))) t1
  exact CastConj.trans t2 (CastConj.whiskerLeft_whiskerLeft _ _ _)

/-- `rcLblockSwapOpStep37_aux0`: the cancelling pair: the step's swap (`sinkBottomPast` of C2 past Cc) against the inverse of κ(w′)'s undo (`srcBottomPast` of Cc past C2) — `sink_src_swap_core`. -/
theorem rcLblockSwapOpStep37_aux0 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcLblockSwapOpStep37 d M N P).hom (RcLSideALeaf.kR37Step1 d M N P).inv := by
  simp only [rcLblockSwapOpStep37, RcLSideALeaf.kR37Step1, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  iterate 10 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  exact CastConj.whiskerRight (CastConj.inv (W := (sinkBottomPast d.coevDual _).symm) (e := srcBottomPast d.coev _)
    (by simpa only [Iso.symm_hom] using sink_src_swap_core d.coevDual d.coev (A ⊗ d.dual))) _

/-- `rcLblockSwapOpStep37_aux1`: head 1 (emitter: Σ_1: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data pe). -/
theorem rcLblockSwapOpStep37_aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step1 d M N P).hom (RcLSideALeaf.kR37Step2 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step1, RcLSideALeaf.kR37Step2, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight (star_top_src_two d.coev A d.dual _) _))
  simp only [Category.assoc, jumpCross_two_sink_assoc]

/-- `rcLblockSwapOpStep37_aux2`: head 2 (emitter: Σ_2: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data pe). -/
theorem rcLblockSwapOpStep37_aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step2 d M N P).hom (RcLSideALeaf.kR37Step3 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step2, RcLSideALeaf.kR37Step3, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight (star_top_src_two d.coev A d.dual _) _))
  simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCross_two_sink_assoc]

/-- `rcLblockSwapOpStep37_aux3`: head 3 (emitter: Σ_3: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data pe). -/
theorem rcLblockSwapOpStep37_aux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step3 d M N P).hom (RcLSideALeaf.kR37Step4 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step3, RcLSideALeaf.kR37Step4, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight (star_top_src_two d.coev A d.dual _) _))
  simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCross_two_sink_assoc]

/-- `rcLblockSwapOpStep37_aux4`: head 4 (emitter: Σ_4: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data pe). -/
theorem rcLblockSwapOpStep37_aux4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step4 d M N P).hom (RcLSideALeaf.kR37Step5 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step4, RcLSideALeaf.kR37Step5, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight (star_top_src_two d.coev A d.dual _) _))
  simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCross_two_sink_assoc]

/-- `rcLblockSwapOpStep37_aux5`: head 5 (emitter: Σ_5: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data pe). -/
theorem rcLblockSwapOpStep37_aux5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step5 d M N P).hom (RcLSideALeaf.kR37Step6 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step5, RcLSideALeaf.kR37Step6, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight (star_top_src_two d.coev A d.dual _) _))
  simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCross_two_sink_assoc]

/-- `rcLblockSwapOpStep37_aux6`: head 6 (emitter: Σ_6: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data pe). -/
theorem rcLblockSwapOpStep37_aux6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step6 d M N P).hom (RcLSideALeaf.kR37Step7 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step6, RcLSideALeaf.kR37Step7, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight (star_top_src_two d.coev A d.dual _) _))
  simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCross_two_sink_assoc]

/-- `rcLblockSwapOpStep37_aux7`: head 7 (emitter: Σ_7: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data pe). -/
theorem rcLblockSwapOpStep37_aux7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step7 d M N P).hom (RcLSideALeaf.kR37Step8 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step7, RcLSideALeaf.kR37Step8, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  have h₁ := star_top_src_ins [A] d.coev d.dual d.coev
  have h₂ := star_top_src [] d.coev A (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))
  simp only [nestComp₂₂, nestHom] at h₁ h₂
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight (CastConj.trans (CastConj.whiskerRight h₂ _) h₁) _))
  simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCross_two_sink_assoc]

/-- `rcLblockSwapOpStep37_aux8`: head 8 (emitter: Σ_8: KIND-DIFF head — the same swap `('P', 'Cc')` spelled by different bricks (κ(w): box/s). -/
theorem rcLblockSwapOpStep37_aux8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step8 d M N P).hom (RcLSideALeaf.kR37Step9 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step8, RcLSideALeaf.kR37Step9, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  have rows := braidSlide_rows_insertion [] P d.dual d.coev
  have h1 := rows.1
  rw [blockInterchange_inv_eq_interchanger_hom] at h1
  have hσ₁ : HEq (blockInterchange P (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))).hom (interchanger (P ⊗ₘ 𝟙 d.dual) d.coev).inv := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    exact Iso.heq_inv_of_heq_hom (tensorObj_unit _).symm (by simp only [nestObj, tensorObj_assoc]) rows.2.1 rows.2.2 h1
  obtain ⟨hb, eb⟩ := IsCastHom.braid_unit_snd (A ⊗ d.dual)
  have star := star_exchange (B := B) [] [] [] (P ⊗ₘ 𝟙 d.dual) d.coev (blockInterchange P (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))
    (by simp only [nestObj, tensorObj_unit]) (by simp only [nestObj, tensorObj_assoc]) rows.2.2 rows.2.1 hσ₁
    (srcBottomPast d.coev (P ⊗ₘ 𝟙 d.dual)).symm (by simp only [nestObj, unit_tensorObj]) (by simp only [nestObj, tensorObj_assoc])
    (heq_srcBottom_tgt d.coev _).symm (heq_srcBottom_src d.coev _).symm (heq_srcBottomPast_inv d.coev _)
    (𝟙 _) (heq_of_eq_conj (tensorObj_unit _).symm (unit_tensorObj _).symm (by rw [eb]; simp only [Category.id_comp, eqToHom_trans]))
    ((assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (A ⊗ d.dual) d.dual ≫ (𝟙 A ⊗ₘ assoc A d.dual d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ braid (A ⊗ d.dual) d.dual))) (heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by rw [braid_hex]; jct_norm))
  simp only [nestComp₂₂, nestHom] at star
  have core := CastConj.inv (W := whiskerRightIso (blockInterchange P (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) _)
    (e := (srcBottomPast d.coev (P ⊗ₘ 𝟙 d.dual)).symm) ((CastConj.id_whiskerLeft_castConj _).trans star)
  simp only [whiskerRightIso_inv, Iso.symm_inv] at core
  refine CastConj.splice_eq_left ?_ (CastConj.symm (splice_after _ _ core.symm))
  simp only [Category.assoc, jumpCrossTwo_restless_insert_assoc, jumpCrossTwo_rest_past_assoc, jumpCrossTwo_sink_pair_assoc]

/-- `rcLblockSwapOpStep37_aux9`: head 9 (emitter: Σ_9: KIND-DIFF head — the same swap `('E8', 'Cc')` spelled by different bricks (κ(w): src0). -/
theorem rcLblockSwapOpStep37_aux9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step10 d M N P).hom (RcLSideALeaf.kR37Step11 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step10, RcLSideALeaf.kR37Step11, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  have star := star_exchange (B := B) [] [] [] d.evDual d.coev (srcEmptyPast d.coev d.evDual) (by simp only [nestObj, unit_tensorObj])
    (by simp only [nestObj, tensorObj_assoc]) (heq_srcEmpty_src d.coev d.evDual).symm (heq_srcEmpty_tgt d.coev d.evDual).symm
    ((heq_srcEmptyPast_hom d.coev d.evDual).trans (heq_of_eq (blockInterchange_hom_eq_interchanger_inv d.evDual d.coev)))
    (srcEmptyPast d.evDual d.coev).symm (by simp only [nestObj, unit_tensorObj]) (by simp only [nestObj, tensorObj_assoc])
    (heq_srcEmpty_tgt d.evDual d.coev).symm (heq_srcEmpty_src d.evDual d.coev).symm (heq_srcEmptyPast_inv d.evDual d.coev)
    (𝟙 _) (heq_of_eq_conj (unit_tensorObj _).symm (unit_tensorObj _).symm
      (by rw [braid_unit_unit]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]))
    ((assocInv d.dual A (A ⊗ d.dual) ≫ assocInv (d.dual ⊗ A) A d.dual ≫ (braid (d.dual ⊗ A) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ braid (d.dual ⊗ A) d.dual))) (heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by rw [braid_hex]; jct_norm))
  simp only [nestComp₂₂, nestHom] at star
  have core := CastConj.inv (W := whiskerRightIso (srcEmptyPast d.coev d.evDual) _) (e := (srcEmptyPast d.evDual d.coev).symm)
    ((CastConj.id_whiskerLeft_castConj _).trans star)
  simp only [whiskerRightIso_inv, Iso.symm_inv] at core
  refine CastConj.splice_eq_left ?_ (CastConj.symm (splice_after _ _ core.symm))
  simp only [Category.assoc]
  rw [jumpCrossTwo_restless_pair_block_past_assoc (braid d.dual A) A d.dual]
  simp only [jumpCrossTwo_restless_pair_box_past_fst_assoc, jumpCrossTwo_restless_insert_assoc, jumpCrossTwo_rest_past_assoc,
    jumpCrossTwo_sink_pair_assoc]

/-- `rcLblockSwapOpStep37_aux10`: head 10 (emitter: Σ_10: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step11 d M N P).hom (RcLSideALeaf.kR37Step12 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step11, RcLSideALeaf.kR37Step12, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlComp₂₂_symm]
  iterate 1 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 1 (refine CastConj.merge_W ?_)
  iterate 1 (refine CastConj.merge_θ ?_)
  have rows₁ := braidSlide_rows_insertion [d.dual, A] P d.dual d.coev
  have rows₂ := braidSlide_rows_insertion [] P d.dual d.coev
  have hc : IsCastIso (blockInterchange ((assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (A ⊗ d.dual) d.dual ≫ (𝟙 A ⊗ₘ assoc A d.dual d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ braid (A ⊗ d.dual) d.dual))) d.coev) := by kit_closure
  have star := star_core_g (B := B) [] [] [A, d.dual] (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) (P ⊗ₘ 𝟙 d.dual) d.coev
    ((assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (A ⊗ d.dual) d.dual ≫ (𝟙 A ⊗ₘ assoc A d.dual d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ braid (A ⊗ d.dual) d.dual))) ((assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (A ⊗ d.dual) d.dual ≫ (𝟙 A ⊗ₘ assoc A d.dual d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ braid (A ⊗ d.dual) d.dual)))
    (by simpa only [nestHom, Category.assoc] using (jumpCrossTwo_restless_pair_box_past_fst P d.dual A d.dual).symm) hc hc
    (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))).symm (by simp only [tensorObj_unit])
    (by simp only [tensorObj_assoc]) rows₁.2.1 rows₁.2.2 rows₁.1
    (blockInterchange P (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))).symm (by simp only [tensorObj_unit]) (by simp only [tensorObj_assoc])
    rows₂.2.1 rows₂.2.2 rows₂.1
    ((assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 d.dual) ≫ assoc A (A ⊗ d.dual) d.dual ≫ (𝟙 A ⊗ₘ assoc A d.dual d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ braid (A ⊗ d.dual) d.dual))) (heq_tensorHom_id_unit _).symm
    ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))))) (heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by jct_norm))
  simp only [nestComp₂₂, nestHom, Iso.symm_hom, tlComp₂₂_symm] at star
  refine CastConj.of_prefix_eq ?_ (CastConj.splice_eq_left ?_ (CastConj.symm (splice_cross _ _ _ star.symm)))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_restless_src_under d.evDual A d.dual]
    simp only [Category.assoc, jumpCrossTwo_restless_pair_block_past_assoc]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCrossTwo_sink_pair_assoc]

/-- `rcLblockSwapOpStep37_aux11`: head 11 (emitter: Σ_11: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step13 d M N P).hom (RcLSideALeaf.kR37Step14 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step13, RcLSideALeaf.kR37Step14, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 1 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  have h₁ := star_top_src_ins [A] d.evDual d.dual d.coev
  have h₂ := star_top_src [] d.evDual A (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))
  simp only [nestComp₂₂, nestHom] at h₁ h₂
  have k11 := CastConj.inv (W := tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫
    (α_ _ _ _).symm)) (e := whiskerRightIso (whiskerRightIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) _) _)
    (CastConj.trans (CastConj.whiskerRight h₂ _) h₁)
  simp only [whiskerRightIso_inv] at k11
  refine CastConj.symm (CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm (CastConj.trans (CastConj.whiskerRight_whiskerRight _ _ _)
    (CastConj.whiskerRight_whiskerRight _ _ _))) (CastConj.whiskerRight k11 _)))
  simp only [Category.assoc, jumpCrossTwo_pair_block_past_assoc, jumpCrossTwo_pair_box_past_fst_assoc, jumpCrossTwo_rest_past_assoc,
    jumpCrossTwo_sink_pair_assoc]

/-- `rcLblockSwapOpStep37_aux12`: head 12 (emitter: Σ_12: class (b), the strands below the pair permuted by a crossing (`CastConj.sigma_past_c). -/
theorem rcLblockSwapOpStep37_aux12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step14 d M N P).hom (RcLSideALeaf.kR37Step15 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step14, RcLSideALeaf.kR37Step15, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 4 (refine CastConj.merge_W ?_)
  iterate 4 (refine CastConj.merge_θ ?_)
  refine CastConj.whiskerLeft_eq ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.splice_eq_right ?_
    (jumpCross_rest_natural_rest A d.dual A d.dual _ _))) (CastConj.whiskerLeft_whiskerLeft _ _ _))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_src_above_assoc d.evDual A d.dual (A ⊗ d.dual)]
    simp only [jumpCrossTwo_rest_past_assoc, jumpCrossTwo_under_box_past_fst_assoc,
      jumpCrossTwo_under_block_past_assoc]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      jumpCross_two_sink_assoc]


/-- `rcLblockSwapOpStep37_aux13`: head 13 (emitter: Σ_13: class (b), the strands below the pair permuted by a crossing (`CastConj.sigma_past_c). -/
theorem rcLblockSwapOpStep37_aux13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step15 d M N P).hom (RcLSideALeaf.kR37Step16 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step15, RcLSideALeaf.kR37Step16, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 2 (refine CastConj.merge_W ?_)
  iterate 2 (refine CastConj.merge_θ ?_)
  refine CastConj.whiskerLeft_eq ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.splice_eq_right ?_
    (jumpCross_rest_natural_rest A d.dual A d.dual _ _))) (CastConj.whiskerLeft_whiskerLeft _ _ _))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_src_above_assoc d.evDual A d.dual (A ⊗ d.dual)]
    simp only [jumpCrossTwo_under_box_past_fst_assoc,
      jumpCrossTwo_under_block_past_assoc]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      jumpCross_two_sink_assoc]


/-- `rcLblockSwapOpStep37_aux14`: head 14 (emitter: Σ_14: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux14 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step16 d M N P).hom (RcLSideALeaf.kR37Step17 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step16, RcLSideALeaf.kR37Step17, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlComp₂₂_symm]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 1 (refine CastConj.merge_W ?_)
  iterate 1 (refine CastConj.merge_θ ?_)
  refine CastConj.of_prefix_eq ?_ (CastConj.splice_eq_left ?_ (CastConj.symm (splice_cross _ _ _ (CastConj.trans
    (CastConj.symm (CastConj.whiskerRight_whiskerRight _ _ _)) (CastConj.inv
    (W := whiskerLeftIso _ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P _))))
    (e := whiskerRightIso (whiskerRightIso (blockInterchange P _) _) _) (rcLblockSwapOpStep37_star_top_box_two_fst P d.dual A d.dual _))))))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpUnderStrand_two d.evDual A d.dual (A ⊗ d.dual)]
    simp only [Category.assoc,
      jumpCrossTwo_pair_block_past_assoc]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      jumpCrossTwo_sink_pair_assoc]


/-- `rcLblockSwapOpStep37_aux15`: head 15 (emitter: Σ_15: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux15 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step18 d M N P).hom (RcLSideALeaf.kR37Step19 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step18, RcLSideALeaf.kR37Step19, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlComp₂₂_symm]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 2 (refine CastConj.merge_W ?_)
  iterate 2 (refine CastConj.merge_θ ?_)
  refine CastConj.of_prefix_eq ?_ (CastConj.splice_eq_left ?_ (CastConj.symm (splice_cross _ _ _ (CastConj.trans
    (CastConj.symm (CastConj.whiskerRight_whiskerRight _ _ _)) (CastConj.inv
    (W := whiskerLeftIso _ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P _))))
    (e := whiskerRightIso (whiskerRightIso (blockInterchange P _) _) _) (rcLblockSwapOpStep37_star_top_box_two_fst P d.dual A d.dual _))))))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpUnderStrand_two d.evDual A d.dual (A ⊗ d.dual)]
    simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      jumpCrossTwo_pair_block_past_assoc]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      jumpCrossTwo_sink_pair_assoc]


/-- `rcLblockSwapOpStep37_aux16`: head 16 (emitter: Σ_16: class (b), the strands below the pair permuted by a crossing (`CastConj.sigma_past_c). -/
theorem rcLblockSwapOpStep37_aux16 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step20 d M N P).hom (RcLSideALeaf.kR37Step21 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step20, RcLSideALeaf.kR37Step21, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 6 (refine CastConj.merge_W ?_)
  iterate 6 (refine CastConj.merge_θ ?_)
  refine CastConj.whiskerLeft_eq ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.splice_eq_right ?_
    (jumpCross_rest_natural_rest A d.dual A d.dual _ _))) (CastConj.whiskerLeft_whiskerLeft _ _ _))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_src_above_assoc d.evDual A d.dual (A ⊗ d.dual)]
    simp only [jumpCrossTwo_rest_past_assoc, jumpCrossTwo_under_box_past_fst_assoc,
      jumpCrossTwo_under_block_past_assoc]
  · simp only [Category.assoc,
      jumpCross_two_sink_assoc]


/-- `rcLblockSwapOpStep37_aux17`: head 17 (emitter: Σ_17: class (b), the strands below the pair permuted by a crossing (`CastConj.sigma_past_c). -/
theorem rcLblockSwapOpStep37_aux17 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step21 d M N P).hom (RcLSideALeaf.kR37Step22 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step21, RcLSideALeaf.kR37Step22, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 5 (refine CastConj.merge_W ?_)
  iterate 5 (refine CastConj.merge_θ ?_)
  refine CastConj.whiskerLeft_eq ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.splice_eq_right ?_
    (jumpCross_rest_natural_rest A d.dual A d.dual _ _))) (CastConj.whiskerLeft_whiskerLeft _ _ _))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_src_above_assoc d.evDual A d.dual (A ⊗ d.dual)]
    simp only [jumpCrossTwo_rest_past_assoc, jumpCrossTwo_under_box_past_fst_assoc,
      jumpCrossTwo_under_block_past_assoc]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      jumpCross_two_sink_assoc]


/-- `rcLblockSwapOpStep37_aux18`: head 18 (emitter: Σ_18: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux18 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step23 d M N P).hom (RcLSideALeaf.kR37Step24 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step23, RcLSideALeaf.kR37Step24, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 7 (refine CastConj.merge_W ?_)
  iterate 7 (refine CastConj.merge_θ ?_)
  simp only [Bicategory.whiskerLeft_comp]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  have core := CastConj.inv (W := whiskerLeftIso _ (sinkBottomPast d.coevDual _).symm)
    (e := tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual _).symm)) (sink_under_jump_two d.coevDual (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))
  simp only [whiskerLeftIso_inv, Iso.symm_inv, tlComp₂₂_symm] at core
  refine CastConj.whiskerLeft_eq ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.trans (CastConj.whiskerRight core _)
    (CastConj.whiskerLeft_whiskerRight _ _ _))) (CastConj.whiskerLeft_whiskerLeft _ _ _))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_src_above_assoc d.evDual A d.dual (A ⊗ d.dual)]
    simp only [jumpCrossTwo_rest_past_assoc, jumpCrossTwo_under_box_past_assoc,
      jumpCrossTwo_under_block_past_assoc]


/-- `rcLblockSwapOpStep37_aux19`: head 19 (emitter: Σ_19: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux19 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step24 d M N P).hom (RcLSideALeaf.kR37Step25 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step24, RcLSideALeaf.kR37Step25, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 6 (refine CastConj.merge_W ?_)
  iterate 6 (refine CastConj.merge_θ ?_)
  simp only [Bicategory.whiskerLeft_comp]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  have core := CastConj.inv (W := whiskerLeftIso _ (sinkBottomPast d.coevDual _).symm)
    (e := tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual _).symm)) (sink_under_jump_two d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))
  simp only [whiskerLeftIso_inv, Iso.symm_inv, tlComp₂₂_symm] at core
  refine CastConj.whiskerLeft_eq ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.trans (CastConj.whiskerRight core _)
    (CastConj.whiskerLeft_whiskerRight _ _ _))) (CastConj.whiskerLeft_whiskerLeft _ _ _))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_src_above_assoc d.evDual A d.dual (A ⊗ d.dual)]
    simp only [jumpCrossTwo_rest_past_assoc, jumpCrossTwo_under_box_past_assoc,
      jumpCrossTwo_under_block_past_assoc]


/-- `rcLblockSwapOpStep37_aux20`: head 20 (emitter: Σ_20: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux20 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step26 d M N P).hom (RcLSideALeaf.kR37Step27 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step26, RcLSideALeaf.kR37Step27, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlComp₂₂_symm]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 2 (refine CastConj.merge_W ?_)
  iterate 2 (refine CastConj.merge_θ ?_)
  refine CastConj.of_prefix_eq ?_ (CastConj.splice_eq_left ?_ (CastConj.symm (splice_cross _ _ _ (CastConj.trans
    (CastConj.symm (CastConj.whiskerRight_whiskerRight _ _ _)) (CastConj.inv
    (W := whiskerLeftIso _ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ d.dual (blockInterchange P _)))))
    (e := whiskerRightIso (whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P _)) _) _) (star_top_box_two d.dual P A d.dual _))))))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpUnderStrand_two d.evDual A d.dual (A ⊗ d.dual)]
    simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      ]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      jumpCrossTwo_pair_block_past_assoc, jumpCrossTwo_sink_pair_assoc]


/-- `rcLblockSwapOpStep37_aux21`: head 21 (emitter: Σ_21: class (b), the strands below the pair permuted by a crossing (`CastConj.sigma_past_c). -/
theorem rcLblockSwapOpStep37_aux21 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step27 d M N P).hom (RcLSideALeaf.kR37Step28 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step27, RcLSideALeaf.kR37Step28, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 1 (refine CastConj.merge_W ?_)
  iterate 1 (refine CastConj.merge_θ ?_)
  refine CastConj.whiskerLeft_eq ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.splice_eq_right ?_
    (jumpCross_rest_natural_rest A d.dual d.dual A _ _))) (CastConj.whiskerLeft_whiskerLeft _ _ _))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpCrossTwo_src_above_assoc d.evDual A d.dual (A ⊗ d.dual)]
    simp only [jumpCrossTwo_rest_past_assoc,
      ]
  · simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCrossTwo_under_box_past_assoc,
      jumpCrossTwo_under_block_past_assoc, jumpCross_two_sink_assoc]


/-- `rcLblockSwapOpStep37_aux22`: head 22 (emitter: Σ_22: braid-separated head (DEPTH ?; the second hand's star: `star_top` where TOP). Data p). -/
theorem rcLblockSwapOpStep37_aux22 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR36Step29 d M N P).hom (RcLSideALeaf.kR37Step30 d M N P).hom := by
  simp only [RcLSideALeaf.kR36Step29, RcLSideALeaf.kR37Step30, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlComp₂₂_symm]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  iterate 3 (refine CastConj.merge_W ?_)
  iterate 3 (refine CastConj.merge_θ ?_)
  refine CastConj.of_prefix_eq ?_ (CastConj.splice_eq_left ?_ (CastConj.symm (splice_cross _ _ _ (CastConj.trans
    (CastConj.symm (CastConj.whiskerRight_whiskerRight _ _ _)) (CastConj.inv
    (W := whiskerLeftIso _ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ d.dual (blockInterchange P _)))))
    (e := whiskerRightIso (whiskerRightIso (tlComp₂₂ d.dual (blockInterchange P _)) _) _) (star_top_box_two d.dual P A d.dual _))))))
  · refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [jumpUnderStrand_two d.evDual A d.dual (A ⊗ d.dual)]
    simp only [Category.assoc, jumpCrossTwo_rest_past_assoc,
      ]
  · simp only [Category.assoc,
      jumpCrossTwo_pair_block_past_assoc, jumpCrossTwo_sink_pair_assoc]


/-- The two κ-runs end on the same events, but the K modules spell the two end words differently (`kR36Word29` vs `kR37Word30`): the 1-cell equality holds by the casts of the differing letters; not spelled by the emitter. -/
theorem castEnd_rcLblockSwapOpStep37 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR36Word29 d M N P = RcLSideALeaf.kR37Word30 d M N P := by
  unfold RcLSideALeaf.kR36Word29 RcLSideALeaf.kR37Word30
  simp only [Category.assoc]
  rw [jumpUnderStrand_two d.evDual A d.dual (A ⊗ d.dual)]
  simp only [Category.assoc, jumpCrossTwo_rest_past_assoc, jumpCrossTwo_pair_box_past_assoc,
    jumpCrossTwo_pair_block_past_assoc, jumpCrossTwo_sink_pair_assoc]

/-- **κ-square of the step `rcLblockSwapOpStep37`**: the K modules spell the two κ-runs' end words differently (`kR36Word29` vs `kR37Word30`) although the engine's letters agree, so the runs' cells are not paired by the emitter (a `refl` pairing would be wrong where the K spellings differ); the square's conjugacy must be built from the K cells by hand — not spelled by the emitter. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep37 d M N P).hom ≫ (RcLSideALeaf.kR37C d M N P).hom = (RcLSideALeaf.kR36C d M N P).hom ≫ eqToHom (castEnd_rcLblockSwapOpStep37 d M N P) := by
  simp only [kR36C, kR37C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR36C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (rcLblockSwapOpStep37_aux0 d M N P)) (CastConj.comp (rcLblockSwapOpStep37_aux1 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux2 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux3 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux4 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux5 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux6 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux7 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux8 d M N P) (CastConj.cast_left (kR36Step9_isCast d M N P) (CastConj.comp_left (kR37Step10_isCast d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux9 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux10 d M N P) (CastConj.cast_left (kR36Step12_isCast d M N P) (CastConj.comp_left (kR37Step13_isCast d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux11 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux12 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux13 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux14 d M N P) (CastConj.cast_left (kR36Step17_isCast d M N P) (CastConj.comp_left (kR37Step18_isCast d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux15 d M N P) (CastConj.cast_left (kR36Step19_isCast d M N P) (CastConj.comp_left (kR37Step20_isCast d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux16 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux17 d M N P) (CastConj.cast_left (kR36Step22_isCast d M N P) (CastConj.comp_left (kR37Step23_isCast d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux18 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux19 d M N P) (CastConj.cast_left (kR36Step25_isCast d M N P) (CastConj.comp_left (kR37Step26_isCast d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux20 d M N P) (CastConj.comp (rcLblockSwapOpStep37_aux21 d M N P) (CastConj.cast_left (kR36Step28_isCast d M N P) (CastConj.comp_left (kR37Step29_isCast d M N P) (rcLblockSwapOpStep37_aux22 d M N P))))))))))))))))))))))))))))))))))))) (by simp only [Category.assoc])) (CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _))


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
