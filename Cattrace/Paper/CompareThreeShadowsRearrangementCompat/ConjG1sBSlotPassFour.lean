import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnACasts
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBOpens2
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot.StageB2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools

/-!
# The slot-pass squares of the bare four-event slot: `rcL_conjG1sBSq_17`, `rcL_conjG1sBSq_18` (RESIDUES, SCOPE_CONJ.md §5)

Route (i): both sides of the inner square (`rcL_slotPassFour_inner`, generic in the passing event `G` and the tail `T`) are cast-conjugates
of one Σ-word `spfW` — the two interchanger atoms `blockInterchange d.evDual G`, `blockInterchange d.ev G` nested under `[A, A*]` with merged
1-cell contexts (`CastConj.square_of_castConj`). Slotted side: `slotPast` → κ⁻ ∘ Σ ∘ κ, the composite slot's interchanger split by
`blockInterchange_comp_left_castConj` (the braids' interchangers casts), the nest `tlWhisk A (tlWhisk A* ·)` pushed through. Opened side: the
four passes, the crossings' transports casts, the sink/source passes their atoms. The two squares then follow by `xlc_wl_sq4R` under the word
tower, the landed `Word.transport` cells being the generic `crossPast` cells (two casts).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section

/-- the two-letter nest of the slot `[A, A*]`. -/
abbrev spfN2 (d : TwoDualizableData A) {X Y : B} (f : X ⟶ Y) : A ⊗ (d.dual ⊗ X) ⟶ A ⊗ (d.dual ⊗ Y) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ f)

/-- the Σ atoms of the four-event slot pass, nested. -/
abbrev spfAtomS (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') := tlWhisk A (tlWhisk d.dual (blockInterchange d.evDual G))
abbrev spfAtomF (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') := tlWhisk A (tlWhisk d.dual (blockInterchange d.ev G))

/-- the merged Σ-word of the source pass (the second opened step). -/
def spfW2 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :=
  ((spfN2 d (crossEv (braid A d.dual) R) ≫ spfN2 d (sinkEv d.ev R)) ≫ spfN2 d (lunitInv R)) ◁
    ((spfAtomS d G).inv ▷ (spfN2 d (assoc d.dual A R') ≫ spfN2 d (crossEv (braid d.dual A) R') ≫ T))

/-- the merged Σ-word of the sink pass (the third opened step). -/
def spfW3 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :=
  (spfN2 d (crossEv (braid A d.dual) R) ≫ spfN2 d (assocInv d.dual A R)) ◁
    ((spfAtomF d G).inv ▷ (spfN2 d (lunit R') ≫ spfN2 d (srcEv d.evDual R') ≫ spfN2 d (crossEv (braid d.dual A) R') ≫ T))

/-- the seam: the target of the source pass's word is the source of the sink pass's. -/
theorem spfSeam (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    ((spfN2 d (crossEv (braid A d.dual) R) ≫ spfN2 d (sinkEv d.ev R)) ≫ spfN2 d (lunitInv R)) ≫
        (spfN2 d ((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ (spfN2 d (assoc d.dual A R') ≫ spfN2 d (crossEv (braid d.dual A) R') ≫ T)) =
      (spfN2 d (crossEv (braid A d.dual) R) ≫ spfN2 d (assocInv d.dual A R)) ≫
        (spfN2 d ((d.ev ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ G)) ≫ (spfN2 d (lunit R') ≫ spfN2 d (srcEv d.evDual R') ≫ spfN2 d (crossEv (braid d.dual A) R') ≫ T)) := by
  simp only [spfN2, crossEv, sinkEv, srcEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]

/-- the Σ-word of the inner square. -/
def spfW (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :=
  spfW2 d G T ≫ eqToHom (spfSeam d G T) ≫ spfW3 d G T

set_option maxHeartbeats 1000000 in
theorem isCast_spfOp4 (d : TwoDualizableData A) (R : B) : IsCastIso (rcL_conjG1sBOp4 d [A, d.dual] R) := by
  unfold rcL_conjG1sBOp4 rcL_nestSplit₄'; kit_closure

set_option maxHeartbeats 1000000 in
/-- the second opened step (the source pass) is a cast-conjugate of its merged Σ-word. -/
theorem spf_h2 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    CastConj (spfW2 d G T)
      (whiskerLeftIso (spfN2 d (crossEv (braid A d.dual) R)) (whiskerLeftIso (spfN2 d (sinkEv d.ev R))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((srcBottomPast d.evDual G).symm))) (spfN2 d (crossEv (braid d.dual A) R') ≫ T) ≪≫ α_ _ _ _))).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.merge_θ ?_
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  -- the wrapped brick against the nested atom
  have ha : CastConj (tlWhisk A (tlWhisk d.dual (whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange d.evDual G) (assoc d.dual A R'))).symm)).hom
      (tlComp₂₂ A (tlComp₂₂ d.dual (srcBottomPast d.evDual G).symm)).hom :=
    (rcL_castConj_tlWhisk_tlComp₂₂ A (CastConj.refl _)).trans
      (CastConj.tlWhisk_congr A (rcL_castConj_tlWhisk_tlComp₂₂ d.dual (rcL_castConj_srcBottomPast_inv d.evDual G)))
  have hb : CastConj ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ lunitInv R)) ◁ ((spfAtomS d G).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc d.dual A R'))))
      (tlWhisk A (tlWhisk d.dual (whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange d.evDual G) (assoc d.dual A R'))).symm)).hom := by
    rw [tlWhisk_symm, tlWhisk_symm]
    have h1 := rcL_castConj_tlWhisk_whisker_inv d.dual (lunitInv R) (blockInterchange d.evDual G) (assoc d.dual A R')
    have h2 := CastConj.tlWhisk_congr A (σ := (whiskerLeftIso (𝟙 d.dual ⊗ₘ lunitInv R) (whiskerRightIso (tlWhisk d.dual (blockInterchange d.evDual G)) (𝟙 d.dual ⊗ₘ assoc d.dual A R'))).symm)
      (e := (tlWhisk d.dual (whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange d.evDual G) (assoc d.dual A R')))).symm)
      (by simpa only [Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv] using h1)
    have h3 := rcL_castConj_tlWhisk_whisker_inv A (𝟙 d.dual ⊗ₘ lunitInv R) (tlWhisk d.dual (blockInterchange d.evDual G)) (𝟙 d.dual ⊗ₘ assoc d.dual A R')
    rw [tlWhisk_symm] at h2
    exact (h2.trans (by simpa only [Iso.symm_hom] using h3))
  have hY := ha.trans hb
  unfold spfW2
  exact (((hY.whiskerRight _).whiskerLeft _)).trans (rcL_castConj_merge3 _ _ _ _ _)

set_option maxHeartbeats 1000000 in
/-- the third opened step (the sink pass) is a cast-conjugate of its merged Σ-word. -/
theorem spf_h3 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    CastConj (spfW3 d G T)
      (whiskerLeftIso (spfN2 d (crossEv (braid A d.dual) R))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.ev G).symm))) (spfN2 d (srcEv d.evDual R') ≫ spfN2 d (crossEv (braid d.dual A) R') ≫ T) ≪≫ α_ _ _ _)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  have ha : CastConj (tlWhisk A (tlWhisk d.dual (whiskerLeftIso (assocInv d.dual A R) (whiskerRightIso (blockInterchange d.ev G) (lunit R'))).symm)).hom
      (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.ev G).symm)).hom :=
    (rcL_castConj_tlWhisk_tlComp₂₂ A (CastConj.refl _)).trans
      (CastConj.tlWhisk_congr A (rcL_castConj_tlWhisk_tlComp₂₂ d.dual (rcL_castConj_sinkBottomPast_inv d.ev G)))
  have hb : CastConj ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv d.dual A R)) ◁ ((spfAtomF d G).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ lunit R'))))
      (tlWhisk A (tlWhisk d.dual (whiskerLeftIso (assocInv d.dual A R) (whiskerRightIso (blockInterchange d.ev G) (lunit R'))).symm)).hom := by
    rw [tlWhisk_symm, tlWhisk_symm]
    have h1 := rcL_castConj_tlWhisk_whisker_inv d.dual (assocInv d.dual A R) (blockInterchange d.ev G) (lunit R')
    have h2 := CastConj.tlWhisk_congr A (σ := (whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv d.dual A R) (whiskerRightIso (tlWhisk d.dual (blockInterchange d.ev G)) (𝟙 d.dual ⊗ₘ lunit R'))).symm)
      (e := (tlWhisk d.dual (whiskerLeftIso (assocInv d.dual A R) (whiskerRightIso (blockInterchange d.ev G) (lunit R')))).symm)
      (by simpa only [Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv] using h1)
    have h3 := rcL_castConj_tlWhisk_whisker_inv A (𝟙 d.dual ⊗ₘ assocInv d.dual A R) (tlWhisk d.dual (blockInterchange d.ev G)) (𝟙 d.dual ⊗ₘ lunit R')
    rw [tlWhisk_symm] at h2
    exact (h2.trans (by simpa only [Iso.symm_hom] using h3))
  have hY := ha.trans hb
  unfold spfW3
  exact (((hY.whiskerRight _).whiskerLeft _)).trans (rcL_castConj_merge3 _ _ _ _ _)

theorem spfQ0 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    (d.ev ⊗ₘ 𝟙 R) ≫ (((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ (braid d.dual A ⊗ₘ 𝟙 R')) =
      (d.ev ⊗ₘ 𝟙 R) ≫ ((𝟙 (unitObj B) ⊗ₘ G) ≫ ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]; simp only [Bicategory.Strict.assoc]

theorem spfQ1 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) ≫ (((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ (braid d.dual A ⊗ₘ 𝟙 R')) =
      (braid A d.dual ⊗ₘ 𝟙 R) ≫ (((d.ev ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ G)) ≫ ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]; simp only [Bicategory.Strict.assoc]

set_option maxHeartbeats 1000000 in
/-- the four-event slot's interchanger (inverse) is the two Σ atoms (the braids' interchangers are casts), contexts merged. -/
theorem spf_split (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    CastConj (((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) ◁ ((blockInterchange d.evDual G).inv ▷ (braid d.dual A ⊗ₘ 𝟙 R')) ≫
        eqToHom (spfQ1 d G) ≫ (braid A d.dual ⊗ₘ 𝟙 R) ◁ ((blockInterchange d.ev G).inv ▷ ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')))
      (blockInterchange (pentLZ0 d) G).inv := by
  have h₁ := rcLg1c_castConj_sigma_left_inv (braid A d.dual) (d.ev ≫ d.evDual ≫ braid d.dual A) G
  have hb : IsCast ((α_ (braid A d.dual ⊗ₘ 𝟙 R) (𝟙 (d.dual ⊗ A) ⊗ₘ G) ((d.ev ≫ d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')).inv ≫
      (blockInterchange (braid A d.dual) G).inv ▷ ((d.ev ≫ d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')) :=
    IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (IsCastIso.inv (by kit_closure)) _)
  have h₁' := h₁.trans (CastConj.comp_right (CastConj.refl _) hb)
  have h₂ := rcLg1c_castConj_sigma_left_inv d.ev (d.evDual ≫ braid d.dual A) G
  have h₃ := rcLg1c_castConj_sigma_left_inv d.evDual (braid d.dual A) G
  have hA : IsCast ((d.evDual ⊗ₘ 𝟙 R) ◁ (blockInterchange (braid d.dual A) G).inv) :=
    IsCast.whiskerLeft _ (IsCastIso.inv (by kit_closure))
  have h₃' := h₃.trans (CastConj.comp_left hA (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.refl _)))
  have h₂' := h₂.trans (rcL_castConj_comp_glue (spfQ0 d G) (h₃'.whiskerLeft (d.ev ⊗ₘ 𝟙 R)) (CastConj.refl _))
  have h := h₁'.trans (h₂'.whiskerLeft (braid A d.dual ⊗ₘ 𝟙 R))
  refine h.trans ?_
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.comp (CastConj.whiskerLeft_whiskerLeft _ _ _) ?_
  exact (CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.eqToHom _)) (CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
    (CastConj.refl _))).trans (CastConj.comp_left (IsCast.eqToHom _) (CastConj.refl _)).symm

/-- the depth-0 split as an iso. -/
def spfSplitIso (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :=
  whiskerLeftIso ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) (whiskerRightIso (blockInterchange d.evDual G).symm (braid d.dual A ⊗ₘ 𝟙 R')) ≪≫
    eqToIso (spfQ1 d G) ≪≫ whiskerLeftIso (braid A d.dual ⊗ₘ 𝟙 R) (whiskerRightIso (blockInterchange d.ev G).symm ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R'))

theorem spf_split' (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') : CastConj (spfSplitIso d G).hom (blockInterchange (pentLZ0 d) G).inv := by
  have h := spf_split d G
  simpa only [spfSplitIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, eqToIso.hom] using h

/-- the seam of the nested split (nests merged). -/
theorem spfQ2 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    spfN2 d ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) ≫ (spfN2 d ((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ spfN2 d (braid d.dual A ⊗ₘ 𝟙 R')) =
      spfN2 d (braid A d.dual ⊗ₘ 𝟙 R) ≫ (spfN2 d ((d.ev ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ G)) ≫ spfN2 d ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]
  simp only [spfN2, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, Bicategory.Strict.id_comp]

set_option maxHeartbeats 1000000 in
/-- the nested slot's interchanger (inverse) is the two nested atoms with merged contexts. -/
theorem spf_hX (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    CastConj ((spfN2 d ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) ◁ ((spfAtomS d G).inv ▷ spfN2 d (braid d.dual A ⊗ₘ 𝟙 R')) ≫
        eqToHom (spfQ2 d G) ≫ (spfN2 d (braid A d.dual ⊗ₘ 𝟙 R)) ◁ ((spfAtomF d G).inv ▷ spfN2 d ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')))
      (tlWhisk A (tlWhisk d.dual (blockInterchange (pentLZ0 d) G))).inv := by
  have h₁ := CastConj.tlWhisk_congr d.dual (σ := spfSplitIso d G) (e := (blockInterchange (pentLZ0 d) G).symm) (spf_split' d G)
  have h₂ := CastConj.tlWhisk_congr A h₁
  rw [tlWhisk_symm, tlWhisk_symm] at h₂
  simp only [spfSplitIso, tlWhisk_trans, Iso.trans_hom] at h₂
  refine h₂.trans ?_
  have hκ : IsCast (tlWhisk A (tlWhisk d.dual (eqToIso (spfQ1 d G)))).hom := IsCastIso.tlWhisk A (IsCastIso.tlWhisk d.dual (IsCast.eqToHom (spfQ1 d G)))
  refine rcL_castConj_comp_glue (spfQ2 d G) ?p1 (CastConj.comp_left hκ ?p3)
  · have k1 := rcL_castConj_tlWhisk_whisker d.dual ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) (blockInterchange d.evDual G).symm (braid d.dual A ⊗ₘ 𝟙 R')
    have k2 := CastConj.tlWhisk_congr A (σ := whiskerLeftIso (𝟙 d.dual ⊗ₘ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)))
        (whiskerRightIso (tlWhisk d.dual (blockInterchange d.evDual G).symm) (𝟙 d.dual ⊗ₘ (braid d.dual A ⊗ₘ 𝟙 R'))))
      (e := tlWhisk d.dual (whiskerLeftIso ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) (whiskerRightIso (blockInterchange d.evDual G).symm (braid d.dual A ⊗ₘ 𝟙 R'))))
      (by simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using k1)
    have k3 := rcL_castConj_tlWhisk_whisker A (𝟙 d.dual ⊗ₘ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) (tlWhisk d.dual (blockInterchange d.evDual G).symm)
      (𝟙 d.dual ⊗ₘ (braid d.dual A ⊗ₘ 𝟙 R'))
    have := k2.trans k3
    simpa only [tlWhisk_symm, Iso.symm_hom] using this
  · have k1 := rcL_castConj_tlWhisk_whisker d.dual (braid A d.dual ⊗ₘ 𝟙 R) (blockInterchange d.ev G).symm ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R')
    have k2 := CastConj.tlWhisk_congr A (σ := whiskerLeftIso (𝟙 d.dual ⊗ₘ (braid A d.dual ⊗ₘ 𝟙 R))
        (whiskerRightIso (tlWhisk d.dual (blockInterchange d.ev G).symm) (𝟙 d.dual ⊗ₘ ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R'))))
      (e := tlWhisk d.dual (whiskerLeftIso (braid A d.dual ⊗ₘ 𝟙 R) (whiskerRightIso (blockInterchange d.ev G).symm ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R'))))
      (by simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using k1)
    have k3 := rcL_castConj_tlWhisk_whisker A (𝟙 d.dual ⊗ₘ (braid A d.dual ⊗ₘ 𝟙 R)) (tlWhisk d.dual (blockInterchange d.ev G).symm)
      (𝟙 d.dual ⊗ₘ ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R'))
    have := k2.trans k3
    simpa only [tlWhisk_symm, Iso.symm_hom] using this

/-- the context equalities of the slotted side against the opened contexts. -/
theorem spfLS (d : TwoDualizableData A) (R : B) :
    (spfN2 d (crossEv (braid A d.dual) R) ≫ spfN2 d (sinkEv d.ev R)) ≫ spfN2 d (lunitInv R) =
      spfN2 d (assocInv A d.dual R) ≫ spfN2 d ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) := by
  simp only [spfN2, crossEv, sinkEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]
theorem spfQS (d : TwoDualizableData A) {R' W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    spfN2 d (assoc d.dual A R') ≫ spfN2 d (crossEv (braid d.dual A) R') ≫ T = spfN2 d (braid d.dual A ⊗ₘ 𝟙 R') ≫ (spfN2 d (assoc A d.dual R') ≫ T) := by
  simp only [spfN2, crossEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_assocInv_assoc_cancel, assoc_comp_assocInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]
theorem spfLF (d : TwoDualizableData A) (R : B) :
    spfN2 d (crossEv (braid A d.dual) R) ≫ spfN2 d (assocInv d.dual A R) = spfN2 d (assocInv A d.dual R) ≫ spfN2 d (braid A d.dual ⊗ₘ 𝟙 R) := by
  simp only [spfN2, crossEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_assocInv_assoc_cancel, assoc_comp_assocInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]
theorem spfQF (d : TwoDualizableData A) {R' W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    spfN2 d (lunit R') ≫ spfN2 d (srcEv d.evDual R') ≫ spfN2 d (crossEv (braid d.dual A) R') ≫ T =
      spfN2 d ((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (spfN2 d (assoc A d.dual R') ≫ T) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]
  simp only [spfN2, crossEv, srcEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]

set_option maxHeartbeats 2000000 in
/-- the slotted side of the inner square is a cast-conjugate of the Σ-word. -/
theorem spf_hL (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    CastConj (spfW d G T)
      (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((slotPast (pentLZ0 d) G).symm))) T ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G)))) (whiskerRightIso (rcL_conjG1sBOp4 d [A, d.dual] R') T ≪≫ (xlc_reg4 _ _ _ _ _).symm)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCast.comp (IsCast.whiskerRight (isCast_spfOp4 d R') _) (IsCastIso.inv (by kit_closure))))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  have ha : CastConj (tlWhisk A (tlWhisk d.dual (whiskerLeftIso (assocInv A d.dual R) (whiskerRightIso (blockInterchange (pentLZ0 d) G) (assoc A d.dual R'))).symm)).hom
      (tlComp₂₂ A (tlComp₂₂ d.dual (slotPast (pentLZ0 d) G).symm)).hom :=
    (rcL_castConj_tlWhisk_tlComp₂₂ A (CastConj.refl _)).trans
      (CastConj.tlWhisk_congr A (rcL_castConj_tlWhisk_tlComp₂₂ d.dual (rcL_castConj_slotPast_inv (pentLZ0 d) G)))
  have hb : CastConj ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual R)) ◁ ((tlWhisk A (tlWhisk d.dual (blockInterchange (pentLZ0 d) G))).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R'))))
      (tlWhisk A (tlWhisk d.dual (whiskerLeftIso (assocInv A d.dual R) (whiskerRightIso (blockInterchange (pentLZ0 d) G) (assoc A d.dual R'))).symm)).hom := by
    rw [tlWhisk_symm, tlWhisk_symm]
    have h1 := rcL_castConj_tlWhisk_whisker_inv d.dual (assocInv A d.dual R) (blockInterchange (pentLZ0 d) G) (assoc A d.dual R')
    have h2 := CastConj.tlWhisk_congr A (σ := (whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual R) (whiskerRightIso (tlWhisk d.dual (blockInterchange (pentLZ0 d) G)) (𝟙 d.dual ⊗ₘ assoc A d.dual R'))).symm)
      (e := (tlWhisk d.dual (whiskerLeftIso (assocInv A d.dual R) (whiskerRightIso (blockInterchange (pentLZ0 d) G) (assoc A d.dual R')))).symm)
      (by simpa only [Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv] using h1)
    have h3 := rcL_castConj_tlWhisk_whisker_inv A (𝟙 d.dual ⊗ₘ assocInv A d.dual R) (tlWhisk d.dual (blockInterchange (pentLZ0 d) G)) (𝟙 d.dual ⊗ₘ assoc A d.dual R')
    rw [tlWhisk_symm] at h2
    exact (h2.trans (by simpa only [Iso.symm_hom] using h3))
  have hXw := ((spf_hX d G).whiskerRight (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R'))).whiskerLeft (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual R))
  have hY := ((ha.trans hb).trans hXw).whiskerRight T
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp] at hY
  refine hY.trans ?_
  unfold spfW
  refine rcL_castConj_comp_glue (spfSeam d G T) ?hS (CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom _) _)) _) ?hF)
  · refine (rcL_castConj_merge4 _ _ _ _ _ _).trans ?_
    unfold spfW2
    exact CastConj.whiskerLeft_congr (spfLS d R) (CastConj.whiskerRight_congr (CastConj.refl _) (spfQS d T))
  · refine (rcL_castConj_merge4 _ _ _ _ _ _).trans ?_
    unfold spfW3
    exact CastConj.whiskerLeft_congr (spfLF d R) (CastConj.whiskerRight_congr (CastConj.refl _) (spfQF d T))

/-- a transport of `G` past an opened crossing is a cast (whiskered into the word). -/
theorem spf_crossStep_isCast (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {y₁ y₂ z₁ z₂ : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂)
    {X₀ X₁ : B} (u₁ : X₀ ⟶ X₁) (u₂ : X₁ ⟶ A ⊗ (d.dual ⊗ (y₁ ⊗ (y₂ ⊗ R)))) {W : B} (T : A ⊗ (d.dual ⊗ (z₁ ⊗ (z₂ ⊗ R'))) ⟶ W) (hb : IsCastIso (crossPast b G)) :
    IsCast (u₁ ◁ (u₂ ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (crossPast b G).symm)).hom ▷ T ≫ (α_ _ _ _).hom))) :=
  IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.comp (IsCastIso.associator _ _ _).inv
    (IsCast.comp (IsCast.whiskerRight (IsCastIso.tlComp₂₂ A (IsCastIso.tlComp₂₂ d.dual hb.symm)) _) (IsCastIso.associator _ _ _))))

set_option maxHeartbeats 2000000 in
/-- the opened side of the inner square is a cast-conjugate of the Σ-word. -/
theorem spf_hR (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    CastConj (spfW d G T)
      ((whiskerRightIso (rcL_conjG1sBOp4 d [A, d.dual] R) _ ≪≫ (xlc_reg4 _ _ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((crossPast (braid d.dual A) G).symm))) T ≪≫ α_ _ _ _))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((srcBottomPast d.evDual G).symm))) _ ≪≫ α_ _ _ _)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.ev G).symm))) _ ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((crossPast (braid A d.dual) G).symm))) _ ≪≫ α_ _ _ _)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.comp_left (IsCast.comp (IsCast.whiskerRight (isCast_spfOp4 d R) _) (IsCastIso.inv (by kit_closure))) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (spf_crossStep_isCast d G (braid d.dual A) _ _ T (by unfold crossPast; kit_closure))) ?_
  unfold spfW
  refine rcL_castConj_comp_glue (spfSeam d G T) (spf_h2 d G T) (CastConj.comp_right (spf_h3 d G T) ?_)
  exact IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight (IsCastIso.tlComp₂₂ A (IsCastIso.tlComp₂₂ d.dual
    (IsCastIso.symm (by unfold crossPast; kit_closure)))) _) (IsCastIso.associator _ _ _))

set_option maxHeartbeats 2000000 in
/-- **The inner square of the bare four-event slot pass** (window-relative). -/
theorem rcL_slotPassFour_inner (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ R'))) ⟶ W) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((slotPast (pentLZ0 d) G).symm))) T ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ G)))) (whiskerRightIso (rcL_conjG1sBOp4 d [A, d.dual] R') T ≪≫ (xlc_reg4 _ _ _ _ _).symm) =
      (whiskerRightIso (rcL_conjG1sBOp4 d [A, d.dual] R) _ ≪≫ (xlc_reg4 _ _ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((crossPast (braid d.dual A) G).symm))) T ≪≫ α_ _ _ _))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((srcBottomPast d.evDual G).symm))) _ ≪≫ α_ _ _ _)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.ev G).symm))) _ ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((crossPast (braid A d.dual) G).symm))) _ ≪≫ α_ _ _ _) := by
  apply Iso.ext
  exact CastConj.square_of_castConj (W := spfW d G T) (spf_hL d G T) (spf_hR d G T)

set_option maxHeartbeats 1000000 in
/-- the landed transport cells of `N` past the crossings are the generic `crossPast` cells (two casts). -/
theorem rcL_aux9_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux9 d M N P = crossPast (braid d.dual A) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux9; kit_closure
  · unfold crossPast; kit_closure

set_option maxHeartbeats 1000000 in
theorem rcL_aux11_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux11 d M N P = crossPast (braid A d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux11; kit_closure
  · unfold crossPast; kit_closure


set_option maxHeartbeats 1000000 in
theorem rcL_aux10_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux10 d M N P = crossPast (braid d.dual A) (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux10; kit_closure
  · unfold crossPast; kit_closure

set_option maxHeartbeats 1000000 in
theorem rcL_aux12_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux12 d M N P = crossPast (braid A d.dual) (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux12; kit_closure
  · unfold crossPast; kit_closure

set_option maxHeartbeats 1000000 in
/-- Sq_17 from the inner square. -/
theorem rcL_conjG1sBSq_17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sBStep17 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sBOpen_17 d M N P =
      rcL_conjG1sBOpen_16 d M N P ≪≫ rcL_g1sBOpRStepNE1 d M N P ≪≫ rcL_g1sBOpRStepNE2 d M N P ≪≫ rcL_g1sBOpRStepNE3 d M N P ≪≫ rcL_g1sBOpRStepNE4 d M N P := by
  unfold g1sBStep17 rcL_conjG1sBOpen_17 rcL_conjG1sBOpen_16 rcL_g1sBOpRStepNE1 rcL_g1sBOpRStepNE2 rcL_g1sBOpRStepNE3 rcL_g1sBOpRStepNE4
  rw [rcL_aux9_eq_crossPast, rcL_aux11_eq_crossPast]
  exact xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (rcL_slotPassFour_inner d _ _))))))))

set_option maxHeartbeats 1000000 in
/-- Sq_18 from the inner square. -/
theorem rcL_conjG1sBSq_18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sBStep18 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sBOpen_18 d M N P =
      rcL_conjG1sBOpen_17 d M N P ≪≫ rcL_g1sBOpRStepNE5 d M N P ≪≫ rcL_g1sBOpRStepNE6 d M N P ≪≫ rcL_g1sBOpRStepNE7 d M N P ≪≫ rcL_g1sBOpRStepNE8 d M N P := by
  unfold g1sBStep18 rcL_conjG1sBOpen_18 rcL_conjG1sBOpen_17 rcL_g1sBOpRStepNE5 rcL_g1sBOpRStepNE6 rcL_g1sBOpRStepNE7 rcL_g1sBOpRStepNE8
  rw [rcL_aux10_eq_crossPast, rcL_aux12_eq_crossPast]
  exact xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (xlc_wl_sq4R _ (rcL_slotPassFour_inner d _ _)))))))))

end

end TwoDualizableData

end Cattrace
