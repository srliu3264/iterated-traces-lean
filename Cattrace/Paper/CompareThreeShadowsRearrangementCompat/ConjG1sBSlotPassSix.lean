import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSlotPassFour
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnACasts
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBOpens1
import Cattrace.Paper.ThreeFoldTwistingGamma1Slot.StageB1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools

/-!
# The slot-pass square of the conjugated six-event slot: `rcL_conjG1sBSq_3` (RESIDUES, SCOPE_CONJ.md §5)

`Eb` (a source below the pair) passes the conjugated slot `Zt = b4 ≫ pentLZ0 d ≫ b5` under the nest `[A]`. Route (i) as in
ConjG1sBSlotPassFour: the inner square `rcL_slotPassSix_inner` (generic in the passing event `G` and the tail `T`) by
`CastConj.square_of_castConj` with the Σ-word `spsW` (the two interchanger atoms `blockInterchange d.evDual G`, `blockInterchange d.ev G`
under `tlWhisk A`, merged contexts, one seam cast). Slotted side: `slotPast` → κ⁻ ∘ Σ ∘ κ; the conjugated slot's interchanger split by
`rcLg1c_castConj_sigma_left_inv` twice (b4 | pentLZ0 ≫ b5, pentLZ0 | b5; the braids' interchangers casts), its core being the landed
`spf_split` (ConjG1sBSlotPassFour); the nest pushed through. Opened side: the six passes (four crossing transports casts, the source and
sink passes their atoms). `Sq_3` follows by `xlc_wl_sq6R` under the word tower, the landed `Word.transport` cells being `crossPast` cells.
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

/-- A square whose opened side is a chain of six cells, under one more left whisker. -/
theorem xlc_wl_sq6R {a b c : B} (u : a ⟶ b) {f g f' g₁ g₂ g₃ g₄ g₅ g' : b ⟶ c} {X : f ≅ g} {FB : g ≅ g'} {FA : f ≅ f'} {Y₁ : f' ≅ g₁} {Y₂ : g₁ ≅ g₂}
    {Y₃ : g₂ ≅ g₃} {Y₄ : g₃ ≅ g₄} {Y₅ : g₄ ≅ g₅} {Y₆ : g₅ ≅ g'} (h : X ≪≫ FB = FA ≪≫ Y₁ ≪≫ Y₂ ≪≫ Y₃ ≪≫ Y₄ ≪≫ Y₅ ≪≫ Y₆) :
    whiskerLeftIso u X ≪≫ whiskerLeftIso u FB = whiskerLeftIso u FA ≪≫ whiskerLeftIso u Y₁ ≪≫ whiskerLeftIso u Y₂ ≪≫ whiskerLeftIso u Y₃ ≪≫
      whiskerLeftIso u Y₄ ≪≫ whiskerLeftIso u Y₅ ≪≫ whiskerLeftIso u Y₆ := by
  have h' := congrArg Iso.hom h; simp only [Iso.trans_hom] at h'
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, ← Bicategory.whiskerLeft_comp, h']

/-- the one-letter nest of the slot `[A]`. -/
abbrev spsN (d : TwoDualizableData A) {X Y : B} (f : X ⟶ Y) : A ⊗ X ⟶ A ⊗ Y := 𝟙 A ⊗ₘ f

/-- the conjugated slot's 1-cell. -/
abbrev spsZt (d : TwoDualizableData A) : d.dual ⊗ A ⟶ d.dual ⊗ A := braid d.dual A ≫ pentLZ0 d ≫ braid A d.dual

/-- the Σ atoms of the six-event slot pass, nested under `[A]`. -/
abbrev spsAtomS (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') := tlWhisk A (blockInterchange d.evDual G)
abbrev spsAtomF (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') := tlWhisk A (blockInterchange d.ev G)

/-- the merged Σ-word of the source pass (opened step E8). -/
def spsW2 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :=
  (((spsN d (crossEv (braid d.dual A) R) ≫ spsN d (crossEv (braid A d.dual) R)) ≫ spsN d (sinkEv d.ev R)) ≫ spsN d (lunitInv R)) ◁
    ((spsAtomS d G).inv ▷ (spsN d (assoc d.dual A R') ≫ (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T))))

/-- the merged Σ-word of the sink pass (opened step Ex). -/
def spsW3 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :=
  ((spsN d (crossEv (braid d.dual A) R) ≫ spsN d (crossEv (braid A d.dual) R)) ≫ spsN d (assocInv d.dual A R)) ◁
    ((spsAtomF d G).inv ▷ (spsN d (lunit R') ≫ (spsN d (srcEv d.evDual R') ≫ (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T)))))

theorem spsSeam (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    (((spsN d (crossEv (braid d.dual A) R) ≫ spsN d (crossEv (braid A d.dual) R)) ≫ spsN d (sinkEv d.ev R)) ≫ spsN d (lunitInv R)) ≫
        (spsN d ((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ (spsN d (assoc d.dual A R') ≫ (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T)))) =
      ((spsN d (crossEv (braid d.dual A) R) ≫ spsN d (crossEv (braid A d.dual) R)) ≫ spsN d (assocInv d.dual A R)) ≫
        (spsN d ((d.ev ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ G)) ≫ (spsN d (lunit R') ≫ (spsN d (srcEv d.evDual R') ≫ (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T))))) := by
  simp only [spsN, crossEv, sinkEv, srcEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]

def spsW (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) := spsW2 d G T ≫ eqToHom (spsSeam d G T) ≫ spsW3 d G T

set_option maxHeartbeats 1000000 in
theorem isCast_spsOp6 (d : TwoDualizableData A) (R : B) : IsCastIso (rcL_conjG1sBOp6 d [A] R) := by
  unfold rcL_conjG1sBOp6 rcL_nestSplit₆ rcL_nestSplit₄'; kit_closure

/-- a right whisker merged into the right context. -/
theorem rcL_castConj_mergeR {X Y Z Z' Z'' : B} (L : X ⟶ Y) {s t : Y ⟶ Z} (θ : s ⟶ t) (Q : Z ⟶ Z') (v : Z' ⟶ Z'') :
    CastConj (L ◁ (θ ▷ (Q ≫ v))) ((L ◁ (θ ▷ Q)) ▷ v) :=
  (rcL_castConj_whisker_assoc L (θ ▷ Q) v).trans ((rcL_castConj_whiskerRight_whiskerRight θ Q v).whiskerLeft L)

/-- a crossing-pass cell is a cast (window-relative, one nest letter). -/
theorem sps_crossCell_isCast (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {y₁ y₂ z₁ z₂ : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂)
    {W : B} (T : A ⊗ (z₁ ⊗ (z₂ ⊗ R')) ⟶ W) (hb : IsCastIso (crossPast b G)) :
    IsCast ((α_ (𝟙 A ⊗ₘ crossEv b R) (𝟙 A ⊗ₘ nestG z₁ z₂ G) T).inv ≫ (tlComp₂₂ A (crossPast b G).symm).hom ▷ T ≫ (α_ _ _ _).hom) :=
  IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight (IsCastIso.tlComp₂₂ A hb.symm) _) (IsCastIso.associator _ _ _))

set_option maxHeartbeats 1000000 in
/-- the source pass (depth 3) is a cast-conjugate of its merged Σ-word. -/
theorem sps_h2 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    CastConj (spsW2 d G T)
      (whiskerLeftIso (spsN d (crossEv (braid d.dual A) R)) (whiskerLeftIso (spsN d (crossEv (braid A d.dual) R)) (whiskerLeftIso (spsN d (sinkEv d.ev R))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((srcBottomPast d.evDual G).symm)) (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T)) ≪≫ α_ _ _ _)))).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.merge_θ (CastConj.merge_θ ?_)
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  have ha : CastConj (tlWhisk A (whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange d.evDual G) (assoc d.dual A R'))).symm).hom
      (tlComp₂₂ A (srcBottomPast d.evDual G).symm).hom := rcL_castConj_tlWhisk_tlComp₂₂ A (rcL_castConj_srcBottomPast_inv d.evDual G)
  have hb : CastConj ((𝟙 A ⊗ₘ lunitInv R) ◁ ((spsAtomS d G).inv ▷ (𝟙 A ⊗ₘ assoc d.dual A R')))
      (tlWhisk A (whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange d.evDual G) (assoc d.dual A R'))).symm).hom := by
    rw [tlWhisk_symm]; exact rcL_castConj_tlWhisk_whisker_inv A (lunitInv R) (blockInterchange d.evDual G) (assoc d.dual A R')
  have hY := ha.trans hb
  unfold spsW2
  exact (((hY.whiskerRight _).whiskerLeft _)).trans (rcL_castConj_merge3 _ _ _ _ _)

set_option maxHeartbeats 1000000 in
/-- the sink pass (depth 2). -/
theorem sps_h3 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    CastConj (spsW3 d G T)
      (whiskerLeftIso (spsN d (crossEv (braid d.dual A) R)) (whiskerLeftIso (spsN d (crossEv (braid A d.dual) R))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((sinkBottomPast d.ev G).symm)) (spsN d (srcEv d.evDual R') ≫ (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T))) ≪≫ α_ _ _ _))).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.merge_θ ?_
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  have ha : CastConj (tlWhisk A (whiskerLeftIso (assocInv d.dual A R) (whiskerRightIso (blockInterchange d.ev G) (lunit R'))).symm).hom
      (tlComp₂₂ A (sinkBottomPast d.ev G).symm).hom := rcL_castConj_tlWhisk_tlComp₂₂ A (rcL_castConj_sinkBottomPast_inv d.ev G)
  have hb : CastConj ((𝟙 A ⊗ₘ assocInv d.dual A R) ◁ ((spsAtomF d G).inv ▷ (𝟙 A ⊗ₘ lunit R')))
      (tlWhisk A (whiskerLeftIso (assocInv d.dual A R) (whiskerRightIso (blockInterchange d.ev G) (lunit R'))).symm).hom := by
    rw [tlWhisk_symm]; exact rcL_castConj_tlWhisk_whisker_inv A (assocInv d.dual A R) (blockInterchange d.ev G) (lunit R')
  have hY := ha.trans hb
  unfold spsW3
  exact (((hY.whiskerRight _).whiskerLeft _)).trans (rcL_castConj_merge3 _ _ _ _ _)

set_option maxHeartbeats 2000000 in
/-- the opened side of the six-event inner square. -/
theorem sps_hR (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    CastConj (spsW d G T)
      ((whiskerRightIso (rcL_conjG1sBOp6 d [A] R) _ ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid A d.dual) G).symm)) T ≪≫ α_ _ _ _))))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid d.dual A) G).symm)) _ ≪≫ α_ _ _ _)))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((srcBottomPast d.evDual G).symm)) _ ≪≫ α_ _ _ _))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((sinkBottomPast d.ev G).symm)) _ ≪≫ α_ _ _ _)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid A d.dual) G).symm)) _ ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid d.dual A) G).symm)) _ ≪≫ α_ _ _ _)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.comp_left (IsCast.comp (IsCast.whiskerRight (isCast_spsOp6 d R) _) (IsCastIso.inv (by kit_closure))) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _
    (sps_crossCell_isCast d G (braid A d.dual) T (by unfold crossPast; kit_closure))))))) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _
    (sps_crossCell_isCast d G (braid d.dual A) _ (by unfold crossPast; kit_closure)))))) ?_
  unfold spsW
  refine rcL_castConj_comp_glue (spsSeam d G T) (sps_h2 d G T) (CastConj.comp_right (sps_h3 d G T) ?_)
  exact IsCast.comp (IsCast.whiskerLeft _ (sps_crossCell_isCast d G (braid A d.dual) _ (by unfold crossPast; kit_closure)))
    (sps_crossCell_isCast d G (braid d.dual A) _ (by unfold crossPast; kit_closure))


theorem spsQ6' (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R)) ≫ (((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) =
      (braid A d.dual ⊗ₘ 𝟙 R) ≫ (((d.ev ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ G)) ≫ (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]; simp only [Bicategory.Strict.assoc]

theorem spsQ6 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    ((braid d.dual A ⊗ₘ 𝟙 R) ≫ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) ≫ (((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) =
      ((braid d.dual A ⊗ₘ 𝟙 R) ≫ (braid A d.dual ⊗ₘ 𝟙 R)) ≫ (((d.ev ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ G)) ≫ (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]; simp only [Bicategory.Strict.assoc]

set_option maxHeartbeats 1000000 in
/-- the conjugated slot's interchanger (inverse) is the two Σ atoms, contexts merged. -/
theorem sps_split (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    CastConj (((braid d.dual A ⊗ₘ 𝟙 R) ≫ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) ◁ ((blockInterchange d.evDual G).inv ▷ ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) ≫ eqToHom (spsQ6 d G) ≫
        ((braid d.dual A ⊗ₘ 𝟙 R) ≫ (braid A d.dual ⊗ₘ 𝟙 R)) ◁ ((blockInterchange d.ev G).inv ▷ (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))))
      (blockInterchange (spsZt d) G).inv := by
  have h₁ := rcLg1c_castConj_sigma_left_inv (braid d.dual A) (pentLZ0 d ≫ braid A d.dual) G
  have hb : IsCast ((α_ (braid d.dual A ⊗ₘ 𝟙 R) (𝟙 (A ⊗ d.dual) ⊗ₘ G) ((pentLZ0 d ≫ braid A d.dual) ⊗ₘ 𝟙 R')).inv ≫
      (blockInterchange (braid d.dual A) G).inv ▷ ((pentLZ0 d ≫ braid A d.dual) ⊗ₘ 𝟙 R')) :=
    IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (IsCastIso.inv (by kit_closure)) _)
  have h₁' := h₁.trans (CastConj.comp_right (CastConj.refl _) hb)
  have h₂ := rcLg1c_castConj_sigma_left_inv (pentLZ0 d) (braid A d.dual) G
  have hA : IsCast ((pentLZ0 d ⊗ₘ 𝟙 R) ◁ (blockInterchange (braid A d.dual) G).inv) := IsCast.whiskerLeft _ (IsCastIso.inv (by kit_closure))
  have h₂' := h₂.trans (CastConj.comp_left hA (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.refl _)))
  have h₃ := (spf_split d G).whiskerRight (braid A d.dual ⊗ₘ 𝟙 R')
  simp only [Bicategory.comp_whiskerRight] at h₃
  have h₃' := h₃.trans (rcL_castConj_comp_glue (spsQ6' d G) (rcL_castConj_mergeR _ _ _ _)
    (CastConj.comp_left (IsCast.whiskerRight (IsCast.eqToHom _) _) (rcL_castConj_mergeR _ _ _ _)))
  refine (h₁'.trans ((h₂'.trans h₃').whiskerLeft _)).trans ?_
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  exact rcL_castConj_comp_glue (spsQ6 d G) (CastConj.whiskerLeft_whiskerLeft _ _ _)
    (CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.eqToHom _)) (CastConj.whiskerLeft_whiskerLeft _ _ _))

def spsSplitIso (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :=
  whiskerLeftIso ((braid d.dual A ⊗ₘ 𝟙 R) ≫ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) (whiskerRightIso (blockInterchange d.evDual G).symm ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) ≪≫ eqToIso (spsQ6 d G) ≪≫
    whiskerLeftIso ((braid d.dual A ⊗ₘ 𝟙 R) ≫ (braid A d.dual ⊗ₘ 𝟙 R)) (whiskerRightIso (blockInterchange d.ev G).symm (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R')))

theorem sps_split' (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') : CastConj (spsSplitIso d G).hom (blockInterchange (spsZt d) G).inv := by
  simpa only [spsSplitIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, eqToIso.hom] using sps_split d G

theorem spsQ7 (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    spsN d ((braid d.dual A ⊗ₘ 𝟙 R) ≫ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) ≫ (spsN d ((𝟙 (unitObj B) ⊗ₘ G) ≫ (d.evDual ⊗ₘ 𝟙 R')) ≫ spsN d ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) =
      spsN d ((braid d.dual A ⊗ₘ 𝟙 R) ≫ (braid A d.dual ⊗ₘ 𝟙 R)) ≫ (spsN d ((d.ev ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ G)) ≫ spsN d (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]
  simp only [spsN, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, Bicategory.Strict.id_comp]

set_option maxHeartbeats 1000000 in
theorem sps_hX (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    CastConj (spsN d ((braid d.dual A ⊗ₘ 𝟙 R) ≫ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) ◁ ((spsAtomS d G).inv ▷ spsN d ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))) ≫ eqToHom (spsQ7 d G) ≫
        spsN d ((braid d.dual A ⊗ₘ 𝟙 R) ≫ (braid A d.dual ⊗ₘ 𝟙 R)) ◁ ((spsAtomF d G).inv ▷ spsN d (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))))
      (tlWhisk A (blockInterchange (spsZt d) G)).inv := by
  have h₁ := CastConj.tlWhisk_congr A (σ := spsSplitIso d G) (e := (blockInterchange (spsZt d) G).symm) (sps_split' d G)
  rw [tlWhisk_symm] at h₁
  simp only [spsSplitIso, tlWhisk_trans, Iso.trans_hom] at h₁
  refine h₁.trans ?_
  have hκ : IsCast (tlWhisk A (eqToIso (spsQ6 d G))).hom := IsCastIso.tlWhisk A (IsCast.eqToHom (spsQ6 d G))
  refine rcL_castConj_comp_glue (spsQ7 d G) ?p1 (CastConj.comp_left hκ ?p3)
  · have k := rcL_castConj_tlWhisk_whisker A ((braid d.dual A ⊗ₘ 𝟙 R) ≫ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) (blockInterchange d.evDual G).symm ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))
    simpa only [tlWhisk_symm, Iso.symm_hom] using k
  · have k := rcL_castConj_tlWhisk_whisker A ((braid d.dual A ⊗ₘ 𝟙 R) ≫ (braid A d.dual ⊗ₘ 𝟙 R)) (blockInterchange d.ev G).symm (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R'))
    simpa only [tlWhisk_symm, Iso.symm_hom] using k

theorem spsLS (d : TwoDualizableData A) (R : B) :
    (((spsN d (crossEv (braid d.dual A) R) ≫ spsN d (crossEv (braid A d.dual) R)) ≫ spsN d (sinkEv d.ev R)) ≫ spsN d (lunitInv R)) =
      spsN d (assocInv d.dual A R) ≫ spsN d ((braid d.dual A ⊗ₘ 𝟙 R) ≫ ((braid A d.dual ⊗ₘ 𝟙 R) ≫ (d.ev ⊗ₘ 𝟙 R))) := by
  simp only [spsN, crossEv, sinkEv, srcEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]
theorem spsQS (d : TwoDualizableData A) {R' W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    spsN d (assoc d.dual A R') ≫ (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T)) =
      spsN d ((braid d.dual A ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R')) ≫ (spsN d (assoc d.dual A R') ≫ T) := by
  simp only [spsN, crossEv, sinkEv, srcEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]
theorem spsLF (d : TwoDualizableData A) (R : B) :
    ((spsN d (crossEv (braid d.dual A) R) ≫ spsN d (crossEv (braid A d.dual) R)) ≫ spsN d (assocInv d.dual A R)) =
      spsN d (assocInv d.dual A R) ≫ spsN d ((braid d.dual A ⊗ₘ 𝟙 R) ≫ (braid A d.dual ⊗ₘ 𝟙 R)) := by
  simp only [spsN, crossEv, sinkEv, srcEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]
theorem spsQF (d : TwoDualizableData A) {R' W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    spsN d (lunit R') ≫ (spsN d (srcEv d.evDual R') ≫ (spsN d (crossEv (braid d.dual A) R') ≫ (spsN d (crossEv (braid A d.dual) R') ≫ T))) =
      spsN d (((d.evDual ≫ braid d.dual A) ⊗ₘ 𝟙 R') ≫ (braid A d.dual ⊗ₘ 𝟙 R')) ≫ (spsN d (assoc d.dual A R') ≫ T) := by
  rw [← tensorHom_id_comp_tensorHom d.evDual (braid d.dual A) (𝟙 R')]
  simp only [spsN, crossEv, sinkEv, srcEv, tensorHom_comp_id_tensorHom, rcL_tensorHom_comp_id_tensorHom_assoc', Bicategory.Strict.assoc, rcL_assoc_assocInv_cancel,
    rcL_lunit_lunitInv_cancel, rcL_assocInv_assoc_cancel, rcL_lunitInv_lunit_cancel, assoc_comp_assocInv, lunit_comp_lunitInv, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]

set_option maxHeartbeats 2000000 in
/-- the slotted side of the six-event inner square. -/
theorem sps_hL (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    CastConj (spsW d G T)
      (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((slotPast (spsZt d) G).symm)) T ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G))) (whiskerRightIso (rcL_conjG1sBOp6 d [A] R') T ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCast.comp (IsCast.whiskerRight (isCast_spsOp6 d R') _) (IsCastIso.inv (by kit_closure))))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  have ha : CastConj (tlWhisk A (whiskerLeftIso (assocInv d.dual A R) (whiskerRightIso (blockInterchange (spsZt d) G) (assoc d.dual A R'))).symm).hom
      (tlComp₂₂ A (slotPast (spsZt d) G).symm).hom := rcL_castConj_tlWhisk_tlComp₂₂ A (rcL_castConj_slotPast_inv (spsZt d) G)
  have hb : CastConj ((𝟙 A ⊗ₘ assocInv d.dual A R) ◁ ((tlWhisk A (blockInterchange (spsZt d) G)).inv ▷ (𝟙 A ⊗ₘ assoc d.dual A R')))
      (tlWhisk A (whiskerLeftIso (assocInv d.dual A R) (whiskerRightIso (blockInterchange (spsZt d) G) (assoc d.dual A R'))).symm).hom := by
    rw [tlWhisk_symm]; exact rcL_castConj_tlWhisk_whisker_inv A (assocInv d.dual A R) (blockInterchange (spsZt d) G) (assoc d.dual A R')
  have hXw := ((sps_hX d G).whiskerRight (𝟙 A ⊗ₘ assoc d.dual A R')).whiskerLeft (𝟙 A ⊗ₘ assocInv d.dual A R)
  have hY := ((ha.trans hb).trans hXw).whiskerRight T
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp] at hY
  refine hY.trans ?_
  unfold spsW
  refine rcL_castConj_comp_glue (spsSeam d G T) ?hS (CastConj.comp_left (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom _) _)) _) ?hF)
  · refine (rcL_castConj_merge4 _ _ _ _ _ _).trans ?_
    unfold spsW2
    exact CastConj.whiskerLeft_congr (spsLS d R) (CastConj.whiskerRight_congr (CastConj.refl _) (spsQS d T))
  · refine (rcL_castConj_merge4 _ _ _ _ _ _).trans ?_
    unfold spsW3
    exact CastConj.whiskerLeft_congr (spsLF d R) (CastConj.whiskerRight_congr (CastConj.refl _) (spsQF d T))

set_option maxHeartbeats 2000000 in
/-- **The inner square of the conjugated six-event slot pass** (window-relative, nest `[A]`). -/
theorem rcL_slotPassSix_inner (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') {W : B} (T : A ⊗ (d.dual ⊗ (A ⊗ R')) ⟶ W) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((slotPast (spsZt d) G).symm)) T ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G))) (whiskerRightIso (rcL_conjG1sBOp6 d [A] R') T ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm) =
      (whiskerRightIso (rcL_conjG1sBOp6 d [A] R) _ ≪≫ (xlc_reg6 _ _ _ _ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid A d.dual) G).symm)) T ≪≫ α_ _ _ _))))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid d.dual A) G).symm)) _ ≪≫ α_ _ _ _)))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((srcBottomPast d.evDual G).symm)) _ ≪≫ α_ _ _ _))) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((sinkBottomPast d.ev G).symm)) _ ≪≫ α_ _ _ _)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid A d.dual) G).symm)) _ ≪≫ α_ _ _ _) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A ((crossPast (braid d.dual A) G).symm)) _ ≪≫ α_ _ _ _) := by
  apply Iso.ext
  exact CastConj.square_of_castConj (W := spsW d G T) (sps_hL d G T) (sps_hR d G T)

set_option maxHeartbeats 1000000 in
theorem rcL_aux1_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux1 d M N P = crossPast (braid A d.dual) (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux1; kit_closure
  · unfold crossPast; kit_closure
set_option maxHeartbeats 1000000 in
theorem rcL_aux2_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux2 d M N P = crossPast (braid d.dual A) (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux2; kit_closure
  · unfold crossPast; kit_closure
set_option maxHeartbeats 1000000 in
theorem rcL_aux3_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux3 d M N P = crossPast (braid A d.dual) (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux3; kit_closure
  · unfold crossPast; kit_closure
set_option maxHeartbeats 1000000 in
theorem rcL_aux4_eq_crossPast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcLg1sBOpAux4 d M N P = crossPast (braid d.dual A) (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) := by
  apply IsCastIso.ext
  · unfold rcLg1sBOpAux4; kit_closure
  · unfold crossPast; kit_closure

set_option maxHeartbeats 1000000 in
/-- Sq_3 from the inner square. -/
theorem rcL_conjG1sBSq_3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1sBStep3 d M N P (pentLZ0 d) ≪≫ rcL_conjG1sBOpen_3 d M N P =
      rcL_conjG1sBOpen_2 d M N P ≪≫ rcLg1sBOpStep2 d M N P ≪≫ rcLg1sBOpStep3 d M N P ≪≫ rcLg1sBOpStep4 d M N P ≪≫ rcLg1sBOpStep5 d M N P ≪≫
        rcLg1sBOpStep6 d M N P ≪≫ rcLg1sBOpStep7 d M N P := by
  unfold g1sBStep3 rcL_conjG1sBOpen_3 rcL_conjG1sBOpen_2 rcLg1sBOpStep2 rcLg1sBOpStep3 rcLg1sBOpStep4 rcLg1sBOpStep5 rcLg1sBOpStep6 rcLg1sBOpStep7
  rw [rcL_aux1_eq_crossPast, rcL_aux2_eq_crossPast, rcL_aux3_eq_crossPast, rcL_aux4_eq_crossPast]
  exact xlc_wl_sq6R _ (xlc_wl_sq6R _ (rcL_slotPassSix_inner d _ _))

end

end TwoDualizableData

end Cattrace
