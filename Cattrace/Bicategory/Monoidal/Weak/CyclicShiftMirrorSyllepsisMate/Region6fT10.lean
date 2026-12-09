import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT9
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBpCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, brick KSΘLᵐ (pair 2) — slide_Qᵐ's preparation inverted against `K_Lᵐ`'s opening of `b_{S',Qᵐ} ⊗ R`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT10` (md5 4230820d; generator `gen_region6fT10_mirror.py`). After pair 1 (Region6fT9ᵐ) `Θᵐ_L'`'s
rest reads: slide_Qᵐ's letter slides inverted, slide_Qᵐ's preparation inverted — `(a•_{S',R',S} ⊗ R) ⊙ (hexRTgt S' R' S ⊗ R) ⊙ (a•_{R',S,S'} ⊗ R)` closed to
`b_{S',Qᵐ} ⊗ R` (`Qᵐ = R' ⊗ S`) by `(trWhisk (hexR S' R' S) R)⁻¹`, two fusions and `trWhisk μ_Qᵐ R` — then `K_Lᵐ`'s rest: unit (2) `(a_{R',S,S'} ⊙ a•_{R',S,S'}) ⊗ R`
inserted after `b_{S',Qᵐ} ⊗ R`, cell (5) `tensorRightIso₃₃ (hexR S' R' S) R` opening `(a_{S',R',S} ⊗ R) ⊙ (b_{S',Qᵐ} ⊗ R) ⊙ (a_{R',S,S'} ⊗ R)` (the leading
`a_{S',R',S} ⊗ R` is `K_Lᵐ`'s unit (1), in place since Region6fT7ᵐ), then cells (6), (7). The three cells of the cut are adjacent (no interchange): they equal the
cancellation of `(a_{S',R',S} ⊙ a•_{S',R',S}) ⊗ R` by `whiskerRightEquivCounit (assocUnit S' R' S).symm R` followed by the unfusion of `hexRTgt S' R' S ⊗ R` — no hexagon.

The brick: `μ_Qᵐ = cyclicShiftMirrorSlideZLetter S S' R'` is `unitDressedLetter (assocCounit S' R' S).symm (braid S' (R' ⊗ S)) (assocUnit R' S S').symm` (rfl), so CR's
RIGHT-slot lemma `tensorRightComp₃_trWhisk_unitDressedLetter` (CyclicShiftSyllepsisMate.Region6f3PBpCore; cited, not restated — the slot of the mirror's pair 2 is
`− ⊗ R` where CR's is `R ⊗ −`, so the two chains cite each other's slot lemma) reads `trWhisk μ_Qᵐ R` after the fusions as the two whiskered cancellations;
`map₂Iso_eq_tensorRightIso₃₃` reads `trWhisk (hexR S' R' S) R` as the `₃₃` between fusions; unit (2) cancels the second whiskered cancellation (`Iso.hom_inv_id`);
the right zigzag `whiskerLeftEquiv_assocUnit_assocCounit_right_mirror R S R' S'` turns the first one, under `(a_{S',R',S} ⊗ R) ◁`, into
`whiskerRightEquivCounit (assocUnit S' R' S).symm R ▷ …`, which one interchange moves before the `₃₃⁻¹`; the `₃₃⁻¹ ; ₃₃` pair cancels.

* `cyclicShiftMirrorKSThetaLSlide`, `cyclicShiftMirrorKSThetaLFrame`, `ksThetaLMirror_core : cyclicShiftMirrorKSThetaLSlide = cyclicShiftMirrorKSThetaLFrame`;
* `cyclicShiftMirrorKillThetaLOpenQ` (cells (2), (5)), `cyclicShiftMirrorKillThetaLRest₂` (cells (6), (7)), `killThetaLMirrorRest_split` (coherence);
* `cyclicShiftMirrorThetaLRest₅`, `thetaLMirrorRest₄_eq₅` (coherence); `cyclicShiftMirrorThetaLRest₆`, `thetaLMirrorRest₅_eq₆` (`ksThetaLMirror_core`);
* `cyclicShiftMirrorMiddleHeadΘ₈`, `middleThetaMirror_head₈`; `cyclicShiftMirrorMiddleHeadΘ₉`, `middleThetaMirror_head₉`; `cyclicShiftMirrorMiddleΘ₈`,
  `middleThetaMirror_eq₈ : cyclicShiftMirrorMiddleΘ₇ = cyclicShiftMirrorMiddleΘ₈` — PROVED.

Dictionary of this module: the Θ atoms (`theta_atoms.THETA_SIGMA`) and the SLOT FLIP `tlWhisk R x ↦ trWhisk xᵐ R`, `tensorLeftComp(₃) R … ↦ tensorRightComp(₃) …ᵐ R`,
`whiskerLeftEquivUnit R η ↦ whiskerRightEquivUnit ηᵐ R`, `whiskerLeftEquivCounit R ε ↦ whiskerRightEquivCounit εᵐ R` (unit ↔ counit: `assocUnit S R' S' ↦
(assocCounit S' R' S).symm`), `whiskerLeftEquiv_assocUnit_assocCounit_right ↦ …_right_mirror` (AssocEquivTrianglesMirror), `map₂Iso_eq_tensorLeftIso₃₃ ↦ …RightIso₃₃`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The slide side of brick KSΘLᵐ (pair 2) on the right factor `− ⊗ R`: slide_Qᵐ's preparation inverted (closing `(a•_{S',R',S} ⊗ R) ⊙ (hexRTgt S' R' S ⊗ R) ⊙
(a•_{R',S,S'} ⊗ R)` to `b_{S',Qᵐ} ⊗ R`, `Qᵐ = R' ⊗ S`), `K_Lᵐ`'s unit (2) `(a_{R',S,S'} ⊙ a•_{R',S,S'}) ⊗ R` inserted, `K_Lᵐ`'s cell (5) `R_{S',R',S} ⊗ R` opening
`(a_{S',R',S} ⊗ R) ⊙ (b_{S',Qᵐ} ⊗ R) ⊙ (a_{R',S,S'} ⊗ R)` — the leading `a_{S',R',S} ⊗ R` is `K_Lᵐ`'s unit (1). The mirror of CR's `cyclicShiftKSThetaLSlide`. -/
def cyclicShiftMirrorKSThetaLSlide (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≅
      ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R' S ⊗ₘ 𝟙 R) (cyclicShiftMirrorSlideZPrep S S' R R').symm ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) (whiskerRightEquivCounit (assocUnit R' S S').symm R).symm ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexR S' R' S) R) (assocInv R' S S' ⊗ₘ 𝟙 R) ≪⊗≫
    Iso.refl _

/-- The frame side of brick KSΘLᵐ: the unit `(a_{S',R',S} ⊙ a•_{S',R',S}) ⊗ R` cancelled by `whiskerRightEquivCounit η⁻¹_{S',R',S} R`, the fused letter
`hexRTgt S' R' S ⊗ R` split into its three letters — fusions and units only, no hexagon. -/
def cyclicShiftMirrorKSThetaLFrame (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≅
      ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocUnit S' R' S).symm R) ((hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S) R).symm (assocInv R' S S' ⊗ₘ 𝟙 R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **KSΘLᵐ core.** The slide side equals the frame side: CR's right-slot lemma `tensorRightComp₃_trWhisk_unitDressedLetter` (cited) reads `trWhisk μ_Qᵐ R` as the two
whiskered cancellations, `map₂Iso_eq_tensorRightIso₃₃` reads `trWhisk (hexR S' R' S) R` as the `₃₃` between fusions, unit (2) cancels one of them, the right zigzag
`whiskerLeftEquiv_assocUnit_assocCounit_right_mirror R S R' S'` turns the other into `whiskerRightEquivCounit η⁻¹ R ▷ …`, one interchange, the `₃₃⁻¹ ; ₃₃` pair cancels. -/
theorem ksThetaLMirror_core (R R' S S' : B) : cyclicShiftMirrorKSThetaLSlide R R' S S' = cyclicShiftMirrorKSThetaLFrame R R' S S' := by
  have hT : (assoc S' R' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).inv =
      (α_ _ _ _).inv ≫ (whiskerRightEquivCounit (assocUnit S' R' S).symm R).hom ▷ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    have h := whiskerLeftEquiv_assocUnit_assocCounit_right_mirror R S R' S'
    calc (assoc S' R' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).inv
        = (assoc S' R' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).inv ≫
            ((assoc S' R' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).hom ≫
              (α_ (assoc S' R' S ⊗ₘ 𝟙 R) (assocInv S' R' S ⊗ₘ 𝟙 R) (assoc S' R' S ⊗ₘ 𝟙 R)).inv ≫
              (whiskerRightEquivCounit (assocUnit S' R' S).symm R).hom ▷ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫
            ((λ_ _).hom ≫ (ρ_ _).inv) := by
          rw [h]; simp
      _ = _ := by simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
  unfold cyclicShiftMirrorKSThetaLSlide cyclicShiftMirrorKSThetaLFrame cyclicShiftMirrorSlideZPrep
  have hμ : cyclicShiftMirrorSlideZLetter S S' R' = unitDressedLetter (assocCounit S' R' S).symm (braid S' (R' ⊗ S)) (assocUnit R' S S').symm := rfl
  rw [hμ]
  have hP : (trWhisk (unitDressedLetter (assocCounit S' R' S).symm (braid S' (R' ⊗ S)) (assocUnit R' S S').symm) R).symm ≪≫
      (tensorRightComp (assocInv S' R' S) (hexRSrc S' R' S ≫ assocInv R' S S') R).symm ≪≫
      whiskerLeftIso (assocInv S' R' S ⊗ₘ 𝟙 R) ((tensorRightComp (hexRSrc S' R' S) (assocInv R' S S') R).symm ≪≫
        whiskerRightIso (trWhisk (hexR S' R' S) R) (assocInv R' S S' ⊗ₘ 𝟙 R)) =
      (tensorRightComp₃ (assocInv S' R' S) (assoc S' R' S ≫ braid S' (R' ⊗ S) ≫ assoc R' S S') (assocInv R' S S') R ≪≫
        trWhisk (unitDressedLetter (assocCounit S' R' S).symm (braid S' (R' ⊗ S)) (assocUnit R' S S').symm) R).symm ≪≫
      whiskerLeftIso (assocInv S' R' S ⊗ₘ 𝟙 R) (whiskerRightIso (trWhisk (hexR S' R' S) R) (assocInv R' S S' ⊗ₘ 𝟙 R)) := by
    ext
    simp [tensorRightComp₃]
  rw [hP, tensorRightComp₃_trWhisk_unitDressedLetter, whiskerRightEquivCounit_symm_eq,
    show trWhisk (hexR S' R' S) R = (tensorFun B).map₂Iso (Iso.prod (hexR S' R' S) (Iso.refl (𝟙 R))) from rfl, map₂Iso_eq_tensorRightIso₃₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, tensorRightComp₃, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assoc S' R' S ⊗ₘ 𝟙 R) ◁ ((assocInv S' R' S ⊗ₘ 𝟙 R) ◁ (((tensorRightComp (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S ≫ (𝟙 R' ⊗ₘ braid S' S)) R).inv ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S) R).inv ≫ (tensorRightIso₃₃ (hexR S' R' S) R).inv) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        (assoc S' R' S ⊗ₘ 𝟙 R) ◁ ((assocInv S' R' S ⊗ₘ 𝟙 R) ◁ ((((assoc S' R' S ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid S' (R' ⊗ S)) (assoc R' S S') R).hom) ≫ ((tensorRightComp (assoc S' R' S) (braid S' (R' ⊗ S) ≫ assoc R' S S') R).hom ≫ (tensorRightComp (assoc S' R' S) (braid S' (R' ⊗ S) ≫ assoc R' S S') R).inv) ≫ ((assoc S' R' S ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid S' (R' ⊗ S)) (assoc R' S S') R).inv)) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        ((assoc S' R' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).inv) ▷ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assoc S' R' S ⊗ₘ 𝟙 R) ◁ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocUnit R' S S').symm R).hom ≫ (whiskerRightEquivCounit (assocUnit R' S S').symm R).inv)) ⊗≫
        (tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫ 𝟙 (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) := by
        bicategory
    _ = 𝟙 ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assoc S' R' S ⊗ₘ 𝟙 R) ◁ ((assocInv S' R' S ⊗ₘ 𝟙 R) ◁ (((tensorRightComp (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S ≫ (𝟙 R' ⊗ₘ braid S' S)) R).inv ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S) R).inv ≫ (tensorRightIso₃₃ (hexR S' R' S) R).inv) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        ((assoc S' R' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivUnit (assocCounit S' R' S).symm R).inv) ▷ ((braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫ 𝟙 (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) := by
        simp only [Iso.hom_inv_id, Category.id_comp, whiskerLeft_hom_inv, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R)) ◁ (((tensorRightComp (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S ≫ (𝟙 R' ⊗ₘ braid S' S)) R).inv ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S) R).inv ≫ (tensorRightIso₃₃ (hexR S' R' S) R).inv) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≫ (whiskerRightEquivCounit (assocUnit S' R' S).symm R).hom ▷ (((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        (tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫ 𝟙 (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) := by
        rw [hT]; bicategory
    _ = 𝟙 ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        ((whiskerRightEquivCounit (assocUnit S' R' S).symm R).hom ▷ ((hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≫ 𝟙 (((S' ⊗ R') ⊗ S) ⊗ R) ◁ (((tensorRightComp (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S ≫ (𝟙 R' ⊗ₘ braid S' S)) R).inv ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S) R).inv ≫ (tensorRightIso₃₃ (hexR S' R' S) R).inv) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        (tensorRightIso₃₃ (hexR S' R' S) R).hom ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫ 𝟙 (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocUnit S' R' S).symm R).hom ▷ ((hexRTgt S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        ((tensorRightComp (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S ≫ (𝟙 R' ⊗ₘ braid S' S)) R).inv ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S) R).inv) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫
        ((tensorRightIso₃₃ (hexR S' R' S) R).inv ≫ (tensorRightIso₃₃ (hexR S' R' S) R).hom) ▷ (assocInv R' S S' ⊗ₘ 𝟙 R) ⊗≫ 𝟙 (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

/-- `K_Lᵐ`'s cells (2) and (5) on the letters `(a_{S',R',S} ⊗ R) ⊙ (b_{S',Qᵐ} ⊗ R)`: the unit `(a_{R',S,S'} ⊙ a•_{R',S,S'}) ⊗ R` inserted after, then
`R_{S',R',S} ⊗ R` opens `(a ⊗ R) ⊙ (b_{S',Qᵐ} ⊗ R) ⊙ (a ⊗ R)`. -/
def cyclicShiftMirrorKillThetaLOpenQ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≅ (((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R)) (whiskerRightEquivCounit (assocUnit R' S S').symm R).symm ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexR S' R' S) R) (assocInv R' S S' ⊗ₘ 𝟙 R) ≪⊗≫
    Iso.refl _

/-- `K_Lᵐ`'s cells (6), (7): the four strand-level cancellations and the closing unit. -/
def cyclicShiftMirrorKillThetaLRest₂ (R R' S S' : B) :
    ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ ((((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≅ 𝟙 (((R' ⊗ S) ⊗ S') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (syllepsisHexSStrandsWR R' S S' R) (assocInv R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightEquivCounit (assocUnit R' S S').symm R ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `K_Lᵐ`'s rest is cells (2), (5) on `(a_{S',R',S} ⊗ R) ⊙ (b_{S',Qᵐ} ⊗ R)`, then cells (6), (7) (coherence). -/
theorem killThetaLMirrorRest_split (R R' S S' : B) :
    cyclicShiftMirrorKillThetaLRest R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (cyclicShiftMirrorKillThetaLOpenQ R R' S S') ≪⊗≫
        cyclicShiftMirrorKillThetaLRest₂ R R' S S' ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorKillThetaLRest, cyclicShiftMirrorKillThetaLOpenQ, cyclicShiftMirrorKillThetaLRest₂, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Θᵐ_L'`'s rest with pair 2's cut as ONE cell: slide_Qᵐ's letter slides inverted, `cyclicShiftMirrorKSThetaLSlide`, `K_Lᵐ`'s cells (6), (7). -/
def cyclicShiftMirrorThetaLRest₅ (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorSlideZMid S S' R R').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)))) (whiskerRightIso (cyclicShiftMirrorKSThetaLSlide R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorKillThetaLRest₂ R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorThetaLRest₄ = cyclicShiftMirrorThetaLRest₅` (`killThetaLMirrorRest_split`; coherence — the cut's three cells are adjacent already). -/
theorem thetaLMirrorRest₄_eq₅ (R R' S S' : B) : cyclicShiftMirrorThetaLRest₄ R R' S S' = cyclicShiftMirrorThetaLRest₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaLRest₄ cyclicShiftMirrorThetaLRest₅ cyclicShiftMirrorKSThetaLSlide
  rw [killThetaLMirrorRest_split]
  unfold cyclicShiftMirrorKillThetaLOpenQ
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Θᵐ_L'`'s rest after brick KSΘLᵐ: the frame side `cyclicShiftMirrorKSThetaLFrame` in place of the slide side. -/
def cyclicShiftMirrorThetaLRest₆ (R R' S S' : B) :
    (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) ≫ braid (S' ⊗ (R' ⊗ S)) R ≫ ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) ≫ (assoc S' R' S ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorSlideZMid S S' R R').symm ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)))) (whiskerRightIso (cyclicShiftMirrorKSThetaLFrame R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorKillThetaLRest₂ R R' S S') (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Brick KSΘLᵐ (pair 2) is `ksThetaLMirror_core`: `cyclicShiftMirrorThetaLRest₅ = cyclicShiftMirrorThetaLRest₆`. -/
theorem thetaLMirrorRest₅_eq₆ (R R' S S' : B) : cyclicShiftMirrorThetaLRest₅ R R' S S' = cyclicShiftMirrorThetaLRest₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaLRest₅ cyclicShiftMirrorThetaLRest₆
  rw [ksThetaLMirror_core]

/-- `Xᵐ_Θ`'s head with pair 2's cut as one cell. -/
def cyclicShiftMirrorMiddleHeadΘ₈ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeft R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₅ R R' S S' ≪⊗≫ Iso.refl _

/-- `cyclicShiftMirrorMiddleHeadΘ₇ = cyclicShiftMirrorMiddleHeadΘ₈` (`thetaLMirrorRest₄_eq₅`). -/
theorem middleThetaMirror_head₈ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₇ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₈ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₇ cyclicShiftMirrorMiddleHeadΘ₈
  rw [thetaLMirrorRest₄_eq₅]

/-- `Xᵐ_Θ`'s head after brick KSΘLᵐ. -/
def cyclicShiftMirrorMiddleHeadΘ₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordR R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (cyclicShiftMirrorPBrickPFrame S S' R R').symm) (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaPSideLeft R R' S S') (((𝟙 R ⊗ₘ assocInv S' R' S) ≫ ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaLRest₆ R R' S S' ≪⊗≫ Iso.refl _

/-- `cyclicShiftMirrorMiddleHeadΘ₈ = cyclicShiftMirrorMiddleHeadΘ₉` (`thetaLMirrorRest₅_eq₆`). -/
theorem middleThetaMirror_head₉ (R R' S S' : B) : cyclicShiftMirrorMiddleHeadΘ₈ R R' S S' = cyclicShiftMirrorMiddleHeadΘ₉ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHeadΘ₈ cyclicShiftMirrorMiddleHeadΘ₉
  rw [thetaLMirrorRest₅_eq₆]

/-- `Xᵐ_Θ⁸`: `Xᵐ_Θ⁷` after pair 2 (KSΘLᵐ). -/
def cyclicShiftMirrorMiddleΘ₈ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₂ R R' S S'

/-- `Xᵐ_Θ⁷ = Xᵐ_Θ⁸`. -/
theorem middleThetaMirror_eq₈ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₇ R R' S S' = cyclicShiftMirrorMiddleΘ₈ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₇ cyclicShiftMirrorMiddleΘ₈
  rw [middleThetaMirror_head₈, middleThetaMirror_head₉]

end BraidedMonoidalBicategory
end Cattrace
