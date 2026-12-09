import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3c

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, the R side's splits — slide_Vᵐ's preparation exposed; `K_Rᵐ` split

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT11` (md5 046d9e8a; generator `gen_region6fT11_mirror.py`; the Θᵐ twins of BB's Region6f3cᵐ and
of the `K_Lᵐ` split of Region6fT7ᵐ, on `Xᵐ_Θ`'s tail). Inside `cyclicShiftMirrorThetaSlideVHex` (slide_Vᵐ at strand level; Region6eT12ᵐ) the first four cells —
`(trWhisk μ_Vᵐ R)⁻¹`, two unfusions, `trWhisk (hexS S S' R') R` — prepare the letter `b_{Vᵐ,R'} ⊗ R` (`Vᵐ = S ⊗ S'`) before any strand of `R` slides; only the slide of
`a_{R',S,S'} ⊗ R` is interleaved, and `squarePaste_whiskerRight_trans` (CS's generic, Region6f3c) puts it after. The strand-level kill
`cyclicShiftMirrorKillThetaR : (b_{R',Vᵐ} ⊗ R) ⊙ (b_{Vᵐ,R'} ⊗ R) ≅ 𝟙` (Region6dᵐ) opens its first letter with cells (1), (3), (4) before anything touches
`b_{Vᵐ,R'} ⊗ R`; read backwards (the un-kill of `Xᵐ_Θ`'s tail) that block is the closing of `b_{R',Vᵐ} ⊗ R` — pair 4's cell (PB'Θᵐ) — and the rest's cells (5)⁻¹, (2)⁻¹
the closing of `b_{Vᵐ,R'} ⊗ R` — pair 5's cell (KSΘRᵐ), whose partner is the preparation.

* `cyclicShiftMirrorSlideVPrep`, `cyclicShiftMirrorSlideVHexRest`, `slideVHexMirror_eq_prep` (one generic interchange, coherence);
* `cyclicShiftMirrorKillThetaROpenCore` (cells (1), (3), (4)), `cyclicShiftMirrorKillThetaRRest` ((2), (5), (6), (7)), `killThetaRMirror_split` (two pinned
  `whisker_exchange`s).

Dictionary of this module: the slot swap `R ⊗ − ↔ − ⊗ R` (`tlWhisk R x ↔ trWhisk xᵐ R`, `tensorLeftComp(₃) R … ↔ tensorRightComp(₃) …ᵐ R`, `braidNat (𝟙 R) x ↔
braidNat xᵐ (𝟙 R)`, `braid R X ↔ braid Xᵐ R`), the V-side letters (`V = S' ⊗ S ↦ Vᵐ = S ⊗ S'`, `hexR R' S' S ↦ hexS S S' R'`, …) and the Θ atoms (`theta_atoms.THETA_SIGMA`);
CR's `cyclicShiftKillThetaR`, `cyclicShiftThetaSlideVLetter`, `cyclicShiftThetaSlideVHex` map onto BB's landed definitions verbatim (`theta_check.py`), so the two
moves transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- slide_Vᵐ's letter preparation: `(trWhisk μ_Vᵐ R)⁻¹`, the two unfusions, `trWhisk (hexS S S' R') R` — from `b_{Vᵐ,R'} ⊗ R` to
`(a_{S,S',R'} ⊗ R) ⊙ (hexSTgt S S' R' ⊗ R) ⊙ (a_{R',S,S'} ⊗ R)` (`Vᵐ = S ⊗ S'`). The partner of the un-kill's closing of `b_{Vᵐ,R'} ⊗ R` (pair 5, KSΘRᵐ);
the mirror of CR's `cyclicShiftSlideVPrep`. -/
def cyclicShiftMirrorSlideVPrep (R R' S S' : B) :
    (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≅ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) :=
  (trWhisk (cyclicShiftMirrorThetaSlideVLetter R' S S') R).symm ≪≫
    (tensorRightComp (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S') R).symm ≪≫
    whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R)
      ((tensorRightComp (hexSSrc S S' R') (assoc R' S S') R).symm ≪≫ whiskerRightIso (trWhisk (hexS S S' R') R) (assoc R' S S' ⊗ₘ 𝟙 R))

/-- `cyclicShiftMirrorThetaSlideVHex` after the preparation: the slides of the letters of `hexSTgt S S' R' ⊗ R`, of `a_{R',S,S'} ⊗ R` and `a_{S,S',R'} ⊗ R` across `R`,
the fusions, `(tlWhisk R (hexS S S' R'))⁻¹` and `tlWhisk R μ_Vᵐ` — the same cells as in `cyclicShiftMirrorThetaSlideVHex`. -/
def cyclicShiftMirrorSlideVHexRest (R R' S S' : B) :
    ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ braid (R' ⊗ (S ⊗ S')) R ≅ braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') :=
  squarePaste (braidNat (assoc S S' R') (𝟙 R))
      (squarePaste
          (              (whiskerRightIso (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).symm (braid ((R' ⊗ S) ⊗ S') R) ≪≫
                squarePaste (braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R))
                  (whiskerRightIso (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).symm (braid ((R' ⊗ S) ⊗ S') R) ≪≫
                    squarePaste (braidNat (assocInv S R' S') (𝟙 R)) (braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)) ≪≫
                    whiskerLeftIso (braid (S ⊗ (R' ⊗ S')) R) (tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S'))) ≪≫
                whiskerLeftIso (braid (S ⊗ (S' ⊗ R')) R) (tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')))) ≪≫
              whiskerLeftIso (braid (S ⊗ (S' ⊗ R')) R) (tlWhisk R (hexS S S' R')).symm)
          (braidNat (assoc R' S S') (𝟙 R)) ≪≫
        whiskerLeftIso (braid (S ⊗ (S' ⊗ R')) R) (tensorLeftComp R (hexSSrc S S' R') (assoc R' S S'))) ≪≫
    whiskerLeftIso (braid ((S ⊗ S') ⊗ R') R) (tensorLeftComp R (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S')) ≪≫
    whiskerLeftIso (braid ((S ⊗ S') ⊗ R') R) (tlWhisk R (cyclicShiftMirrorThetaSlideVLetter R' S S'))

set_option maxHeartbeats 1000000 in
/-- slide_Vᵐ's hex form is the preparation (whiskered by the braid) followed by the rest: one interchange of `trWhisk (hexS S S' R') R` with the slide of
`a_{R',S,S'} ⊗ R` (CS's generic `squarePaste_whiskerRight_trans`), then coherence. -/
theorem slideVHexMirror_eq_prep (R R' S S' : B) :
    cyclicShiftMirrorThetaSlideVHex R R' S S' =
      whiskerRightIso (cyclicShiftMirrorSlideVPrep R R' S S') (braid (R' ⊗ (S ⊗ S')) R) ≪≫ cyclicShiftMirrorSlideVHexRest R R' S S' := by
  unfold cyclicShiftMirrorThetaSlideVHex
  rw [squarePaste_whiskerRight_trans]
  ext
  simp only [cyclicShiftMirrorSlideVPrep, cyclicShiftMirrorSlideVHexRest, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory



/-- `K_Rᵐ`'s opening of the letter `b_{R',Vᵐ} ⊗ R` (`Vᵐ = S ⊗ S'`): the unit `(a_{S,S',R'} ⊙ a•_{S,S',R'}) ⊗ R` inserted after, the unit
`(a•_{R',S,S'} ⊙ a_{R',S,S'}) ⊗ R` inserted before, then `R_{R',S,S'} ⊗ R` opens `(a ⊗ R) ⊙ (b_{R',Vᵐ} ⊗ R) ⊙ (a ⊗ R)` (cells (1), (3), (4) of
`cyclicShiftMirrorKillThetaR`; the mirror of CR's `cyclicShiftKillThetaROpenCore`). Inverted, it is the un-kill's closing of `b_{R',Vᵐ} ⊗ R` — pair 4's cell (PB'Θᵐ). -/
def cyclicShiftMirrorKillThetaROpenCore (R R' S S' : B) :
    (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≅ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) (whiskerRightEquivCounit (assocUnit S S' R').symm R).symm ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S S') R).symm ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R' S S' ⊗ₘ 𝟙 R) (whiskerRightIso (tensorRightIso₃₃ (hexR R' S S') R) (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- `K_Rᵐ` after the opening of `b_{R',Vᵐ} ⊗ R`: the unit at the end, `S_{S,S',R'} ⊗ R` opens `b_{Vᵐ,R'} ⊗ R`, the four strand-level cells kill, the unit
closes (cells (2), (5), (6), (7) of `cyclicShiftMirrorKillThetaR`). Inverted, its cells (5)⁻¹, (2)⁻¹ are the un-kill's closing of `b_{Vᵐ,R'} ⊗ R` — pair 5's cell (KSΘRᵐ). -/
def cyclicShiftMirrorKillThetaRRest (R R' S S' : B) :
    ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≅ 𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) (whiskerRightEquivCounit (assocCounit R' S S') R).symm ≪⊗≫
    whiskerLeftIso ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) (whiskerRightIso (tensorRightIso₃₃ (hexS S S' R') R) (assoc R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R' S S' ⊗ₘ 𝟙 R) (whiskerRightIso (syllepsisHexRStrandsWR R' S S' R) (assoc R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R' S S') R ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The split: cell (2) of `cyclicShiftMirrorKillThetaR` (the unit at the end) commutes past cells (3) and (4) (disjoint letters; two pinned `whisker_exchange`s). -/
theorem killThetaRMirror_split (R R' S S' : B) :
    cyclicShiftMirrorKillThetaR R R' S S' =
      whiskerRightIso (cyclicShiftMirrorKillThetaROpenCore R R' S S') (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≪⊗≫ cyclicShiftMirrorKillThetaRRest R R' S S' := by
  ext
  simp only [cyclicShiftMirrorKillThetaR, cyclicShiftMirrorKillThetaROpenCore, cyclicShiftMirrorKillThetaRRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocUnit S S' R').symm R).inv ▷ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        (((𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) ≫ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ◁ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S S') R).inv) ≫ ((whiskerRightEquivCounit (assocCounit R' S S') R).inv ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ▷ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)))) ⊗≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S S') R).hom ▷ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexS S S' R') R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexRStrandsWR R' S S' R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocCounit R' S S') R).hom ⊗≫ 𝟙 (𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) := by
        bicategory
    _ = 𝟙 ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocUnit S S' R').symm R).inv ▷ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        (((whiskerRightEquivCounit (assocCounit R' S S') R).inv ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ▷ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ 𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) ≫ (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ◁ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S S') R).inv)) ⊗≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S S') R).hom ▷ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexS S S' R') R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexRStrandsWR R' S S' R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocCounit R' S S') R).hom ⊗≫ 𝟙 (𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocUnit S S' R').symm R).inv ▷ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        ((whiskerRightEquivCounit (assocCounit R' S S') R).inv ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ▷ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ⊗≫
        (((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ◁ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S S') R).inv) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S S') R).hom ▷ (assocInv S S' R' ⊗ₘ 𝟙 R))) ▷ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)))) ⊗≫
        ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexS S S' R') R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexRStrandsWR R' S S' R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocCounit R' S S') R).hom ⊗≫ 𝟙 (𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) := by
        bicategory
    _ = 𝟙 ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivCounit (assocUnit S S' R').symm R).inv ▷ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ⊗≫
        ((whiskerRightEquivCounit (assocCounit R' S S') R).inv ▷ ((braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ▷ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ⊗≫
        (((assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S S') R).hom ▷ (assocInv S S' R' ⊗ₘ 𝟙 R))) ▷ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ 𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ◁ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S S') R).inv)) ⊗≫
        ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ◁ ((tensorRightIso₃₃ (hexS S S' R') R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv R' S S' ⊗ₘ 𝟙 R) ◁ ((syllepsisHexRStrandsWR R' S S' R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (whiskerRightEquivCounit (assocCounit R' S S') R).hom ⊗≫ 𝟙 (𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R)) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
