import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3e

/-!
# Region 6f₃f₂ of the MIRROR mate identity: the Mᵐ-half, Stage 2, P2.4bᵐ — `KitR²ᵐ`'s closing block split off

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f2` (md5 b02825f3; generator `gen_region6f3f2_mirror.py`). `cyclicShiftMirrorRCoreSuffix`'s cells 3–9
are the un-kill of `(b_{Wᵐ,S} ⊙ b_{S,Wᵐ}) ⊗ S'`: cell 3 inserts `(a_{R,R',S} ⊙ a•_{R,R',S}) ⊗ S'`, cell 4 the strand-level un-kill (six letters), cell 5 closes
`hexRTgt S R R' ⊗ S'` to `hexRSrc S R R' ⊗ S'`, cell 6 closes `hexSTgt R' R S ⊗ S'` to `hexSSrc R' R S ⊗ S'`, cells 7, 8, 9 kill the three unit pairs. The partner block of
`blockBraidHalfLToWordL S S' R R'`'s `tensorRightIso₃₃ (hexR S R R') S'` (GBᵐ) is cells {5, 8, 9} on the letters `(a•_{S,R,R'} ⊗ S') ⊙ (hexRTgt S R R' ⊗ S') ⊙ (a•_{R,R',S} ⊗ S')`:
`cyclicShiftMirrorKitR2CloseCore`. Cell 5 passes cells 6 and 7 (one interchange; disjoint letters), and the thirteen cells regroup as `Aᵐ` (1, 2, 3, 4, 6, 7), the
closing block, `Bᵐ` (10–13).

* `cyclicShiftMirrorKitR2CloseCore`, `cyclicShiftMirrorRCoreSuffixA`, `cyclicShiftMirrorRCoreSuffixB`, `rCoreSuffixMirror_split` (one pinned `whisker_exchange`) — PROVED.

Dictionary of this module: the Λᵐ_R-core cells of Region6f2fᵐ (CS's `S' ⊗ …` letters and kit pieces ↦ `… ⊗ S'` with the kit twins: `whiskerLeftEquivCounit S' ε ↦
whiskerRightEquivCounit εᵐ S'`, `tensorLeftIso₃₃ S' e ↦ tensorRightIso₃₃ eᵐ S'`, `syllepsisHexRStrandsW S' S R' R ↦ syllepsisHexSStrandsWR R R' S S'`); the pinned
interchange transcribes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `KitR²ᵐ`'s closing block: `(tensorRightIso₃₃ (hexR S R R') S')⁻¹` closes the three letters of `hexRTgt S R R' ⊗ S'` to `hexRSrc S R R' ⊗ S'`, then
`η⁻¹_{R,R',S} ⊗ S'` and `ε_{S,R,R'} ⊗ S'` eat its two `a` against the neighbouring `a•`'s — from `(a•_{S,R,R'} ⊗ S') ⊙ (hexRTgt S R R' ⊗ S') ⊙ (a•_{R,R',S} ⊗ S')`
to `b_{S,Wᵐ} ⊗ S'` (cells 5, 8, 9 of `cyclicShiftMirrorRCoreSuffix`). The partner of `blockBraidHalfLToWordL S S' R R'`'s `tensorRightIso₃₃ (hexR S R R') S'` (GBᵐ);
the mirror of CS's `cyclicShiftKitR2CloseCore`. -/
def cyclicShiftMirrorKitR2CloseCore (R R' S S' : B) :
    (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≅ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S R R' ⊗ₘ 𝟙 S') (whiskerRightIso (tensorRightIso₃₃ (hexR S R R') S').symm (assocInv R R' S ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightEquivCounit (assocUnit R R' S).symm S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit S R R') S') (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorRCoreSuffix`'s cells 1, 2, 3, 4, 6, 7 — the two outer units, the inserted unit, the strand-level un-kill, the closing of `hexSTgt R' R S ⊗ S'`, the first
unit kill — with the three letters of `hexRTgt S R R' ⊗ S'` still open. -/
def cyclicShiftMirrorRCoreSuffixA (R R' S S' : B) :
    (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S') ≅ (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (syllepsisHexSStrandsWR R R' S S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexS R R' S) S').symm ((((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorRCoreSuffix`'s cells 10–13. -/
def cyclicShiftMirrorRCoreSuffixB (R R' S S' : B) :
    (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≅ braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit S (R ⊗ R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) (whiskerRightIso (hexS (R ⊗ R') S' S).symm (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    (whiskerRightIso (assocUnit (R ⊗ R') S' S).symm (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (braid ((R ⊗ R') ⊗ S') S) (whiskerRightIso (assocCounit S (R ⊗ R') S') (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMirrorRCoreSuffix` regrouped: `Aᵐ`, the closing block, `Bᵐ` — cell 5 passes cells 6 and 7 (disjoint letters; one pinned interchange). -/
theorem rCoreSuffixMirror_split (R R' S S' : B) :
    cyclicShiftMirrorRCoreSuffix R R' S S' =
      Iso.refl _ ≪⊗≫ cyclicShiftMirrorRCoreSuffixA R R' S S' ≪⊗≫ whiskerLeftIso ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftMirrorKitR2CloseCore R R' S S') (assoc (R ⊗ R') S S')) ≪⊗≫ cyclicShiftMirrorRCoreSuffixB R R' S S' ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorRCoreSuffix, cyclicShiftMirrorRCoreSuffixA, cyclicShiftMirrorRCoreSuffixB, cyclicShiftMirrorKitR2CloseCore, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocUnit R R' (S ⊗ S')).inv ⊗≫
        (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit (assocUnit R R' S).symm S').inv ▷ (assoc (R ⊗ R') S S')) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((syllepsisHexSStrandsWR R R' S S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ≫ (((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S'))) ◁ ((tensorRightIso₃₃ (hexR S R R') S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≫ (((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ (tensorRightIso₃₃ (hexS R R' S) S').inv ⊗≫ ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit (assocUnit R R' S).symm S').hom ▷ ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')))) ▷ (((assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ≫ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (assocUnit R R' S).symm S').hom ▷ (assoc (R ⊗ R') S S')) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (assocCounit S R R') S').hom ▷ ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').hom ▷ ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        (assoc (R ⊗ R') S' S) ◁ ((hexS (R ⊗ R') S' S).inv ▷ (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        (assocUnit (R ⊗ R') S' S).inv ▷ (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
        (braid ((R ⊗ R') ⊗ S') S) ◁ ((assocCounit S (R ⊗ R') S').hom ▷ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        𝟙 (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') := by bicategory
    _ = 𝟙 ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocUnit R R' (S ⊗ S')).inv ⊗≫
        (assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ◁ (assocCounit (R ⊗ R') S S').inv ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit (assocUnit R R' S).symm S').inv ▷ (assoc (R ⊗ R') S S')) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ ((syllepsisHexSStrandsWR R R' S S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ (tensorRightIso₃₃ (hexS R R' S) S').inv ⊗≫ ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit (assocUnit R R' S).symm S').hom ▷ ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')))) ▷ ((((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≫ (((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ≫ (𝟙 (((R ⊗ R') ⊗ S) ⊗ S') ≫ ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')))) ◁ ((tensorRightIso₃₃ (hexR S R R') S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (assocUnit R R' S).symm S').hom ▷ (assoc (R ⊗ R') S S')) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) ◁ ((whiskerRightEquivCounit (assocCounit S R R') S').hom ▷ ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) ◁ ((assocUnit S (R ⊗ R') S').hom ▷ ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        (assoc (R ⊗ R') S' S) ◁ ((hexS (R ⊗ R') S' S).inv ▷ (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        (assocUnit (R ⊗ R') S' S).inv ▷ (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
        (braid ((R ⊗ R') ⊗ S') S) ◁ ((assocCounit S (R ⊗ R') S').hom ▷ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ⊗≫
        𝟙 (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') := by
          rw [whisker_exchange (((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ◁ (tensorRightIso₃₃ (hexS R R' S) S').inv ⊗≫ ((assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') ◁ ((whiskerRightEquivCounit (assocUnit R R' S).symm S').hom ▷ ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S')))) ((tensorRightIso₃₃ (hexR S R R') S').inv ▷ ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'))]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
