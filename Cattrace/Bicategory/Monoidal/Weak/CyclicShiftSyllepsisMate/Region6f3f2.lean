import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3e

/-!
# Region 6f₃f₂: the M-half, Stage 2, P2.4b — `KitR²`'s closing block split off

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'''' GB). `cyclicShiftRCoreSuffix`'s cells 3–9 are the
un-kill of `S' ⊗ (b_{S,W} ⊙ b_{W,S})`: cell 3 inserts `S' ⊗ (a•_{S,R',R} ⊙ a_{S,R',R})`, cell 4 the strand-level un-kill (six letters), cell 5 closes
`S' ⊗ hexSTgt R' R S` to `S' ⊗ hexSSrc R' R S`, cell 6 closes `S' ⊗ hexRTgt S R' R` to `S' ⊗ hexRSrc S R' R`, cells 7, 8, 9 kill the three unit pairs. The partner block
of `blockBraidHalfRToWordR R' R S' S`'s `tensorLeftIso₃₃ S' (hexS R' R S)` (GB) is cells {5, 8, 9} on the letters `(S' ⊗ a_{R',R,S}) ⊙ (S' ⊗ hexSTgt R' R S) ⊙ (S' ⊗ a_{S,R',R})`,
the twin of `cyclicShiftKillLOpenCore` read backwards: `cyclicShiftKitR2CloseCore`. Cell 5 passes cells 6 and 7 (one interchange; disjoint letters), and the
thirteen cells regroup as `A` (1, 2, 3, 4, 6, 7), the closing block, `B` (10–13).

* `cyclicShiftKitR2CloseCore`, `cyclicShiftRCoreSuffixA`, `cyclicShiftRCoreSuffixB`, `rCoreSuffix_split` (one pinned `whisker_exchange`) — PROVED.

Mirror (BB) / Θ-half (CR, pairs 4 and 5 of §7.5.D''Θ: the two kills' closing blocks): the same split.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `KitR²`'s closing block: `(tensorLeftIso₃₃ S' (hexS R' R S))⁻¹` closes the three letters of `S' ⊗ hexSTgt R' R S` to `S' ⊗ hexSSrc R' R S`, then
`S' ⊗ ε_{S,R',R}` and `S' ⊗ η⁻¹_{R',R,S}` eat its two `a•` against the neighbouring `a`'s — from `(S' ⊗ a_{R',R,S}) ⊙ (S' ⊗ hexSTgt R' R S) ⊙ (S' ⊗ a_{S,R',R})`
to `S' ⊗ b_{W,S}` (cells 5, 8, 9 of `cyclicShiftRCoreSuffix`). The partner of `blockBraidHalfRToWordR R' R S' S`'s `tensorLeftIso₃₃ S' (hexS R' R S)` (GB). -/
def cyclicShiftKitR2CloseCore (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 S' ⊗ₘ assoc R' R S) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' R S)).symm (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (whiskerLeftEquivCounit S' (assocCounit S R' R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R' R S).symm) (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftRCoreSuffix`'s cells 1, 2, 3, 4, 6, 7 — the two outer units, the inserted unit, the strand-level un-kill, the closing of `S' ⊗ hexRTgt S R' R`, the first
unit kill — with the three letters of `S' ⊗ hexSTgt R' R S` still open. -/
def cyclicShiftRCoreSuffixA (R R' S S' : B) :
    (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅ (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (syllepsisHexRStrandsW S' S R' R).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR S R' R)).symm (((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftRCoreSuffix`'s cells 10–13: `ε⁻¹_{S',W,S}`, `hexR⁻¹_{S,S',W}`, `ε_{S,S',W}`, `η⁻¹_{S',W,S}`. -/
def cyclicShiftRCoreSuffixB (R R' S S' : B) :
    (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R) ≅ braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (assocCounit S' (R' ⊗ R) S).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R)) (whiskerRightIso (hexR S S' (R' ⊗ R)).symm (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    (whiskerRightIso (assocCounit S S' (R' ⊗ R)) (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (braid S (S' ⊗ (R' ⊗ R))) (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftRCoreSuffix` regrouped: `A`, the closing block, `B` — cell 5 passes cells 6 and 7 (disjoint letters). -/
theorem rCoreSuffix_split (R R' S S' : B) :
    cyclicShiftRCoreSuffix R R' S S' =
      Iso.refl _ ≪⊗≫ cyclicShiftRCoreSuffixA R R' S S' ≪⊗≫ whiskerLeftIso ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (cyclicShiftKitR2CloseCore R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫ cyclicShiftRCoreSuffixB R R' S S' ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftRCoreSuffix, cyclicShiftRCoreSuffixA, cyclicShiftRCoreSuffixB, cyclicShiftKitR2CloseCore, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocCounit (S' ⊗ S) R' R).hom ⊗≫
        (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).inv ▷ (assocInv S' S (R' ⊗ R))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((syllepsisHexRStrandsW S' S R' R).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        ((((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ ((𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)))) ◁ ((tensorLeftIso₃₃ S' (hexS R' R S)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≫ (((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ (tensorLeftIso₃₃ S' (hexR S R' R)).inv ⊗≫ ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom ▷ ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S)))) ▷ (((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom ▷ (assocInv S' S (R' ⊗ R))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) ◁ ((whiskerLeftEquivCounit S' (assocUnit R' R S).symm).hom ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) ◁ ((assocCounit S' (R' ⊗ R) S).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        (assocInv S S' (R' ⊗ R)) ◁ ((hexR S S' (R' ⊗ R)).inv ▷ (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        (assocCounit S S' (R' ⊗ R)).hom ▷ (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
        (braid S (S' ⊗ (R' ⊗ R))) ◁ ((assocUnit S' (R' ⊗ R) S).inv ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        𝟙 (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) := by bicategory
    _ = 𝟙 ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocCounit (S' ⊗ S) R' R).hom ⊗≫
        (assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).inv ▷ (assocInv S' S (R' ⊗ R))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ ((syllepsisHexRStrandsW S' S R' R).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        ((((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ (tensorLeftIso₃₃ S' (hexR S R' R)).inv ⊗≫ ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom ▷ ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S)))) ▷ (((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≫ (((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ≫ (𝟙 (S' ⊗ (S ⊗ (R' ⊗ R))) ≫ ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S)))) ◁ ((tensorLeftIso₃₃ S' (hexS R' R S)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom ▷ (assocInv S' S (R' ⊗ R))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) ◁ ((whiskerLeftEquivCounit S' (assocUnit R' R S).symm).hom ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) ◁ ((assocCounit S' (R' ⊗ R) S).inv ▷ ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        (assocInv S S' (R' ⊗ R)) ◁ ((hexR S S' (R' ⊗ R)).inv ▷ (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        (assocCounit S S' (R' ⊗ R)).hom ▷ (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
        (braid S (S' ⊗ (R' ⊗ R))) ◁ ((assocUnit S' (R' ⊗ R) S).inv ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        𝟙 (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) := by
          rw [whisker_exchange (((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ◁ (tensorLeftIso₃₃ S' (hexR S R' R)).inv ⊗≫ ((assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) ◁ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).hom ▷ ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S)))) ((tensorLeftIso₃₃ S' (hexS R' R S)).inv ▷ ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)))]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
