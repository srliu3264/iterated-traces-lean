import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5b

/-!
# Region 6e₅ of the lower mate identity: `M₅ = M₆` — slide_W and R8 fused (N2)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, step 6e₅, first half).
In `Λ_R`'s core (`cyclicShiftLambdaRCore`, Region6e2) the last four cells are slide_W = `braidNat (𝟙 S) (b_{W,S'})` (whiskered by `S ⊗ a•_{R',R,S'}`
on the left and by REST = `a_{S',W,S} ⊙ (S' ⊗ b_{W,S}) ⊙ a•_{S',S,W}` on the right), `R⁻¹_{W,S',S}`, `η⁻¹_{S',S,W}` and R8 = `braidNat (𝟙 S) (a•_{R',R,S'})`.
R8 acts on the first two letters `(S ⊗ a•) ⊙ b_{S,W⊗S'}`, `R⁻¹ ; η⁻¹` on the letters to their right: one interchange moves R8 before them, where it meets
slide_W, and N2 (`braidNat_id_comp_weak S a• b`, Region6e5a) fuses the two slides into the slide of the composite letter `S ⊗ (a•_{R',R,S'} ⊙ b_{W,S'})`
between the tensorators `tensorLeftComp S a• b` and `(tensorRightComp a• b S).symm`.

* `cyclicShiftSlideWTail` — the four cells, verbatim (so that `cyclicShiftLambdaRCore = prefix ≪⊗≫ cyclicShiftSlideWTail` by `rfl`);
* `cyclicShiftSlideWFused` — the fused slide (whiskered by REST), then `R⁻¹_{W,S',S}`, `η⁻¹_{S',S,W}` whiskered on the left by `b_{S,R'⊗Z} ⊙ (a• ⊗ S)`;
* `cyclicShiftSlideWTail_eq` — PROVED: N2, the two tensorator round trips, one pinned interchange
  (`whisker_exchange R8.hom (R⁻¹_{W,S',S} ▷ a•_{S',S,W} ⊗≫ (a_{W,S',S} ⊙ g') ◁ η⁻¹_{S',S,W})`), coherence;
* `cyclicShiftLambdaRCore₁`, `lambdaRCore_eq₁` — the core with the fused tail (`rfl` up to the tail);
* `cyclicShiftMateStrand₃` (= `M₆`: `M₅` with `Λ_R`-core₁), `mateStrand_eq₃ : cyclicShiftMateStrand₂ = cyclicShiftMateStrand₃` — PROVED (`rw`).

Next (6e₆, one module): the counit insertion `(S ⊗ a•_{S',R',R}) ⊙ (S ⊗ a_{S',R',R})` after the composite letter completes it to `S ⊗ hexSSrc R' R S'`
(`hexSSrc R' R S' = a•_{R',R,S'} ⊙ b_{W,S'} ⊙ a•_{S',R',R}`); then `braidNat_id_hexSSrc S S' R' R`, `braidNat_id_hexSTgt_expand S S' R' R` (Region6e5b),
`braidNat_tensor_snd_left (braid R S') R' S`, `braidNat_tensor_snd_right (braid R' S') R S` bring the slide to strand level.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6e5.lean`).** Atom map as in 6a–6e₂ (slide_W, R8, `R⁻¹_{W,S',S} ↦ S-form`,
`η⁻¹ ↦ ε⁻¹` by 6a's dictionary; REST transcribes). The mirror's moving strand is the FIRST argument of `braidNat`: `braidNat (𝟙 S) g ↦ braidNat gᵐ (𝟙 S)`,
so the mirror of N2 is the twin of the form `braidNat (g ≫ g') (𝟙 Z) = whiskerRightIso (tensorRightComp g g' Z).symm (braid _ Z) ≪≫ (paste) ≪≫
whiskerLeftIso (braid _ Z) (tensorLeftComp Z g g')` (`tensorLeftComp`/`tensorRightComp` exchanged, the paste of `braidNat g (𝟙 Z)` and `braidNat g' (𝟙 Z)`) —
the twin named in Region6e5a's note, which BB is checking for; it is proved like N2 from `braidNat_comp_conj_weak` with `(ρ_ (𝟙 Z)).symm` in place of
`(λ_ (𝟙 Z)).symm`. The two tensorator round trips are `hom_inv_whiskerRight`/`whiskerLeft_hom_inv` with ◁/▷ exchanged; `whisker_exchange` is self-mirror
(the same identity read with η, θ exchanged); the coherence steps transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The tail of `cyclicShiftLambdaRCore` (its last four cells, verbatim): slide_W, `R⁻¹_{W,S',S}`, `η⁻¹_{S',S,W}`, R8. -/
def cyclicShiftSlideWTail (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ (((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ braid S (S' ⊗ (R' ⊗ R))) ≫ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S'))
      (whiskerRightIso (braidNat (𝟙 S) (braid (R' ⊗ R) S'))
        (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ braid S ((R' ⊗ R) ⊗ S'))
      (whiskerRightIso (hexR (R' ⊗ R) S' S).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))
      (assocUnit S' S (R' ⊗ R)).symm ≪⊗≫
    (whiskerRightIso (braidNat (𝟙 S) (assocInv R' R S')) (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S))) ≪⊗≫
    Iso.refl _

/-- The same tail with R8 moved before `R⁻¹ ; η⁻¹` and fused with slide_W (N2) into the slide of `S ⊗ (a•_{R',R,S'} ⊙ b_{W,S'})`
between the tensorators `tensorLeftComp`, `tensorRightComp`. -/
def cyclicShiftSlideWFused (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ (((𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ braid S (S' ⊗ (R' ⊗ R))) ≫ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S')) (braid S (S' ⊗ (R' ⊗ R))) ≪⊗≫
      braidNat (𝟙 S) (assocInv R' R S' ≫ braid (R' ⊗ R) S') ≪⊗≫
      whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm)
      (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (hexR (R' ⊗ R) S' S).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) (assocUnit S' S (R' ⊗ R)).symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- N2 for the fused slide, then the exchange of R8 (on `S ⊗ a•`, `b_{S,W⊗S'}`) past `R⁻¹_{W,S',S} ; η⁻¹_{S',S,W}` (on the letters to their right). -/
theorem cyclicShiftSlideWTail_eq (R R' S S' : B) :
    cyclicShiftSlideWTail R R' S S' = cyclicShiftSlideWFused R R' S S' := by
  ext
  simp only [cyclicShiftSlideWTail, cyclicShiftSlideWFused, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [braidNat_id_comp_weak]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv]
  calc _ = (𝟙 S ⊗ₘ assocInv R' R S') ◁ (braidNat (𝟙 S) (braid (R' ⊗ R) S')).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
        (((𝟙 S ⊗ₘ assocInv R' R S') ≫ braid S ((R' ⊗ R) ⊗ S')) ◁ ((hexR (R' ⊗ R) S' S).inv ▷ assocInv S' S (R' ⊗ R) ⊗≫ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocUnit S' S (R' ⊗ R)).inv) ≫ (braidNat (𝟙 S) (assocInv R' R S')).hom ▷ ((assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ≫ 𝟙 _)) ⊗≫ 𝟙 _ := by bicategory
    _ = (𝟙 S ⊗ₘ assocInv R' R S') ◁ (braidNat (𝟙 S) (braid (R' ⊗ R) S')).hom ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ⊗≫
        ((braidNat (𝟙 S) (assocInv R' R S')).hom ▷ (((braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) ≫ assocInv S' S (R' ⊗ R)) ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁ ((hexR (R' ⊗ R) S' S).inv ▷ assocInv S' S (R' ⊗ R) ⊗≫ (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocUnit S' S (R' ⊗ R)).inv)) ⊗≫ 𝟙 _ := by rw [whisker_exchange (braidNat (𝟙 S) (assocInv R' R S')).hom]
    _ = _ := by bicategory

/-- `Λ_R`'s core with its tail fused (`cyclicShiftSlideWFused`). -/
def cyclicShiftLambdaRCore₁ (R R' S S' : B) :
    blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (syllepsisHexRStrandsW S' S R' R).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' R S)).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR S R' R)).symm (((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R' R S).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (assocCounit S' (R' ⊗ R) S).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ assocInv S S' (R' ⊗ R))
      (whiskerRightIso (hexR S S' (R' ⊗ R)).symm
        (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (assocCounit S S' (R' ⊗ R))
        (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫
          assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ braid S (S' ⊗ (R' ⊗ R)))
      (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftSlideWFused R R' S S'

/-- `cyclicShiftLambdaRCore` is `cyclicShiftLambdaRCore₁` up to its tail (`cyclicShiftSlideWTail_eq`); the rest is `rfl`. -/
theorem lambdaRCore_eq₁ (R R' S S' : B) :
    cyclicShiftLambdaRCore R R' S S' = cyclicShiftLambdaRCore₁ R R' S S' := by
  rw [cyclicShiftLambdaRCore₁, ← cyclicShiftSlideWTail_eq]
  rfl

/-- `M₆`: `M₅` with `Λ_R`'s core replaced by `cyclicShiftLambdaRCore₁` (slide_W and R8 fused). -/
def cyclicShiftMateStrand₃ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- `M₅ = M₆`. -/
theorem mateStrand_eq₃ (R R' S S' : B) :
    cyclicShiftMateStrand₂ R R' S S' = cyclicShiftMateStrand₃ R R' S S' := by
  unfold cyclicShiftMateStrand₂ cyclicShiftMateStrand₃
  rw [lambdaRCore_eq₁]

end BraidedMonoidalBicategory
end Cattrace
