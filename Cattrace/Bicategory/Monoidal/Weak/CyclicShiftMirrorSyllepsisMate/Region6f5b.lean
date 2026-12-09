import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5bt
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5bh

/-!
# Region 6f₅b of the MIRROR mate identity: `cyclicShiftMirrorPPrimeNF ≪≫ cyclicShiftMirrorSixV3 = cyclicShiftMirrorBHead₁` — block B0ᵐ and the junction J1ᵐ assembled

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, 2026-12-02): the mirror of CS2's Region6f5b (`REMAINING_20261202.md`
§4f). The last statements of the mirror HEAD block, from the cut of Region6f5b0ᵐ — the head `bkHeadMirror_eq_steps` (Region6f5bhᵐ) and the tail
`bkSixTailMirror_eq_frame_steps` (Region6f5btᵐ) — and `pPrimeMirror_eq_nf` (Region6f5aᵐ). Iso algebra only: CS2's, with one more factor, the frame
change `(cyclicShiftMirrorFrame₅).symm` at the end of the tail (`cyclicShiftMirrorBHead₁ = Frame₀ ≪≫ Step₁ ≪≫ … ≪≫ Step₁₀ ≪≫ Frame₅⁻¹`,
Region6f5a0H1ᵐ). The mirror of `middleM₁₆_eq_head₁` follows in Region6f6ᵐ from `middleMMirror₁₆_split`, `lambdaRMirror_eq_six` and
`pPrimeMirror_six_eq_head₁`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **B0ᵐ + J1ᵐ.** The normal form of the `P'ᵐ`-side followed by Sixᵐ is the head of the mirror path `P1ᵐ` (mirror of `pPrimeNF_six_eq_head₁`). -/
theorem pPrimeNFMirror_six_eq_head₁ (R R' S S' : B) :
    cyclicShiftMirrorPPrimeNF R R' S S' ≪≫ cyclicShiftMirrorSixV3 R R' S S' = cyclicShiftMirrorBHead₁ R R' S S' := by
  have h := congrArg (· ≪≫ (cyclicShiftMirrorBHStep₈ R R' S S' ≪≫ cyclicShiftMirrorBHStep₉ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁₀ R R' S S' ≪≫
      (cyclicShiftMirrorFrame₅ R R' S S').symm))
    (bkHeadMirror_eq_steps R R' S S')
  simp only [Iso.trans_assoc] at h
  rw [sixV3Mirror_eq_head_tail, bkSixTailMirror_eq_frame_steps]
  unfold cyclicShiftMirrorBHead₁
  simpa only [Iso.trans_assoc] using h

/-- **The mirror HEAD block's second half.** The `P'ᵐ`-side of `Mᵐ₁₆` (the first factor of `middleMMirror₁₆_split`) followed by Sixᵐ is
`cyclicShiftMirrorBHead₁` (mirror of `pPrime_six_eq_head₁`). -/
theorem pPrimeMirror_six_eq_head₁ (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3F₀ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftMirrorStage3GBF R R' S S' : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorV3 R R' S S') ≪≫ cyclicShiftMirrorSixV3 R R' S S' =
      cyclicShiftMirrorBHead₁ R R' S S' := by
  rw [pPrimeMirror_eq_nf, pPrimeNFMirror_six_eq_head₁]

end BraidedMonoidalBicategory
end Cattrace
