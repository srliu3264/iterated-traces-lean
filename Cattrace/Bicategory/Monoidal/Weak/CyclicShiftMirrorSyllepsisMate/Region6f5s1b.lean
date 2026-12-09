import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s1a

/-!
# Region 6f5s1b of the MIRROR mate identity: the reordered tail of the head as its segments

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s1b` (md5 7c1a4966; DESIGN57.md §7.6.P0 M-(B), block B1). `bhTailWinMirror_eq_segments`, `bjEightMirror_eq_frames_theta` (coherence only).
ASYMMETRY (as in Region6f5a0H1ᵐ): CS's end words `cyclicShiftOpenWord₀/₅` are `blockBraidWordR` words, the landed mirror words `blockBraidWordL`
words; the cells run between SU2's letterwise `cyclicShiftMirrorOpenWord₀Fr/₅Fr`, and a head `Wordᵐ₀ ≅ Wordᵐ₅` is framed by
`cyclicShiftMirrorFrame₀` in front and `(cyclicShiftMirrorFrame₅)⁻¹` behind.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `bhTailWin_eq_segments` (lower module Region6f5s1b). -/
theorem bhTailWinMirror_eq_segments (R R' S S' : B) :
    cyclicShiftMirrorBHTailWin R R' S S' (cyclicShiftMirrorBWin₁₁Right R R' S S') =
      cyclicShiftMirrorBJEight R R' S S' ≪≫ cyclicShiftMirrorBJPath₁ R R' S S' ≪≫ cyclicShiftMirrorBJSevHead R R' S S' ≪≫ cyclicShiftMirrorBJTenTail R R' S S' := by
  ext
  simp only [cyclicShiftMirrorBHTailWin, blockReorderWin, cyclicShiftMirrorBCSixA, cyclicShiftMirrorBCSevenA, cyclicShiftMirrorBCNineA, cyclicShiftMirrorBCTenA, cyclicShiftMirrorBCWinA, bcTenMirror_eq_head_suffix, cyclicShiftMirrorBJEight, cyclicShiftMirrorBJPath₁, cyclicShiftMirrorBJSevHead, cyclicShiftMirrorBJTenTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bjEight_eq_frames_theta` (lower module Region6f5s1b). -/
theorem bjEightMirror_eq_frames_theta (R R' S S' : B) :
    cyclicShiftMirrorBJEight R R' S S' = cyclicShiftMirrorBJEightFr R R' S S' ≪≫ cyclicShiftMirrorBJTheta R R' S S' := by
  ext
  simp only [cyclicShiftMirrorBJEight, cyclicShiftMirrorBCEight, cyclicShiftMirrorBJEightFr, cyclicShiftMirrorBJTheta, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

