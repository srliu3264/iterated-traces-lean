import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1y
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a0P1

/-!
# Region 6f₅c₁g of the MIRROR mate identity: rewrite B1.1 on the path — `cyclicShiftMirrorBHead₁ = cyclicShiftMirrorBHead₁₁`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1g` (md5 5a1722b3; DESIGN57.md §7.6.P0 M-(B), block B1). `cyclicShiftMirrorBHTailWin`, `bWinLeftMirror_eq_cells`, `bhTailMirror_eq_win_left`, `bhTailMirror_eq_win_right` (the window rewritten by
`bWinMirror₁₁_left_eq_right`, Region6f5c1Wᵐ), `cyclicShiftMirrorBHead₁₁`, `bHeadMirror₁_eq₁₁` and `bPathMirror₁_eq₁₁`. Two places are not the
letterwise transcription: `cyclicShiftMirrorBHead₁₁` carries the two frames of `cyclicShiftMirrorBHead₁`, and in `bHeadMirror₁_eq₁₁` the tail
is therefore not a subterm of the unfolded head — the window form is rewritten back on the right side and both sides are re-associated.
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

/-- The letterwise mirror of `cyclicShiftBHTailWin` (lower module Region6f5c1g). -/
def cyclicShiftMirrorBHTailWin (R R' S S' : B)
    (W : (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S' ≅ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBWin₁₁Five R R' S S') :
    cyclicShiftMirrorBHW₅ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Fr R R' S S' :=
  Iso.refl _ ≪⊗≫ blockReorderWin (cyclicShiftMirrorBCSixA R R' S S') (cyclicShiftMirrorBCSevenA R R' S S') (cyclicShiftMirrorBCEight R R' S S') (cyclicShiftMirrorBCNineA R R' S S') ((assocUnit S' S (R ⊗ R')).symm) (braidInterchange S R' S' R) (cyclicShiftMirrorBCWinA R R' S S' W) (cyclicShiftMirrorBCTenA R R' S S') ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `bWinLeft_eq_cells` (lower module Region6f5c1g). -/
theorem bWinLeftMirror_eq_cells (R R' S S' : B) :
    cyclicShiftMirrorBCWinA R R' S S' (cyclicShiftMirrorBWin₁₁Left R R' S S') =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R') (cyclicShiftMirrorBCYbA R R' S S') ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorBCKill R R' S S') (cyclicShiftMirrorBCFive₁ R R' S S' ≫ cyclicShiftMirrorBCFive₂ R R' S S') ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorBCWinA, cyclicShiftMirrorBWin₁₁Left, cyclicShiftMirrorBCYbA, cyclicShiftMirrorBCKill, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bhTail_eq_win_left` (lower module Region6f5c1g). -/
theorem bhTailMirror_eq_win_left (R R' S S' : B) :
    cyclicShiftMirrorBHStep₆ R R' S S' ≪≫ cyclicShiftMirrorBHStep₇ R R' S S' ≪≫ cyclicShiftMirrorBHStep₈ R R' S S' ≪≫ cyclicShiftMirrorBHStep₉ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁₀ R R' S S' =
      cyclicShiftMirrorBHTailWin R R' S S' (cyclicShiftMirrorBWin₁₁Left R R' S S') := by
  rw [bhTailMirror_eq_src, blockReorderSrc_eq_tgt, blockReorderTgt_eq_win _ _ _ _ _ _ _ _ _ (cyclicShiftMirrorBCWinA R R' S S' (cyclicShiftMirrorBWin₁₁Left R R' S S')) (bWinLeftMirror_eq_cells R R' S S')]
  rfl

/-- The letterwise mirror of `bhTail_eq_win_right` (lower module Region6f5c1g). -/
theorem bhTailMirror_eq_win_right (R R' S S' : B) :
    cyclicShiftMirrorBHStep₆ R R' S S' ≪≫ cyclicShiftMirrorBHStep₇ R R' S S' ≪≫ cyclicShiftMirrorBHStep₈ R R' S S' ≪≫ cyclicShiftMirrorBHStep₉ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁₀ R R' S S' =
      cyclicShiftMirrorBHTailWin R R' S S' (cyclicShiftMirrorBWin₁₁Right R R' S S') := by
  rw [bhTailMirror_eq_win_left, bWinMirror₁₁_left_eq_right]

/-- The head of the path after B1.1ᵐ: the frame change `cyclicShiftMirrorFrame₀`, Steps 1–5, the reordered tail with the window in its Right form,
the frame change back (`cyclicShiftMirrorFrame₅⁻¹`). The mirror of CS's `cyclicShiftBHead₁₁` (framed as `cyclicShiftMirrorBHead₁` is). -/
def cyclicShiftMirrorBHead₁₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁ R R' S S' ≪≫ cyclicShiftMirrorBHStep₂ R R' S S' ≪≫ cyclicShiftMirrorBHStep₃ R R' S S' ≪≫ cyclicShiftMirrorBHStep₄ R R' S S' ≪≫ cyclicShiftMirrorBHStep₅ R R' S S' ≪≫ cyclicShiftMirrorBHTailWin R R' S S' (cyclicShiftMirrorBWin₁₁Right R R' S S') ≪≫
    (cyclicShiftMirrorFrame₅ R R' S S').symm

/-- The letterwise mirror of `bHead₁_eq₁₁` (lower module Region6f5c1g). -/
theorem bHeadMirror₁_eq₁₁ (R R' S S' : B) :
    cyclicShiftMirrorBHead₁ R R' S S' = cyclicShiftMirrorBHead₁₁ R R' S S' := by
  unfold cyclicShiftMirrorBHead₁ cyclicShiftMirrorBHead₁₁
  rw [← bhTailMirror_eq_win_right]
  simp only [Iso.trans_assoc]

/-- The letterwise mirror of `bPath₁_eq₁₁` (lower module Region6f5c1g). -/
theorem bPathMirror₁_eq₁₁ (R R' S S' : B) :
    cyclicShiftMirrorBPath₁ R R' S S' = cyclicShiftMirrorBHead₁₁ R R' S S' ≪≫ cyclicShiftMirrorRedWord₅ R R' S S' := by
  unfold cyclicShiftMirrorBPath₁
  rw [bHeadMirror₁_eq₁₁]

end BraidedMonoidalBicategory
end Cattrace

