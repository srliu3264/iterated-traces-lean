import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3g2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4f

/-!
# Region 6f₆ of the MIRROR mate identity: the Mᵐ-half of (γᵐ) — `middleMMirror_eq_canon`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02): the mirror of CS2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f6` (md5 680560aa; DESIGN57.md §7.5.C, §7.6.P0; `REMAINING_20261202.md` §1, §4e). `middleMMirror₁₆_eq_head₁ : cyclicShiftMirrorMiddleM₁₆ = cyclicShiftMirrorBHead₁` — the mirror HEAD block: `middleMMirror₁₆_split` (Region6f4aᵐ),
(A)ᵐ `lambdaRMirror_eq_six` (Region6f4eᵐ), (B0 + J1)ᵐ `pPrimeMirror_six_eq_head₁` (Region6f5bᵐ) — and `middleMMirror_eq_canon :
cyclicShiftMirrorMiddleM = cyclicShiftMirrorReduce₀ ≪≫ (cyclicShiftMirrorReduce₅).symm` — `middleMMirror_eq_stage2'` (Region6f3g2ᵐ), the HEAD block,
block B1ᵐ `bPathMirror₁_eq_path₃` (Region6f5s6ᵐ) with `cyclicShiftMirrorBPath₁ = cyclicShiftMirrorBHead₁ ≪≫ cyclicShiftMirrorRedWord₅` (by
definition), `bPathMirror₃_eq_reduce₀` (Region6f5a0P3ᵐ) and (C)ᵐ `reduceMirror₅_eq_red` (Region6f4fᵐ). No 2-cell computation here.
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

/-- The letterwise mirror of `middleM₁₆_eq_head₁` (lower module Region6f6). -/
theorem middleMMirror₁₆_eq_head₁ (R R' S S' : B) :
    cyclicShiftMirrorMiddleM₁₆ R R' S S' = cyclicShiftMirrorBHead₁ R R' S S' := by
  rw [middleMMirror₁₆_split, lambdaRMirror_eq_six, pPrimeMirror_six_eq_head₁]

/-- The letterwise mirror of `middleM_eq_canon` (lower module Region6f6). -/
theorem middleMMirror_eq_canon (R R' S S' : B) :
    cyclicShiftMirrorMiddleM R R' S S' = cyclicShiftMirrorReduce₀ R R' S S' ≪≫ (cyclicShiftMirrorReduce₅ R R' S S').symm := by
  have h := bPathMirror₁_eq_path₃ R R' S S'
  rw [bPathMirror₃_eq_reduce₀] at h
  unfold cyclicShiftMirrorBPath₁ at h
  rw [middleMMirror_eq_stage2', middleMMirror₁₆_eq_head₁, reduceMirror₅_eq_red, ← h]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end BraidedMonoidalBicategory
end Cattrace

