import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s5
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jc
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronRWordEq

/-!
# Region 6f₅s₆ of the MIRROR mate identity: block B1ᵐ — `cyclicShiftMirrorBPath₁ = cyclicShiftMirrorBPath₃` (surgery of block B1ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s6` (md5 515703af; DESIGN57.md §7.6.P0 M-(B), block B1). `bPathMirror₁_eq_path₃`: `bPathMirror₁_eq₁₁` (Region6f5c1gᵐ); `bPathMirror₁₁_eq_segments`; the junctions `bJunctionMirror₁/₂/₃`;
`bjRoutesMirror_eq_first_kills`; the tetrahedron brick of the right strand `braidNatR_triangle_word_eq` inside `cyclicShiftMirrorBJFirst` (it becomes
`cyclicShiftMirrorBJLast`); `bjLastMirror_eq_head_tail`; `bJunctionCMirror`; `bjSecondMirror_eq_pair_reduce`; the junctions `bJunctionDMirror₁/₂`;
`bjPairHeadMirror_red_eq_path₃`. Iso algebra only (`Iso.trans_assoc`).
ASYMMETRY (as in Region6f5a0H1ᵐ): CS's end words `cyclicShiftOpenWord₀/₅` are `blockBraidWordR` words, the landed mirror words `blockBraidWordL`
words; the cells run between SU2's letterwise `cyclicShiftMirrorOpenWord₀Fr/₅Fr`, and a head `Wordᵐ₀ ≅ Wordᵐ₅` is framed by
`cyclicShiftMirrorFrame₀` in front and `(cyclicShiftMirrorFrame₅)⁻¹` behind.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
FRAME: the mirror paths run from `cyclicShiftMirrorOpenWord₀`, the cells of the surgery from SU2's letterwise word `cyclicShiftMirrorOpenWord₀Fr`; the
chain of cells therefore begins with the frame change `cyclicShiftMirrorFrame₀` (Region6f1bᵐ) — the one place where the statement is not the
letterwise image (as `cyclicShiftMirrorBHead₁`, Region6f5a0H1ᵐ).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `bPath₁_eq_path₃` (lower module Region6f5s6). -/
theorem bPathMirror₁_eq_path₃ (R R' S S' : B) :
    cyclicShiftMirrorBPath₁ R R' S S' = cyclicShiftMirrorBPath₃ R R' S S' := by
  have hT : cyclicShiftMirrorBJFirst R R' S S' = cyclicShiftMirrorBJLast R R' S S' := by
    unfold cyclicShiftMirrorBJFirst cyclicShiftMirrorBJLast
    rw [braidNatR_triangle_word_eq]
  rw [bPathMirror₁_eq₁₁, bPathMirror₁₁_eq_segments, bJunctionMirror₁, bJunctionMirror₂, bJunctionMirror₃, bjRoutesMirror_eq_first_kills, hT, bjLastMirror_eq_head_tail]
  calc _ = cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁ R R' S S' ≪≫ cyclicShiftMirrorBHStep₂ R R' S S' ≪≫ cyclicShiftMirrorBJCPath R R' S S' ≪≫ cyclicShiftMirrorBJLastTail R R' S S' ≪≫ cyclicShiftMirrorBJKills R R' S S' := by
        simp only [cyclicShiftMirrorBJCPath, Iso.trans_assoc]
    _ = cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorBJPairHead R R' S S' ≪≫ cyclicShiftMirrorBJDPath₁ R R' S S' ≪≫ cyclicShiftMirrorBJDPath₂ R R' S S' := by
        rw [bJunctionCMirror, bjSecondMirror_eq_pair_reduce]
    _ = _ := by
        rw [bJunctionDMirror₁, bJunctionDMirror₂, bjPairHeadMirror_red_eq_path₃]

end BraidedMonoidalBicategory
end Cattrace

