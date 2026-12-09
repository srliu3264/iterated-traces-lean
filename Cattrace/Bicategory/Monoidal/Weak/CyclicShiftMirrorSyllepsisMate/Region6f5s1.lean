import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s1c

/-!
# Region 6f5s1 of the MIRROR mate identity: the path after B1.1 as its segments (surgery of block B1ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s1` (md5 bac7b47c; DESIGN57.md §7.6.P0 M-(B), block B1). `bPathMirror₁₁_eq_segments`.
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

/-- The letterwise mirror of `bPath₁₁_eq_segments` (lower module Region6f5s1). -/
theorem bPathMirror₁₁_eq_segments (R R' S S' : B) :
    cyclicShiftMirrorBHead₁₁ R R' S S' ≪≫ cyclicShiftMirrorRedWord₅ R R' S S' =
      cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁ R R' S S' ≪≫ cyclicShiftMirrorBHStep₂ R R' S S' ≪≫ cyclicShiftMirrorBHStep₃ R R' S S' ≪≫ cyclicShiftMirrorBHStep₄ R R' S S' ≪≫ cyclicShiftMirrorBHStep₅ R R' S S' ≪≫ cyclicShiftMirrorBJEightFr R R' S S' ≪≫ cyclicShiftMirrorBJTheta R R' S S' ≪≫ cyclicShiftMirrorBJPath₁ R R' S S' ≪≫ cyclicShiftMirrorBJPath₂ R R' S S' ≪≫ cyclicShiftMirrorBJPath₃ R R' S S' := by
  have h : ∀ {Z : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S')} (X : cyclicShiftMirrorWord₅₂ R R' S S' ≅ Z), cyclicShiftMirrorBJTenTail R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step2 R R' S S' ≪≫ X = cyclicShiftMirrorBJRedTail R R' S S' ≪≫ cyclicShiftMirrorBJTenB R R' S S' ≪≫ X := by
    intro Z X
    rw [← Iso.trans_assoc (cyclicShiftMirrorBJRedTail R R' S S'), ← bjTenTailMirror_red_eq]
    simp only [Iso.trans_assoc]
  unfold cyclicShiftMirrorBHead₁₁ cyclicShiftMirrorRedWord₅ cyclicShiftMirrorBJPath₃
  rw [bhTailWinMirror_eq_segments, bjEightMirror_eq_frames_theta, bjPathMirror₂_eq_sevHead_redTail]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [h]

end BraidedMonoidalBicategory
end Cattrace

