import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4c2

/-!
# Region 6f₄c₃ of the MIRROR mate identity: KYB#1 — the kill of `(R, S)` through the first Yang–Baxter — the segment definitions (a module of their own in the mirror's cut)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c3` (md5 ae98de29; Stage 3 M-half (A), `lambdaRMirror_eq_six`: CS's rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The letterwise mirror of SU3's definitions `cyclicShiftA4Mid`, `cyclicShiftA4Post` (names before mirroring), split off the lower module so that
`cyclicShiftMirrorSixV3` (Region6f4aSᵐ), which names these segments, does not import the window and move modules of the regions.
Cut and citations (lead's conditions of 2026-12-02 11:57Z): the far-move and BRK-N windows of the lower W modules are NOT twinned — the move chains
cite LA's landed `strandSlideR_window₃` / `strandSlideL_window₃` (BrickStrandSlideRM4 / LM4) and `strandRSlideNWin_window₂`
(BrickStrandRSlideKillWindowM3) at the permuted letters; a move theorem that was slow on the lower side is cut into parts `…_p1, …_p2, …`
(one part per module, modules `<lower name>a`, `<lower name>b`, …) and keeps its name as the chain of its parts.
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

/-- The letterwise mirror of `cyclicShiftA4Mid` (lower module Region6f4c3). -/
def cyclicShiftMirrorA4Mid (R R' S S' : B) :
    (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≅
      assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) (whiskerRightIso ((assocUnit S' R' (R ⊗ S))) (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S)) (whiskerRightIso ((pentRev S' R' R S).symm) ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit S' R' R).symm) S).symm) (assoc S' (R' ⊗ R) S)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) ((assocCounit S' (R' ⊗ R) S)) ≪⊗≫
    whiskerRightIso ((tensorIdLeft S' R' (braid S R)).symm) (assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S') (𝟙 R') (braid S R)) ((𝟙 S' ⊗ₘ assocInv R' R S)) ≪⊗≫
    whiskerLeftIso (assoc S' R' (S ⊗ R)) (whiskerRightIso (whiskerLeftEquivUnit S' ((assocCounit R' S R).symm)) ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftA4Post` (lower module Region6f4c3). -/
def cyclicShiftMirrorA4Post (R R' S S' : B) :
    assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≅
      assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (assocInvNat (𝟙 S') (braid R' S) (𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc S' R' (S ⊗ R)) (whiskerRightIso (varSrcLast (whiskerRightEquivUnit ((assocCounit S' R' S).symm) R) ((α_ (𝟙 S' ⊗ₘ assocInv R' S R) (assocInv S' (R' ⊗ S) R) (assocInv S' R' S ⊗ₘ 𝟙 R)) ≪≫ pentRev S' R' S R)) (((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso ((assocUnit S' R' (S ⊗ R)).symm) (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

