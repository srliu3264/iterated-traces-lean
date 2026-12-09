import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4c1

/-!
# Region 6f₄c₂ of the MIRROR mate identity: the boundary c1 | c4, the first Yang–Baxter and the boundary c4 | c5 on their own letters — part 1 of 2 of the mirror's cut

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c2` (md5 38d0a316; Stage 3 M-half (A), `lambdaRMirror_eq_six`: CS's rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The letterwise mirror of SU3's module, statements and proofs. This module: `cyclicShiftA2Open`, `cyclicShiftA2Unfuse`, `cyclicShiftA2Frame` (names before mirroring).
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

/-- The letterwise mirror of `cyclicShiftA2Open` (lower module Region6f4c2). -/
def cyclicShiftMirrorA2Open (R R' S S' : B) :
    (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≅
      ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ ((assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (whiskerRightIso (varSrcFirst (whiskerLeftEquivCounit S' ((assocUnit S R R').symm)) (pentRev S' S R R')) (((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso ((assocInvNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso ((tensorIdRight (braid S' S) R R')) (assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (varSrcFirst ((assocUnit S S' (R ⊗ R')).symm) ((pentRev S S' R R').symm)) ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit S S' R).symm) R').symm) (assoc S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso ((hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ((assocCounit S (S' ⊗ R) R')) ≪⊗≫
    whiskerRightIso ((tensorRightComp ((braid R' S' ⊗ₘ 𝟙 R)) (assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) S).symm) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftA2Unfuse` (lower module Region6f4c2). -/
def cyclicShiftMirrorA2Unfuse (R R' S S' : B) :
    ((assoc S' R' R ≫ (𝟙 S' ⊗ₘ braid R' R)) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≅
      (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((tensorRightComp (assoc S' R' R) ((𝟙 S' ⊗ₘ braid R' R)) S).symm) (assoc S' (R ⊗ R') S) ≪⊗≫
    whiskerLeftIso ((assoc S' R' R ⊗ₘ 𝟙 S)) (assocNat (𝟙 S') (braid R' R) (𝟙 S)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftA2Frame` (lower module Region6f4c2). -/
def cyclicShiftMirrorA2Frame (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R') ≅
      assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R)) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 S) (braid R' R)) ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 S') (𝟙 S)) (braid R' R)) (assoc S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) (assocNat (𝟙 S) (𝟙 S') (braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivUnit S ((assocCounit S' R' R).symm)) ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit S S' R').symm) R) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso ((varSrcFirst ((assocUnit S S' (R' ⊗ R)).symm) ((pentRev S S' R' R).symm)).symm) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso ((tensorIdRight (braid S' S) R' R).symm) (assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso (assocInvNat (braid S' S) (𝟙 R') (𝟙 R)) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerRightIso ((varSrcFirst (whiskerLeftEquivCounit S' ((assocUnit S R' R).symm)) (pentRev S' S R' R)).symm) (((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

