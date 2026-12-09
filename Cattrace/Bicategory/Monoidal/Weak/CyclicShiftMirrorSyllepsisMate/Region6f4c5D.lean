import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4c4D

/-!
# Region 6f₄c₅ of the MIRROR mate identity: FN#2 — the kill of `(S', S)` through the far move of `b_{R,R'}`; the far move behind the second Yang–Baxter — the segment definitions (a module of their own in the mirror's cut)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c5` (md5 1e95bec4; Stage 3 M-half (A), `lambdaRMirror_eq_six`: CS's rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The letterwise mirror of SU3's definitions `cyclicShiftA6Pre`, `cyclicShiftA6Mid`, `cyclicShiftA6Post` (names before mirroring), split off the lower module so that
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

/-- The letterwise mirror of `cyclicShiftA6Pre` (lower module Region6f4c5). -/
def cyclicShiftMirrorA6Pre (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≅
      assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R)) (assocInvNat (𝟙 S') (𝟙 S) (braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) (tensorIdLeft S' S (braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso ((assocCounit (S' ⊗ S) R' R).symm) ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R))) ≪⊗≫
    whiskerRightIso ((varSrcFirst (whiskerLeftEquivCounit S' ((assocUnit S R' R).symm)) (pentRev S' S R' R)).symm) (assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftA6Mid` (lower module Region6f4c5). -/
def cyclicShiftMirrorA6Mid (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫ assocNat (braid S S') (𝟙 R') (𝟙 R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (tensorIdRight (braid S S') R' R) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftA6Post` (lower module Region6f4c5). -/
def cyclicShiftMirrorA6Post (R R' S S' : B) :
    (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R') ≅
      assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso ((tensorIdLeft S S' (braid R' R)).symm) (assoc S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (assocNat (𝟙 S) (𝟙 S') (braid R' R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivUnit S ((assocCounit S' R' R).symm)) ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit S S' R').symm) R) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso ((varSrcFirst ((assocUnit S S' (R' ⊗ R)).symm) ((pentRev S S' R' R).symm)).symm) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit (S ⊗ S') R' R).symm) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit ((assocCounit S S' R').symm) R).symm) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

