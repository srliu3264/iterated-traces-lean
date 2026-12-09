import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4c5b

/-!
# Region 6f₄c₅ of the MIRROR mate identity: FN#2 — the kill of `(S', S)` through the far move of `b_{R,R'}`; the far move behind the second Yang–Baxter — part 3 of 4 of the mirror's cut

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c5` (md5 1e95bec4; Stage 3 M-half (A), `lambdaRMirror_eq_six`: CS's rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The letterwise mirror of SU3's module, statements and proofs. This module: `cyclicShiftA5_top_tgt` (names before mirroring).
Cut and citations (lead's conditions of 2026-12-02 11:57Z): the far-move and BRK-N windows of the lower W modules are NOT twinned — the move chains
cite LA's landed `strandSlideR_window₃` / `strandSlideL_window₃` (BrickStrandSlideRM4 / LM4) and `strandRSlideNWin_window₂`
(BrickStrandRSlideKillWindowM3) at the permuted letters; a move theorem that was slow on the lower side is cut into parts `…_p1, …_p2, …`
(one part per module, modules `<lower name>a`, `<lower name>b`, …) and keeps its name as the chain of its parts.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
Region 5 cites a fourth window: the lower `cyclicShiftA6_brkN R R' S S'` is the right-strand twin of RB's BRK-N window, so its mirror is RB's landed
`strandSlideNWin_window₂ R' S S' R` (BrickStrandSlideKillWindowM3).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA5_top_tgt` (lower module Region6f4c5). -/
theorem cyclicShiftMirrorA5_top_tgt (R R' S S' : B) :
    𝟙 ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R')) ⊗≫
      (𝟙 ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R')) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ◁ ((assocInvNat (𝟙 S') (𝟙 S) (braid R' R)).hom ▷ ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ◁ ((tensorIdLeft S' S (braid R' R)).hom ▷ ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ◁ ((assocCounit (S' ⊗ S) R' R).inv ▷ ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ◁ ((varSrcFirst (whiskerLeftEquivCounit S' ((assocUnit S R' R).symm)) (pentRev S' S R' R)).inv ▷ (assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) ◁ ((cyclicShiftMirrorA4Post R R' S S').hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (cyclicShiftMirrorA5Pre R R' S S').hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R')) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit ((assocUnit S' S R').symm) R).hom ▷ (assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ◁ ((assocNat (braid S S') (𝟙 R') (𝟙 R)).hom ▷ ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((tensorIdRight (braid S S') R' R).hom ▷ ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((braidInterchange S R' S' R).hom ▷ ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((whiskerRightEquivCounit (syllepsis S S') (R ⊗ R')).hom ▷ (assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((tensorIdLeft S S' (braid R' R)).inv ▷ (assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((assocNat (𝟙 S) (𝟙 S') (braid R' R)).hom) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R)) ◁ ((whiskerLeftEquivUnit S ((assocCounit S' R' R).symm)).hom ▷ ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) ◁ ((assocCounit S (S' ⊗ R') R).inv ▷ ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) ◁ ((whiskerRightEquivUnit ((assocCounit S S' R').symm) R).hom ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((varSrcFirst ((assocUnit S S' (R' ⊗ R)).symm) ((pentRev S S' R' R).symm)).inv ▷ ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ◁ ((assocUnit (S ⊗ S') R' R).inv ▷ ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivUnit ((assocCounit S S' R').symm) R).inv ▷ (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      𝟙 (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ⊗≫
      𝟙 (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) =
      𝟙 ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R')) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ◁ ((cyclicShiftMirrorA6Pre R R' S S').hom ▷ ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R))) ◁ ((cyclicShiftMirrorA4Post R R' S S').hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (cyclicShiftMirrorA5Pre R R' S S').hom ▷ ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R')) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R).hom ▷ ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit ((assocUnit S' S R').symm) R).hom ▷ (assoc (S' ⊗ S) R' R ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ◁ ((cyclicShiftMirrorA6Mid R R' S S').hom ▷ ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) ◁ ((braidInterchange S R' S' R).hom ▷ ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) ◁ ((whiskerRightEquivCounit (syllepsis S S') (R ⊗ R')).hom ▷ (assoc S S' (R ⊗ R'))) ⊗≫
      (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ◁ ((cyclicShiftMirrorA6Post R R' S S').hom) ⊗≫
      𝟙 (assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) := by
  simp only [cyclicShiftMirrorA6Pre, cyclicShiftMirrorA6Mid, cyclicShiftMirrorA6Post, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

