import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4c1WNatUnit
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideRM4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideKillWindowM3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c5W

/-!
# Region 6f₄c₁ of the MIRROR mate identity: FN#1 — the kill of `(R, S)` through the far move of `b_{S',R'}`; the frames in front of it opened — the window lemmas

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c1W` (md5 5203cf52; Stage 3 M-half (A), `lambdaRMirror_eq_six`: CS's rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The letterwise mirror of SU3's module, statements and proofs.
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

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA1_pentUnit` (lower module Region6f4c1W). -/
theorem cyclicShiftMirrorA1_pentUnit (R R' S S' : B) :
    𝟙 ((𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ S') R S) ⊗≫
      (varSrcLast ((assocCounit (R' ⊗ S') R S).symm) ((pentRev R' S' R S).symm)).inv ⊗≫
      𝟙 (assocInv R' S' (R ⊗ S)) = 𝟙 ((𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ S') R S) ⊗≫
      (pentRev R' S' R S).hom ▷ (assoc (R' ⊗ S') R S) ⊗≫
      (assocInv R' S' (R ⊗ S)) ◁ ((assocCounit (R' ⊗ S') R S).hom) ⊗≫
      𝟙 (assocInv R' S' (R ⊗ S)) := by
  simp only [varSrcLast, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA1_unitPent` (lower module Region6f4c1W). -/
theorem cyclicShiftMirrorA1_unitPent (R R' S S' : B) :
    𝟙 (assocInv S' R' (R ⊗ S)) ⊗≫ (varSrcLast ((assocCounit (S' ⊗ R') R S).symm) ((pentRev S' R' R S).symm)).hom ⊗≫
      𝟙 ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) =
      𝟙 (assocInv S' R' (R ⊗ S)) ⊗≫ (assocInv S' R' (R ⊗ S)) ◁ ((assocCounit (S' ⊗ R') R S).inv) ⊗≫
      (pentRev S' R' R S).inv ▷ (assoc (S' ⊗ R') R S) ⊗≫
      𝟙 ((𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S) := by
  simp only [varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

