import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b9k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4c3WCounitNat

/-!
# Region 6f₄c₃ of the MIRROR mate identity: KYB#1 — the kill of `(R, S)` through the first Yang–Baxter — the window lemmas

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c3W` (md5 0f72d094; Stage 3 M-half (A), `lambdaRMirror_eq_six`: CS's rewrites A1–A7 on the normal form of `Λ_Rᵐ`). The letterwise mirror of SU3's module, statements and proofs.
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
/-- The letterwise mirror of `cyclicShiftA4_slR` (lower module Region6f4c3W). -/
theorem cyclicShiftMirrorA4_slR (R R' S S' : B) :
    𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R)) ⊗≫
      ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) ◁ ((assocInvNat (𝟙 S') (𝟙 R') (braid R S)).hom) ⊗≫
      ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S)) ◁ ((tensorIdLeft S' R' (braid R S)).hom) ⊗≫
      (assocInvNat (𝟙 S') (𝟙 R') (braid S R)).hom ▷ ((𝟙 (S' ⊗ R') ⊗ₘ braid R S)) ⊗≫
      (assocInv S' R' (S ⊗ R)) ◁ ((tensorIdLeft S' R' (braid S R)).hom ▷ ((𝟙 (S' ⊗ R') ⊗ₘ braid R S))) ⊗≫
      (assocInv S' R' (S ⊗ R)) ◁ ((whiskerLeftEquivCounit (S' ⊗ R') (syllepsis S R)).hom) ⊗≫
      𝟙 (assocInv S' R' (S ⊗ R)) = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R)) ⊗≫
      (whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ▷ (assocInv S' R' (S ⊗ R)) ⊗≫
      𝟙 (assocInv S' R' (S ⊗ R)) := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerLeftEquivCounit_nested_eq S' R' (syllepsis S R))
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at h
  symm
  calc _ = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R)) ⊗≫
        ((whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ▷ (assocInv S' R' (S ⊗ R)) ≫ (λ_ (assocInv S' R' (S ⊗ R))).hom) ⊗≫
        𝟙 (assocInv S' R' (S ⊗ R)) := by bicategory
    _ = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R)) ⊗≫
          (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ◁ (assocInvNat (𝟙 S') (𝟙 R') (braid R S)).hom ⊗≫
          ((𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S)) ⊗≫ (assocInvNat (𝟙 S') (𝟙 R') (braid S R)).hom ⊗≫ (assocInv S' R' (S ⊗ R)) ◁ (tensorIdLeft S' R' (braid S R)).hom ⊗≫ 𝟙 ((assocInv S' R' (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) : (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S) ⟶ (assocInv S' R' (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ▷ ((𝟙 S' ⊗ₘ 𝟙 R') ⊗ₘ braid R S) ≫ ((assocInv S' R' (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ◁ (tensorIdLeft S' R' (braid R S)).hom) ⊗≫
          (assocInv S' R' (S ⊗ R)) ◁ (whiskerLeftEquivCounit (S' ⊗ R') (syllepsis S R)).hom ⊗≫
          𝟙 (assocInv S' R' (S ⊗ R)) := by
        rw [h]; bicategory
    _ = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R)) ⊗≫
          (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ◁ (assocInvNat (𝟙 S') (𝟙 R') (braid R S)).hom ⊗≫
          (((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S)) ◁ (tensorIdLeft S' R' (braid R S)).hom ≫ (𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S)) ⊗≫ (assocInvNat (𝟙 S') (𝟙 R') (braid S R)).hom ⊗≫ (assocInv S' R' (S ⊗ R)) ◁ (tensorIdLeft S' R' (braid S R)).hom ⊗≫ 𝟙 ((assocInv S' R' (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) : (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ assocInv S' R' (R ⊗ S) ⟶ (assocInv S' R' (S ⊗ R)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ▷ (𝟙 (S' ⊗ R') ⊗ₘ braid R S)) ⊗≫
          (assocInv S' R' (S ⊗ R)) ◁ (whiskerLeftEquivCounit (S' ⊗ R') (syllepsis S R)).hom ⊗≫
          𝟙 (assocInv S' R' (S ⊗ R)) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA4_zigzagIns` (lower module Region6f4c3W). -/
theorem cyclicShiftMirrorA4_zigzagIns (R R' S S' : B) :
    𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
      (whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ▷ ((𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
      𝟙 ((𝟙 S' ⊗ₘ assocInv R' S R)) = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
      (whiskerLeftEquivUnit S' ((assocCounit R' S R).symm)).hom ▷ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
      ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ◁ ((whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ▷ ((𝟙 S' ⊗ₘ assocInv R' S R))) ⊗≫
      ((𝟙 S' ⊗ₘ assocInv R' S R)) ◁ ((whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).hom) ⊗≫
      𝟙 ((𝟙 S' ⊗ₘ assocInv R' S R)) := by
  symm
  calc _ = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
        ((whiskerLeftEquivUnit S' ((assocCounit R' S R).symm)).hom ▷ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) ≫ ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) ◁ (whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom) ▷ (𝟙 S' ⊗ₘ assocInv R' S R) ⊗≫
        (𝟙 S' ⊗ₘ assocInv R' S R) ◁ (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).hom ⊗≫
        𝟙 ((𝟙 S' ⊗ₘ assocInv R' S R)) := by bicategory
    _ = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
          (𝟙 (S' ⊗ (R' ⊗ (S ⊗ R))) ◁ (whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ≫ (whiskerLeftEquivUnit S' ((assocCounit R' S R).symm)).hom ▷ 𝟙 (S' ⊗ (R' ⊗ (S ⊗ R)))) ▷ (𝟙 S' ⊗ₘ assocInv R' S R) ⊗≫
          (𝟙 S' ⊗ₘ assocInv R' S R) ◁ (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).hom ⊗≫
          𝟙 ((𝟙 S' ⊗ₘ assocInv R' S R)) := by
        rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
          (whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ▷ (𝟙 S' ⊗ₘ assocInv R' S R) ⊗≫
          ((whiskerLeftEquivUnit S' ((assocCounit R' S R).symm)).hom ▷ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (α_ (𝟙 S' ⊗ₘ assocInv R' S R) (𝟙 S' ⊗ₘ assoc R' S R) (𝟙 S' ⊗ₘ assocInv R' S R)).hom ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ◁ (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).hom) ⊗≫
          𝟙 ((𝟙 S' ⊗ₘ assocInv R' S R)) := by bicategory
    _ = 𝟙 ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ⊗≫
          (whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ▷ (𝟙 S' ⊗ₘ assocInv R' S R) ⊗≫
          ((λ_ (𝟙 S' ⊗ₘ assocInv R' S R)).hom ≫ (ρ_ (𝟙 S' ⊗ₘ assocInv R' S R)).inv) ⊗≫
          𝟙 ((𝟙 S' ⊗ₘ assocInv R' S R)) := by rw [whiskerRightEquiv_assocUnit_assocCounit_left_mirror R S R' S']
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `cyclicShiftA4_kyb` (lower module Region6f4c3W). -/
theorem cyclicShiftMirrorA4_kyb (R R' S S' : B) :
    𝟙 ((𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) ⊗≫
      ((𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) ◁ ((tensorLeftIso₆₆ S' (breenFramedIsoMirrorR R' R S).symm).hom) ⊗≫
      ((𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) ◁ ((whiskerLeftEquivUnit S' ((assocCounit R' R S).symm)).inv ▷ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ⊗≫
      ((𝟙 S' ⊗ₘ assoc R' S R)) ◁ ((whiskerLeftEquivCounit S' (whiskerLeftEquivCounit R' (syllepsis S R))).hom ▷ ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ⊗≫
      (whiskerLeftEquivCounit S' ((assocUnit R' S R).symm)).hom ▷ ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) ⊗≫
      𝟙 ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) =
      𝟙 ((𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R)) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) ⊗≫
      (tensorLeftIso₆₆ S' (breenFramedIsoMirrorR R' S R)).hom ▷ ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) ⊗≫
      ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R'))) ◁ ((whiskerLeftEquivCounit S' ((assocUnit R S R').symm)).hom ▷ ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R'))) ⊗≫
      ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ (𝟙 S' ⊗ₘ assocInv S R R')) ◁ ((whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R) R')).hom ▷ ((𝟙 S' ⊗ₘ assoc S R R'))) ⊗≫
      ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) ◁ ((whiskerLeftEquivUnit S' ((assocCounit S R R').symm)).inv) ⊗≫
      𝟙 ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) := by
  have hK := congrArg Iso.hom ((braid_killR_through_yangBaxter_eq_tensorLeft R S R' S').symm)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at hK
  refine Eq.trans ?_ (hK.trans ?_) <;> bicategory

end BraidedMonoidalBicategory
end Cattrace

