import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4e1h

/-!
# Region 6f₄e₁ of the MIRROR mate identity: the normal form of `Λ_Rᵐ` as its chain of segments — the cut: the outer coherence step

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02). The mirror of SU3's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e1` (md5 ff077816) is ONE statement — the 2-cell of a chain definition
is the frame cell followed by the `⊗≫` block of its named segments — proved there by one coherence call (92–94 s on the lower side).
The mirror keeps the statement (the letterwise image, hand BB's generator `gm.py`) and CUTS the proof (lead's condition of 2026-12-02; SU3's
recipe): the cells of the definition and the segments of the statement are grouped into parts — raw definitions, cut from the two texts as
they stand, so that the two regroupings are associativity only (CS2's device of Region6f5b0) —, each part is compared by the lower proof's
script on its own cells, the parts are glued in groups (a second level, coherence on opaque cells), and the statement is one coherence
call on the frame cell and the opaque groups.
The definition `cyclicShiftMirrorLambdaRNF` (Region6f4b10ᵐ, landed) has eight cells behind its frame cell; the first is the slide head
`slideRHexRMidNFHead S R S' R'` (Region6f4b10aᵐ: seven cells) in its context, and the statement has the head's seven cells as its segments
1–7. Parts: the head cell with the head's cells 1–4 / 5–7 (segments 1–4, 5–7), the cells 2–5 (segments 8–11), the cells 6–8 (segments 12–14).
This module: `lambdaRNFMirror_hom_eq_segs` — the statement with the block of segments in its grouped form: the regrouping of the definition,
the two lemmas of the second level, and one coherence call on the frame cell and the two groups of the block (opaque definitions).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 2000000 in
/-- `lambdaRNFMirror_hom_eq_segments` with the segments of its block grouped (`cyclicShiftMirrorLambdaRNFSegHalf₁/₂`). Coherence only. -/
theorem lambdaRNFMirror_hom_eq_segs (R R' S S' : B) :
    (cyclicShiftMirrorLambdaRNF R R' S S').hom = (𝟙 _ ⊗≫
      (cyclicShiftMirrorFPartFrame R R' S S').hom ▷ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
      ((𝟙 (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ⊗≫ cyclicShiftMirrorLambdaRNFSegHalf₁ R R' S S' ⊗≫ cyclicShiftMirrorLambdaRNFSegHalf₂ R R' S S' ⊗≫
        𝟙 (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)))) ▷ (assocInv S S' (R ⊗ R') ≫ blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R')) ⊗≫
      𝟙 _ : cyclicShiftMirrorV3 R R' S S' ⟶ cyclicShiftMirrorOpenWord₅ R R' S S') := by
  rw [lambdaRNFMirror_eq_parts]
  have hc : ∀ {a b : B} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (η : f ≅ g) (θ : h ≅ i),
      (η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom := fun _ _ => rfl
  simp only [hc, Iso.refl_hom, whiskerRightIso_hom, lambdaRNFHalfMirror₁_hom, lambdaRNFHalfMirror₂_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
