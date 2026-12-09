import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j3ab

/-!
# Region 6f₅j₃ (junction JT-3): after `K(S',R')` → `cyclicShiftMinWord` — the path's frames against the slide cells' frames (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4c). The two chains are
defined in Region6f₅j₀ between the same two words; they carry the same moves in the same order — `F` = `(braidInterchange R S S' R').symm`, `YBi(R;S,R')` = `tensorLeftIso₆₆ S' (breenFramedIsoMirror R S R').symm`, the kill `whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)` — the same three cells in the same slot forms on both sides — and different frame cells.

Cells. Path: the nine cells of `cyclicShiftBJTenB`, `cyclicShiftRedFrame₅A` (five), the far move, `cyclicShiftRedFrame₅B` (with `cyclicShiftFrameE`: nine), the Yang–Baxter cell, the kill, the two cells of `cyclicShiftReduce₅Step6` — 28 cells; route: the eleven cells of `strandSlideAssocInv R S' R' S`, the seven of `strandSlideWhiskerLeft R S' S R'`, a counit, `assocNat (𝟙 S') (braid S R') (𝟙 R)`, the kill, three counits — 24 cells.

Proof in words. Unfold both chains to their cells. Carry the frame difference through each move: the three moves stand in the same slot form on
both sides (where the kill changes slot, by the SL lemma named below), so each passage is an interchange of the move with frame cells on other
letters or the naturality of `a`/`a•` at the move's letter (`assocNat`/`assocInvNat` with `tensorIdLeft/Right`; `assocInvNat` is the mate of
`assocNat`: `assocInvNat_eq_counit_counitInv_assocNat`, `assocNat_inv_unitInv_eq_assocInvNat`, Region6f4b5k and its kit). What is left between
two moves is a pure-frame identity: pentagon cells and their mates (`pentRev`, `pentVar₁–₄`, `pentagonator`; the mate relations are the
definitions of the variations and the lemmas of the `fullMate`/`DemateTransparency` kit), units and counits of `a ⊣ a•` (triangle identities),
inverse pairs. Hints: `cyclicShiftBJTenB` re-frames `R×S` as the last three cells of `strandSlideAssocInv R S' R' S` do (`(pentRev S' R' S R).symm` on both sides; `assocNat` with a unit pair against `assocInvNat`): cancel them first; `cyclicShiftFrameF`'s `pentRev R S' R' S` is the slide's first cell; `cyclicShiftFrameE` (`pentagonator S' R' R S` inverted) and `pentagonator S' R R' S` against the slide's `pentVar₁ S' R' R S`, `pentVar₂ S' R R' S`; the end: `pentVar₄ S' S R' R` (in `cyclicShiftBJTenB`) and `pentRev S' S R' R` (Step 6) against three counits. No coherence theorem is used; the chain engines (SU2's `moves2`/`gen_bnd` on a trimmed window; CR's chain engine
with its reducer: inverse pairs, triangle identities, `a•`'s naturality as the mate of `a`'s; `Cattrace.Bicategory.HeadAction` for chains on
right-nested words) apply.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction JT-3.** -/
theorem bJunction₃ (R R' S S' : B) : cyclicShiftBJPath₃ R R' S S' = cyclicShiftBJRoute₃ R R' S S' := by
  have hl := jt3_path_bridge R R' S S'
  have hr := jt3_route_bridge R R' S S'
  rw [jt3_chain_eq R R' S S'] at hl
  have key := hl.trans hr.symm
  have e6 : (cyclicShiftReduce₅Step6 R R' S S' ≪≫ Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) = cyclicShiftReduce₅Step6 R R' S S' := Iso.trans_refl _
  have eR : (cyclicShiftBJRoute₃ R R' S S' ≪≫ Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) = cyclicShiftBJRoute₃ R R' S S' := Iso.trans_refl _
  rw [e6, eR] at key
  unfold cyclicShiftBJPath₃ cyclicShiftRedMiddle₅
  exact key

end BraidedMonoidalBicategory
end Cattrace
