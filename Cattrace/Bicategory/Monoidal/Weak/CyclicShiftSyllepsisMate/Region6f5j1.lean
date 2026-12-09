import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j1M4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j1P3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5j1R2

/-!
# Region 6f₅j₁ (junction JT-1): after `θ` → after `K(S',S)` — the path's frames against the slide cells' frames

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4c). The two chains are
defined in Region6f₅j₀ between the same two words; they carry the same moves in the same order — `F` = `(braidInterchange R S' R' S).symm`, `YBi(R;S',S)` = `tensorLeftIso₆₆ R' (breenFramedIsoMirror R S' S).symm`, the kill of `S'×S · S×S'` — and different frame cells.

Cells. Path: the five frame cells of `cyclicShiftBCNine`, the far move, the twelve of `cyclicShiftBCSix`, the counit `assocCounit (R' ⊗ R) S S'`, the four cells of `cyclicShiftBWin₁₁Right` (kill `whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S' S) R)`) — 23 cells; route: the eleven cells of `strandSlideAssocInv R R' S S'`, the seven of `strandSlideWhiskerLeft R R' S' S`, the counit `whiskerRightEquivCounit (assocCounit R' S S') R`, the kill `whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S' S)) R` — 20 cells.

Proof in words. Unfold both chains to their cells. Carry the frame difference through each move: the three moves stand in the same slot form on
both sides (where the kill changes slot, by the SL lemma named below), so each passage is an interchange of the move with frame cells on other
letters or the naturality of `a`/`a•` at the move's letter (`assocNat`/`assocInvNat` with `tensorIdLeft/Right`; `assocInvNat` is the mate of
`assocNat`: `assocInvNat_eq_counit_counitInv_assocNat`, `assocNat_inv_unitInv_eq_assocInvNat`, Region6f4b5k and its kit). What is left between
two moves is a pure-frame identity: pentagon cells and their mates (`pentRev`, `pentVar₁–₄`, `pentagonator`; the mate relations are the
definitions of the variations and the lemmas of the `fullMate`/`DemateTransparency` kit), units and counits of `a ⊣ a•` (triangle identities),
inverse pairs. Hints: the kill changes slot by SL-mid (`whiskerEquivCounit_mid_eq`, Region6fT20g); `pentRev R R' S S'` is the first cell on both sides; `cyclicShiftBCSix`'s `pentVar₂ R' R S S'`, `pentRev R' S R S'`, `pentRev R' S S' R` against the slide's `pentVar₂ R' R S S'`, `pentVar₁ R' S R S'`, `pentRev R' S S' R` (the middle one is a mate: `pentRev` with two unit pairs). No coherence theorem is used; the chain engines (SU2's `moves2`/`gen_bnd` on a trimmed window; CR's chain engine
with its reducer: inverse pairs, triangle identities, `a•`'s naturality as the mate of `a`'s; `Cattrace.Bicategory.HeadAction` for chains on
right-nested words) apply.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction JT-1.** -/
theorem bJunction₁ (R R' S S' : B) : cyclicShiftBJPath₁ R R' S S' = cyclicShiftBJRoute₁ R R' S S' := by
  ext
  rw [bJunction₁_path_flat, bJunction₁_route_flat, bJunction₁Flat_moves₁ R R' S S', bJunction₁Flat_moves₂ R R' S S', bJunction₁Flat_moves₃ R R' S S', bJunction₁Flat_moves₄ R R' S S']

end BraidedMonoidalBicategory
end Cattrace
