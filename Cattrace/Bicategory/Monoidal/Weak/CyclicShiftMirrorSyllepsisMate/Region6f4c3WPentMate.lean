import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b9k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b7h
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4c3WPentMatea

/-!
# Region 6f₄c₃ of the MIRROR mate identity: KYB#1ᵐ — the window lemma `cyclicShiftMirrorA4_pentMate`

One window lemma of region A3ᵐ of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the letterwise mirror of the frozen
statement `cyclicShiftA4_pentMate` of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4c3WPentMate` (md5 b8307b81; statement SU3,
proof by G3's engine: 121 private cells, not transcribed). The statement is FROZEN (the mirror move modules of region A3ᵐ will cite it verbatim).
Proved by G1 hand MW (2026-12-02) in the part module `Region6f4c3WPentMatea`: G3 hand BN's engine of the lower proof run on this statement (`Cattrace.Bicategory.HeadAction`;
exchanges, inverse pairs, three zigzags by the triangle identities; `pentRev` opaque), the head is one `rw` of its three ends. Mirror dictionary (hand BB's `gm.py`): objects reversed,
`assoc X Y Z ↔ assocInv Z Y X`, `pentagonator X Y Z W ↔ pentRev W Z Y X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`; in the statement the cells appear in simp normal form
(`((assocUnit …).symm).hom` is written `(assocUnit …).inv`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **L1ᵐ — the mate of `(π•)⁻¹_{S',R',R,S}` computed two ways** (STATEMENT FROZEN; LOAN; the letterwise mirror of SU3's `cyclicShiftA4_pentMate`,
lower Region6f4c3WPentMate, at the same arguments). On the letters
`(𝟙 ⊗ b_{S,R}) · a•_{S'⊗R',R,S} · (a_{S',R',R} ⊗ S) · a_{S',R'⊗R,S} · (S' ⊗ a_{R',R,S}) · a•_{S',R',R⊗S}` (the first letter is context) both sides
remove the last five letters. LEFT: the pair `a•_{S'⊗R',R,S} · a_{S'⊗R',R,S}` inserted at the right end (the inverse counit of `a ⊣ a•`, i.e. the
unit of `a• ⊣ a`), `(π•)⁻¹ = (pentRev S' R' R S)⁻¹` on `a•_{S',R',R⊗S} · a•_{S'⊗R',R,S}`, the three inverse units of `S' ⊗ a_{R',R,S}`,
`a_{S',R'⊗R,S}`, `a_{S',R',R} ⊗ S` (the counits of the three `a• ⊣ a`) against the three letters on their left, the counit of `a ⊣ a•` on
`a•_{S'⊗R',R,S} · a_{S'⊗R',R,S}`. RIGHT: the pair `a_{S',R',R⊗S} · a•_{S',R',R⊗S}` inserted at the left end (the unit of `a ⊣ a•`), `(π•)⁻¹` on the
inserted `a•_{S',R',R⊗S}` and the word's `a•_{S'⊗R',R,S}`, the three counits of `a_{S',R',R} ⊗ S`, `a_{S',R'⊗R,S}`, `S' ⊗ a_{R',R,S}` (the unit
inverses of the three `a• ⊣ a`) against the three letters on their right, the inverse unit of `a ⊣ a•` on the inserted `a_{S',R',R⊗S}` and the
word's `a•_{S',R',R⊗S}`.

**Source.** SU3's lower stub (`direct_plans/SU3/loan/Region6f4c3WPentMate`, proof in words) and G3's proof of it (lower Region6f4c3WPentMate, engine
output on `Cattrace.Bicategory.HeadAction`); this is its letterwise mirror.

**Proof (in words; the mirror of SU3's).** Both sides are the full mate of `(π•)⁻¹_{S',R',R,S}` under the five adjoint equivalences `a• ⊣ a`
(units `(assocCounit …)⁻¹`, counits `(assocUnit …)⁻¹`, and their `whiskerLeftEquiv` / `whiskerRightEquiv` forms). Move the three cells of the left
side that stand on the left of `(π•)⁻¹` to the other side of it by the triangle identities of `a• ⊣ a` — the landed mirror triangles
`assocUnit_assocCounit_left_mirror` / `_right_mirror`, their whiskered forms `whiskerLeftEquiv_assocUnit_assocCounit_left_mirror`,
`whiskerRightEquiv_assocUnit_assocCounit_left_mirror` (`ThreeBlockCells/AssocEquivTrianglesMirror`), and `zigzag_inv_of_left_triangle`
(`Monoidal/BraidNatMate`) —, each time exchanging the cell with `(π•)⁻¹` (bare interchange: the cell and `(π•)⁻¹` act on disjoint letters after the
zigzag); the two inserted pairs then cancel by two more zigzags. The lower proof is G3's engine run on SU3's statement; the same engine run on this
statement (cells: `pentRev`, the units and counits above; the context letter `𝟙 ⊗ b_{S,R}` is never touched) gives the mirror proof. -/
theorem cyclicShiftMirrorA4_pentMate (R R' S S' : B) :
    𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S)) ◁ ((assocCounit (S' ⊗ R') R S).inv) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) ◁ ((pentRev S' R' R S).inv ▷ (assoc (S' ⊗ R') R S)) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S) ◁ ((whiskerLeftEquivCounit S' ((assocUnit R' R S).symm)).hom ▷ (assocInv S' (R' ⊗ R) S ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S)) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ◁ ((assocUnit S' (R' ⊗ R) S).inv ▷ ((assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S)) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) ◁ ((whiskerRightEquivCounit ((assocUnit S' R' R).symm) S).hom ▷ (assoc (S' ⊗ R') R S)) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ◁ ((assocCounit (S' ⊗ R') R S).hom) ⊗≫
      𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) = 𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S)) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ◁ ((assocUnit S' R' (R ⊗ S)).hom ▷ (assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S))) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S)) ◁ ((pentRev S' R' R S).inv ▷ ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S))) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ assocInv S' (R' ⊗ R) S) ◁ ((whiskerRightEquivUnit ((assocCounit S' R' R).symm) S).inv ▷ (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S))) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S)) ◁ ((assocCounit S' (R' ⊗ R) S).hom ▷ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ assocInv S' R' (R ⊗ S))) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assoc S' R' (R ⊗ S)) ◁ ((whiskerLeftEquivUnit S' ((assocCounit R' R S).symm)).inv ▷ (assocInv S' R' (R ⊗ S))) ⊗≫
      ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) ◁ ((assocUnit S' R' (R ⊗ S)).inv) ⊗≫
      𝟙 ((𝟙 (S' ⊗ R') ⊗ₘ braid S R)) := by
  rw [cyclicShiftMirrorA4_pentMate_left R R' S S', cyclicShiftMirrorA4_pentMate_right R R' S S', cyclicShiftMirrorA4_pentMate_chain R R' S S']

end BraidedMonoidalBicategory
end Cattrace

