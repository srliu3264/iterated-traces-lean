import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd2aa
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd2g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd2h
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd2k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd2l
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a0H1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideKillCells
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# Region 6f5jd2 of the MIRROR mate identity — junction JD-2ᵐ: behind the far move of `r4ᵐ` → `cyclicShiftMirrorMinWord` (with `cyclicShiftMirrorBPairClose`) (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement: G1 hand BB3, 2026-12-02 — the letterwise mirror of the
lower junction JD-2 `bJunctionD₂` (CS's stub `direct_plans/CS/stub_JD2`, md5 9ec36962; PARKED on the lower side, not proved)).
The two chains `cyclicShiftMirrorBJDPath₂` and `cyclicShiftMirrorBJDRed₂` are defined in Region6f5jd0ᵐ between the same two words; both are explicit chains of landed
mirror cells, each the letterwise image of the lower chain of the same name. Sizes (lower): 20 cells against 31; both kills are the same cells on both sides; the inverted frame's cells cancel against the path's unit pair
and the first cells of `cyclicShiftMirrorReduce₀Step5`; what is left is `cyclicShiftMirrorReduce₀Step6` against the slide (CS's
`BRIEF_JT_20261202.md`, section JD-2, read through the dictionary).
The statement is FROZEN.

Mirror dictionary (hand BB's `gm.py`; every cell of the two chains is the letterwise image of the lower cell in the same place): objects
reversed, `assoc X Y Z ↔ assocInv Z Y X`, `assocNat f g h ↔ assocInvNat hᵐ gᵐ fᵐ`, `tensorIdLeft ↔ tensorIdRight`, `pentagonator ↔ pentRev`,
`pentVar₁/₂/₃ X Y Z W ↦ pentVar₁/₂/₃Mirror W Z Y X`, `pentVar₄ X Y Z W ↦ (pentVar₃ W Z Y X).symm`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `tensorLeftIso₆₆ X e ↔ tensorRightIso₆₆ eᵐ X`,
`braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `syllepsis X Y ↦
syllepsis Y X`; the slide cells `strandSlideWhiskerRight/Left ↦ strandRSlideWhiskerLeft/Right`, `strandSlideAssocInv/Assoc ↦
strandRSlideAssoc/AssocInv` (BrickStrandRSlideCells), `strandSlideNWinLeft/Right ↦ strandRSlideNWinRight/Left` (BrickStrandRSlideKillCells).
Kit lemmas under the mirror (landed twins, same argument lists): M1 `assocInvNat_eq_counit_counitInv_assocNat ↦
assocNat_eq_unitInv_unit_assocInvNat` (mirror Region6f4b5k), M1′ `assocNat_inv_unitInv_eq_assocInvNat ↦ assocInvNat_inv_counit_eq_assocNat`
(BrickSlideRBoundaryLAK), the triangles `assocUnit_assocCounit_left/right ↦ …_mirror` (ThreeBlockCells/AssocEquivTrianglesMirror), SL-L ↔ SL-R
(`whiskerLeftEquivCounit_nested_eq ↔ whiskerRightEquivCounit_nested_eq`, lower Region6fT20f/g, generic), SL-La ↔ SL-Raᵐ (mirror Region6f5cSL),
BRK-N `braid_kill_through_interchange_left_eq ↔ _right_eq` (generic), the far moves `farMoveLeft_eq ↔ farMoveRight_eq` (generic).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction JD-2ᵐ** (STATEMENT FROZEN; LOAN): `cyclicShiftMirrorBJDPath₂ R R' S S' = cyclicShiftMirrorBJDRed₂ R R' S S'`.

**Source.** The lower junction JD-2 `bJunctionD₂` (CS's stub `direct_plans/CS/stub_JD2`, md5 9ec36962; PARKED on the lower side, not proved); this is its letterwise mirror (module docstring).

**Proof (in words; the mirror of CS's).** Unfold both chains to their cells. The two chains carry the same moves in the same order with
different frame cells between them. Carry the frame difference through each move: where the move stands in the same slot form on both sides the
passage is an interchange of the move with frame cells on other letters, or the naturality of `a` / `a•` at the move's letter (`assocNat` /
`assocInvNat` with `tensorIdLeft/Right`; `assocNat` is the mate of `assocInvNat` along `a• ⊣ a`: M1ᵐ, M1′ᵐ); where a kill changes slot, by the
nested-counit lemma named in the dictionary. What is left between two moves is a pure-frame identity: pentagon cells and their mates
(`pentRev`, `pentagonator`, `pentVar₁/₂/₃Mirror`; the mate relations are the definitions of the variations and the `fullMate` / demate kit),
units and counits of `a• ⊣ a` (the mirror triangle identities), inverse pairs. No coherence theorem. The lower junction is proved by a move
engine (cells listed, windows rewritten one by one, a reducer for inverse pairs and triangles); the same engine run on the two chains of this
statement, with the dictionary above for the kit, gives the mirror proof. -/
theorem bJunctionDMirror₂ (R R' S S' : B) : cyclicShiftMirrorBJDPath₂ R R' S S' = cyclicShiftMirrorBJDRed₂ R R' S S' := by
  have hl := bJunctionDMirrorTwo_path_bridge R R' S S'
  have hr := bJunctionDMirrorTwo_route_bridge R R' S S'
  rw [bJunctionDMirrorTwo_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
