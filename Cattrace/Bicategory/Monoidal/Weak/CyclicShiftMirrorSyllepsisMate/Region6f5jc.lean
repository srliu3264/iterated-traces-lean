import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jc0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jcah
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jcav
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jcaw
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jcax

/-!
# Region 6f5jc of the MIRROR mate identity — junction JCᵐ: Steps 3, 4, 5 of the head, the frame cells of Step 8 and the first three slides of route LASTᵐ against the first move of `Reduceᵐ₀` in its frame (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement: G1 hand BB3, 2026-12-02 — the letterwise mirror of the
lower junction JC `bJunctionC` (CS's stub `direct_plans/CS/stub_JC`, md5 ab7070b9; PARKED on the lower side since 09:30Z, not proved)).
The two chains `cyclicShiftMirrorBJCPath` and `cyclicShiftMirrorBJCFrame` are defined in Region6f5jc0ᵐ between the same two words; both are explicit chains of landed
mirror cells, each the letterwise image of the lower chain of the same name. Sizes (lower): 57 cells against 9 — a REDUCTION, not a two-sided junction: one Yang–Baxter pair and two far-move pairs cancel (literal inverse
pairs after bare interchanges; the frame cells between the far moves are carried through by `assocNat` / `assocInvNat` with
`tensorIdLeft/Right` and M1ᵐ / M1′ᵐ); left over: one pentagon variation with a unit and a counit against `cyclicShiftMirrorFrameA` (mates).
The statement is FROZEN. Until its body is proved this module is a stub for the text protocol: the proof in words is the theorem's docstring;
the proving hand replaces the body (part modules, helper lemmas and further imports of landed modules are free) and drops this sentence.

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

/-- **Junction JCᵐ** (STATEMENT FROZEN; LOAN): `cyclicShiftMirrorBJCPath R R' S S' = cyclicShiftMirrorBJCFrame R R' S S'`.

**Source.** The lower junction JC `bJunctionC` (CS's stub `direct_plans/CS/stub_JC`, md5 ab7070b9; PARKED on the lower side since 09:30Z, not proved); this is its letterwise mirror (module docstring).

**Proof (in words; the mirror of CS's).** Unfold both chains to their cells. The two chains carry the same moves in the same order with
different frame cells between them. Carry the frame difference through each move: where the move stands in the same slot form on both sides the
passage is an interchange of the move with frame cells on other letters, or the naturality of `a` / `a•` at the move's letter (`assocNat` /
`assocInvNat` with `tensorIdLeft/Right`; `assocNat` is the mate of `assocInvNat` along `a• ⊣ a`: M1ᵐ, M1′ᵐ); where a kill changes slot, by the
nested-counit lemma named in the dictionary. What is left between two moves is a pure-frame identity: pentagon cells and their mates
(`pentRev`, `pentagonator`, `pentVar₁/₂/₃Mirror`; the mate relations are the definitions of the variations and the `fullMate` / demate kit),
units and counits of `a• ⊣ a` (the mirror triangle identities), inverse pairs. No coherence theorem. The lower junction is proved by a move
engine (cells listed, windows rewritten one by one, a reducer for inverse pairs and triangles); the same engine run on the two chains of this
statement, with the dictionary above for the kit, gives the mirror proof. -/
theorem bJunctionCMirror (R R' S S' : B) : cyclicShiftMirrorBJCPath R R' S S' = cyclicShiftMirrorBJCFrame R R' S S' := by
  have hl := jcRedMirror_left_bridge R R' S S'
  have hr := jcRedMirror_frame_bridge R R' S S'
  rw [jcRedMirror_chain_eq R R' S S', jcRedMirror_right_top R R' S S'] at hl
  unfold cyclicShiftMirrorBJCPath
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
