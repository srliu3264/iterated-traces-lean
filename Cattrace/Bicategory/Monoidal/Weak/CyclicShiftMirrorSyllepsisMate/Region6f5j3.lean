import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j3M15
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j3P1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j3R1

/-!
# Region 6f5j3 of the MIRROR mate identity — junction JT-3ᵐ: after the kill of `(R', S')` → `cyclicShiftMirrorMinWord`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement: G1 hand BB3, 2026-12-02 — the letterwise mirror of the
lower junction JT-3 `bJunction₃` (landed: Region6f5j3a–ab and Region6f5j3, md5 9650b3e2 — G3's engine output)).
The two chains `cyclicShiftMirrorBJPath₃` and `cyclicShiftMirrorBJRoute₃` are defined in Region6f5j0ᵐ between the same two words; both are explicit chains of landed
mirror cells, each the letterwise image of the lower chain of the same name. Sizes (lower): 28 cells against 24, three moves; the right-nested end of the word (lower: TT's `HeadAction` for the chain on the right-nested
word, CR's reducer for the windows).
The statement is FROZEN. Proof (G1 hand LA2, 2026-12-02): the moves of the junction on the seventeen-letter word (Region6f5j3M1–M15
of this directory), the two chains as their cells on the word (Region6f5j3P1, Region6f5j3R1); the generic window bricks are
BrickPentVarMirrorWindowsK3, BrickPentVarThreeWindow and the landed BrickSlideRBoundaryLAK, BrickFrameWindowsR.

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

/-- **Junction JT-3ᵐ** (STATEMENT FROZEN; LOAN): `cyclicShiftMirrorBJPath₃ R R' S S' = cyclicShiftMirrorBJRoute₃ R R' S S'`.

**Source.** The lower junction JT-3 `bJunction₃` (landed: Region6f5j3a–ab and Region6f5j3, md5 9650b3e2 — G3's engine output); this is its letterwise mirror (module docstring).

**Proof (in words; the mirror of CS's).** Unfold both chains to their cells. The two chains carry the same moves in the same order with
different frame cells between them. Carry the frame difference through each move: where the move stands in the same slot form on both sides the
passage is an interchange of the move with frame cells on other letters, or the naturality of `a` / `a•` at the move's letter (`assocNat` /
`assocInvNat` with `tensorIdLeft/Right`; `assocNat` is the mate of `assocInvNat` along `a• ⊣ a`: M1ᵐ, M1′ᵐ); where a kill changes slot, by the
nested-counit lemma named in the dictionary. What is left between two moves is a pure-frame identity: pentagon cells and their mates
(`pentRev`, `pentagonator`, `pentVar₁/₂/₃Mirror`; the mate relations are the definitions of the variations and the `fullMate` / demate kit),
units and counits of `a• ⊣ a` (the mirror triangle identities), inverse pairs. No coherence theorem. The lower junction is proved by a move
engine (cells listed, windows rewritten one by one, a reducer for inverse pairs and triangles); the same engine run on the two chains of this
statement, with the dictionary above for the kit, gives the mirror proof. -/
theorem bJunctionMirror₃ (R R' S S' : B) : cyclicShiftMirrorBJPath₃ R R' S S' = cyclicShiftMirrorBJRoute₃ R R' S S' := by
  ext
  rw [bJunctionMirror₃_path_flat, bJunctionMirror₃_route_flat, bJunctionMirror₃Flat_moves₁ R R' S S', bJunctionMirror₃Flat_moves₂ R R' S S', bJunctionMirror₃Flat_moves₃ R R' S S', bJunctionMirror₃Flat_moves₄ R R' S S', bJunctionMirror₃Flat_moves₅ R R' S S', bJunctionMirror₃Flat_moves₆ R R' S S', bJunctionMirror₃Flat_moves₇ R R' S S', bJunctionMirror₃Flat_moves₈ R R' S S', bJunctionMirror₃Flat_moves₉ R R' S S', bJunctionMirror₃Flat_moves_10 R R' S S', bJunctionMirror₃Flat_moves_11 R R' S S', bJunctionMirror₃Flat_moves_12 R R' S S', bJunctionMirror₃Flat_moves_13 R R' S S', bJunctionMirror₃Flat_moves_14 R R' S S', bJunctionMirror₃Flat_moves_15 R R' S S']

end BraidedMonoidalBicategory
end Cattrace
