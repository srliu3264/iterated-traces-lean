import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5j0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s2g
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# Region 6f5s2 of the MIRROR mate identity — the routes of the three junctions are route FIRSTᵐ, then the kills (surgery of block B1ᵐ, step s2ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement: G1 hand BB3, 2026-12-02 — the letterwise mirror of
CS's statement `bjRoutes_eq_first_kills` (lower Region6f5s2, md5 cd3ac162; proof: G3's engine, Region6f5s2a–g)).
Both sides are chains of landed mirror cells, each the letterwise image of the lower cell of the same name (Region6f5s0ᵐ, Region6f5j0ᵐ,
Region6f5jc0ᵐ, Region6f5jd0ᵐ, Region6f5a0H1ᵐ). The statement is FROZEN. Proof (G1 hand BB2, 2026-12-02): the part
modules Region6f5s2b–gᵐ of this directory — the letterwise mirror (hand BB's `gm.py`) of G3 hand GR's lower Region6f5s2b–g, over GR's generic
exchange and gluing lemmas on abstract letters (lower Region6f5s2a: `bjRoutes_double_exchange`, `bjRoutes_glue₃`, `bjRoutes_glue₂`), cited as they are.

Mirror dictionary (hand BB's `gm.py`; every cell of the chains is the letterwise image of the lower cell in the same place): objects reversed,
`assoc X Y Z ↔ assocInv Z Y X`, `assocNat f g h ↔ assocInvNat hᵐ gᵐ fᵐ`, `tensorIdLeft ↔ tensorIdRight`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `tensorLeftIso₆₆ X e ↔ tensorRightIso₆₆ eᵐ X`,
`braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `syllepsis X Y ↦ syllepsis Y X`;
the slide cells `strandSlideWhiskerRight/Left ↦ strandRSlideWhiskerLeft/Right`, `strandSlideAssocInv/Assoc ↦ strandRSlideAssoc/AssocInv`
(BrickStrandRSlideCells) at the lower argument lists, `strandSlideNWinLeft/Right ↦ strandRSlideNWinRight/Left` (BrickStrandRSlideKillCells);
bricks: `strandSlideNWin_left_eq_right ↦ strandRSlideNWin_right_eq_left` (BrickStrandRSlideKillWindow), `braid_double_kill_through_yangBaxter_eq_tensorRight ↦
braid_double_killR_through_yangBaxter_eq_tensorLeft` (BrickDoubleKillRYangBaxterTransport), `triangleSlideRouteFirst ↦ triangleSlideRRouteFirst`
(BrickTetrahedronRWordG), both at the lower argument lists; the interchange lemmas on abstract letters of the lower part modules are bare-bicategory
statements and serve the mirror as they are, with left and right contexts exchanged.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The routes of the three junctions are route FIRSTᵐ, then the kills (surgery of block B1ᵐ, step s2ᵐ)** (STATEMENT FROZEN; LOAN).

**Source.** CS's statement `bjRoutes_eq_first_kills` (lower Region6f5s2, md5 cd3ac162; proof: G3's engine, Region6f5s2a–g); this is its letterwise mirror (module docstring).

**Proof (in words; the mirror of CS's).** (1) Unfold `cyclicShiftMirrorBJRoute₂` and rewrite its second cell by BRK-N on the slide of the right
strand, `strandRSlideNWin_right_eq_left` (BrickStrandRSlideKillWindow) at the letters of the lower proof's `strandSlideNWin_left_eq_right R S' R' S`:
it becomes the slide cell of the crossing letter, the unit pair removed, and the nested kill in the slot `R ⊗ (S ⊗ −)`. (2) The left side is now
`θᵐ`, then six slide cells with three brackets between them — after the second slide a counit and a kill, after the fourth the unit pair and a
kill, after the sixth a counit, an associator passing a crossing, a kill and three counits. Each bracket acts on letters in front of the
strand's block (the mirror of "behind"), each later slide on the block and one letter behind it: move the first two brackets to the end by
interchanges (the generic lemma on abstract letters of the lower proof — six cells `s_i : u_i ≫ B_{i-1} ≅ B_i ≫ v_i` and three cells on the
prefix; six `whisker_exchange`). (3) The six slides with `θᵐ` in front are `cyclicShiftMirrorBJFirst` (unfold `triangleSlideRRouteFirst`: the same
seven cells whiskered inside the word of the triangle; coherence), the three brackets in their final context are `cyclicShiftMirrorBJKills`
(coherence). The lower proof is G3's engine run on CS's statement; the same engine run on this statement, with the dictionary of the module
docstring for the bricks, gives the mirror proof. -/
theorem bjRoutesMirror_eq_first_kills (R R' S S' : B) :
    cyclicShiftMirrorBJTheta R R' S S' ≪≫ cyclicShiftMirrorBJRoute₁ R R' S S' ≪≫ cyclicShiftMirrorBJRoute₂ R R' S S' ≪≫ cyclicShiftMirrorBJRoute₃ R R' S S' =
      cyclicShiftMirrorBJFirst R R' S S' ≪≫ cyclicShiftMirrorBJKills R R' S S' := by
  ext
  exact (bjRoutesMirror_hom_eq_chain R R' S S').trans (bjFirstKillsMirror_hom_eq_chain R R' S S').symm

end BraidedMonoidalBicategory
end Cattrace
