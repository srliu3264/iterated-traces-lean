import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarPentagonInvPair
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f₃FBa: the frame cells of brick FB and their identities with B1's head and tail cells (FB-A, FB-C)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; DESIGN57.md §7.5.D''' brick FB).

* `cyclicShiftFrontFrame : Front R S' S R' ≅ a•_{Z,S,R'} ⊙ (a_{R,S',S} ⊗ R')` (frame cell (A): B1's head cell through the counit of `a ⊗ R' ⊣ a• ⊗ R'`);
* `cyclicShiftBackFrame : Back R S' S R' ⊙ a_{S,R',Z} ≅ S ⊗ a_{R',R,S'}` (frame cell (C): B1's tail cell through the unit of `S ⊗ a ⊣ S ⊗ a•`);
* `frontHalfRHead_unit_eq_frontFrame` (FB-A): B1's head cell followed by KillL's unit insertion `(a_{R,S',S} ⊗ R') ⊙ (a•_{R,S',S} ⊗ R')` is
  `cyclicShiftFrontFrame ▷ (a•_{R,S',S} ⊗ R')` — the letter `a•_{R,S',S} ⊗ R'` is untouched (`unit_hom_eq_varSrcLast_whiskerRight`);
* `killL_unit_eq`: KillL's cell (3) is that unit;
* `cyclicShiftFPartFrame` — brick FB's right-hand side (the fusion `tensorLeftComp₃ S` of `WordR`'s `S ⊗ −` triple, then the frame cells only:
  `cyclicShiftFrontFrame`, the pentagonator `S R S' R'` inverted, `cyclicShiftBackFrame`);
* `halfRBackTail_counit_inv_eq_backFrame` (FB-C): B1's tail cell followed by slide_Z's re-created `(S ⊗ a•_{R',R,S'}) ⊙ (S ⊗ a_{R',R,S'})` is
  `(S ⊗ a•_{R',R,S'}) ◁ cyclicShiftBackFrame` — the letter `S ⊗ a•_{R',R,S'}` is untouched (`counit_inv_eq_whiskerLeft_varSrcFirst`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Frame cell (A): node F's `Front R S' S R'` against `a•_{Z,S,R'} ⊙ (a_{R,S',S} ⊗ R')` — B1's head cell `blockBraidFrontHalfRHead` read through
the counit of `a_{R,S',S} ⊗ R' ⊣ a•_{R,S',S} ⊗ R'` (CS: "by one triangle"). (It is also `pentVar₂ R S' S R'` followed by `η⁻¹_{R,S'⊗S,R'}`; that
identity is not needed for brick FB and is not proved here.) -/
def cyclicShiftFrontFrame (R R' S S' : B) :
    blockBraidFront R S' S R' ≅ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') :=
  varSrcLast (whiskerRightEquivCounit (assocCounit R S' S) R').symm (blockBraidFrontHalfRHead R R' S S')

/-- Frame cell (C): node F's `Back R S' S R' ⊙ a_{S,R',Z}` against `S ⊗ a_{R',R,S'}` — B1's tail cell `blockBraidHalfRBackTail` read through the unit of
`S ⊗ a_{R',R,S'} ⊣ S ⊗ a•_{R',R,S'}`. -/
def cyclicShiftBackFrame (R R' S S' : B) :
    blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≅ 𝟙 S ⊗ₘ assoc R' R S' :=
  varSrcFirst (whiskerLeftEquivUnit S (assocUnit R' R S')).symm (blockBraidHalfRBackTail R R' S S') ≪≫ ρ_ _

/-- **(FB-C)** B1's tail cell followed by the re-created `(S ⊗ a•_{R',R,S'}) ⊙ (S ⊗ a_{R',R,S'})` is `(S ⊗ a•_{R',R,S'}) ◁ cyclicShiftBackFrame`. -/
theorem halfRBackTail_counit_inv_eq_backFrame (R R' S S' : B) :
    (blockBraidHalfRBackTail R R' S S').hom ≫ (whiskerLeftEquivCounit S (assocCounit R' R S')).inv =
      (𝟙 S ⊗ₘ assocInv R' R S') ◁ (cyclicShiftBackFrame R R' S S').hom :=
  counit_inv_eq_whiskerLeft_varSrcFirst (whiskerLeftEquivUnit S (assocUnit R' R S'))
    (whiskerLeftEquivCounit S (assocCounit R' R S'))
    (whiskerLeftEquiv_left_triangle S (assocUnit R' R S') (assocCounit R' R S') (assocUnit_assocCounit_left R' R S'))
    (blockBraidHalfRBackTail R R' S S')

/-- **(FB-A)** B1's head cell followed by KillL's unit insertion `(a_{R,S',S} ⊗ R') ⊙ (a•_{R,S',S} ⊗ R')` is
`cyclicShiftFrontFrame ▷ (a•_{R,S',S} ⊗ R')` — the letter is untouched. -/
theorem frontHalfRHead_unit_eq_frontFrame (R R' S S' : B) :
    (blockBraidFrontHalfRHead R R' S S').hom ≫ (ρ_ _).inv ≫
        assocInv (R ⊗ S') S R' ◁ (whiskerRightEquivUnit (assocUnit R S' S) R').hom =
      (cyclicShiftFrontFrame R R' S S').hom ▷ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (α_ _ _ _).hom :=
  unit_hom_eq_varSrcLast_whiskerRight (whiskerRightEquivUnit (assocUnit R S' S) R')
    (whiskerRightEquivCounit (assocCounit R S' S) R')
    (whiskerRightEquiv_left_triangle (assocUnit R S' S) (assocCounit R S' S) (assocUnit_assocCounit_left R S' S) R')
    (blockBraidFrontHalfRHead R R' S S')

/-- KillL's cell (3), `(whiskerRightEquivCounit (assocUnit R S' S).symm R').symm`, is the unit `whiskerRightEquivUnit (assocUnit R S' S) R'`. -/
theorem killL_unit_eq (R R' S S' : B) :
    (whiskerRightEquivCounit (assocUnit R S' S).symm R').symm = whiskerRightEquivUnit (assocUnit R S' S) R' := by
  rw [whiskerRightEquivCounit_symm_eq, Iso.symm_symm_eq]

/-- Brick FB, right-hand side: the three `S ⊗ −` letters of `WordR` fused into `S ⊗ hexSTgt R S' R'` (`tensorLeftComp₃`; the `− ⊗ R'` triple is already
`hexSTgt R S' S ⊗ R'` in three letters), then frame cells only — (A) on `Front`, the pentagonator `S R S' R'` inverted on `a_{S⊗R,S',R'} ⊙ a_{S,R,S'⊗R'}`,
(C) on `Back ⊙ a_{S,R',Z}`. -/
def cyclicShiftFPartFrame (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≅
      assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R' ≫ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫
        assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))
      (whiskerRightIso (tensorLeftComp₃ S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S'))
        (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftFrontFrame R R' S S')
      (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫
        assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫
        ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R'))
      (whiskerRightIso (pentagonator S R S' R').symm ((𝟙 S ⊗ₘ hexSTgt R S' R') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫
        ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R'))
      (cyclicShiftBackFrame R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
