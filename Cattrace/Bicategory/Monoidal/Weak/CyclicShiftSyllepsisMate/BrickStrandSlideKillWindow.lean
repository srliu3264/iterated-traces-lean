import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideKillCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideKillWindowM4

/-!
# BRK-N on a type-R strand slide: `strandSlideNWinLeft = strandSlideNWinRight`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, proof G1 hand RB with SU2's move engine, 2026-12-02; `REMAINING_20261202.md` §4c; it replaces the path
window R3 of `BRIEF_RB_20261202.md`). The two cells are defined in `BrickStrandSlideKillCells`.

Proof in words. (1) In `strandSlideNWinLeft` the first cell and the Yang–Baxter cell of the slide act on the letters in front of `a_{Q⊗P,X,T}`,
the five cells around the far move on the letters behind it: bring the two slide cells to the front (two bare interchanges). (2) The kill
`whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T` in front of `a_{P⊗Q,X,T}` is the passage of both letters through `a`
(`assocNat (braid P Q) (𝟙 X) (𝟙 T)`, `assocNat (braid Q P) (𝟙 X) (𝟙 T)`, `tensorIdRight`) followed by the block kill
`whiskerRightEquivCounit (syllepsis P Q) (X ⊗ T)` behind `a` — SL-R, the landed `assoc` form (`whiskerRightEquivCounit_nested_eq`,
Region6fT20g). The passage of `b_{Q,P}` cancels the cell `(assocNat (braid Q P) (𝟙 X) (𝟙 T)).symm` of the
Left form. (3) Now the far move `(braidInterchange Q X P T).symm` and the block kill stand as the LEFT side of
`braid_kill_through_interchange_left_eq P Q X T`: rewrite to its RIGHT side, the far move `braidInterchange P X Q T` and the block kill
`whiskerRightEquivCounit (syllepsis P Q) (T ⊗ X)`. (4) That block kill in front of `a•_{P⊗Q,T,X}` is the passage of both letters through `a•`
followed by the nested kill `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) T) X` (the twin of SL-R through `a•`, block form: `whiskerRightEquivCounit_block_assocInv_eq`, CyclicShiftMirrorSyllepsisMate.Region6f5cSL); the passages
are the last two cells of `strandSlideWhiskerRight X P Q T` and the inverse of the two cells `(assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).symm`,
`tensorIdRight (braid Q P) T X` of the Left form. (5) Coherence. Size: that of the B1.1 window (`kybSecond_tensorLeft_block_window`, Region6f5c1W).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **BRK-N on a type-R strand slide.** -/
theorem strandSlideNWin_left_eq_right (X P Q T : B) : strandSlideNWinLeft X P Q T = strandSlideNWinRight X P Q T := by
  unfold strandSlideNWinLeft strandSlideNWinRight strandSlideWhiskerRight
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((braidInterchange Q X P T).inv ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((braidInterchange P X Q T).hom ▷ (assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid P Q) T X).inv ▷ (assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid P Q) (𝟙 T) (𝟙 X)).hom ▷ ((assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) T) X).hom) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) := by
          rw [(strandSlideNWin_moves₁ X P Q T).trans ((strandSlideNWin_moves₂ X P Q T).trans ((strandSlideNWin_moves₃ X P Q T).trans ((strandSlideNWin_moves₄ X P Q T))))]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
