import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# Nest regroupings S, R1, R2 (wave 2 of node lem_pentrev_associahedron; statements FROZEN 2026-11-15 by G3 hand UE, gen/stubs.py)

For a word shared by two consecutive faces of `pentRev_associahedron`, the natural `compUnit₂` nest of the face the assembly meets first equals the
natural nest of the next face up to the associators of `B`: pure coherence (`simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
whiskerRightIso_inv]; bicategory`; `compUnit₂_assoc_inv` of PentRevAssocDemate as the fallback, one regrouping at a time).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **Word `S`** (letters `s1 s2 s3 s4 s5 s6`): the nest of face f1° regrouped to the nest of face f2°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_S (X Y Z W V : B) :
    (compUnit₂ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (whiskerLeftEquivUnit V (assocUnit W Z Y)) X) (assocUnit V (W ⊗ (Z ⊗ Y)) X)))) (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv =
      𝟙 ((((((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ (((𝟙 V ⊗ₘ assoc W Z Y) ⊗ₘ 𝟙 X) ≫ assoc V (W ⊗ (Z ⊗ Y)) X))) ≫ (𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X)) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ ((𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (((assocInv V (W ⊗ (Z ⊗ Y)) X ≫ ((𝟙 V ⊗ₘ assocInv W Z Y) ⊗ₘ 𝟙 X)) ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X)) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))))) ⊗≫ (compUnit₂ (compUnit₂ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (whiskerRightEquivUnit (whiskerLeftEquivUnit V (assocUnit W Z Y)) X))) (assocUnit V (W ⊗ (Z ⊗ Y)) X)) (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv := by
  -- EJ (G1), 2026-11-15: nest regrouping of 6 letter units — pure coherence: unfold `compUnit₂` (the letter units
  -- `η₁ … η6` stay atoms, in the same order on both sides), `bicategory` closes.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **Word `R1`** (letters `r1 r2 s4 s5 s6`): the nest of face f2° regrouped to the nest of face f3°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_R1 (X Y Z W V : B) :
    (compUnit₂ (compUnit₂ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (assocUnit (V ⊗ W) Z Y) X) (whiskerRightEquivUnit (assocUnit V W (Z ⊗ Y)) X)) (assocUnit V (W ⊗ (Z ⊗ Y)) X)) (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv =
      𝟙 ((((((assoc (V ⊗ W) Z Y ⊗ₘ 𝟙 X) ≫ (assoc V W (Z ⊗ Y) ⊗ₘ 𝟙 X)) ≫ assoc V (W ⊗ (Z ⊗ Y)) X) ≫ (𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X)) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ ((𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (assocInv V (W ⊗ (Z ⊗ Y)) X ≫ ((assocInv V W (Z ⊗ Y) ⊗ₘ 𝟙 X) ≫ (assocInv (V ⊗ W) Z Y ⊗ₘ 𝟙 X)))))) ⊗≫ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (assocUnit (V ⊗ W) Z Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V W (Z ⊗ Y)) X) (compUnit₂ (assocUnit V (W ⊗ (Z ⊗ Y)) X) (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X))))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv := by
  -- EJ (G1), 2026-11-15: nest regrouping of 5 letter units — pure coherence: unfold `compUnit₂` (the letter units
  -- `η₁ … η5` stay atoms, in the same order on both sides), `bicategory` closes.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **Word `R2`** (letters `r1 q1 q2 s6`): the nest of face f3° regrouped to the nest of face f4°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_R2 (X Y Z W V : B) :
    (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (assocUnit (V ⊗ W) Z Y) X) (compUnit₂ (assocUnit (V ⊗ W) (Z ⊗ Y) X) (assocUnit V W ((Z ⊗ Y) ⊗ X)))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv =
      𝟙 ((((assoc (V ⊗ W) Z Y ⊗ₘ 𝟙 X) ≫ (assoc (V ⊗ W) (Z ⊗ Y) X ≫ assoc V W ((Z ⊗ Y) ⊗ X))) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ ((assocInv V W ((Z ⊗ Y) ⊗ X) ≫ assocInv (V ⊗ W) (Z ⊗ Y) X) ≫ (assocInv (V ⊗ W) Z Y ⊗ₘ 𝟙 X)))) ⊗≫ (compUnit₂ (whiskerRightEquivUnit (assocUnit (V ⊗ W) Z Y) X) (compUnit₂ (assocUnit (V ⊗ W) (Z ⊗ Y) X) (compUnit₂ (assocUnit V W ((Z ⊗ Y) ⊗ X)) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))))).inv := by
  -- EJ (G1), 2026-11-15: nest regrouping of 4 letter units — pure coherence: unfold `compUnit₂` (the letter units
  -- `η₁ … η4` stay atoms, in the same order on both sides), `bicategory` closes.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Cattrace.MonoidalBicategory
