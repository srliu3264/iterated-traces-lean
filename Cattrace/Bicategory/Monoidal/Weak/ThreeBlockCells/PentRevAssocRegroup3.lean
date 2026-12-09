import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# Nest regroupings S2, S3, S4 (wave 2 of node lem_pentrev_associahedron; statements FROZEN 2026-11-15 by G3 hand UE, gen/stubs.py)

For a word shared by two consecutive faces of `pentRev_associahedron`, the natural `compUnit₂` nest of the face the assembly meets first equals the
natural nest of the next face up to the associators of `B`: pure coherence (`simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
whiskerRightIso_inv]; bicategory`; `compUnit₂_assoc_inv` of PentRevAssocDemate as the fallback, one regrouping at a time).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **Word `S2`** (letters `s1 s2 s3' u1 u2`): the nest of face g1° regrouped to the nest of face g2°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_S2 (X Y Z W V : B) :
    (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (assocUnit V ((W ⊗ Z) ⊗ Y) X) (compUnit₂ (whiskerLeftEquivUnit V (assocUnit (W ⊗ Z) Y X)) (whiskerLeftEquivUnit V (assocUnit W Z (Y ⊗ X))))))).inv =
      𝟙 ((((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ (assoc V ((W ⊗ Z) ⊗ Y) X ≫ ((𝟙 V ⊗ₘ assoc (W ⊗ Z) Y X) ≫ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X)))))) ≫ (((((𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ≫ (𝟙 V ⊗ₘ assocInv (W ⊗ Z) Y X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X) ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X)) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (assocUnit V ((W ⊗ Z) ⊗ Y) X) (whiskerLeftEquivUnit V (assocUnit (W ⊗ Z) Y X))))) (whiskerLeftEquivUnit V (assocUnit W Z (Y ⊗ X)))).inv := by
  -- EL (G1), 2026-11-15: a nest regrouping of `compUnit₂` units — pure coherence: unfold `compUnit₂` (its `.inv` by `Iso.trans_inv`, `Iso.symm_inv`,
  -- `whiskerLeftIso_inv`, `whiskerRightIso_inv`), the letter units stay atoms, `bicategory` closes.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **Word `S3`** (letters `s1 v1 v2 u2`): the nest of face g2° regrouped to the nest of face g3°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_S3 (X Y Z W V : B) :
    (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (assocUnit (V ⊗ (W ⊗ Z)) Y X) (assocUnit V (W ⊗ Z) (Y ⊗ X)))) (whiskerLeftEquivUnit V (assocUnit W Z (Y ⊗ X)))).inv =
      𝟙 (((((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc (V ⊗ (W ⊗ Z)) Y X ≫ assoc V (W ⊗ Z) (Y ⊗ X))) ≫ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))) ≫ ((𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ≫ ((assocInv V (W ⊗ Z) (Y ⊗ X) ≫ assocInv (V ⊗ (W ⊗ Z)) Y X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)))) ⊗≫ (compUnit₂ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (assocUnit (V ⊗ (W ⊗ Z)) Y X)) (assocUnit V (W ⊗ Z) (Y ⊗ X))) (whiskerLeftEquivUnit V (assocUnit W Z (Y ⊗ X)))).inv := by
  -- EL (G1), 2026-11-15: a nest regrouping of `compUnit₂` units — pure coherence: unfold `compUnit₂` (its `.inv` by `Iso.trans_inv`, `Iso.symm_inv`,
  -- `whiskerLeftIso_inv`, `whiskerRightIso_inv`), the letter units stay atoms, `bicategory` closes.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **Word `S4`** (letters `t1 w1 v2 u2`): the nest of face g3° regrouped to the nest of face g4°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_S4 (X Y Z W V : B) :
    (compUnit₂ (compUnit₂ (compUnit₂ (assocUnit ((V ⊗ W) ⊗ Z) Y X) (whiskerRightEquivUnit (assocUnit V W Z) (Y ⊗ X))) (assocUnit V (W ⊗ Z) (Y ⊗ X))) (whiskerLeftEquivUnit V (assocUnit W Z (Y ⊗ X)))).inv =
      𝟙 ((((assoc ((V ⊗ W) ⊗ Z) Y X ≫ (assoc V W Z ⊗ₘ 𝟙 (Y ⊗ X))) ≫ assoc V (W ⊗ Z) (Y ⊗ X)) ≫ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))) ≫ ((𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ≫ (assocInv V (W ⊗ Z) (Y ⊗ X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assocInv ((V ⊗ W) ⊗ Z) Y X)))) ⊗≫ (compUnit₂ (assocUnit ((V ⊗ W) ⊗ Z) Y X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V W Z) (Y ⊗ X)) (compUnit₂ (assocUnit V (W ⊗ Z) (Y ⊗ X)) (whiskerLeftEquivUnit V (assocUnit W Z (Y ⊗ X)))))).inv := by
  -- EL (G1), 2026-11-15: a nest regrouping of `compUnit₂` units — pure coherence: unfold `compUnit₂` (its `.inv` by `Iso.trans_inv`, `Iso.symm_inv`,
  -- `whiskerLeftIso_inv`, `whiskerRightIso_inv`), the letter units stay atoms, `bicategory` closes.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Cattrace.MonoidalBicategory
