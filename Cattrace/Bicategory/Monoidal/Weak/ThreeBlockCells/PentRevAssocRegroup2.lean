import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# Nest regroupings R3, T, S1 (wave 2 of node lem_pentrev_associahedron; statements FROZEN 2026-11-15 by G3 hand UE, gen/stubs.py)

For a word shared by two consecutive faces of `pentRev_associahedron`, the natural `compUnit₂` nest of the face the assembly meets first equals the
natural nest of the next face up to the associators of `B`: pure coherence (`simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
whiskerRightIso_inv]; bicategory`; `compUnit₂_assoc_inv` of PentRevAssocDemate as the fallback, one regrouping at a time).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **Word `R3`** (letters `r1 q1 p1 t3`): the nest of face f4° regrouped to the nest of face f5°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_R3 (X Y Z W V : B) :
    (compUnit₂ (whiskerRightEquivUnit (assocUnit (V ⊗ W) Z Y) X) (compUnit₂ (assocUnit (V ⊗ W) (Z ⊗ Y) X) (compUnit₂ (whiskerLeftEquivUnit (V ⊗ W) (assocUnit Z Y X)) (assocUnit V W (Z ⊗ (Y ⊗ X)))))).inv =
      𝟙 (((assoc (V ⊗ W) Z Y ⊗ₘ 𝟙 X) ≫ (assoc (V ⊗ W) (Z ⊗ Y) X ≫ ((𝟙 (V ⊗ W) ⊗ₘ assoc Z Y X) ≫ assoc V W (Z ⊗ (Y ⊗ X))))) ≫ (((assocInv V W (Z ⊗ (Y ⊗ X)) ≫ (𝟙 (V ⊗ W) ⊗ₘ assocInv Z Y X)) ≫ assocInv (V ⊗ W) (Z ⊗ Y) X) ≫ (assocInv (V ⊗ W) Z Y ⊗ₘ 𝟙 X))) ⊗≫ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (assocUnit (V ⊗ W) Z Y) X) (compUnit₂ (assocUnit (V ⊗ W) (Z ⊗ Y) X) (whiskerLeftEquivUnit (V ⊗ W) (assocUnit Z Y X)))) (assocUnit V W (Z ⊗ (Y ⊗ X)))).inv := by
  -- EK (G1), 2026-11-15: both nests are the same letter units `ηᵢ.inv` in the same order under different whisker shapes;
  -- unfold `compUnit₂` to them (`Iso.trans_inv`, `Iso.symm_inv`, `whiskerLeftIso_inv`, `whiskerRightIso_inv`) and close by coherence.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **Word `T`** (letters `t1 t2 t3`): the nest of face f5° regrouped to the nest of face g4°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_T (X Y Z W V : B) :
    (compUnit₂ (compUnit₂ (assocUnit ((V ⊗ W) ⊗ Z) Y X) (assocUnit (V ⊗ W) Z (Y ⊗ X))) (assocUnit V W (Z ⊗ (Y ⊗ X)))).inv =
      𝟙 (((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X))) ≫ (assocInv V W (Z ⊗ (Y ⊗ X)) ≫ (assocInv (V ⊗ W) Z (Y ⊗ X) ≫ assocInv ((V ⊗ W) ⊗ Z) Y X))) ⊗≫ (compUnit₂ (assocUnit ((V ⊗ W) ⊗ Z) Y X) (compUnit₂ (assocUnit (V ⊗ W) Z (Y ⊗ X)) (assocUnit V W (Z ⊗ (Y ⊗ X))))).inv := by
  -- EK (G1), 2026-11-15: both nests are the same letter units `ηᵢ.inv` in the same order under different whisker shapes;
  -- unfold `compUnit₂` to them (`Iso.trans_inv`, `Iso.symm_inv`, `whiskerLeftIso_inv`, `whiskerRightIso_inv`) and close by coherence.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **Word `S1`** (letters `s1 s2 s3' s4' s5 s6`): the nest of face g1° regrouped to the nest of face f1°. Coherence. Statement FROZEN; proof by a G1 hand. -/
theorem pentRevAssoc_regroup_S1 (X Y Z W V : B) :
    (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (assocUnit V ((W ⊗ Z) ⊗ Y) X) (compUnit₂ (whiskerLeftEquivUnit V (whiskerRightEquivUnit (assocUnit W Z Y) X)) (compUnit₂ (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X)) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))))))).inv =
      𝟙 ((((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ (assoc V ((W ⊗ Z) ⊗ Y) X ≫ ((𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫ ((𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X))))))) ≫ ((((((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X)) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X))) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X) ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X)) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫ (compUnit₂ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (assocUnit V ((W ⊗ Z) ⊗ Y) X) (whiskerLeftEquivUnit V (whiskerRightEquivUnit (assocUnit W Z Y) X))))) (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv := by
  -- EK (G1), 2026-11-15: both nests are the same letter units `ηᵢ.inv` in the same order under different whisker shapes;
  -- unfold `compUnit₂` to them (`Iso.trans_inv`, `Iso.symm_inv`, `whiskerLeftIso_inv`, `whiskerRightIso_inv`) and close by coherence.
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Cattrace.MonoidalBicategory
