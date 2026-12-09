import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# The two hands of the reversed pentagonator `π•`

Generic brick (G3 hand KT for G1's lower cyclic-shift node `lem_cyclic_shift_braiding_syllepsis_compat`, 2026-12-02; the last cell of the slide
identity of type A′, `BrickStrandSlideAi`). `pentRev X Y Z W` (`Weak/Basic.lean` l. 215) is the full reversal of the pentagonator
`π_{X,Y,Z,W} : (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ≅ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` built with the COUNIT of the source composite and the UNIT
of the target composite: `π` stands to the LEFT of the letters `(X ⊗ a•) ⊙ a• ⊙ (a• ⊗ W)` it removes. Its inverse is the full reversal of `π⁻¹` with
the roles exchanged — the counit of the TARGET composite `a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` and the unit of the SOURCE composite: `π` stands to the RIGHT
of the letters `a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}` it removes (the other hand; a full turn, not a zigzag, apart). The two are equal by the inverse law of
full mates, `fullMate_symm` (`BraidingUnitAgreeWeak/FullMateVarCommute`), under the left triangle identities of the two composites
(`compUnit₂_leftZigzag` of `whiskerRightEquiv_assoc_left_triangle`, `assocUnit_assocCounit_left`, `whiskerLeftEquiv_assoc_left_triangle`). The fact
is used inside the proof of `pentVar₄_eq_var_pentRev_inv` (FullMateVarCommute) and was a private lemma of
`Weak/ThreeBlockCells/EvalGenMirrorShiftAssoc` in its generic form (`fullMate_symm_dc`, which stays); this module states it for the pentagon.
Binder `[MonoidalBicategoryWeak B]`; namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The other hand of `π•`**: `(pentRev X Y Z W)⁻¹` is the full reversal of `π⁻¹_{X,Y,Z,W}` along the counit of the target composite
`a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` and the unit of the source composite `(a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W})`, followed by the associator
that right-nests `((X ⊗ a•) ⊙ a•) ⊙ (a• ⊗ W)`. -/
theorem pentRev_symm_eq_fullMate (X Y Z W : B) :
    (pentRev X Y Z W).symm =
      fullMate (compCounit₂ (assocCounit (X ⊗ Y) Z W) (assocCounit X Y (Z ⊗ W)))
          (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
            (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W))))
          (pentagonator X Y Z W).symm ≪≫
        α_ (𝟙 X ⊗ₘ assocInv Y Z W) (assocInv X (Y ⊗ Z) W) (assocInv X Y Z ⊗ₘ 𝟙 W) := by
  have hT₁ := whiskerRightEquiv_assoc_left_triangle X Y Z W
  have hT₂ := whiskerLeftEquiv_assoc_left_triangle X Y Z W
  have hTF := assocUnit_assocCounit_left X (Y ⊗ Z) W
  have hTG := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag (assocUnit (X ⊗ Y) Z W) (assocCounit (X ⊗ Y) Z W)
    (assocUnit X Y (Z ⊗ W)) (assocCounit X Y (Z ⊗ W)) (assocUnit_assocCounit_left (X ⊗ Y) Z W) (assocUnit_assocCounit_left X Y (Z ⊗ W)))
  have hX := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag (whiskerRightEquivUnit (assocUnit X Y Z) W)
    (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))
    (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))) hT₁
    ((leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag _ _ _ _ hTF hT₂)))
  rw [← BraidedMonoidalBicategory.fullMate_symm _ _ hX _ _ hTG (pentagonator X Y Z W)]
  rfl

end Cattrace.MonoidalBicategory
