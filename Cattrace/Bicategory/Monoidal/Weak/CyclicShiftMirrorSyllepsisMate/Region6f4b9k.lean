import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# Region 6f₄b₉k of the MIRROR mate identity: a frame mate for the boundary between the slide block and `Y₄ᵐ`

Toolkit module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b9k` (md5 a06f1712), generic in a monoidal bicategory:
`whiskerLeftEquivUnit_inv_whiskerRight_eq X Y Z W` — the zigzag of `W ⊗ a• ⊣ W ⊗ a` at `(Z, Y, X)` as a rewrite (the letterwise mirror of SU2's
`whiskerRightEquivUnit_inv_whiskerRight_eq` at the same argument list; triangle `whiskerRightEquiv_assocUnit_assocCounit_left_mirror`,
ThreeBlockCells/AssocEquivTrianglesMirror). Searched before writing (2026-12-02, `grep -rlE "EquivUnit_inv_whiskerRight"` over the library and
`lean/.sandbox/G2`, `G3`, `G4`): the only hits are the PRIVATE lemmas `whiskerLeftEquivUnit_inv_whiskerRight` (ThreeBlockCells/ClosingSlotNormal l. 221)
and `…_mirror` (ClosingSlotNormalMirror l. 169) and their sandbox copies — private, so not citable; no public twin exists.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
open scoped Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The letterwise mirror of `whiskerRightEquivUnit_inv_whiskerRight_eq` (lower module Region6f4b9k). -/
theorem whiskerLeftEquivUnit_inv_whiskerRight_eq (X Y Z W : B) :
    (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm)).inv ▷ (𝟙 W ⊗ₘ assocInv Z Y X) =
      (α_ (𝟙 W ⊗ₘ assocInv Z Y X) (𝟙 W ⊗ₘ assoc Z Y X) (𝟙 W ⊗ₘ assocInv Z Y X)).hom ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ≫ (ρ_ (𝟙 W ⊗ₘ assocInv Z Y X)).hom ≫ (λ_ (𝟙 W ⊗ₘ assocInv Z Y X)).inv := by
  have zig := zigzag_inv_of_left_triangle (whiskerLeftEquivUnit W ((assocCounit Z Y X).symm)) (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)) (whiskerRightEquiv_assocUnit_assocCounit_left_mirror X Y Z W)
  rw [← zig]; simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

end MonoidalBicategory
end Cattrace

