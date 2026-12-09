import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryRAiK
import Cattrace.Bicategory.Monoidal.Weak.PentVarOneMirrorBridge

/-!
# BRK-Dᵐ, the LEFT window: `pentVar₁Mirror` and an `a•`-square against `pentVar₁⁻¹` and the `a`-square

Part module of `Cattrace.Bicategory.Monoidal.Weak.BlockBraidingDressingMirror` (`blockBraidDressing_symm_eq_mirror`, G1's node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; G3 hand GR's cut of 2026-12-02). Generic in a weak monoidal bicategory: no braiding
enters, the middle crossing is any 1-cell `g : V ⟶ Y₁ ⊗ Y₂` (in the brick: `g = braid Z Y`, `(X, Y₁, Y₂, W) = (W, Y, Z, X)`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The LEFT window of BRK-Dᵐ.** On the word `a_{X,V,W} ⊙ (X ⊗ (g ⊗ W)) ⊙ (X ⊗ a_{Y₁,Y₂,W}) ⊙ a•_{X,Y₁,Y₂⊗W}`: the mirror variation
`pentVar₁Mirror X Y₁ Y₂ W` and the `a•`-square `assocInvNat (𝟙 X) g (𝟙 W)` under the leading `a_{X,V,W}`, then the unit inverse
`(assocUnit X V W)⁻¹` removing the pair `a a•` in front, is the inverse `a`-square `(assocNat (𝟙 X) g (𝟙 W))⁻¹` followed by the inverse
variation `(pentVar₁ X Y₁ Y₂ W)⁻¹`.

**Source.** The cells R7ᵐ, R9ᵐ of `blockBraidDressingMirror` with the front unit cell of `blockBraidDressing_symm_eq_mirror` against the cells
R9′⁻¹, R7′⁻¹ of the inverse dressing (the plan in that theorem's docstring, step (3) LEFT), with the braiding replaced by a variable 1-cell.

**Proof.** Write `a₂ = a_{X,Y₁⊗Y₂,W}`, `η₂ = assocUnit X (Y₁ ⊗ Y₂) W`, `P = ((𝟙 X ⊗ g) ⊗ 𝟙 W)`.
(i) The mate relation M1′ `assocNat_inv_unitInv_eq_assocInvNat (𝟙 X) g (𝟙 W)` (CyclicShiftSyllepsisMate/BrickSlideBoundaryRAiK) reads
`a_{X,V,W} ◁ (assocInvNat (𝟙 X) g (𝟙 W)).hom ; (assocUnit X V W)⁻¹ ▷ P = (assocNat (𝟙 X) g (𝟙 W))⁻¹ ▷ a•₂ ; P ◁ η₂⁻¹`. Substituting it for the last two
cells of the left side (both whiskered on the right by `(a•_{X,Y₁,Y₂} ⊗ W) ⊙ a_{X⊗Y₁,Y₂,W}`) and exchanging `pentVar₁Mirror` (letters after
`X ⊗ (g ⊗ W)`) with the inverse `a`-square (letters `a_{X,V,W}`, `X ⊗ (g ⊗ W)`) leaves
`(assocNat (𝟙 X) g (𝟙 W))⁻¹ ▷ (…) ; P ◁ (a₂ ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom ; η₂⁻¹ ▷ (…))`.
(ii) `a₂ ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom ; η₂⁻¹ ▷ ((a•_{X,Y₁,Y₂} ⊗ W) ⊙ a_{X⊗Y₁,Y₂,W}) = (pentVar₁ X Y₁ Y₂ W).inv`: the bridge (A₁)
`pentVar₁_eq_pentVar₁Mirror_bridge X Y₁ Y₂ W` (Weak/PentVarOneMirrorBridge, G3 hand PX: `pentVar₁ = varSrcFirst η₂.symm (pentVar₁Mirror …).symm`,
the twin of `pentVar₂_eq_pentVar₂Mirror_bridge`), read at `.inv` with `varSrcFirst` unfolded; coherence closes. -/
theorem blockBraidDressingMirror_left (X Y₁ Y₂ W : B) {V : B} (g : V ⟶ Y₁ ⊗ Y₂) :
    𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
        assoc X V W ◁ ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom) ⊗≫
        assoc X V W ◁ ((assocInvNat (𝟙 X) g (𝟙 W)).hom ▷ ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W)) ⊗≫
        (assocUnit X V W).inv ▷ (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) ⊗≫
        𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) =
      𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
        (assocNat (𝟙 X) g (𝟙 W)).inv ▷ ((𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
        ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ◁ (pentVar₁ X Y₁ Y₂ W).inv ⊗≫
        𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by
  have m1 := assocNat_inv_unitInv_eq_assocInvNat (𝟙 X) g (𝟙 W)
  have key₂ : (pentVar₁ X Y₁ Y₂ W).inv =
      𝟙 (assoc X (Y₁ ⊗ Y₂) W ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          assoc X (Y₁ ⊗ Y₂) W ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom ⊗≫
          (assocUnit X (Y₁ ⊗ Y₂) W).inv ▷ ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) ⊗≫
          𝟙 ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by
    have h := congrArg Iso.inv (pentVar₁_eq_pentVar₁Mirror_bridge X Y₁ Y₂ W)
    rw [h]
    simp only [varSrcFirst, Iso.trans_inv, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  have ex := whisker_exchange (assocNat (𝟙 X) g (𝟙 W)).inv (pentVar₁Mirror X Y₁ Y₂ W).hom
  calc _ = 𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          assoc X V W ◁ ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom) ⊗≫
          (𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ assocInv X (Y₁ ⊗ Y₂) W) ⊗≫
          assoc X V W ◁ (assocInvNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (assocUnit X V W).inv ▷ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W))) ▷ ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by bicategory
    _ = 𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          assoc X V W ◁ ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom) ⊗≫
          (𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ assocInv X (Y₁ ⊗ Y₂) W) ⊗≫
          (assocNat (𝟙 X) g (𝟙 W)).inv ▷ assocInv X (Y₁ ⊗ Y₂) W ⊗≫
          ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ◁ (assocUnit X (Y₁ ⊗ Y₂) W).inv ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W))) ▷ ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by rw [← m1]
    _ = 𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          ((assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom ≫ (assocNat (𝟙 X) g (𝟙 W)).inv ▷ (assocInv X (Y₁ ⊗ Y₂) W ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W)) ⊗≫
          ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y₁ ⊗ Y₂) W).inv ▷ ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W)) ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by bicategory
    _ = 𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          ((assocNat (𝟙 X) g (𝟙 W)).inv ▷ ((𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ≫ (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X (Y₁ ⊗ Y₂) W) ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom) ⊗≫
          ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ◁ ((assocUnit X (Y₁ ⊗ Y₂) W).inv ▷ ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W)) ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by rw [ex]
    _ = 𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          (assocNat (𝟙 X) g (𝟙 W)).inv ▷ ((𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ◁ (𝟙 (assoc X (Y₁ ⊗ Y₂) W ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          assoc X (Y₁ ⊗ Y₂) W ◁ (pentVar₁Mirror X Y₁ Y₂ W).hom ⊗≫
          (assocUnit X (Y₁ ⊗ Y₂) W).inv ▷ ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) ⊗≫
          𝟙 ((assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W)) ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by bicategory
    _ = 𝟙 (assoc X V W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          (assocNat (𝟙 X) g (𝟙 W)).inv ▷ ((𝟙 X ⊗ₘ assoc Y₁ Y₂ W) ≫ assocInv X Y₁ (Y₂ ⊗ W)) ⊗≫
          ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ◁ (pentVar₁ X Y₁ Y₂ W).inv ⊗≫
          𝟙 (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ (assocInv X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y₁) Y₂ W) := by rw [← key₂]

end MonoidalBicategory

end Cattrace
