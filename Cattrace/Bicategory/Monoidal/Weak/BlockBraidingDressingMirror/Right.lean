import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5k
import Cattrace.Bicategory.Monoidal.Weak.PentVarMirrorBridge

/-!
# BRK-Dᵐ, the RIGHT window: `pentVar₂Mirror` and an inverse `a•`-square against the `a`-square and `pentVar₂⁻¹`

Part module of `Cattrace.Bicategory.Monoidal.Weak.BlockBraidingDressingMirror` (`blockBraidDressing_symm_eq_mirror`, G1's node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; G3 hand GR's cut of 2026-12-02). Generic in a weak monoidal bicategory: no braiding
enters, the middle crossing is any 1-cell `g : Y₁ ⊗ Y₂ ⟶ V` (in the brick: `g = braid W X`, `(X, Y₁, Y₂, W) = (Y, W, X, Z)`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The RIGHT window of BRK-Dᵐ.** On the word `a•_{X⊗Y₁,Y₂,W} ⊙ (a_{X,Y₁,Y₂} ⊗ W) ⊙ ((X ⊗ g) ⊗ W) ⊙ a_{X,V,W}`: the mirror variation
`pentVar₂Mirror X Y₁ Y₂ W` and the inverse `a•`-square `(assocInvNat (𝟙 X) g (𝟙 W))⁻¹` before the trailing `a_{X,V,W}`, then the counit
`assocCounit X V W` removing the pair `a• a` at the end, is the `a`-square `assocNat (𝟙 X) g (𝟙 W)` followed by the inverse variation
`(pentVar₂ X Y₁ Y₂ W)⁻¹`.

**Source.** The cells R8ᵐ, R10ᵐ of `blockBraidDressingMirror` with the end counit of `blockBraidDressing_symm_eq_mirror` against the cells
R10′⁻¹, R8′⁻¹ of the inverse dressing (the plan in that theorem's docstring, step (3) RIGHT), with the braiding replaced by a variable 1-cell.

**Proof.** Write `a₂ = a_{X,Y₁⊗Y₂,W}`, `ε₂ = assocCounit X (Y₁ ⊗ Y₂) W`, `Q = (𝟙 X ⊗ (g ⊗ 𝟙 W))`.
(i) The mate relation M1 `assocInvNat_eq_counit_counitInv_assocNat (𝟙 X) g (𝟙 W)` (CyclicShiftSyllepsisMate/Region6f4b5k), inverted, reads
`(assocInvNat (𝟙 X) g (𝟙 W)).inv ▷ a_{X,V,W} ; Q ◁ (assocCounit X V W).hom = a•₂ ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ; ε₂.hom ▷ Q`. Substituting it for the
last two cells of the left side (both whiskered on the left by `a_{X,Y₁,Y₂⊗W} ⊙ (X ⊗ a•_{Y₁,Y₂,W})`) and exchanging `pentVar₂Mirror` (letters
before `(X ⊗ g) ⊗ W`) with the `a`-square (letters `(X ⊗ g) ⊗ W`, `a_{X,V,W}`) leaves
`(…) ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ; ((pentVar₂Mirror X Y₁ Y₂ W).hom ▷ a₂ ; (…) ◁ ε₂.hom) ▷ Q`.
(ii) `(pentVar₂Mirror X Y₁ Y₂ W).hom ▷ a₂ ; (a_{X,Y₁,Y₂⊗W} ⊙ (X ⊗ a•_{Y₁,Y₂,W})) ◁ ε₂.hom = (pentVar₂ X Y₁ Y₂ W).inv`: the bridge (A)
`pentVar₂_eq_pentVar₂Mirror_bridge X Y₁ Y₂ W` (Weak/PentVarMirrorBridge: `pentVar₂ = varSrcLast ε₂.symm (α ≪≫ (pentVar₂Mirror …).symm) ≪≫ α`),
read at `.inv` with `varSrcLast` unfolded; coherence closes. -/
theorem blockBraidDressingMirror_right (X Y₁ Y₂ W : B) {V : B} (g : Y₁ ⊗ Y₂ ⟶ V) :
    𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
        ((pentVar₂Mirror X Y₁ Y₂ W).hom ▷ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W)) ▷ assoc X V W ⊗≫
        ((assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) ◁ (assocInvNat (𝟙 X) g (𝟙 W)).inv) ▷ assoc X V W ⊗≫
        (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) ◁ (assocCounit X V W).hom ⊗≫
        𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) =
      𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
        (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W)) ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
        (pentVar₂ X Y₁ Y₂ W).inv ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
        𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by
  have m1 := assocInvNat_eq_counit_counitInv_assocNat (𝟙 X) g (𝟙 W)
  have key₁ : 𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInvNat (𝟙 X) g (𝟙 W)).inv ▷ assoc X V W ⊗≫
          (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (assocCounit X V W).hom ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) =
      𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          assocInv X (Y₁ ⊗ Y₂) W ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by
    calc _ = 𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInvNat (𝟙 X) g (𝟙 W)).inv ▷ assoc X V W ⊗≫
          (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (assocCounit X V W).hom ⊗≫
          ((assocCounit X (Y₁ ⊗ Y₂) W).inv ≫ (assocCounit X (Y₁ ⊗ Y₂) W).hom) ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by
          rw [(assocCounit X (Y₁ ⊗ Y₂) W).inv_hom_id]; bicategory
      _ = 𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInvNat (𝟙 X) g (𝟙 W)).inv ▷ assoc X V W ⊗≫
          (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (assocCounit X V W).hom ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).inv ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          assocInv X (Y₁ ⊗ Y₂) W ◁ ((assocNat (𝟙 X) g (𝟙 W)).inv ≫ (assocNat (𝟙 X) g (𝟙 W)).hom) ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by
          rw [(assocNat (𝟙 X) g (𝟙 W)).inv_hom_id]; bicategory
      _ = 𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInvNat (𝟙 X) g (𝟙 W)).inv ▷ assoc X V W ⊗≫
          (𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ assocInv X V W ≫ assoc X V W) ⊗≫
          (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (assocCounit X V W).hom ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).inv ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          assocInv X (Y₁ ⊗ Y₂) W ◁ (assocNat (𝟙 X) g (𝟙 W)).inv ⊗≫
          𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W)) ⊗≫
          assocInv X (Y₁ ⊗ Y₂) W ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by bicategory
      _ = 𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInvNat (𝟙 X) g (𝟙 W)).inv ▷ assoc X V W ⊗≫
          (𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫ assocInv X V W ≫ assoc X V W) ⊗≫
          (assocInvNat (𝟙 X) g (𝟙 W)).hom ▷ assoc X V W ⊗≫
          𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W)) ⊗≫
          assocInv X (Y₁ ⊗ Y₂) W ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by rw [m1]
      _ = 𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          ((assocInvNat (𝟙 X) g (𝟙 W)).inv ≫ (assocInvNat (𝟙 X) g (𝟙 W)).hom) ▷ assoc X V W ⊗≫
          assocInv X (Y₁ ⊗ Y₂) W ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by bicategory
      _ = _ := by rw [(assocInvNat (𝟙 X) g (𝟙 W)).inv_hom_id]; bicategory
  have key₂ : (pentVar₂ X Y₁ Y₂ W).inv =
      𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc X (Y₁ ⊗ Y₂) W) ⊗≫
          (pentVar₂Mirror X Y₁ Y₂ W).hom ▷ assoc X (Y₁ ⊗ Y₂) W ⊗≫
          (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) ◁ (assocCounit X (Y₁ ⊗ Y₂) W).hom ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) := by
    have h := congrArg Iso.inv (pentVar₂_eq_pentVar₂Mirror_bridge X Y₁ Y₂ W)
    rw [h]
    simp only [varSrcLast, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  have ex := whisker_exchange (pentVar₂Mirror X Y₁ Y₂ W).hom (assocNat (𝟙 X) g (𝟙 W)).hom
  calc _ = 𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (pentVar₂Mirror X Y₁ Y₂ W).hom ▷ (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) ◁ (𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInvNat (𝟙 X) g (𝟙 W)).inv ▷ assoc X V W ⊗≫
          (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ◁ (assocCounit X V W).hom ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)))) ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by bicategory
    _ = 𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (pentVar₂Mirror X Y₁ Y₂ W).hom ▷ (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) ◁ (𝟙 (assocInv X (Y₁ ⊗ Y₂) W ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          assocInv X (Y₁ ⊗ Y₂) W ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)))) ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by rw [key₁]
    _ = 𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          ((pentVar₂Mirror X Y₁ Y₂ W).hom ▷ (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ≫ (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ assocInv X (Y₁ ⊗ Y₂) W) ◁ (assocNat (𝟙 X) g (𝟙 W)).hom) ⊗≫
          (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) ◁ ((assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by bicategory
    _ = 𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          ((assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W)) ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ≫ (pentVar₂Mirror X Y₁ Y₂ W).hom ▷ (assoc X (Y₁ ⊗ Y₂) W ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)))) ⊗≫
          (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) ◁ ((assocCounit X (Y₁ ⊗ Y₂) W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by rw [← ex]
    _ = 𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W)) ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ assoc X (Y₁ ⊗ Y₂) W) ⊗≫
          (pentVar₂Mirror X Y₁ Y₂ W).hom ▷ assoc X (Y₁ ⊗ Y₂) W ⊗≫
          (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W)) ◁ (assocCounit X (Y₁ ⊗ Y₂) W).hom ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W))) ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by bicategory
    _ = 𝟙 (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W) ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 W) ≫ assoc X V W) ⊗≫
          (assocInv (X ⊗ Y₁) Y₂ W ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 W)) ◁ (assocNat (𝟙 X) g (𝟙 W)).hom ⊗≫
          (pentVar₂ X Y₁ Y₂ W).inv ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 (assoc X Y₁ (Y₂ ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W))) := by rw [← key₂]

end MonoidalBicategory

end Cattrace
