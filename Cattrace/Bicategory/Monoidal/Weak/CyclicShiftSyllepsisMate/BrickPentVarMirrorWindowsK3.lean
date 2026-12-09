import Cattrace.Bicategory.Monoidal.Weak.PentVarOneMirrorBridge
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideBoundaryRAiK
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAK

/-!
# Pentagon and naturality windows of the right strand, kit of the junction JT-3ᵐ

Generic kit of the MIRROR frame junction JT-3ᵐ, `bJunctionMirror₃` (node `lem_cyclic_shift_braiding_syllepsis_compat_mirror`; G1 hand LA2,
2026-12-02). A frame junction compares two chains of cells on one word; the move engine rewrites a WINDOW of consecutive cells by an equation
of `⊗≫`-blocks on the window's own letters. The statements, generic in the objects and in the 1-cells `f`, `g`, `h`:

* `pentVar₁Mirror_hom_pentRev X Y Z W`, `pentVar₂Mirror_inv_pentRev X Y Z W`, `pentVar₃_inv_pentagonator X Y Z W` — the pentagon variations by their definitions
  (`varSrcLast`, `varTgtFirst`, `varSrcFirst`, `varTgtLast`; the glue is `bicategory`): `pentVar₁Mirror` is the inverse counit of
  `a_{X⊗Y,Z,W}` behind, `pentRev⁻¹`, and the counit of `X ⊗ a_{Y,Z,W}` in the text `whiskerLeftEquivCounit X ((assocUnit Y Z W).symm)`
  (`whiskerLeftEquivCounit_symm_eq`, FullMateDemate); `(pentVar₂Mirror)⁻¹` is the inverse counit of `a_{X,Y,Z} ⊗ U_W` behind, `pentRev`,
  the inverse unit of `a_{X,Y,Z⊗W}` (the inverse of `pentVar₂Mirror_hom_pentRev`, BrickPentVarMirrorWindowsK); `(pentVar₃)⁻¹` is `π⁻¹`, the
  counit of `a_{X,Y,Z} ⊗ U_W`, the inverse unit of `X ⊗ a_{Y,Z,W}`.
* `assocInvNat_hom_eq_counitInv_assocNat_inv_unitInv f g h` — `a•`'s naturality square as the mate of `a`'s: the inverse counit of
  `a_{X,Y,Z}` in front, the inverse of `a`'s square, the inverse unit of `a_{X',Y',Z'}` behind (`assocInvNat_symm_eq_vmate_weak`,
  AssocInvNatSymmVmateWeak, with `vmate` unfolded).
* `unitInv_eq_assocNat_assocInvNat_unitInv f g h` — the inverse unit of `a_{X',Y',Z'}` behind the letter `(f ⊗ g) ⊗ h` is `a`'s square, `a•`'s square
  and the inverse unit of `a_{X,Y,Z}` in front of the letter: M1′ (`assocNat_inv_unitInv_eq_assocInvNat`, BrickSlideBoundaryRAiK) with
  `a`'s square cancelled.
* `whiskerLeft_assoc_unitOfCounit_unitInv_window X Y Z W` — the right triangle of `X ⊗ a ⊣ X ⊗ a•` with inverse cells, in the texts of the mirror paths: on
  the letter `X ⊗ a_{Y,Z,W}`, `whiskerLeftEquivUnit X ((assocCounit Y Z W).symm)` inserting `(X ⊗ a•)(X ⊗ a)` behind and
  `(whiskerLeftEquivUnit X (assocUnit Y Z W))⁻¹` in front compose to the identity (`whiskerLeft_assoc_counitInv_unitInv_window`,
  BrickStrandSlideAK, G1 hand RB, up to the first text).
* `whiskerRight_assoc_counit_eq_unitInvOfCounit_window X Y Z W` — the triangle of `a_{X,Y,Z} ⊗ U_W` in the form `a ◁ ε = η⁻¹ ▷ a`: on
  `(a ⊗ W) ⊙ (a• ⊗ W) ⊙ (a ⊗ W)`, the counit `whiskerRightEquivCounit (assocCounit X Y Z) W` on the last two letters equals
  `whiskerRightEquivCounit ((assocUnit X Y Z).symm) W` (the inverse unit) on the first two
  (`whiskerRightEquiv_assocUnit_assocCounit_left_id`, AssocEquivTriangles; `whiskerRightEquivCounit_symm_eq`, FullMateDemate).

No coherence theorem. Binder `[MonoidalBicategoryWeak B]`; namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `pentVar₁Mirror` by its definition: the inverse counit of `a_{X⊗Y,Z,W}` behind, `(pentRev X Y Z W)⁻¹`, the counit of `X ⊗ a_{Y,Z,W}`
in front. -/
theorem pentVar₁Mirror_hom_pentRev (X Y Z W : B) :
    (pentVar₁Mirror X Y Z W).hom =
      𝟙 ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ⊗≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ◁ ((assocCounit (X ⊗ Y) Z W).inv) ⊗≫
          ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((pentRev X Y Z W).inv ▷ (assoc (X ⊗ Y) Z W)) ⊗≫
          ((whiskerLeftEquivCounit X ((assocUnit Y Z W).symm))).hom ▷ (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ⊗≫
          𝟙 (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) := by
  rw [whiskerLeftEquivCounit_symm_eq X (assocUnit Y Z W), Iso.symm_hom]
  simp only [pentVar₁Mirror, varSrcLast, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  bicategory

/-- `(pentVar₂Mirror)⁻¹` by its definition: the inverse counit of `a_{X,Y,Z} ⊗ U_W` behind, `pentRev X Y Z W`, the inverse unit of
`a_{X,Y,Z⊗W}` in front. -/
theorem pentVar₂Mirror_inv_pentRev (X Y Z W : B) :
    (pentVar₂Mirror X Y Z W).inv =
      𝟙 (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ⊗≫
          (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).inv) ⊗≫
          (assoc X Y (Z ⊗ W)) ◁ ((pentRev X Y Z W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫
          (assocUnit X Y (Z ⊗ W)).inv ▷ (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 (assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) := by
  simp only [pentVar₂Mirror, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  bicategory

/-- `(pentVar₃)⁻¹` by its definition: `π⁻¹`, the counit of `a_{X,Y,Z} ⊗ U_W`, the inverse unit of `X ⊗ a_{Y,Z,W}`. -/
theorem pentVar₃_inv_pentagonator (X Y Z W : B) :
    (pentVar₃ X Y Z W).inv =
      𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
          ((assocInv X Y Z ⊗ₘ 𝟙 W)) ◁ ((pentagonator X Y Z W).inv ▷ ((𝟙 X ⊗ₘ assocInv Y Z W))) ⊗≫
          (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ▷ (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ⊗≫
          (assoc X (Y ⊗ Z) W) ◁ ((whiskerLeftEquivUnit X (assocUnit Y Z W)).inv) ⊗≫
          𝟙 (assoc X (Y ⊗ Z) W) := by
  simp only [pentVar₃, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  bicategory

/-- `a•`'s naturality square as the mate of `a`'s: the inverse counit of `a_{X,Y,Z}` in front, the inverse of `a`'s square, the inverse unit
of `a_{X',Y',Z'}` behind. -/
theorem assocInvNat_hom_eq_counitInv_assocNat_inv_unitInv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocInvNat f g h).hom =
      𝟙 ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
          (assocCounit X Y Z).inv ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
          (assocInv X Y Z) ◁ ((assocNat f g h).inv ▷ (assocInv X' Y' Z')) ⊗≫
          (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁ ((assocUnit X' Y' Z').inv) ⊗≫
          𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) := by
  have hv := congrArg Iso.inv (assocInvNat_symm_eq_vmate_weak f g h)
  simp only [vmate, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at hv
  rw [hv]
  bicategory

/-- The inverse unit of `a_{X',Y',Z'}` behind the letter `(f ⊗ g) ⊗ h` is `a`'s square, `a•`'s square and the inverse unit of `a_{X,Y,Z}` in
front of the letter. -/
theorem unitInv_eq_assocNat_assocInvNat_unitInv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' ≫ assocInv X' Y' Z') ⊗≫
        (((f ⊗ₘ g) ⊗ₘ h)) ◁ ((assocUnit X' Y' Z').inv) ⊗≫
        𝟙 (((f ⊗ₘ g) ⊗ₘ h)) =
      𝟙 (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' ≫ assocInv X' Y' Z') ⊗≫
          (assocNat f g h).hom ▷ (assocInv X' Y' Z') ⊗≫
          (assoc X Y Z) ◁ ((assocInvNat f g h).hom) ⊗≫
          (assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
          𝟙 (((f ⊗ₘ g) ⊗ₘ h)) := by
  have hm : 𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ (assocNat f g h).inv ▷ assocInv X' Y' Z' ⊗≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫ 𝟙 ((f ⊗ₘ g) ⊗ₘ h) =
      𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ assoc X Y Z ◁ (assocInvNat f g h).hom ⊗≫ (assocUnit X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ 𝟙 ((f ⊗ₘ g) ⊗ₘ h) :=
    assocNat_inv_unitInv_eq_assocInvNat f g h
  calc _ = 𝟙 (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' ≫ assocInv X' Y' Z') ⊗≫
        ((assocNat f g h).hom ≫ (assocNat f g h).inv) ▷ assocInv X' Y' Z' ⊗≫
        ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          conv_rhs => rw [Iso.hom_inv_id]
          bicategory
    _ = 𝟙 (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' ≫ assocInv X' Y' Z') ⊗≫
        (assocNat f g h).hom ▷ assocInv X' Y' Z' ⊗≫
        (𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ (assocNat f g h).inv ▷ assocInv X' Y' Z' ⊗≫ ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ⊗≫ 𝟙 ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          bicategory
    _ = 𝟙 (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' ≫ assocInv X' Y' Z') ⊗≫
        (assocNat f g h).hom ▷ assocInv X' Y' Z' ⊗≫
        (𝟙 (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ assoc X Y Z ◁ (assocInvNat f g h).hom ⊗≫ (assocUnit X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ⊗≫ 𝟙 ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫
        𝟙 ((f ⊗ₘ g) ⊗ₘ h) := by
          rw [hm]
    _ = _ := by
          bicategory

/-- The right triangle of `X ⊗ a ⊣ X ⊗ a•` with inverse cells as a window: on the letter `X ⊗ a_{Y,Z,W}`,
`whiskerLeftEquivUnit X ((assocCounit Y Z W).symm)` behind and `(whiskerLeftEquivUnit X (assocUnit Y Z W))⁻¹` in front compose to the identity. -/
theorem whiskerLeft_assoc_unitOfCounit_unitInv_window (X Y Z W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        ((𝟙 X ⊗ₘ assoc Y Z W)) ◁ ((whiskerLeftEquivUnit X ((assocCounit Y Z W).symm)).hom) ⊗≫
        (whiskerLeftEquivUnit X (assocUnit Y Z W)).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) =
      𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) := by
  have hu : whiskerLeftEquivUnit X ((assocCounit Y Z W).symm) = (whiskerLeftEquivCounit X (assocCounit Y Z W)).symm := by
    ext
    simp [whiskerLeftEquivUnit, whiskerLeftEquivCounit]
  rw [hu, Iso.symm_hom]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) ⊗≫ 𝟙 ((𝟙 X ⊗ₘ assoc Y Z W)) := whiskerLeft_assoc_counitInv_unitInv_window X Y Z W
    _ = _ := by bicategory

/-- The triangle of `a_{X,Y,Z} ⊗ U_W` in the form `a ◁ ε = η⁻¹ ▷ a`: on `(a ⊗ W) ⊙ (a• ⊗ W) ⊙ (a ⊗ W)`, the counit on the last two letters
equals `whiskerRightEquivCounit ((assocUnit X Y Z).symm) W` on the first two. -/
theorem whiskerRight_assoc_counit_eq_unitInvOfCounit_window (X Y Z W : B) :
    𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W)) ◁ ((whiskerRightEquivCounit (assocCounit X Y Z) W).hom) ⊗≫
        𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) =
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
          (whiskerRightEquivCounit ((assocUnit X Y Z).symm) W).hom ▷ ((assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) := by
  have hz : 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) =
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) := by
    calc _ = (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ≫
          (α_ (assoc X Y Z ⊗ₘ 𝟙 W) (assocInv X Y Z ⊗ₘ 𝟙 W) (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ≫ (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom := by bicategory
      _ = _ := whiskerRightEquiv_assocUnit_assocCounit_left_id X Y Z W
  rw [whiskerRightEquivCounit_symm_eq (assocUnit X Y Z) W, Iso.symm_hom]
  calc _ = 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        ((whiskerRightEquivUnit (assocUnit X Y Z) W).inv ≫ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom) ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫
        𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) := by
          conv_rhs => rw [Iso.inv_hom_id]
          bicategory
    _ = 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫
        (whiskerRightEquivUnit (assocUnit X Y Z) W).inv ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫
        (𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) ⊗≫ (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ⊗≫ (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom ⊗≫ 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W))) ⊗≫
        𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W)) := by
          bicategory
    _ = _ := by
          rw [hz]
          bicategory

end Cattrace.MonoidalBicategory
