import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocNatFirstDemateMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The last-slot naturality of `a` de-mated (brick L4 of `pentRev_associahedron`, node lem_pentrev_associahedron; statement FROZEN 2026-11-15 by G3 hand UE)

The demate relation `Dm(θ°, θ')` of PLAN.md §1 for the face f4° of the stub: `θ° = assocInvNat (𝟙 X) (𝟙 Y) (assocInv Z W V) ≫ a• ◁ tensorIdLeft`
(the a•-naturality at `(U_X, U_Y, a•_{Z,W,V})` with the unit constraint), `θ' = (g3)⁻¹`, the inverse of the associahedron's face
`g3 = (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V))⁻¹ ≫ tensorIdLeft ▷ a`. Instance in the stub: `(X, Y, Z, W, V) := (V, W, Z, Y, X)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `whiskerLeftEquivUnit X ε.symm = (whiskerLeftEquivCounit X ε).symm`: the unit of the whiskered equivalence built from an inverted counit is
the inverted whiskered counit (the fourth of EE's `…_symm_eq` identities, SortBotLevelsCoevUnitTensorPentMirrorAxiom; the other three are landed).
Private helper of G4 hand B7 for `assocNat_last_demate_weak`. -/
private theorem whiskerLeftEquivUnit_symm_eq_mirror_g4 (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerLeftEquivUnit X ε.symm = (whiskerLeftEquivCounit X ε).symm := by
  ext
  simp [whiskerLeftEquivUnit, whiskerLeftEquivCounit]

/-- **The a•-naturality at `a•_{Z,W,V}` in the last slot is the demate of the a-naturality at `a_{Z,W,V}`.** Words `P = (U_{X⊗Y} ⊗ a_{Z,W,V}) ⊙ a_{X,Y,Z⊗(W⊗V)}`,
`Q = a_{X,Y,(Z⊗W)⊗V} ⊙ (U_X ⊗ (U_Y ⊗ a_{Z,W,V}))`. Route: the LANDED horizontal mate `assocNat_assocInv_first_demate_mirror X Y Z W V`
(AssocNatFirstDemateMirror: `assocInvNatLast X Y (assoc Z W V)` against `assocInvNatLast X Y (assocInv Z W V)`, with `assocInvNat_eq_assocInvNatLast`,
SortBotLevelsBoxesBridgesMirror l.210) composed with the vertical mate `assocInvNat_symm_eq_vmate_weak (𝟙 X) (𝟙 Y) (assoc Z W V)`
(DC's weak brick AssocInvNatSymmVmateWeak; the Symmetric-binder `assocInvNat_symm_eq_vmate` is not citable here). Statement FROZEN; proof by a G2-routed hand. -/
theorem assocNat_last_demate_weak (X Y Z W V : B) :
    ((𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) ◁
          ((assocInvNat (𝟙 X) (𝟙 Y) (assocInv Z W V)).hom ≫
            assocInv X Y (Z ⊗ (W ⊗ V)) ◁ (tensorIdLeft X Y (assocInv Z W V)).hom) ⊗≫
        (compUnit₂ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocUnit X Y (Z ⊗ (W ⊗ V)))).inv =
      ((tensorIdLeft X Y (assoc Z W V)).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).hom) ▷
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z W V)) ≫ assocInv X Y ((Z ⊗ W) ⊗ V)) ⊗≫
        (compUnit₂ (assocUnit X Y ((Z ⊗ W) ⊗ V)) (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V)))).inv := by
  -- B7 (G4), 2026-11-15. Letters: E = assoc Z W V, a = assoc X Y (Z⊗(W⊗V)), b = assoc X Y ((Z⊗W)⊗V); UE = U_{X⊗Y} ⊗ E, UUE = U_X ⊗ (U_Y ⊗ E);
  -- P = UE ≫ a, Q = b ≫ UUE, Γ = k16Gen X Y E : Q ≅ P (the a-form, f4/g3 of the axiom), L = assocInvNatLast X Y E (a•-form at the a-letter),
  -- L• = assocInvNatLast X Y E• (a•-form at the a•-letter) = θ°. Route: L• = vmate_{UUE,UE} L (the LANDED third-slot brick, inverted by the
  -- uniqueness of mates), L⁻¹ = vmate_{b,a} Γ (DC's brick + (G2)), the composite of the two vertical mates IS the full mate of Γ along the
  -- stub's nests (one coherence step), and `fullMate_whiskerLeft_demate` is the demate law.
  -- (0) the triangles of the letters `E`, `UE`, `UUE` (left; and the right one of `UE`, from the left one)
  have triE := assocUnit_assocCounit_left Z W V
  have triUE := left_triangle_comp_of_explicit (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V))
    (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)) (whiskerLeftEquiv_left_triangle (X ⊗ Y) _ _ triE)
  have triUEr : (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom ⊗≫
        (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) =
      (ρ_ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V)).hom ≫ (λ_ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V)).inv :=
    right_triangle_of_left_triangle _ _ triUE
  have triUUE := whiskerLeftEquiv_left_triangle X _ _ (whiskerLeftEquiv_left_triangle Y _ _ triE)
  have triUUE' := left_triangle_comp_of_explicit (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V)))
    (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y (assocCounit Z W V))) triUUE
  -- (1) the LANDED third-slot horizontal demate (AssocNatFirstDemateMirror), its unit/counit nests read as `η_UUE` and `ε_UE`
  have hbrick := assocNat_assocInv_first_demate_mirror V W Z Y X
  rw [whiskerLeftEquivCounit_symm_eq, whiskerLeftEquivCounit_symm_eq, whiskerLeftEquivUnit_symm_eq_mirror_g4] at hbrick
  simp only [Iso.symm_inv] at hbrick
  -- (2) `assocInvNatLast X Y E` is `assocInvNat (𝟙 X) (𝟙 Y) E` followed by `b• ◁ tensorIdLeft` (its definition), inverted
  have hL : (assocInvNatLast X Y (assoc Z W V)).symm =
      whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V)) (tensorIdLeft X Y (assoc Z W V)).symm ≪≫
        (assocInvNat (𝟙 X) (𝟙 Y) (assoc Z W V)).symm := by
    ext; simp [assocInvNatLast]
  -- (3) the vertical mate along `b ⊣ b•`, `a ⊣ a•`: `L⁻¹` is the mate of `Γ = k16Gen X Y E` (DC's `assocInvNat_symm_eq_vmate_weak`, (G2))
  have hA1 : (vmate (assocCounit X Y ((Z ⊗ W) ⊗ V)) (assocUnit X Y (Z ⊗ (W ⊗ V))) (k16Gen X Y (assoc Z W V))).hom =
      (assocInvNatLast X Y (assoc Z W V)).inv := by
    rw [show k16Gen X Y (assoc Z W V) = (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).symm ≪≫
        whiskerRightIso (tensorIdLeft X Y (assoc Z W V)) (assoc X Y (Z ⊗ (W ⊗ V))) from rfl,
      vmate_trans_whiskerRightIso, ← assocInvNat_symm_eq_vmate_weak, ← hL]
    rfl
  -- (4) θ° = L• is the vertical mate along `UUE ⊣ UUE•`, `UE ⊣ UE•` of `L`: the brick (1) inverted by the uniqueness of mates
  -- (`eq_vmate_of_whiskerLeft`): two exchanges, the cancellation of `η_UUE`, the right triangle of `UE`
  have hi : assocInvNatLast X Y (assocInv Z W V) =
      vmate (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y (assocCounit Z W V)))
        (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocInvNatLast X Y (assoc Z W V)) := by
    apply eq_vmate_of_whiskerLeft _ (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))) triUUE'
    rw [hbrick]
    have ex1 := whisker_exchange (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))).inv
      (assocInv X Y ((Z ⊗ W) ⊗ V) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom)
    have ex2 := whisker_exchange (assocInvNatLast X Y (assocInv Z W V)).hom (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom
    symm
    calc _ = 𝟙 _ ⊗≫
          ((whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))).inv ▷ (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ 𝟙 _) ≫
            𝟙 _ ◁ (assocInv X Y ((Z ⊗ W) ⊗ V) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom)) ⊗≫
          ((whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))).hom ▷
            (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V))) ▷ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ◁ ((assocInvNatLast X Y (assocInv Z W V)).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V))) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫
          (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ assocInv X Y (Z ⊗ (W ⊗ V))) ◁ (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)).hom) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫
          (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z W V))) ◁
              (assocInv X Y ((Z ⊗ W) ⊗ V) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom) ≫
            (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))).inv ▷
              (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ≫ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V)))) ⊗≫
          ((whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))).hom ▷
            (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V))) ▷ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ◁ ((assocInvNatLast X Y (assocInv Z W V)).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V))) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫
          (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ assocInv X Y (Z ⊗ (W ⊗ V))) ◁ (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)).hom) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫ 𝟙 _ := by
          rw [← ex1]
      _ = 𝟙 _ ⊗≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z W V))) ◁
            (assocInv X Y ((Z ⊗ W) ⊗ V) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom) ⊗≫
          (((whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))).inv ≫
              (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))).hom) ▷
            (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ≫ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V)))) ⊗≫
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ◁ ((assocInvNatLast X Y (assocInv Z W V)).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V))) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫
          (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ assocInv X Y (Z ⊗ (W ⊗ V))) ◁ (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)).hom) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ◁
            (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z W V)) ≫ assocInv X Y ((Z ⊗ W) ⊗ V)) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom ≫
              (assocInvNatLast X Y (assocInv Z W V)).hom ▷ ((𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ≫ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V))) ⊗≫
          (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ assocInv X Y (Z ⊗ (W ⊗ V))) ◁ (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)).hom) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
      _ = 𝟙 _ ⊗≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ◁
            ((assocInvNatLast X Y (assocInv Z W V)).hom ▷ 𝟙 _ ≫
              (assocInv X Y (Z ⊗ (W ⊗ V)) ≫ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V)) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom) ⊗≫
          (((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ assocInv X Y (Z ⊗ (W ⊗ V))) ◁ (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)).hom) ▷
            (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ⊗≫ 𝟙 _ := by
          rw [ex2]
      _ = 𝟙 _ ⊗≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ◁ (assocInvNatLast X Y (assocInv Z W V)).hom ⊗≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ◁ (assocInv X Y (Z ⊗ (W ⊗ V)) ◁
            ((𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V) ◁ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)).hom ⊗≫
              (whiskerLeftEquivCounit (X ⊗ Y) (assocCounit Z W V)).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ assocInv Z W V))) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [triUEr]; bicategory
  -- (5) the two vertical mates compose to the full mate of `Γ` along the stub's nests: the same five cells
  -- (η_UE, η_a, Γ⁻¹, ε_b, ε_UUE) in the same order and contexts — one coherence step
  have hA2 : (vmate (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y (assocCounit Z W V)))
        (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocInvNatLast X Y (assoc Z W V))).hom =
      (fullMate (compCounit₂ (assocCounit X Y ((Z ⊗ W) ⊗ V)) (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y (assocCounit Z W V))))
        (compUnit₂ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocUnit X Y (Z ⊗ (W ⊗ V)))) (k16Gen X Y (assoc Z W V))).hom := by
    rw [vmate_hom, ← hA1, vmate_hom]
    simp only [fullMate, compUnit₂, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  -- (6) `Γ⁻¹` as the stub writes it
  have hΓ : (k16Gen X Y (assoc Z W V)).inv =
      (tensorIdLeft X Y (assoc Z W V)).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).hom := by
    simp [k16Gen]
  -- (7) the demate law: `fullMate_whiskerLeft_demate` with the left triangle of `Q = b ≫ UUE` (`compUnit₂` of the letters' triangles)
  have hdm := fullMate_whiskerLeft_demate
    (compCounit₂ (assocCounit X Y ((Z ⊗ W) ⊗ V)) (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y (assocCounit Z W V))))
    (compUnit₂ (assocUnit X Y ((Z ⊗ W) ⊗ V)) (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V))))
    (compUnit₂ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocUnit X Y (Z ⊗ (W ⊗ V))))
    (compUnit₂_left_triangle _ _ _ _ (assocUnit_assocCounit_left X Y ((Z ⊗ W) ⊗ V)) triUUE) (k16Gen X Y (assoc Z W V))
  -- (8) assembly: θ° ↦ the full mate ((4), (5)), `Γ⁻¹` folded, `⊗≫` is `≫` here
  have hθ : (assocInvNat (𝟙 X) (𝟙 Y) (assocInv Z W V)).hom ≫ assocInv X Y (Z ⊗ (W ⊗ V)) ◁ (tensorIdLeft X Y (assocInv Z W V)).hom =
      (fullMate (compCounit₂ (assocCounit X Y ((Z ⊗ W) ⊗ V)) (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y (assocCounit Z W V))))
        (compUnit₂ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocUnit X Y (Z ⊗ (W ⊗ V)))) (k16Gen X Y (assoc Z W V))).hom := by
    rw [← hA2, ← hi]
    rfl
  rw [hθ, ← hΓ]
  calc _ = ((𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) ◁
          (fullMate (compCounit₂ (assocCounit X Y ((Z ⊗ W) ⊗ V)) (whiskerLeftEquivCounit X (whiskerLeftEquivCounit Y (assocCounit Z W V))))
            (compUnit₂ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocUnit X Y (Z ⊗ (W ⊗ V)))) (k16Gen X Y (assoc Z W V))).hom ≫
        (compUnit₂ (whiskerLeftEquivUnit (X ⊗ Y) (assocUnit Z W V)) (assocUnit X Y (Z ⊗ (W ⊗ V)))).inv := by
        bicategory
    _ = (k16Gen X Y (assoc Z W V)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assocInv Z W V)) ≫ assocInv X Y ((Z ⊗ W) ⊗ V)) ≫
        (compUnit₂ (assocUnit X Y ((Z ⊗ W) ⊗ V)) (whiskerLeftEquivUnit X (whiskerLeftEquivUnit Y (assocUnit Z W V)))).inv := hdm
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory
