import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The associahedron solved for the a-cell `T ⟶ S₁` (brick A of `pentRev_associahedron`, node lem_pentrev_associahedron; statement FROZEN 2026-11-15 by G3 hand UE)

The class axiom `MonoidalBicategoryWeak.associahedron X Y Z W V` reads `f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 = g1 ≫ g2 ≫ g3 ≫ g4` (faces as in Weak/Basic l.77–120,
whiskered, `⊗≫` glue). Solved for the two cells `T ⟶ S₁` (`T` the right-clustered word, `S₁` the source word after f1): `g4⁻¹ ≫ g3⁻¹ ≫ g2⁻¹ ≫ g1⁻¹ ≫ f1 =
f5⁻¹ ≫ f4⁻¹ ≫ f3⁻¹ ≫ f2⁻¹`, the faces inverted piece by piece (`C ◁ (θ.hom ▷ D)` ↦ `C ◁ (θ.inv ▷ D)`, `(u ≫ v)` ↦ `(v⁻¹ ≫ u⁻¹)`). This is the a-cell both sides
of `pentRev_associahedron` de-mate to (PLAN.md §1), at the letters `(V, W, Z, Y, X)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The associahedron in inverse form**: `g4⁻¹ ⊗≫ g3⁻¹ ⊗≫ g2⁻¹ ⊗≫ g1⁻¹ ⊗≫ f1 = f5⁻¹ ⊗≫ f4⁻¹ ⊗≫ f3⁻¹ ⊗≫ f2⁻¹` as cells `T ⟶ S₁`. From
`MonoidalBicategoryWeak.associahedron X Y Z W V` by `cancel_epi`/`cancel_mono` of the iso faces (`Iso.hom_inv_id` of the whiskered pieces) and `bicategory` for
the glue, one face per calc step. Statement FROZEN; proof by a G2-routed hand. -/
theorem associahedron_inv_form (X Y Z W V : B) :
    𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁
          ((tensorIdLeft X Y (assoc Z W V)).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).hom) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷
          (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
          ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫
          (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) =
      𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷
          (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁
          (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫
          (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
  have h := MonoidalBicategoryWeak.associahedron X Y Z W V
  -- the whiskered iso faces cancel pairwise (`g ≫ g⁻¹ = 𝟙`, `f ≫ f⁻¹ = 𝟙`)
  have c4 : (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (pentagonator (X ⊗ Y) Z W V).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) = 𝟙 _ := hom_inv_whiskerRight _ _
  have c3 : (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((tensorIdLeft X Y (assoc Z W V)).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).hom) = 𝟙 _ := by
    simp only [← whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id]
  have c2 : (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  have c1 : (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) = 𝟙 _ := hom_inv_whiskerRight _ _
  have d5 : assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv = 𝟙 _ := whiskerLeft_hom_inv _ _
  have d4 : ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) = 𝟙 _ := by
    simp only [← comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, id_whiskerRight]
  have d3 : ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  have d2 : ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv = 𝟙 _ := by
    simp only [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  -- the axiom's right side is an iso of the hom-category: cancel it on the left
  have hG : IsIso (𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V)))) := by
    simp only [bicategoricalComp]; infer_instance
  rw [← cancel_epi (𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V))))]
  calc (𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V)))) ≫
      (𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((tensorIdLeft X Y (assoc Z W V)).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).hom) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))))
      = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        ((pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (pentagonator (X ⊗ Y) Z W V).inv ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((tensorIdLeft X Y (assoc Z W V)).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).hom) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((tensorIdLeft X Y (assoc Z W V)).inv ▷ assoc X Y (Z ⊗ (W ⊗ V)) ≫ (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).hom)) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [c4]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [c3]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (tensorRightIso₃₂ (pentagonator X Y Z W) V).inv ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [c2]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [c1]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [d2]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [d3]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        (((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [d4]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv) ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) := by
        rw [d5]; bicategory
    _ = (𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).hom) ≫
      (𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) := by
        bicategory
    _ = (𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V)))) ≫
      (𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).inv ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) := by
        rw [h]

end Cattrace.MonoidalBicategory
