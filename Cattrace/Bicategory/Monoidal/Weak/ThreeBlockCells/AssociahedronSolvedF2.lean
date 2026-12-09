import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The associahedron solved for its face f2 = `X ⊗ π_(Y,Z,W,V)` (brick B0 of R4b `openingsResidue_tail_pentagon_pair_z`; G1 hand RB, 2026-11-17)

The class axiom `MonoidalBicategoryWeak.associahedron X Y Z W V` reads `f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 = g1 ≫ g2 ≫ g3 ≫ g4` (faces as in Weak/Basic l. 77–120,
whiskered, `⊗≫` glue). Solved for the face `f2 = ((a_(X,Y,Z) ⊗ U_W) ⊗ U_V) ◁ (a_(X,Y⊗Z,W) ⊗ U_V) ◁ a_(X,(Y⊗Z)⊗W,V) ◁ tensorLeftIso₃₂ X π_(Y,Z,W,V)`, the face the
K5 cell `closeRebracket` of the three-block canonical form is the mate of (R4b, `TailPentagonPairZ`): `f2 = f1⁻¹ ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ f5⁻¹ ≫ f4⁻¹ ≫ f3⁻¹`,
each inverted face letter by letter (`C ◁ (θ.hom ▷ D)` ↦ `C ◁ (θ.inv ▷ D)`, `(u ≫ v) ▷ D` ↦ `(v⁻¹ ≫ u⁻¹) ▷ D`), as 2-cells from the word after f1,
`S₁ = ((a ⊗ U) ⊗ U) ⊙ (a ⊗ U) ⊙ a_(X,(Y⊗Z)⊗W,V) ⊙ (U_X ⊗ (a_(Y,Z,W) ⊗ U_V)) ⊙ (U_X ⊗ a_(Y,Z⊗W,V)) ⊙ (U_X ⊗ (U_Y ⊗ a_(Z,W,V)))`, to the word after f2,
`S₂ = ((a ⊗ U) ⊗ U) ⊙ (a ⊗ U) ⊙ a_(X,(Y⊗Z)⊗W,V) ⊙ (U_X ⊗ a_(Y⊗Z,W,V)) ⊙ (U_X ⊗ a_(Y,Z,W⊗V))`. The pattern of UE's `associahedron_inv_form`
(AssociahedronInvForm): the whiskered iso faces cancel pairwise, `bicategory` for the glue. No cast, no `sorry`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The associahedron solved for `f2 = X ⊗ π_(Y,Z,W,V)`**: `f2 = 𝟙 S₁ ⊗≫ f1⁻¹ ⊗≫ g1 ⊗≫ g2 ⊗≫ g3 ⊗≫ g4 ⊗≫ f5⁻¹ ⊗≫ f4⁻¹ ⊗≫ f3⁻¹ ⊗≫ 𝟙 S₂` as cells
`S₁ ⟶ S₂` (faces and letters of `MonoidalBicategoryWeak.associahedron X Y Z W V`, Weak/Basic l. 92–120). From the axiom: `f2 = (f1⁻¹ ≫ f1) ≫ f2 ≫
(f3 ≫ f4 ≫ f5) ≫ (f5⁻¹ ≫ f4⁻¹ ≫ f3⁻¹)` (`inv_hom_whiskerRight`, `hom_inv_whiskerRight`, `whiskerLeft_hom_inv` of the whiskered pieces), the axiom replaces
`f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5` by `g1 ≫ g2 ≫ g3 ≫ g4`; `bicategory` for the glue at each step. -/
theorem associahedron_solved_f2 (X Y Z W V : B) :
    ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom =
      𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) := by
  have h := MonoidalBicategoryWeak.associahedron X Y Z W V
  have c1 : ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) = 𝟙 _ := by
    simp only [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  have c3 : ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  have c4 : ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) = 𝟙 _ := by
    simp only [← comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, id_whiskerRight]
  have c5 : assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv = 𝟙 _ := whiskerLeft_hom_inv _ _
  calc ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom
      = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) := by
        rw [c1, c3]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        (((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) := by
        rw [c4]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv) ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) := by
        rw [c5]; bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        (𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫ assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).hom) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) := by
        bicategory
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        (𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V)))) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) := by
        rw [h]
    _ = 𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
        (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
        (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
        (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
        assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).inv ⊗≫
        (assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((pentagonator X (Y ⊗ Z) W V).inv ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
        𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫ assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) := by
        bicategory

end Cattrace.MonoidalBicategory
