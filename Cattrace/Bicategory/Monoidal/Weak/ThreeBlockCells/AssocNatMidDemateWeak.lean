import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocNatMidDemateWeakBookkeeping
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# The middle-slot naturality of `a` de-mated (brick L3 of `pentRev_associahedron`, node lem_pentrev_associahedron; statement FROZEN 2026-11-15 by G3 hand UE)

The demate relation `Dm(θ°, θ')` of PLAN.md §1 for the face f1° of the stub: `θ° = assocInvNat (𝟙 X) (assocInv Y Z W) (𝟙 V)` (the naturality of
`a•` at `(U_X, a•_{Y,Z,W}, U_V)`), `θ' = assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)` (the associahedron's face f1, the naturality of `a` at
`(U_X, a_{Y,Z,W}, U_V)`). Instance in the stub: `(X, Y, Z, W, V) := (V, W, Z, Y, X)`. The landed strong-class `assocNat_assocInv_mid_demate`
(SlotUnitForms/SinkRegroupTensorNest l.411) does not fit, by binder and by letters: see the docstring of the theorem.

Depends on the sibling `AssocNatMidDemateWeakBookkeeping` (the two `tensorFun` bookkeeping identities, proved by G4 hand B3).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The a•-naturality at `a•_{Y,Z,W}` in the middle slot is the demate of the a-naturality at `a_{Y,Z,W}`.** Both squares relate the words
`P = ((U_X ⊗ a_{Y,Z,W}) ⊗ U_V) ⊙ a_{X,Y⊗(Z⊗W),V}` and `Q = a_{X,(Y⊗Z)⊗W,V} ⊙ (U_X ⊗ (a_{Y,Z,W} ⊗ U_V))`. Route (MF's AssocNatFirstDemate template):
the vertical mate along the two outer `a`s (`assocInvNat_symm_eq_vmate_weak`, DC's weak brick AssocInvNatSymmVmateWeak) composed with the horizontal
mate along the moving letter `a_{Y,Z,W} ⊣ a•_{Y,Z,W}` (the pseudonaturality of `a` at the composite `(U, a ⊙ a•, U)` against `assocCounit Y Z W`).

Why the landed strong lemma does not fit. `assocNat_assocInv_mid_demate` (SlotUnitForms/SinkRegroupTensorNest l.411) is stated under
`[MonoidalBicategory B]`, the strong class, while this module and `pentRev_associahedron` are `[MonoidalBicategoryWeak B]`, so it cannot be cited
here; and its letters differ: it relates the two *a*-naturality cells `assocNat (𝟙 W) (assocInv y₁ y₂ T) (𝟙 R)` and
`assocNat (𝟙 W) (assoc y₁ y₂ T) (𝟙 R)` (the horizontal demate along `a_{y₁,y₂,T} ⊣ a•_{y₁,y₂,T}` alone, with the collapses written as
`tensorLeftComp`/`tlWhisk`/`tensorRightComp`/`trWhisk`/`mapId` atoms and unitors), whereas this theorem relates the *a•*-naturality
`assocInvNat (𝟙 X) (assocInv Y Z W) (𝟙 V)` to the *a*-naturality `assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)` in the `Dm` form of PLAN.md §1, whose
word units are the right-nested `compUnit₂` of the letter units. Even on the strong class it would be an input to the horizontal step `hφ`
below only; the vertical mate along the outer `a`s (`assocInvNat_symm_eq_vmate_weak`) is what turns that step into the a•-cell.

Statement FROZEN; proof by MF (G3). -/
theorem assocNat_mid_demate_weak (X Y Z W V : B) :
    (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (assocInvNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom ⊗≫
        (compUnit₂ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V) (assocUnit X (Y ⊗ (Z ⊗ W)) V)).inv =
      (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ assocInv X ((Y ⊗ Z) ⊗ W) V) ⊗≫
        (compUnit₂ (assocUnit X ((Y ⊗ Z) ⊗ W) V) (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V))).inv := by
  -- (1) the pseudonaturality of `a` at the composite `(U_X ⊙ U_X, a• ⊙ a, U_V ⊙ U_V)` is natural in `(λ, ε_a, λ)`
  have hnat : (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (assocCounit Y Z W).hom) ×ₘ (λ_ (𝟙 V)).hom) ▷
        (assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (assocNat (𝟙 X) (𝟙 (Y ⊗ (Z ⊗ W))) (𝟙 V)).hom =
      (assocNat (𝟙 X ≫ 𝟙 X) (assocInv Y Z W ≫ assoc Y Z W) (𝟙 V ≫ 𝟙 V)).hom ≫
        (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (tensorFun B).map₂ ((assocCounit Y Z W).hom ×ₘ (λ_ (𝟙 V)).hom)) :=
    (assocEquiv B).hom.naturality_naturality (a := (X, Y ⊗ (Z ⊗ W), V)) (b := (X, Y ⊗ (Z ⊗ W), V))
      (f := (𝟙 X ≫ 𝟙 X) ×ₘ ((assocInv Y Z W ≫ assoc Y Z W) ×ₘ (𝟙 V ≫ 𝟙 V))) (g := 𝟙 X ×ₘ (𝟙 (Y ⊗ (Z ⊗ W)) ×ₘ 𝟙 V))
      ((λ_ (𝟙 X)).hom ×ₘ ((assocCounit Y Z W).hom ×ₘ (λ_ (𝟙 V)).hom))
  rw [BraidedMonoidalBicategory.assocNat_comp, assocNat_id_id_id_conj] at hnat
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hnat
  -- (2) the two whiskered counits read off (bookkeeping, AssocNatMidDemateWeakBookkeeping)
  have key : (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (λ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).hom ≫ (ρ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).inv =
      (squarePaste (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)) (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))).hom ≫ (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom := by
    rw [← midDemate_nestedCounit_eq, ← midDemate_leftNestedCounit_eq]
    rw [← cancel_epi ((((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ assocInv Y Z W) (𝟙 X ×ₘ assoc Y Z W)) (Iso.refl (𝟙 V ≫ 𝟙 V)))).hom ≫ ((tensorFun B).mapComp ((𝟙 X ⊗ₘ assocInv Y Z W) ×ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ×ₘ 𝟙 V)).hom) ▷ (assoc X (Y ⊗ (Z ⊗ W)) V)), ← cancel_mono ((assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (unitLeftNest X (Y ⊗ (Z ⊗ W)) V).inv)]
    simp only [squarePaste_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv, Category.comp_id]
    exact hnat
  have key' : (squarePaste (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)) (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))).hom =
      (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (λ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).hom ≫ (ρ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).inv ≫ (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv := by
    rw [← cancel_mono ((assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom), ← key]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  -- (3) the triangle laws of the three letters
  have tri_a := assocUnit_assocCounit_left Y Z W
  have triL2 := whiskerLeftEquiv_left_triangle X (whiskerRightEquivUnit (assocUnit Y Z W) V)
    (whiskerRightEquivCounit (assocCounit Y Z W) V) (whiskerRightEquiv_left_triangle (assocUnit Y Z W) (assocCounit Y Z W) tri_a V)
  have triL1 := whiskerRightEquiv_left_triangle (whiskerLeftEquivUnit X (assocUnit Y Z W))
    (whiskerLeftEquivCounit X (assocCounit Y Z W)) (whiskerLeftEquiv_left_triangle X (assocUnit Y Z W) (assocCounit Y Z W) tri_a) V
  -- the right triangle of `U_X ⊗ (a ⊗ U_V) ⊣ U_X ⊗ (a• ⊗ U_V)`, inverted
  have tri2 : (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv =
      (λ_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).hom ≫ (ρ_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).inv := by
    have tr := (adjOfTriangle (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)) (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)) triL2).right_triangle_explicit
    simp only [adjOfTriangle] at tr
    rw [← cancel_epi ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).hom ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).inv ≫ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)))]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv]
    rw [reassoc_of% tr]
    simp
  -- the left triangle of `(U_X ⊗ a) ⊗ U_V ⊣ (U_X ⊗ a•) ⊗ U_V`, inverted
  have tri1 : ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).inv ≫ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) =
      (ρ_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (λ_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).inv := by
    rw [← cancel_epi ((whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).hom ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom)]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% triL1]
    simp
  have tri4 := assocCounit_inv_assocUnit_inv_right X (Y ⊗ (Z ⊗ W)) V
  -- (4) the horizontal demate: `a_{(U,a•,U)}⁻¹` through `a_{(U,a,U)}` with the counit of `s₃` and the unit of `s₄'`
  have hφ : (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).inv = (𝟙 ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ⊗≫ 𝟙 (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V))) := by
    rw [← cancel_mono (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom, Iso.inv_hom_id]
    symm
    calc _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom) ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ⊗≫
          ((((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ≫ (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom) ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ⊗≫
          ((assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom ▷ ((𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (squarePaste (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)) (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ⊗≫
          ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ⊗≫ 𝟙 _ := by
          rw [squarePaste_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ ((whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom) ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫
          (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv) ⊗≫ 𝟙 _ := by
          rw [key']
          bicategory
      _ = 𝟙 _ := by
          rw [Iso.inv_hom_id, id_whiskerRight, tri2]
          bicategory
  -- (5) the vertical mate: `a•`'s naturality at `a•` through `a`'s naturality at `a•` (DC's `assocInvNat_symm_eq_vmate_weak`)
  have hθ : (assocInvNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom =
      (((λ_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).inv ≫ (assocCounit X (Y ⊗ (Z ⊗ W)) V).inv ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (α_ (assocInv X (Y ⊗ (Z ⊗ W)) V) (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).hom ≫ (assocInv X (Y ⊗ (Z ⊗ W)) V) ◁ (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).inv ≫ (α_ (assocInv X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) (assoc X ((Y ⊗ Z) ⊗ W) V)).inv) ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ≫
        (α_ ((assocInv X (Y ⊗ (Z ⊗ W)) V) ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) (assoc X ((Y ⊗ Z) ⊗ W) V) (assocInv X ((Y ⊗ Z) ⊗ W) V)).hom ≫ ((assocInv X (Y ⊗ (Z ⊗ W)) V) ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ◁ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ≫ (ρ_ ((assocInv X (Y ⊗ (Z ⊗ W)) V) ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V))).hom := by
    have h1 : (assocInvNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom = (vmate (assocCounit X (Y ⊗ (Z ⊗ W)) V) (assocUnit X ((Y ⊗ Z) ⊗ W) V) (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).symm).inv := by
      rw [← assocInvNat_symm_eq_vmate_weak]; rfl
    rw [h1, ← cancel_epi (vmate (assocCounit X (Y ⊗ (Z ⊗ W)) V) (assocUnit X ((Y ⊗ Z) ⊗ W) V) (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).symm).hom, Iso.hom_inv_id, vmate_hom]
    simp only [Iso.symm_inv, Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  -- (6) the word units unfolded
  have hP : (compUnit₂ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V) (assocUnit X (Y ⊗ (Z ⊗ W)) V)).inv =
      ((α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) ((assocInv X (Y ⊗ (Z ⊗ W)) V) ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V))).hom ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (((α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (assocInv X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).inv ≫ (assocUnit X (Y ⊗ (Z ⊗ W)) V).inv ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ≫ (λ_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)).hom)) ≫ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv := rfl
  have hQ : (compUnit₂ (assocUnit X ((Y ⊗ Z) ⊗ W) V) (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V))).inv =
      ((α_ (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V))).hom ≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ (((α_ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (assocInv X ((Y ⊗ Z) ⊗ W) V)).inv ≫ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ≫ (λ_ (assocInv X ((Y ⊗ Z) ⊗ W) V)).hom)) ≫ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv := rfl
  -- (7) the demate relation: two snakes (`s₄`, `s₃`) and the coherence
  rw [hθ, hφ, hP, hQ]
  calc _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ ((assoc X (Y ⊗ (Z ⊗ W)) V) ◁ ((assocCounit X (Y ⊗ (Z ⊗ W)) V).inv ▷ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V)))) ⊗≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (assocInv X (Y ⊗ (Z ⊗ W)) V)) ◁ ((𝟙 ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ⊗≫ 𝟙 (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V))) ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ⊗≫ 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ≫ (assocUnit X (Y ⊗ (Z ⊗ W)) V).inv ▷ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ⊗≫ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ ((assoc X (Y ⊗ (Z ⊗ W)) V) ◁ ((assocCounit X (Y ⊗ (Z ⊗ W)) V).inv ▷ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V)))) ⊗≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ ((assocUnit X (Y ⊗ (Z ⊗ W)) V).inv ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ≫ 𝟙 ((X ⊗ (Y ⊗ (Z ⊗ W))) ⊗ V) ◁ ((𝟙 ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ⊗≫ 𝟙 (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V))) ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ⊗≫ 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V))) ⊗≫ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (((assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (assocCounit X (Y ⊗ (Z ⊗ W)) V).inv ≫ (α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (assocInv X (Y ⊗ (Z ⊗ W)) V) (assoc X (Y ⊗ (Z ⊗ W)) V)).inv ≫ (assocUnit X (Y ⊗ (Z ⊗ W)) V).inv ▷ (assoc X (Y ⊗ (Z ⊗ W)) V)) ▷ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V))) ⊗≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ ((𝟙 ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ ((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ⊗≫ (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V)) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ⊗≫ 𝟙 (((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X ((Y ⊗ Z) ⊗ W) V))) ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ⊗≫ 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ⊗≫ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V))) ⊗≫
          ((((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V)) ◁ (((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V) ⊗≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ ((whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ⊗≫ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ⊗≫ 𝟙 (𝟙 ((X ⊗ ((Y ⊗ Z) ⊗ W)) ⊗ V))) ≫ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv ▷ 𝟙 ((X ⊗ ((Y ⊗ Z) ⊗ W)) ⊗ V)) ⊗≫ 𝟙 _ := by
        rw [tri4]
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ ((whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V))) ⊗≫
          ((whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv ▷ (((((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ≫ 𝟙 ((X ⊗ ((Y ⊗ Z) ⊗ W)) ⊗ V) ◁ (((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V) ⊗≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ ((whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ⊗≫ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ⊗≫ 𝟙 (𝟙 ((X ⊗ ((Y ⊗ Z) ⊗ W)) ⊗ V)))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).inv ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).inv ≫ (whiskerRightEquivUnit (whiskerLeftEquivUnit X (assocUnit Y Z W)) V).inv ▷ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)) ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ⊗≫ (((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V) ⊗≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ ((whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).inv ▷ (assocInv X ((Y ⊗ Z) ⊗ W) V)) ⊗≫ (assocUnit X ((Y ⊗ Z) ⊗ W) V).inv ⊗≫ 𝟙 (𝟙 ((X ⊗ ((Y ⊗ Z) ⊗ W)) ⊗ V))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tri1]
        bicategory

end Cattrace.MonoidalBicategory
