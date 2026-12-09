import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The triangle kit, parent-clean

G3 hand BU, 2026-11-18 (the lead's GO of 01:24Z; PLAN.md §13.2, the cut for BL's junction `jQ` and for `FullMateVarCommute`).
The five facts `FullMateVarCommute` took from `SlotUnitForms.Syllepsis` and `Weak.ThreeBlockCells.FullMateDemate` — whose import
cones reach the parent `Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak` through `SlotUnitForms → … → UnitEndomorphismComparison` —
re-proved here from parent-clean modules only (`VerticalMate` 11, `AdjunctionTriangle` 1, `AdjunctionTransport` 14, `AssocEquivTriangles` 16;
nothing from `SlotUnitForms.*`, `UnitIdentity*`, `EvalGen*`, `UnitEndomorphism*`). Every statement is EQUIVALENT to its twin but textually
different (rule 5); the twins are named in the docstrings.

| here | twin |
|---|---|
| `leftZigzag_eq_explicit` (the converter) | — (the `simp only [leftZigzag, bicategoricalComp]; bicategory` step inside `adjOfTriangle`) |
| `adjOfLeftTriangle` (def) | `adjOfTriangle` (Syllepsis, section FullMate) |
| `compUnit₂_leftZigzag` | `compUnit₂_left_triangle` (Syllepsis), stated in Mathlib's `leftZigzag` form |
| `whiskerLeftEquiv_assoc_left_triangle`, `whiskerRightEquiv_assoc_left_triangle` (explicit form, the instances at `a_{X,Y,Z}`) | ALIASES of DS's parent-clean `whiskerLeft/RightEquiv_assocUnit_assocCounit_left` (`AssocEquivTriangles` l. 155 / l. 108, the owners), kept under the first kit's names; Syllepsis's generic `whiskerLeft/RightEquiv_left_triangle` and RB's `leftZigzag` forms (`SlotMateKit2`, not parent-clean) are NOT restated (rule 5) |
| `fullMate_whiskerLeft_demate'` (sides swapped) | `fullMate_whiskerLeft_demate` (FullMateDemate) |
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- Mathlib's `leftZigzag η ε` is the explicit left triangle composite `η ▷ s ≫ α ≫ s ◁ ε`. -/
theorem leftZigzag_eq_explicit {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b) :
    leftZigzag η.hom ε.hom = η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom := by
  simp only [leftZigzag, bicategoricalComp]; bicategory

/-- An adjoint equivalence `(s, t, η, ε)` with the explicit left triangle, as a Mathlib `Adjunction` (the right triangle by
`right_triangle_of_left_triangle`). The twin of Syllepsis's `adjOfTriangle`, parent-clean. -/
def adjOfLeftTriangle {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) : s ⊣ t where
  unit := η.hom
  counit := ε.hom
  left_triangle := by rw [leftZigzag_eq_explicit, tri]
  right_triangle := right_triangle_of_left_triangle η ε (by rw [leftZigzag_eq_explicit, tri])

@[simp] theorem adjOfLeftTriangle_unit {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) :
    (adjOfLeftTriangle η ε tri).unit = η.hom := rfl

@[simp] theorem adjOfLeftTriangle_counit {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) :
    (adjOfLeftTriangle η ε tri).counit = ε.hom := rfl

/-- The composite `(s₁ ≫ s₂, t₂ ≫ t₁)` with `compUnit₂`, `compCounit₂` satisfies the left triangle identity when its factors do, in
Mathlib's `leftZigzag` form (the twin of Syllepsis's `compUnit₂_left_triangle`; the explicit form by `leftZigzag_eq_explicit`). -/
theorem compUnit₂_leftZigzag {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c)
    (tri₁ : η₁.hom ▷ s₁ ≫ (α_ s₁ t₁ s₁).hom ≫ s₁ ◁ ε₁.hom = (λ_ s₁).hom ≫ (ρ_ s₁).inv)
    (tri₂ : η₂.hom ▷ s₂ ≫ (α_ s₂ t₂ s₂).hom ≫ s₂ ◁ ε₂.hom = (λ_ s₂).hom ≫ (ρ_ s₂).inv) :
    leftZigzag (compUnit₂ η₁ η₂).hom (compCounit₂ ε₁ ε₂).hom = (λ_ (s₁ ≫ s₂)).hom ≫ (ρ_ (s₁ ≫ s₂)).inv := by
  have h := (Bicategory.Adjunction.comp (adjOfLeftTriangle η₁ ε₁ tri₁) (adjOfLeftTriangle η₂ ε₂ tri₂)).left_triangle
  have hu : (compUnit₂ η₁ η₂).hom =
      Bicategory.Adjunction.compUnit (adjOfLeftTriangle η₁ ε₁ tri₁) (adjOfLeftTriangle η₂ ε₂ tri₂) := by
    simp only [compUnit₂, Bicategory.Adjunction.compUnit, adjOfLeftTriangle, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hc : (compCounit₂ ε₁ ε₂).hom =
      Bicategory.Adjunction.compCounit (adjOfLeftTriangle η₁ ε₁ tri₁) (adjOfLeftTriangle η₂ ε₂ tri₂) := by
    simp only [compCounit₂, Bicategory.Adjunction.compCounit, adjOfLeftTriangle, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [hu, hc]
  simpa [Bicategory.Adjunction.comp] using h

/-- The full reversal de-mated on the left along `G`, with the sides swapped: `Γ⁻¹ ▷ F' ≫ ηF⁻¹ = G ◁ Γ^• ≫ ηG⁻¹` (the twin of
FullMateDemate's `fullMate_whiskerLeft_demate`, parent-clean; generic over a bicategory, the left triangle of `F ⊣ F'`). -/
theorem fullMate_whiskerLeft_demate' {X Y : C} {F G : X ⟶ Y} {F' G' : Y ⟶ X}
    (εF : F' ≫ F ≅ 𝟙 Y) (ηF : 𝟙 X ≅ F ≫ F') (ηG : 𝟙 X ≅ G ≫ G')
    (triF : ηF.hom ▷ F ≫ (α_ F F' F).hom ≫ F ◁ εF.hom = (λ_ F).hom ≫ (ρ_ F).inv) (Γ : F ≅ G) :
    Γ.inv ▷ F' ≫ ηF.inv = G ◁ (fullMate εF ηG Γ).hom ≫ ηG.inv := by
  have h1 : ηF.inv ▷ F ≫ (λ_ F).hom = (α_ F F' F).hom ≫ F ◁ εF.hom ≫ (ρ_ F).hom := by
    have h := reassoc_of% triF
    rw [← cancel_epi (ηF.hom ▷ F), h, ← Category.assoc, hom_inv_whiskerRight, Category.id_comp]
    simp
  symm
  rw [← cancel_epi (Γ.hom ▷ F'), hom_inv_whiskerRight_assoc, ← whisker_exchange_assoc]
  calc F ◁ (fullMate εF ηG Γ).hom ≫ Γ.hom ▷ G' ≫ ηG.inv
      = 𝟙 _ ⊗≫ (F ≫ F') ◁ (ηG.hom ≫ Γ.inv ▷ G') ⊗≫ F ◁ (εF.hom ▷ G') ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        simp only [fullMate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ F') ◁ (ηG.hom ≫ Γ.inv ▷ G') ⊗≫ (ηF.inv ▷ F ≫ (λ_ F).hom) ▷ G' ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        rw [h1]; bicategory
    _ = 𝟙 _ ⊗≫ ((F ≫ F') ◁ (ηG.hom ≫ Γ.inv ▷ G') ≫ ηF.inv ▷ (F ≫ G')) ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        bicategory
    _ = 𝟙 _ ⊗≫ (ηF.inv ▷ 𝟙 X ≫ 𝟙 X ◁ (ηG.hom ≫ Γ.inv ▷ G')) ⊗≫ Γ.hom ▷ G' ⊗≫ ηG.inv := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ηF.inv ⊗≫ ηG.hom ⊗≫ (Γ.inv ▷ G' ≫ Γ.hom ▷ G') ⊗≫ ηG.inv := by
        bicategory
    _ = 𝟙 _ ⊗≫ ηF.inv ⊗≫ (ηG.hom ≫ ηG.inv) ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

end Generic

section Whiskered

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **The left triangle of the whiskered adjoint equivalence `(U_X ⊗ a_{Y,Z,W}, U_X ⊗ a•_{Y,Z,W})`, explicit form**, with unit
`whiskerLeftEquivUnit X (assocUnit Y Z W)` and counit `whiskerLeftEquivCounit X (assocCounit Y Z W)`. An ALIAS of DS's parent-clean
`whiskerLeftEquiv_assocUnit_assocCounit_left X Y Z W` (`Weak.ThreeBlockCells.AssocEquivTriangles` l. 155, the owner; rule 5), kept under this name
for the consumers of the first kit (`FullMateVarCommute`). Generic twin: G1 RB's `whiskerLeftEquiv_leftZigzag` (`SlotMateKit2`, not parent-clean). -/
theorem whiskerLeftEquiv_assoc_left_triangle (X Y Z W : B) :
    (whiskerLeftEquivUnit X (assocUnit Y Z W)).hom ▷ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ assoc Y Z W) ◁ (whiskerLeftEquivCounit X (assocCounit Y Z W)).hom =
      (λ_ (𝟙 X ⊗ₘ assoc Y Z W)).hom ≫ (ρ_ (𝟙 X ⊗ₘ assoc Y Z W)).inv :=
  whiskerLeftEquiv_assocUnit_assocCounit_left X Y Z W

/-- **The left triangle of the whiskered adjoint equivalence `(a_{X,Y,Z} ⊗ U_W, a•_{X,Y,Z} ⊗ U_W)`, explicit form**, with unit
`whiskerRightEquivUnit (assocUnit X Y Z) W` and counit `whiskerRightEquivCounit (assocCounit X Y Z) W`. An ALIAS of DS's parent-clean
`whiskerRightEquiv_assocUnit_assocCounit_left X Y Z W` (`AssocEquivTriangles` l. 108, the owner; rule 5), kept under this name for the consumers
of the first kit. BL's `jP` instance (`X = Y = Z = W = I`) cites DS's lemma directly. Generic twin: RB's `whiskerRightEquiv_leftZigzag` (`SlotMateKit2`). -/
theorem whiskerRightEquiv_assoc_left_triangle (X Y Z W : B) :
    (whiskerRightEquivUnit (assocUnit X Y Z) W).hom ▷ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (assocCounit X Y Z) W).hom =
      (λ_ (assoc X Y Z ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (assoc X Y Z ⊗ₘ 𝟙 W)).inv :=
  whiskerRightEquiv_assocUnit_assocCounit_left X Y Z W

end Whiskered

end Cattrace.MonoidalBicategory
