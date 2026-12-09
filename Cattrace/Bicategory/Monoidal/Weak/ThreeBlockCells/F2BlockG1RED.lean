import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.F2BlockLeft

/-!
# `pentVar₁TensorRight` with its tensorators, in letters (lemma G1RED of the brick `f2block_right = f2block_left`; G3 hand UE2, 2026-11-18)

The atoms R15–R18 of `f2block_right` — `tensorRightComp`, lv's `pentVar₁TensorRight P Q R S T` (Rows2: the normal form of `pentVar₁ P Q R S` under `− ⊗ U_T`),
two `tensorRightComp⁻¹` — on the letters `(a•_{P,Q,R} ⊗ U_S) ⊗ U_T`, `a_{P⊗Q,R,S} ⊗ U_T`, equal: the whiskered unit of `a_{P,Q,R⊗S} ⊗ U_T` inserted behind, `(tensorRightIso₃₂ π T)⁻¹`
on the two `a`-letters, the whiskered counit of `(a_{P,Q,R} ⊗ U_S) ⊗ U_T` closing the first letter against `π⁻¹`'s first output. `unfold pentVar₁TensorRight`, the whiskered
unit/counit unfolded, the tensorator pairs cancelled, the four whisker exchanges that lv's normal form leaves between a tensorator and the cell it
whiskers (`f2block_ex1`–`f2block_ex4`), coherence.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Exchanges

variable {C : Type u} [Bicategory.{w, v} C]

/-- Exchange (1): an iso whiskered right, a cell whiskered left under its target, the iso back: the cell whiskered left under its source. -/
theorem f2block_ex1 {a b c : C} {f f' : a ⟶ b} (φ : f ≅ f') {h h' : b ⟶ c} (θ : h ⟶ h') {m : a ⟶ c} (ζ : f ≫ h' ⟶ m) :
    φ.hom ▷ h ≫ f' ◁ θ ≫ φ.inv ▷ h' ≫ ζ = f ◁ θ ≫ ζ := by
  rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]

/-- Exchange (2): an iso `μ : g ≫ h ≅ k` opened under `f`, a cell `θ ▷ g ▷ h` through the associators, `μ` closed under `f'`: `θ ▷ k`. -/
theorem f2block_ex2 {a b c d : C} {f f' : a ⟶ b} (θ : f ⟶ f') {g : b ⟶ c} {h : c ⟶ d} {k : b ⟶ d} (μ : g ≫ h ≅ k)
    {m : a ⟶ d} (ζ : f' ≫ k ⟶ m) :
    f ◁ μ.inv ≫ (α_ f g h).inv ≫ θ ▷ g ▷ h ≫ (α_ f' g h).hom ≫ f' ◁ μ.hom ≫ ζ = θ ▷ k ≫ ζ := by
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]

/-- Exchange (3): an iso `μ : l ≅ k` applied under `f ≫ g`, three cells `ξᵢ ▷ k` closing `f ≫ g` to the identity, the left unitor, `μ⁻¹`:
the three cells on `l` and the left unitor of `l`. -/
theorem f2block_ex3 {a b d : C} {f : a ⟶ b} {g : b ⟶ a} {k l : a ⟶ d} (μ : l ≅ k) {p q : a ⟶ a}
    (ξ₁ : f ≫ g ⟶ p) (ξ₂ : p ⟶ q) (ξ₃ : q ⟶ 𝟙 a) {m : a ⟶ d} (ζ : l ⟶ m) :
    f ◁ g ◁ μ.hom ≫ (α_ f g k).inv ≫ ξ₁ ▷ k ≫ ξ₂ ▷ k ≫ ξ₃ ▷ k ≫ (λ_ k).hom ≫ μ.inv ≫ ζ =
      (α_ f g l).inv ≫ ξ₁ ▷ l ≫ ξ₂ ▷ l ≫ ξ₃ ▷ l ≫ (λ_ l).hom ≫ ζ := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc]

/-- Exchange (4): exchange (3) for the iso `ν ▷ h`. -/
theorem f2block_ex4 {a b d e : C} {f : a ⟶ b} {g : b ⟶ a} {k l : a ⟶ d} (ν : l ≅ k) {h : d ⟶ e} {p q : a ⟶ a}
    (ξ₁ : f ≫ g ⟶ p) (ξ₂ : p ⟶ q) (ξ₃ : q ⟶ 𝟙 a) {m : a ⟶ e} (ζ : l ≫ h ⟶ m) :
    f ◁ g ◁ ν.hom ▷ h ≫ (α_ f g (k ≫ h)).inv ≫ ξ₁ ▷ (k ≫ h) ≫ ξ₂ ▷ (k ≫ h) ≫ ξ₃ ▷ (k ≫ h) ≫ (λ_ (k ≫ h)).hom ≫ ν.inv ▷ h ≫ ζ =
      (α_ f g (l ≫ h)).inv ≫ ξ₁ ▷ (l ≫ h) ≫ ξ₂ ▷ (l ≫ h) ≫ ξ₃ ▷ (l ≫ h) ≫ (λ_ (l ≫ h)).hom ≫ ζ := by
  have h3 := f2block_ex3 (whiskerRightIso ν h) ξ₁ ξ₂ ξ₃ ζ
  simp only [whiskerRightIso_hom, whiskerRightIso_inv] at h3
  exact h3

end Exchanges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The whiskered counit, letter by letter (`hom` form). -/
theorem whiskerRightEquivCounit_hom_eq' {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) (W : B) :
    (whiskerRightEquivCounit ε W).hom =
      (tensorRightComp s' s W).hom ≫ (tensorFun B).map₂ (ε.hom ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorFun B).mapId (Z, W)).hom := by
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- The whiskered unit, letter by letter (`hom` form). -/
theorem whiskerRightEquivUnit_hom_eq' {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (W : B) :
    (whiskerRightEquivUnit η W).hom =
      ((tensorFun B).mapId (Y, W)).inv ≫ (tensorFun B).map₂ (η.hom ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp s s' W).inv := by
  simp only [whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

variable (P Q R S T : B)

/-- **G1RED**: R15–R18 (`pentVar₁TensorRight` with its tensorators) in letters. -/
theorem pentVar₁TensorRight_block_eq :
    (𝟙 _ ⊗≫
      (tensorRightComp ((assocInv P Q R) ⊗ₘ (𝟙 S)) (assoc (P ⊗ Q) R S) T).hom ⊗≫
      pentVar₁TensorRight P Q R S T ⊗≫
      (tensorRightComp (assoc P (Q ⊗ R) S) (((𝟙 P) ⊗ₘ (assoc Q R S)) ≫ (assocInv P Q (R ⊗ S))) T).inv ⊗≫
      (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ (tensorRightComp ((𝟙 P) ⊗ₘ (assoc Q R S)) (assocInv P Q (R ⊗ S)) T).inv ⊗≫
      𝟙 _ :
      (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ⟶
        ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) =
      (𝟙 _ ⊗≫
      ((((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T).hom ⊗≫
      ((((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T))) ◁ ((tensorRightIso₃₂ (pentagonator P Q R S) T).inv ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
      (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).hom ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ⊗≫
      𝟙 _ :
      (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ⟶
        ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) := by
  unfold pentVar₁TensorRight
  simp only [whiskerRightEquivUnit_hom_eq', whiskerRightEquivCounit_hom_eq']
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
    Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_id, id_whiskerRight]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [f2block_ex1]
  rw [f2block_ex2]
  rw [f2block_ex3]
  rw [f2block_ex4]
  bicategory

end Cattrace.MonoidalBicategory
