import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# The generic κ cells are natural in their 1-cell

(G4 hand SB; brick for `lem_three_block_openings_sort_bot_levels`, steps S3-S4.) The sorting of the bottom route moves the
coevaluation extraction (the squares `k2Gen`/`k3Gen` of `C'_P ⊗ U` passing a factor) and the Q-box moves past the box-moving cells
`k9Gen`-`k12Gen` at `N`; the "cube" this needs is the naturality of each generic cell in its 1-cell argument: for `θ : f ⟶ f'`,
`θ` whiskered before the cell at `f'` equals the cell at `f` followed by `θ` whiskered. Every cell of the form
`χ_{x,y} ; ⊗(σ, 𝟙) ; χ⁻¹_{u,v}` (a slot sandwich, `tensorRightComp` around a 2-cell `σ` of `B`) inherits it from its inner cell:
`slotSandwich_natural_fst` (the varying 1-cell is the first source factor and the second target factor) and `slotSandwich_natural_snd`
(the mirror), by `tensorRightComp_natural_left/right`, `tensorRightComp_inv_natural_left/right` (`TensoratorCellsNatural`) and the
pseudofunctor law `map₂_comp`. Instances: `k2Gen_natural` (inner `lunitInvNat_natural`), `k3Gen_natural`
(`blockInterchange_natural_right`), `k9Gen_natural` (`runitNat_natural`, inverted), `k10Gen_natural` (`blockInterchange_natural_left`).
The cells built on the pseudonaturality of `a`/`a•` get theirs from the naturality of those cells in their FIRST and SECOND 1-cell
(`assocInvNat_natural₁`, `assocInvNat_natural₂`, `assocNat_natural₁`, by `naturality_naturality` of the equivalence, as
`SlotGenericCellsGamma2.assocInvNat_natural₃` for the third; the raw spellings `…'` keep `⊗(𝟙, 𝟙)` where the equivalence writes it,
the clean ones have `𝟙 (g ⊗ₘ h)` by `map₂_id`): `k8Gen_natural`, `k12Gen_natural` (with `tensorIdRight_natural`), and
`k11Gen_natural` (a sandwich whose inner cell is `tensorIdRight⁻¹` then `assocNat⁻¹`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A slot sandwich `χ_{x,y} ; ⊗(σ, 𝟙) ; χ⁻¹_{u,v}` is natural in the FIRST source factor and the SECOND target factor whenever its
inner cell is: from `η ▷ y ≫ σ' = σ ≫ u ◁ ζ` in `B`. -/
theorem slotSandwich_natural_fst {X Y Y' Z : B} {x x' : X ⟶ Y} (y : Y ⟶ Z) (u : X ⟶ Y') {v v' : Y' ⟶ Z}
    (η : x ⟶ x') (ζ : v ⟶ v') (σ : x ≫ y ⟶ u ≫ v) (σ' : x' ≫ y ⟶ u ≫ v') (h : η ▷ y ≫ σ' = σ ≫ u ◁ ζ) (W : B) :
    (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (y ⊗ₘ 𝟙 W) ≫
        ((tensorRightComp x' y W).hom ≫ (tensorFun B).map₂ (σ' ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp u v' W).inv) =
      ((tensorRightComp x y W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp u v W).inv) ≫
        (u ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (ζ ×ₘ 𝟙 (𝟙 W)) := by
  rw [tensorRightComp_natural_left_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have e : (((η ▷ y) ×ₘ 𝟙 (𝟙 W) : (x ≫ y) ×ₘ 𝟙 W ⟶ (x' ≫ y) ×ₘ 𝟙 W) ≫ (σ' ×ₘ 𝟙 (𝟙 W) : (x' ≫ y) ×ₘ 𝟙 W ⟶ (u ≫ v') ×ₘ 𝟙 W)) =
      (σ ×ₘ 𝟙 (𝟙 W) : (x ≫ y) ×ₘ 𝟙 W ⟶ (u ≫ v) ×ₘ 𝟙 W) ≫ ((u ◁ ζ) ×ₘ 𝟙 (𝟙 W) : (u ≫ v) ×ₘ 𝟙 W ⟶ (u ≫ v') ×ₘ 𝟙 W) :=
    Prod.ext (by simpa using h) (by simp)
  rw [e, PrelaxFunctor.map₂_comp_assoc, tensorRightComp_inv_natural_right]
  simp only [Category.assoc]

/-- The mirror: natural in the SECOND source factor and the FIRST target factor, from `x ◁ η ≫ σ' = σ ≫ ζ ▷ v`. -/
theorem slotSandwich_natural_snd {X Y Y' Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} {u u' : X ⟶ Y'} (v : Y' ⟶ Z)
    (η : y ⟶ y') (ζ : u ⟶ u') (σ : x ≫ y ⟶ u ≫ v) (σ' : x ≫ y' ⟶ u' ≫ v) (h : x ◁ η ≫ σ' = σ ≫ ζ ▷ v) (W : B) :
    (x ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫
        ((tensorRightComp x y' W).hom ≫ (tensorFun B).map₂ (σ' ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp u' v W).inv) =
      ((tensorRightComp x y W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp u v W).inv) ≫
        (tensorFun B).map₂ (ζ ×ₘ 𝟙 (𝟙 W)) ▷ (v ⊗ₘ 𝟙 W) := by
  rw [tensorRightComp_natural_right_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have e : (((x ◁ η) ×ₘ 𝟙 (𝟙 W) : (x ≫ y) ×ₘ 𝟙 W ⟶ (x ≫ y') ×ₘ 𝟙 W) ≫ (σ' ×ₘ 𝟙 (𝟙 W) : (x ≫ y') ×ₘ 𝟙 W ⟶ (u' ≫ v) ×ₘ 𝟙 W)) =
      (σ ×ₘ 𝟙 (𝟙 W) : (x ≫ y) ×ₘ 𝟙 W ⟶ (u ≫ v) ×ₘ 𝟙 W) ≫ ((ζ ▷ v) ×ₘ 𝟙 (𝟙 W) : (u ≫ v) ×ₘ 𝟙 W ⟶ (u' ≫ v) ×ₘ 𝟙 W) :=
    Prod.ext (by simpa using h) (by simp)
  rw [e, PrelaxFunctor.map₂_comp_assoc, tensorRightComp_inv_natural_left]
  simp only [Category.assoc]

/-- `k2Gen W f` is natural in `f`. -/
theorem k2Gen_natural (W : B) {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') :
    (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ▷ (lunitInv Y ⊗ₘ 𝟙 W) ≫ (k2Gen W f').hom =
      (k2Gen W f).hom ≫
        (lunitInv X ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) ×ₘ 𝟙 (𝟙 W)) := by
  simp only [k2Gen, Iso.trans_hom]
  exact slotSandwich_natural_fst _ _ _ _ _ _ (lunitInvNat_natural θ) W

/-- `k9Gen f W` is natural in `f`. -/
theorem k9Gen_natural {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') (W : B) :
    (runit X ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (k9Gen f' W).hom =
      (k9Gen f W).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ×ₘ 𝟙 (𝟙 W)) ▷ (runit Y ⊗ₘ 𝟙 W) := by
  simp only [k9Gen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  refine slotSandwich_natural_snd _ _ _ _ _ _ ?_ W
  have h := runitNat_natural θ
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]


/-- `k3Gen C f W` is natural in `f`. -/
theorem k3Gen_natural {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') {f f' : X ⟶ Y} (θ : f ⟶ f') (W : B) :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) ×ₘ 𝟙 (𝟙 W)) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (k3Gen C f' W).hom =
      (k3Gen C f W).hom ≫
        ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ A')) ×ₘ θ) ×ₘ 𝟙 (𝟙 W)) := by
  simp only [k3Gen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact slotSandwich_natural_fst _ _ _ _ _ _ (blockInterchange_natural_right C θ) W

/-- `k10Gen E f W` is natural in `f`. -/
theorem k10Gen_natural {V V' : B} (E : V ⟶ V') {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') (W : B) :
    ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 V')) ×ₘ 𝟙 (𝟙 W)) ≫ (k10Gen E f' W).hom =
      (k10Gen E f W).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 V)) ×ₘ 𝟙 (𝟙 W)) ▷ ((𝟙 Y ⊗ₘ E) ⊗ₘ 𝟙 W) := by
  simp only [k10Gen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact slotSandwich_natural_snd _ _ _ _ _ _ (blockInterchange_natural_left θ E) W

/-- The naturality of `a•`'s pseudonaturality cell in its first 1-cell (raw spelling of the fixed components). -/
theorem assocInvNat_natural₁' {X' X'' Y' Y'' Z Z' : B} {f f' : X' ⟶ X''} (φ : f ⟶ f') (g : Y' ⟶ Y'') (h : Z ⟶ Z') :
    (tensorFun B).map₂ (φ ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ 𝟙 h)) ▷ assocInv X'' Y'' Z' ≫ (assocInvNat f' g h).hom =
      (assocInvNat f g h).hom ≫ assocInv X' Y' Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 g) ×ₘ 𝟙 h) :=
  (assocEquiv B).inv.naturality_naturality (a := (X', Y', Z)) (b := (X'', Y'', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f' ×ₘ (g ×ₘ h)) (φ ×ₘ (𝟙 g ×ₘ 𝟙 h))

/-- The naturality of `a•`'s pseudonaturality cell in its first 1-cell. -/
theorem assocInvNat_natural₁ {X' X'' Y' Y'' Z Z' : B} {f f' : X' ⟶ X''} (φ : f ⟶ f') (g : Y' ⟶ Y'') (h : Z ⟶ Z') :
    (tensorFun B).map₂ (φ ×ₘ 𝟙 (g ⊗ₘ h)) ▷ assocInv X'' Y'' Z' ≫ (assocInvNat f' g h).hom =
      (assocInvNat f g h).hom ≫ assocInv X' Y' Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 g) ×ₘ 𝟙 h) := by
  have e := assocInvNat_natural₁' φ g h
  rw [show (𝟙 g ×ₘ 𝟙 h : (g, h) ⟶ (g, h)) = 𝟙 (g, h) from rfl, PrelaxFunctor.map₂_id] at e
  exact e

/-- The naturality of `a•`'s pseudonaturality cell in its second 1-cell. -/
theorem assocInvNat_natural₂ {X' X'' Y' Y'' Z Z' : B} (f : X' ⟶ X'') {g g' : Y' ⟶ Y''} (ψ : g ⟶ g') (h : Z ⟶ Z') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (ψ ×ₘ 𝟙 h)) ▷ assocInv X'' Y'' Z' ≫ (assocInvNat f g' h).hom =
      (assocInvNat f g h).hom ≫ assocInv X' Y' Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ ψ) ×ₘ 𝟙 h) :=
  (assocEquiv B).inv.naturality_naturality (a := (X', Y', Z)) (b := (X'', Y'', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f ×ₘ (g' ×ₘ h)) (𝟙 f ×ₘ (ψ ×ₘ 𝟙 h))

/-- The naturality of `a`'s pseudonaturality cell in its first 1-cell (raw spelling of the fixed components). -/
theorem assocNat_natural₁' {X X' Y Y' Z Z' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 g) ×ₘ 𝟙 h) ▷ assoc X' Y' Z' ≫ (assocNat f' g h).hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (φ ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ 𝟙 h)) :=
  (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X', Y', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f' ×ₘ (g ×ₘ h)) (φ ×ₘ (𝟙 g ×ₘ 𝟙 h))

/-- The naturality of `a`'s pseudonaturality cell in its first 1-cell. -/
theorem assocNat_natural₁ {X X' Y Y' Z Z' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 g) ×ₘ 𝟙 h) ▷ assoc X' Y' Z' ≫ (assocNat f' g h).hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (g ⊗ₘ h)) := by
  have e := assocNat_natural₁' φ g h
  rw [show (𝟙 g ×ₘ 𝟙 h : (g, h) ⟶ (g, h)) = 𝟙 (g, h) from rfl, PrelaxFunctor.map₂_id] at e
  exact e

/-- `k8Gen Z f W` is natural in `f`. -/
theorem k8Gen_natural (Z : B) {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') (W : B) :
    assocInv Z X W ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) ×ₘ 𝟙 (𝟙 W)) ≫ (k8Gen Z f' W).hom =
      (k8Gen Z f W).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) ▷ assocInv Z Y W := by
  simp only [k8Gen, Iso.symm_hom]
  have h := assocInvNat_natural₂ (𝟙 Z) θ (𝟙 W)
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `k12Gen A' A f W` is natural in `f`. -/
theorem k12Gen_natural (A' A : B) {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') (W : B) :
    assocInv (X ⊗ A') A W ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 A') : (f ×ₘ 𝟙 A') ⟶ (f' ×ₘ 𝟙 A'))) ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 W)) ≫
        (k12Gen A' A f' W).hom =
      (k12Gen A' A f W).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 A') : (f ×ₘ 𝟙 A') ⟶ (f' ×ₘ 𝟙 A'))) ×ₘ 𝟙 (𝟙 (A ⊗ W))) ▷ assocInv (Y ⊗ A') A W := by
  simp only [k12Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  have h := assocInvNat_natural₁ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 A') : (f ×ₘ 𝟙 A') ⟶ (f' ×ₘ 𝟙 A')))) (𝟙 A) (𝟙 W)
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h
  have h2 := tensorIdRight_natural ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 A') : (f ×ₘ 𝟙 A') ⟶ (f' ×ₘ 𝟙 A')))) A W
  rw [← reassoc_of% h, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h2, comp_whiskerRight]

/-- `k11Gen A' A f W` is natural in `f`. -/
theorem k11Gen_natural (A' A : B) {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') (W : B) :
    (assoc X A' A ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (A' ⊗ A))) ×ₘ 𝟙 (𝟙 W)) ≫
        (k11Gen A' A f' W).hom =
      (k11Gen A' A f W).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorFun B).map₂ ((θ ×ₘ 𝟙 (𝟙 A') : (f ×ₘ 𝟙 A') ⟶ (f' ×ₘ 𝟙 A'))) ×ₘ 𝟙 (𝟙 A)) ×ₘ
          𝟙 (𝟙 W)) ▷ (assoc Y A' A ⊗ₘ 𝟙 W) := by
  simp only [k11Gen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  refine slotSandwich_natural_snd _ _ _ _ _ _ ?_ W
  have h1 := tensorIdRight_natural θ A' A
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h1
  have h2 := assocNat_natural₁ θ (𝟙 A') (𝟙 A)
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h2
  rw [← whiskerLeft_comp_assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp_assoc, ← h2,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]

end Cattrace.MonoidalBicategory
