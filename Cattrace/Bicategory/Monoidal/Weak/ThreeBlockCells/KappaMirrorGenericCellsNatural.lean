import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# The generic mirror κ° cells are natural in their 1-cell

(G2 hand su; brick for `lem_three_block_openings_sort_bot_upper_levels`, steps S3°-S4°; the mirror of G4 hand SB's
`KappaGenericCellsNatural` under the dictionary of `def_shadow_functor_either_side`: the slot `− ⊗ 𝟙 W ↔ 𝟙 W ⊗ₘ −`,
`tensorRightComp ↔ tensorLeftComp`, `L• ↔ R•`, `R ↔ L`, `a ↔ a•`, `tensorIdRight ↔ tensorIdLeft`.) The sorting of the upper bottom route
moves the coevaluation extraction (the squares `k2MirrorGen`/`k3MirrorGen` of `U ⊗ C'_P` passing a factor) and the Q-box moves past the
box-moving cells `k9MirrorGen`-`k12MirrorGen` at `N`; the "cube" this needs is the naturality of each generic cell in its 1-cell argument:
for `θ : f ⟶ f'`, `θ` whiskered before the cell at `f'` equals the cell at `f` followed by `θ` whiskered. Every cell of the form
`χ_{x,y} ; ⊗(𝟙, σ) ; χ⁻¹_{u,v}` (a slot sandwich, `tensorLeftComp W` around a 2-cell `σ` of `B`) inherits it from its inner cell:
`slotSandwichMirror_natural_fst` (the varying 1-cell is the first source factor and the second target factor) and
`slotSandwichMirror_natural_snd`, by `DualPair.tensorLeftComp_natural_left/right`, `DualPair.tensorLeftComp_inv_natural_left` (here) and
`TensoratorUnitCells.tensorLeftComp_inv_natural_right`, and the pseudofunctor law `map₂_comp`. The cells `k2MirrorGen`, `k9MirrorGen`,
`k10MirrorGen` (`KappaMirrorGenericCells2`) are DEFINED as whiskered strong-transformation cells (`postcompNaturality`), so their
naturality in the 1-cell is the whiskered transformation's `StrongTrans.naturality_naturality`
(`StrongTransWhisker.postcomp_naturality_naturality`, stated in the `⊗ₘ` spelling, which is the generic statement by `rfl`):
`k2MirrorGen_natural` directly, `k9MirrorGen_natural` and `k10MirrorGen_natural` inverted (their cells are the `.symm`s). The sandwich
cells get theirs from `slotSandwichMirror_natural_fst/snd` and the inner cell: `k3MirrorGen_natural` (`blockInterchange_natural_left`,
inverted). The cells built on the
pseudonaturality of `a`/`a•` get theirs from the naturality of those cells in their SECOND and THIRD 1-cell (`assocNat_natural₂'/₂`,
`assocNat_natural₃_weak`, `assocInvNat_natural₃_weak`, by `naturality_naturality` of the equivalence; the raw spellings keep `⊗(𝟙, 𝟙)`
where the equivalence writes it, the clean ones have `𝟙 (f ⊗ₘ g)` by `map₂_id`): `k8MirrorGen_natural`, `k12MirrorGen_natural` (with
`tensorIdLeft_natural_weak`), and `k11MirrorGen_natural` (a sandwich whose inner cell is `tensorIdLeft⁻¹` then `assocInvNat⁻¹`).

Names: the quasistrict library (`SlotGenericCells`, `SlotGenericCellsGamma1/2`, `DualPairHomEquiv`, same namespace or `DualPair`) states
`tensorLeftComp_natural_left/right`, `tensorLeftComp_inv_natural_left`, `tensorIdLeft_natural`, `assocNat_natural₃`, `assocInvNat_natural₃`,
`runitInvNat_natural`, `lunitNat_natural` (the last four Struct-bound in `DualPairHomEquiv`); the twins kept here carry the suffix `_weak`
(`tensorIdLeft_natural_weak`, `assocNat/assocInvNat_natural₃_weak`, the project's twin convention), and `runitInvNat_natural_direct` is the
renamed survivor: a different statement from `DualPair.runitInvNat_natural`, not its twin. Binders: `MonoidalBicategoryStruct` for everything
but the two interchange cells (`MonoidalBicategoryWeak`, the binder
of `blockInterchange`). Registry: `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor.StrongTrans

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-! ### The tensorator `tensorLeftComp W x y` is natural in `x` and in `y`: `DualPair.tensorLeftComp_natural_left/right` and
`DualPair.tensorLeftComp_inv_natural_left` (DualPairHomEquiv, Struct-bound); the Struct-level twins `…_weak` that lived here, and the twin
`lunitNat_natural_weak` of `DualPair.lunitNat_natural`, were deleted in step B of the twin merge (2026-11-15). -/

/-! ### Slot sandwiches -/

/-- A slot sandwich `χ_{x,y} ; ⊗(𝟙, σ) ; χ⁻¹_{u,v}` in the slot `𝟙 W ⊗ₘ (−)` is natural in the FIRST source factor and the SECOND target
factor whenever its inner cell is: from `η ▷ y ≫ σ' = σ ≫ u ◁ ζ` in `B`. Mirror of `slotSandwich_natural_fst`. -/
theorem slotSandwichMirror_natural_fst {X Y Y' Z : B} {x x' : X ⟶ Y} (y : Y ⟶ Z) (u : X ⟶ Y') {v v' : Y' ⟶ Z}
    (η : x ⟶ x') (ζ : v ⟶ v') (σ : x ≫ y ⟶ u ≫ v) (σ' : x' ≫ y ⟶ u ≫ v') (h : η ▷ y ≫ σ' = σ ≫ u ◁ ζ) (W : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ y) ≫
        ((tensorLeftComp W x' y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ σ') ≫ (tensorLeftComp W u v').inv) =
      ((tensorLeftComp W x y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ σ) ≫ (tensorLeftComp W u v).inv) ≫
        (𝟙 W ⊗ₘ u) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ζ) := by
  rw [reassoc_of% DualPair.tensorLeftComp_natural_left, ← PrelaxFunctor.map₂_comp_assoc]
  have e : ((𝟙 (𝟙 W) ×ₘ (η ▷ y) : 𝟙 W ×ₘ (x ≫ y) ⟶ 𝟙 W ×ₘ (x' ≫ y)) ≫ (𝟙 (𝟙 W) ×ₘ σ' : 𝟙 W ×ₘ (x' ≫ y) ⟶ 𝟙 W ×ₘ (u ≫ v'))) =
      (𝟙 (𝟙 W) ×ₘ σ : 𝟙 W ×ₘ (x ≫ y) ⟶ 𝟙 W ×ₘ (u ≫ v)) ≫ (𝟙 (𝟙 W) ×ₘ (u ◁ ζ) : 𝟙 W ×ₘ (u ≫ v) ⟶ 𝟙 W ×ₘ (u ≫ v')) :=
    Prod.ext (by simp) (by simpa using h)
  rw [e, PrelaxFunctor.map₂_comp_assoc, tensorLeftComp_inv_natural_right]
  simp only [Category.assoc]

/-- Natural in the SECOND source factor and the FIRST target factor, from `x ◁ η ≫ σ' = σ ≫ ζ ▷ v`. Mirror of
`slotSandwich_natural_snd`. -/
theorem slotSandwichMirror_natural_snd {X Y Y' Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} {u u' : X ⟶ Y'} (v : Y' ⟶ Z)
    (η : y ⟶ y') (ζ : u ⟶ u') (σ : x ≫ y ⟶ u ≫ v) (σ' : x ≫ y' ⟶ u' ≫ v) (h : x ◁ η ≫ σ' = σ ≫ ζ ▷ v) (W : B) :
    (𝟙 W ⊗ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ≫
        ((tensorLeftComp W x y').hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ σ') ≫ (tensorLeftComp W u' v).inv) =
      ((tensorLeftComp W x y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ σ) ≫ (tensorLeftComp W u v).inv) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ζ) ▷ (𝟙 W ⊗ₘ v) := by
  rw [reassoc_of% DualPair.tensorLeftComp_natural_right, ← PrelaxFunctor.map₂_comp_assoc]
  have e : ((𝟙 (𝟙 W) ×ₘ (x ◁ η) : 𝟙 W ×ₘ (x ≫ y) ⟶ 𝟙 W ×ₘ (x ≫ y')) ≫ (𝟙 (𝟙 W) ×ₘ σ' : 𝟙 W ×ₘ (x ≫ y') ⟶ 𝟙 W ×ₘ (u' ≫ v))) =
      (𝟙 (𝟙 W) ×ₘ σ : 𝟙 W ×ₘ (x ≫ y) ⟶ 𝟙 W ×ₘ (u ≫ v)) ≫ (𝟙 (𝟙 W) ×ₘ (ζ ▷ v) : 𝟙 W ×ₘ (u ≫ v) ⟶ 𝟙 W ×ₘ (u' ≫ v)) :=
    Prod.ext (by simp) (by simpa using h)
  rw [e, PrelaxFunctor.map₂_comp_assoc, DualPair.tensorLeftComp_inv_natural_left]
  simp only [Category.assoc]

/-! ### The inner cells' naturality -/

/-- The pseudonaturality 2-cell of `R•` is natural in the 1-cell, stated directly on `(runitEquiv B).inv.naturality` (mirror of
`lunitInvNat_natural`; not a twin of `DualPair.runitInvNat_natural`, which states the inverted cell `runitInvNat g` on `X ⟶ Y ⊗ L`). -/
@[reassoc]
theorem runitInvNat_natural_direct {X Y : B} {M M' : X ⟶ Y} (α : M ⟶ M') :
    α ▷ runitInv Y ≫ ((runitEquiv B).inv.naturality M').hom =
      ((runitEquiv B).inv.naturality M).hom ≫
        runitInv X ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B))) := by
  have h := (runitEquiv B).inv.naturality_naturality (a := X) (b := Y) (f := M) (g := M') α
  exact h

/-- `tensorIdLeft X Y s` is natural in `s` (mirror of `tensorIdRight_natural`). -/
@[reassoc]
theorem tensorIdLeft_natural_weak (X Y : B) {Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') :
    (tensorFun B).map₂ (𝟙 (𝟙 X ⊗ₘ 𝟙 Y) ×ₘ η) ≫ (tensorIdLeft X Y s').hom =
      (tensorIdLeft X Y s).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ η) := by
  simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The naturality of `a`'s pseudonaturality cell in its second 1-cell (raw spelling of the fixed components). -/
theorem assocNat_natural₂' {X X' Y Y' Z Z' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (ψ : g ⟶ g') (h : Z ⟶ Z') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ ψ) ×ₘ 𝟙 h) ▷ assoc X' Y' Z' ≫ (assocNat f g' h).hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (ψ ×ₘ 𝟙 h)) :=
  (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X', Y', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f ×ₘ (g' ×ₘ h)) (𝟙 f ×ₘ (ψ ×ₘ 𝟙 h))

/-- The naturality of `a`'s pseudonaturality cell in its second 1-cell. -/
theorem assocNat_natural₂ {X X' Y Y' Z Z' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (ψ : g ⟶ g') (h : Z ⟶ Z') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ ψ) ×ₘ 𝟙 h) ▷ assoc X' Y' Z' ≫ (assocNat f g' h).hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (ψ ×ₘ 𝟙 h)) :=
  assocNat_natural₂' f ψ h

/-- The naturality of `a`'s pseudonaturality cell in its third 1-cell (raw spelling). -/
theorem assocNat_natural₃_weak' {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (ψ : h ⟶ h') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 g) ×ₘ ψ) ▷ assoc X' Y' Z' ≫ (assocNat f g h').hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ ψ)) :=
  (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X', Y', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f ×ₘ (g ×ₘ h')) (𝟙 f ×ₘ (𝟙 g ×ₘ ψ))

/-- The naturality of `a`'s pseudonaturality cell in its third 1-cell (the weak-class twin of `assocNat_natural₃`). -/
theorem assocNat_natural₃_weak {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (ψ : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 (f ⊗ₘ g) ×ₘ ψ) ▷ assoc X' Y' Z' ≫ (assocNat f g h').hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ ψ)) := by
  have e := assocNat_natural₃_weak' f g ψ
  rw [show (𝟙 f ×ₘ 𝟙 g : (f, g) ⟶ (f, g)) = 𝟙 (f, g) from rfl, PrelaxFunctor.map₂_id] at e
  exact e

/-- The naturality of `a•`'s pseudonaturality cell in its third 1-cell (raw spelling). -/
theorem assocInvNat_natural₃_weak' {X' X'' Y' Y'' Z Z' : B} (f : X' ⟶ X'') (g : Y' ⟶ Y'') {h h' : Z ⟶ Z'} (ψ : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ ψ)) ▷ assocInv X'' Y'' Z' ≫ (assocInvNat f g h').hom =
      (assocInvNat f g h).hom ≫ assocInv X' Y' Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 g) ×ₘ ψ) :=
  (assocEquiv B).inv.naturality_naturality (a := (X', Y', Z)) (b := (X'', Y'', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f ×ₘ (g ×ₘ h')) (𝟙 f ×ₘ (𝟙 g ×ₘ ψ))

/-- The naturality of `a•`'s pseudonaturality cell in its third 1-cell (the weak-class twin of `assocInvNat_natural₃`). -/
theorem assocInvNat_natural₃_weak {X' X'' Y' Y'' Z Z' : B} (f : X' ⟶ X'') (g : Y' ⟶ Y'') {h h' : Z ⟶ Z'} (ψ : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ ψ)) ▷ assocInv X'' Y'' Z' ≫ (assocInvNat f g h').hom =
      (assocInvNat f g h).hom ≫ assocInv X' Y' Z ◁ (tensorFun B).map₂ (𝟙 (f ⊗ₘ g) ×ₘ ψ) := by
  have e := assocInvNat_natural₃_weak' f g ψ
  rw [show (𝟙 f ×ₘ 𝟙 g : (f, g) ⟶ (f, g)) = 𝟙 (f, g) from rfl, PrelaxFunctor.map₂_id] at e
  exact e

/-! ### The instances -/

/-- `k2MirrorGen W f` is natural in `f`. Mirror of `k2Gen_natural`. -/
theorem k2MirrorGen_natural (W : B) {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ▷ (𝟙 W ⊗ₘ runitInv Y) ≫ (k2MirrorGen W f').hom =
      (k2MirrorGen W f).hom ≫
        (𝟙 W ⊗ₘ runitInv X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B)))) := by
  exact postcomp_naturality_naturality (runitEquiv B).inv (tensorLeft W) θ

/-- `k9MirrorGen W f` is natural in `f`. Mirror of `k9Gen_natural`. -/
theorem k9MirrorGen_natural (W : B) {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') :
    (𝟙 W ⊗ₘ lunit X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (k9MirrorGen W f').hom =
      (k9MirrorGen W f).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ)) ▷ (𝟙 W ⊗ₘ lunit Y) := by
  have h : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ)) ▷ (𝟙 W ⊗ₘ lunit Y) ≫
        (k9MirrorGen W f').inv =
      (k9MirrorGen W f).inv ≫ (𝟙 W ⊗ₘ lunit X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) :=
    postcomp_naturality_naturality (lunitEquiv B).hom (tensorLeft W) θ
  rw [Iso.eq_inv_comp] at h
  rw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `k8MirrorGen W f Z` is natural in `f`. Mirror of `k8Gen_natural`. -/
theorem k8MirrorGen_natural (W : B) {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') (Z : B) :
    assoc W X Z ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Z))) ≫ (k8MirrorGen W f' Z).hom =
      (k8MirrorGen W f Z).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ×ₘ 𝟙 (𝟙 Z)) ▷ assoc W Y Z := by
  simp only [k8MirrorGen, Iso.symm_hom]
  have h := assocNat_natural₂ (𝟙 W) θ (𝟙 Z)
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `k12MirrorGen W Y A f` is natural in `f`. Mirror of `k12Gen_natural`. -/
theorem k12MirrorGen_natural (W Y A : B) {X Z : B} {f f' : X ⟶ Z} (θ : f ⟶ f') :
    assoc W Y (A ⊗ X) ◁
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ
          (tensorFun B).map₂ ((𝟙 (𝟙 A) ×ₘ θ : (𝟙 A ×ₘ f) ⟶ (𝟙 A ×ₘ f'))))) ≫
        (k12MirrorGen W Y A f').hom =
      (k12MirrorGen W Y A f).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ Y)) ×ₘ (tensorFun B).map₂ ((𝟙 (𝟙 A) ×ₘ θ : (𝟙 A ×ₘ f) ⟶ (𝟙 A ×ₘ f')))) ▷
          assoc W Y (A ⊗ Z) := by
  simp only [k12MirrorGen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  have h := assocNat_natural₃_weak (𝟙 W) (𝟙 Y) ((tensorFun B).map₂ ((𝟙 (𝟙 A) ×ₘ θ : (𝟙 A ×ₘ f) ⟶ (𝟙 A ×ₘ f'))))
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h
  have h2 := tensorIdLeft_natural_weak W Y ((tensorFun B).map₂ ((𝟙 (𝟙 A) ×ₘ θ : (𝟙 A ×ₘ f) ⟶ (𝟙 A ×ₘ f'))))
  rw [← reassoc_of% h, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h2, comp_whiskerRight]

/-- `k11MirrorGen W Y A f` is natural in `f`. Mirror of `k11Gen_natural`. -/
theorem k11MirrorGen_natural (W Y A : B) {X Z : B} {f f' : X ⟶ Z} (θ : f ⟶ f') :
    (𝟙 W ⊗ₘ assocInv Y A X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 (Y ⊗ A)) ×ₘ θ)) ≫
        (k11MirrorGen W Y A f').hom =
      (k11MirrorGen W Y A f).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ θ))) ▷
          (𝟙 W ⊗ₘ assocInv Y A Z) := by
  simp only [k11MirrorGen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  refine slotSandwichMirror_natural_snd _ _ _ _ _ _ ?_ W
  have h1 := tensorIdLeft_natural_weak Y A θ
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h1
  have h2 := assocInvNat_natural₃_weak (𝟙 Y) (𝟙 A) θ
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h2
  rw [← whiskerLeft_comp_assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp_assoc, ← h2,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `k3MirrorGen W C f` is natural in `f`. Mirror of `k3Gen_natural`. -/
theorem k3MirrorGen_natural (W : B) {A A' : B} (C : unitObj B ⟶ A ⊗ A') {X Z : B} {f f' : X ⟶ Z} (θ : f ⟶ f') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B)))) ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≫
        (k3MirrorGen W C f').hom =
      (k3MirrorGen W C f).hom ≫
        (𝟙 W ⊗ₘ (𝟙 X ⊗ₘ C)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (A ⊗ A')))) := by
  simp only [k3MirrorGen, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  refine slotSandwichMirror_natural_fst _ _ _ _ _ _ ?_ W
  have h := blockInterchange_natural_left θ C
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `k10MirrorGen W E f` is natural in `f`. Mirror of `k10Gen_natural`. -/
theorem k10MirrorGen_natural (W : B) {V V' : B} (E : V ⟶ V') {X Y : B} {f f' : X ⟶ Y} (θ : f ⟶ f') :
    (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 V') ×ₘ θ)) ≫ (k10MirrorGen W E f').hom =
      (k10MirrorGen W E f).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ θ)) ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) := by
  have h : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ θ)) ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫
        (k10MirrorGen W E f').inv =
      (k10MirrorGen W E f).inv ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 V') ×ₘ θ)) :=
    postcomp_naturality_naturality (blockInterchangeTrans E) (tensorLeft W) θ
  rw [Iso.eq_inv_comp] at h
  rw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Weak

end Cattrace.MonoidalBicategory
