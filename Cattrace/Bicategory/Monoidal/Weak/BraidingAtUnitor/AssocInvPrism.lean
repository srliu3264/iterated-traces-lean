import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvSlotComp
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1

/-!
# The bridge of the weak unit leaves, region (K4): the prism of `a•_{X,−,Z}` at a 2-isomorphism `θ : ψ ≅ ζ ≫ κ`

Part module of the family of the weak unit leaves (owner of the bridge: G3 hand KT; this module: G3 hand BN, 2026-12-02; statement
typed by KT, `lean/.sandbox/G3/unit_leaves_KT/scratch/P1Regions.lean` f83b6a10, region T3 of its `FOR TT:`). Node
`lem_braiding_naturality_unitor_bridge_weak`.

`assocInvNat_id_iso_id_prism X Z θ`: for a 2-isomorphism `θ : ψ ≅ ζ ≫ κ`, the cell of `a•` at `(U_X, ψ, U_Z)` followed by `θ` under
`(U_X ⊗ −) ⊗ U_Z`, split into its two letters (`trComp₁₂ (tlComp₁₂ X θ) Z`), is `θ` under `U_X ⊗ (− ⊗ U_Z)`, split
(`tlComp₁₂ X (trComp₁₂ θ Z)`), followed by the cells of `a•` at `κ` and at `ζ`. It is the `a•` twin of the landed
`assocNat_id_iso_id_prism` (`Weak/ThreeBlockCanonical/SwapsResidue/TetraRight/BackPreBStrandPasting`), in the form without mates.

**Proof.** (PRISM) the 2-naturality of `a•` at `(1, θ, 1)` (landed `assocInvNat_natural`) turns the left side into `U_X ⊗ (θ ⊗ U_Z)`
followed by the cell of `a•` at `(U_X, ζ ≫ κ, U_Z)`; (COMPOSITION) that cell is the pasting of the cells at `κ` and at `ζ` between
the tensorators (landed `assocInvNat_id_comp_id_hom`); the two tensorators behind meet their inverses, the two in front are the
splitting of `tlComp₁₂ X (trComp₁₂ θ Z)`; coherence. No axiom of the monoidal structure beyond its pseudonaturality data is used.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (MID) The prism of `a•_{X,−,Z}` at a 2-isomorphism `θ : ψ ≅ ζ ≫ κ`: `θ` under `(U_X ⊗ −) ⊗ U_Z`, split, against `θ` under `U_X ⊗ (− ⊗ U_Z)`,
split, through the cells of `a•` at `ψ`, `ζ`, `κ` (the `a•` twin of the landed `assocNat_id_iso_id_prism`; 2-naturality of `a•` and its
composition axiom at identities in the outer slots). -/
theorem assocInvNat_id_iso_id_prism (X Z : B) {A₀ A₁ A₂ : B} {ψ : A₀ ⟶ A₂} {ζ : A₀ ⟶ A₁} {κ : A₁ ⟶ A₂} (θ : ψ ≅ ζ ≫ κ) :
    (assocInvNat (𝟙 X) ψ (𝟙 Z)).hom ≫ assocInv X A₀ Z ◁ (trComp₁₂ (tlComp₁₂ X θ) Z).hom =
      (tlComp₁₂ X (trComp₁₂ θ Z)).hom ▷ assocInv X A₂ Z ⊗≫
        (𝟙 X ⊗ₘ (ζ ⊗ₘ 𝟙 Z)) ◁ (assocInvNat (𝟙 X) κ (𝟙 Z)).hom ⊗≫
        (assocInvNat (𝟙 X) ζ (𝟙 Z)).hom ▷ ((𝟙 X ⊗ₘ κ) ⊗ₘ 𝟙 Z) ⊗≫ 𝟙 _ := by
  -- (PRISM) the 2-naturality of `a•` at `(1, θ, 1)`
  have hN : (tlWhisk X (trWhisk θ Z)).hom ▷ assocInv X A₂ Z ≫ (assocInvNat (𝟙 X) (ζ ≫ κ) (𝟙 Z)).hom =
      (assocInvNat (𝟙 X) ψ (𝟙 Z)).hom ≫ assocInv X A₀ Z ◁ (trWhisk (tlWhisk X θ) Z).hom :=
    assocInvNat_natural (𝟙 (𝟙 X)) θ.hom (𝟙 (𝟙 Z))
  -- (COMPOSITION) the cell of `a•` at `ζ ≫ κ` between the tensorators
  have hC := assocInvNat_id_comp_id_hom (X := X) (Z := Z) ζ κ
  -- the two split cells, written with the tensorators
  have hL : (trComp₁₂ (tlComp₁₂ X θ) Z).hom =
      (trWhisk (tlWhisk X θ) Z).hom ≫ (trWhisk (tensorLeftComp X ζ κ) Z).inv ≫ (tensorRightComp (𝟙 X ⊗ₘ ζ) (𝟙 X ⊗ₘ κ) Z).inv := by
    simp only [trComp₁₂, tlComp₁₂, trWhisk_trans_weak, trWhisk_symm_weak, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hR : (tlComp₁₂ X (trComp₁₂ θ Z)).hom =
      (tlWhisk X (trWhisk θ Z)).hom ≫ (tlWhisk X (tensorRightComp ζ κ Z)).inv ≫ (tensorLeftComp X (ζ ⊗ₘ 𝟙 Z) (κ ⊗ₘ 𝟙 Z)).inv := by
    simp only [trComp₁₂, tlComp₁₂, tlWhisk_trans, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- the tensorators behind meet their inverses
  have hQ : (tensorFun B).map₂ ((tensorLeftComp X ζ κ).hom ×ₘ 𝟙 (𝟙 Z)) = (trWhisk (tensorLeftComp X ζ κ) Z).hom := rfl
  have hT : assocInv X A₀ Z ◁ ((tensorRightComp (𝟙 X ⊗ₘ ζ) (𝟙 X ⊗ₘ κ) Z).hom ≫
        (tensorFun B).map₂ ((tensorLeftComp X ζ κ).hom ×ₘ 𝟙 (𝟙 Z))) ≫
      assocInv X A₀ Z ◁ ((trWhisk (tensorLeftComp X ζ κ) Z).inv ≫ (tensorRightComp (𝟙 X ⊗ₘ ζ) (𝟙 X ⊗ₘ κ) Z).inv) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Category.assoc, hQ, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_id]
  have hM : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorRightComp ζ κ Z).inv) = (tlWhisk X (tensorRightComp ζ κ Z)).inv := rfl
  rw [hL, hR, whiskerLeft_comp, ← reassoc_of% hN, hC]
  simp only [Category.assoc]
  rw [hT, Category.comp_id, hM]
  bicategory

end Cattrace.BraidedMonoidalBicategory
