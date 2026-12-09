import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# The 2-naturality of the braiding in its second slot, as a window

Toolkit of DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; the back of the right tetrahedron T2, lower side: G1 hand GA on loan, 2026-12-02). Generic in the
letters; no letter of the residue enters. Source: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the braiding as a
pseudonatural transformation (its 2-naturality).

* `braidNat_natural_snd_window θ D` — for a 2-isomorphism `θ : w ≅ w'`, on `(D ⊗ w) ⊙ b_{D,X'}`: `D ⊗ θ` (`tensorLeftIso₁₁ D θ`), then the
  pseudonaturality cell `b_{(U_D,w')}`, is `b_{(U_D,w)}`, then `θ ⊗ D` (`tensorRightIso₁₁ θ D`) behind `b_{D,X}` — the 2-naturality of the
  braiding at `(𝟙, θ)`, `braidNat_natural (𝟙 (𝟙 D)) θ.hom` (BraidingNaturality), in the `⊗≫`-block form in which a move of a chain is stated
  (a window of two consecutive cells on its own letters).

The first-slot twin is `braidNat_natural_fst_window` (`Weak/ThreeBlockXiAssoc/Ends/Windows`); the composition law in the second slot, letter
by letter, is `braidNat_comp₃_unit_eq_pass_mirror` (`Weak/ThreeBlockXiAssoc/DPassLettersMirror`) and, for two letters,
`braidNat_tensorLeftComp_hom` (`Weak/ThreeBlockCells/BraidNatSlotComp`). `tensorLeftIso₁₁ D e` and `tensorRightIso₁₁ e D` are `⊗` applied to
`(𝟙, e)`, `(e, 𝟙)` by definition. No coherence theorem. Binder `[BraidedMonoidalBicategoryStructWeak B]` and namespace
`Cattrace.BraidedMonoidalBicategory`: `tensorLeftIso₁₁`, `tensorRightIso₁₁` are declared there (Weak/Sylleptic).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **A 2-cell under `D ⊗ −` passes the braiding with `D`.** On `(D ⊗ w) ⊙ b_{D,X'}`: `D ⊗ θ`, then the pseudonaturality cell `b_{(U_D,w')}`,
is `b_{(U_D,w)}`, then `θ ⊗ D` behind `b_{D,X}` — the 2-naturality of the braiding at `(𝟙, θ)`. -/
theorem braidNat_natural_snd_window {X X' : B} {w w' : X ⟶ X'} (θ : w ≅ w') (D : B) :
    𝟙 ((𝟙 D ⊗ₘ w) ≫ braid D X') ⊗≫
        (tensorLeftIso₁₁ D θ).hom ▷ braid D X' ⊗≫
        (braidNat (𝟙 D) w').hom ⊗≫
        𝟙 (braid D X ≫ (w' ⊗ₘ 𝟙 D)) =
      𝟙 ((𝟙 D ⊗ₘ w) ≫ braid D X') ⊗≫
        (braidNat (𝟙 D) w).hom ⊗≫
        braid D X ◁ (tensorRightIso₁₁ θ D).hom ⊗≫
        𝟙 (braid D X ≫ (w' ⊗ₘ 𝟙 D)) := by
  have hL : (tensorLeftIso₁₁ D θ).hom = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) := rfl
  have hR : (tensorRightIso₁₁ θ D).hom = (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 (𝟙 D)) := rfl
  rw [hL, hR]
  calc _ = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) ▷ braid D X' ≫ (braidNat (𝟙 D) w').hom := by bicategory
    _ = (braidNat (𝟙 D) w).hom ≫ braid D X ◁ (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 (𝟙 D)) := braidNat_natural (𝟙 (𝟙 D)) θ.hom
    _ = _ := by bicategory

end BraidedMonoidalBicategory

end Cattrace
