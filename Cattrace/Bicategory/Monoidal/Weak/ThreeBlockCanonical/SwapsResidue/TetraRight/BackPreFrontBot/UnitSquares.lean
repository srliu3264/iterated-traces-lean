import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# The right tetrahedron T2 of (Σ), junction J6 of the pre cells: two squares read through unit constraints (generic)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), junction J6 of region T2-B5, part `TetraRight/BackPreFrontBot/UnitSquares`: G2 hand t1,
2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111);
the two statements are the agent's (unit-constraint bookkeeping of the prism `(def)` of junction J6). Generic in the objects and 1-cells.

* `tensorLeftIso₁₁_square_symm_eq`: a square `n : x ≫ s' ≅ s ≫ y` inverted under `U_Y ⊗ −`, written with the tensorators of `U_Y ⊗ −` and a
  2-cell `τ : b ≅ y` in front, is `whiskerNatLeft (𝟙 Y) n` inverted behind `U_Y ⊗ τ` (the form in which the prism of `pentRev` has its
  first square).
* `assocInvNat_unitNest_fst`: the naturality cell of `a•` at `(U_{X⊗Y}, U_Z, g)` through the one at `(U_X ⊗ U_Y, U_Z, g)` — the
  naturality of the naturality cell of `a•` in the unit constraint `ι_{X,Y}` of its first strand; the `a•` twin of the landed
  `assocNat_unitNest_id_eq` (`Weak/ThreeBlockCells/PentagonInvPairNatural`), in the form of an equation of 2-cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **A square inverted under `U_Y ⊗ −`, through the tensorators.** For `n : x ≫ s' ≅ s ≫ y` and `τ : b ≅ y`: the tensorator of
`(U_Y ⊗ s) ⊙ (U_Y ⊗ b)`, then `U_Y ⊗ (s ◁ τ ; n⁻¹)`, then the inverse tensorator of `(U_Y ⊗ x) ⊙ (U_Y ⊗ s')`, is `U_Y ⊗ τ` followed by the
inverse of `whiskerNatLeft (𝟙 Y) n`.

Proof. `tensorLeftIso₁₁ Y (s ◁ τ ≪≫ n.symm)` is `⊗` applied to `(𝟙, s ◁ τ)` and then to `(𝟙, n⁻¹)` (functoriality of `⊗` on 2-cells); the
first passes the tensorator by its naturality (`DualPair.tensorLeftComp_natural_right`); the rest is `whiskerNatLeft_id_inv`
(`Weak/ThreeBlockCells/EvalGenComp`). -/
theorem tensorLeftIso₁₁_square_symm_eq (Y : B) {P P' Q Q' : B} {x : P ⟶ P'} {s' : P' ⟶ Q'} {s : P ⟶ Q} {y b : Q ⟶ Q'}
    (n : x ≫ s' ≅ s ≫ y) (τ : b ≅ y) :
    (tensorLeftComp Y s b).hom ≫ (tensorLeftIso₁₁ Y (whiskerLeftIso s τ ≪≫ n.symm)).hom ≫ (tensorLeftComp Y x s').inv =
      (𝟙 Y ⊗ₘ s) ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) τ)).hom ≫ (whiskerNatLeft (𝟙 Y) n).inv := by
  have hV : (tensorLeftIso₁₁ Y (whiskerLeftIso s τ ≪≫ n.symm)).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (s ◁ τ.hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ n.inv) := by
    rw [← PrelaxFunctor.map₂_comp]
    simp only [tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hT : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) τ)).hom =
      (tensorFun B).map₂ ((𝟙 (𝟙 Y) ×ₘ τ.hom : (𝟙 Y ×ₘ b) ⟶ (𝟙 Y ×ₘ y))) := rfl
  have hNat := DualPair.tensorLeftComp_natural_right Y s τ.hom
  rw [hV, whiskerNatLeft_id_inv, hT, reassoc_of% hNat]
  simp only [Category.assoc]

/-- **`a•_{(U_{X⊗Y}, U_Z, g)}` through `a•_{(U_X ⊗ U_Y, U_Z, g)}`**, as an equation of 2-cells: the unit constraint
`tensorIdLeft X Y (𝟙 Z ⊗ₘ g)` in front of the cell at `U_{X⊗Y}` is the cell at `U_X ⊗ U_Y` followed by the unit constraint
`tensorIdLeft X Y (𝟙 Z)` tensored with `g`.

Proof. The naturality of the naturality cell of `a•` in the 2-cell `(ι_{X,Y}, 𝟙, 𝟙)` (`StrongTrans.naturality_naturality_iso`); the
2-cell carried through `⊗ ∘ (1 × ⊗)` is `tensorIdLeft X Y (𝟙 Z ⊗ₘ g)` (`assocTarget_map₂Iso_mapId_refl_refl`,
`Weak/ThreeBlockCells/PentagonInvPairNatural`), and it cancels against its inverse. -/
theorem assocInvNat_unitNest_fst (X Y Z : B) {W W' : B} (g : W ⟶ W') :
    (tensorIdLeft X Y (𝟙 Z ⊗ₘ g)).hom ▷ assocInv (X ⊗ Y) Z W' ≫ (assocInvNat (𝟙 (X ⊗ Y)) (𝟙 Z) g).hom =
      (assocInvNat (𝟙 X ⊗ₘ 𝟙 Y) (𝟙 Z) g).hom ≫
        assocInv (X ⊗ Y) Z W ◁ ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z)) (Iso.refl g))).hom := by
  have hN := congrArg Iso.hom ((assocEquiv B).inv.naturality_naturality_iso
    (Iso.prod ((tensorFun B).mapId (X, Y)) (Iso.prod (Iso.refl (𝟙 Z)) (Iso.refl g)) :
      ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ (𝟙 Z ×ₘ g)) ≅ (𝟙 (X ⊗ Y) ×ₘ (𝟙 Z ×ₘ g))))
  have h1 := congrArg Iso.inv (assocTarget_map₂Iso_mapId_refl_refl X Y Z g)
  change (assocInvNat (𝟙 (X ⊗ Y)) (𝟙 Z) g).hom = _ at hN
  rw [hN]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have h1' : ∀ {P Q : B × B × B} {a b : P ⟶ Q} (e : a ≅ b),
      ((assocTarget B (tensorFun B)).map₂Iso e.symm).hom = ((assocTarget B (tensorFun B)).map₂Iso e).inv := fun _ => rfl
  rw [h1', h1]
  have h3 : (tensorIdLeft X Y (𝟙 Z ⊗ₘ g)).hom ▷ assocInv (X ⊗ Y) Z W' ≫
      (tensorIdLeft X Y (𝟙 Z ⊗ₘ g)).inv ▷ assocInv (X ⊗ Y) Z W' ≫ (assocInvNat (𝟙 X ⊗ₘ 𝟙 Y) (𝟙 Z) g).hom ≫
        assocInv (X ⊗ Y) Z W ◁ ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z)) (Iso.refl g))).hom =
      (assocInvNat (𝟙 X ⊗ₘ 𝟙 Y) (𝟙 Z) g).hom ≫
        assocInv (X ⊗ Y) Z W ◁ ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z)) (Iso.refl g))).hom := by
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  exact h3

end Cattrace.BraidedMonoidalBicategory
