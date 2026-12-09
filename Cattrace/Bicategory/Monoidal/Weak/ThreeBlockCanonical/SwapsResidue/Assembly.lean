import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.Halves
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.Links
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.LinksRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid

/-!
# The residue (Σ): the assembly of the three tetrahedra

DAG node `lem_three_block_cyclic_shift_compat_weak`, instance (Σ) `threeBlockSwapsResidue_weak` (region S6: the assembly): G2 hand sg,
2026-12-02; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3, §9, §15. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Route (B): directly from Stay's axioms, region by region; no coherence theorem.

(Σ) says that the top swap's three-block cell between two `Ξ` is the pasting of the two bottom swaps' cells. Each of the three cells is a left
half followed by the inverse of a right half (`SwapsResidue.Halves`: `swapTopBlock_hom_eq_halves`, `swapBotBlock_hom_eq_halves`), and the
six halves are compared along the two links `K1 = swapsResidueLinkLeft`, `K2 = swapsResidueLinkRight` (`SwapsResidue.Links`, `LinksRight`) by
three tetrahedra:

* T1 `swapsResidue_tetra_left` (`SwapsResidue.TetraLeft`, DAG node `lem_three_block_swaps_residue_tetra_left`):
  `(Ξ_{Bx,By,Bz} ▷ P[1]) ; topL = (botWord ◁ botL(X,…)) ; K1`;
* T2 `swapsResidue_tetra_right` (`SwapsResidue.TetraRight`, node `lem_three_block_swaps_residue_tetra_right`):
  `(P[3] ◁ Ξ_{Ex,Ey,Ez}) ; topR = (botR(Z,…) ▷ botWord) ; K2`;
* T3 `swapsResidue_tetra_mid` (`SwapsResidue.TetraMid`, node `lem_three_block_swaps_residue_tetra_mid`):
  `(botWord ◁ botR(X,…)) ; K1 = (botL(Z,…) ▷ botWord) ; K2`.

This module: `swapsResidue_tetra_right_mid` (T2 and T3 pasted along `K2`) and `swapsResidue_assembly` — (Σ) in iso form,
`swapsResidueTop X X' Y Y' Z Z' = swapsResidueBot X X' Y Y' Z Z'`; the head `threeBlockSwapsResidue_weak` (`Weak.ThreeBlockCanonical.SwapsResidue`) is
its `.hom` component. No cell of (Σ) is opened here: the proofs use the three tetrahedra, the two halves lemmas, `Iso.inv_hom_id`,
`Iso.hom_inv_id` and the associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- T2 ∘ T3 (region S6 of (Σ), first half of the assembly): the second bottom swap cell `swapBotBlock Z Z' X X' Y Y'` whiskered by the bottom word
of the E-blocks, `P[3] ◁ Ξ_{Ex,Ey,Ez}` and the right half `swapTopBlockR` of the top cell are the right half `swapBotBlockR X X' Y Y' Z Z'` of the
first bottom swap cell (whiskered by the bottom word of the blocks) and the left link `K1 = swapsResidueLinkLeft`.
Proof. The second bottom cell is its left half followed by the inverse of its right half (`swapBotBlock_hom_eq_halves Z Z' X X' Y Y'`). By T2
(`swapsResidue_tetra_right`) `P[3] ◁ Ξ` followed by `topR` is `botR(Z,…) ▷ botWord` followed by `K2`; `botR(Z,…)⁻¹ ; botR(Z,…)` cancels
(`Iso.inv_hom_id`); what is left, `(botL(Z,…) ▷ botWord) ; K2`, is the right side of T3 (`swapsResidue_tetra_mid`), whose left side is the
claim. The regroupings are associators and unitors of `B` (`bicategory` on three or four cells). -/
theorem swapsResidue_tetra_right_mid :
    Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerRightIso (swapBotBlock Z Z' X X' Y Y') (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerLeftIso (cyclicShiftThree Y Y' Z Z' X X') (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        swapTopBlockR X X' Y Y' Z Z' =
      Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerLeftIso (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (swapBotBlockR X X' Y Y' Z Z') ≪⊗≫
        swapsResidueLinkLeft X X' Y Y' Z Z' := by
  have h2 : (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ≫ (swapTopBlockR X X' Y Y' Z Z').hom =
      𝟙 (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockR Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
            ⊗≫ (swapsResidueLinkRight X X' Y Y' Z Z').hom :=
    congrArg Iso.hom (swapsResidue_tetra_right X X' Y Y' Z Z')
  have h3 : 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
        ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom =
      𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockL Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
            ⊗≫ (swapsResidueLinkRight X X' Y Y' Z Z').hom :=
    congrArg Iso.hom (swapsResidue_tetra_mid X X' Y Y' Z Z')
  ext
  show 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
        ⊗≫ (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ⊗≫ (swapTopBlockR X X' Y Y' Z Z').hom =
      𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
            ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom
  rw [h3, swapBotBlock_hom_eq_halves Z Z' X X' Y Y']
  calc _ = 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockL Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
        ⊗≫ (swapBotBlockR Z Z' X X' Y Y').inv ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫
          ((cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ≫ (swapTopBlockR X X' Y Y' Z Z').hom) := by bicategory
    _ = 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockL Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
          ⊗≫ (swapBotBlockR Z Z' X X' Y Y').inv ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫
          (𝟙 (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockR Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
                ⊗≫ (swapsResidueLinkRight X X' Y Y' Z Z').hom) := by rw [h2]
    _ = 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockL Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
          ⊗≫ ((swapBotBlockR Z Z' X X' Y Y').inv ≫ (swapBotBlockR Z Z' X X' Y Y').hom) ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapsResidueLinkRight X X' Y Y' Z Z').hom := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **REGION S6 of (Σ), the assembly: the lower swaps residue in iso form** — `swapsResidueTop X X' Y Y' Z Z' = swapsResidueBot X X' Y Y' Z Z'`.
Proof. The top side is `Ξ_{Bx,By,Bz} ▷ P[1]`, the top swap cell and `P[3] ◁ Ξ⁻¹_{Ex,Ey,Ez}`; the top swap cell is `topL ; topR⁻¹`
(`swapTopBlock_hom_eq_halves`). By T1 (`swapsResidue_tetra_left`) the first two cells are `(botWord ◁ botL(X,…)) ; K1`. Insert
`botR(X,…)⁻¹ ; botR(X,…)` in front of `K1` (`Iso.inv_hom_id`): the first bottom swap cell `botL(X,…) ; botR(X,…)⁻¹` appears
(`swapBotBlock_hom_eq_halves X X' Y Y' Z Z'`), followed by `(botWord ◁ botR(X,…)) ; K1`, which by `swapsResidue_tetra_right_mid` read
backwards is the second bottom swap cell, `P[3] ◁ Ξ_{Ex,Ey,Ez}` and `topR`; the last two cancel against `topR⁻¹` and `P[3] ◁ Ξ⁻¹`
(`Iso.hom_inv_id` twice). What is left is the bottom side: the two bottom swap cells pasted along `P[2]`. The regroupings are associators
and unitors of `B` (`bicategory` on at most five cells; no cell of (Σ) is opened). -/
theorem swapsResidue_assembly :
    swapsResidueTop X X' Y Y' Z Z' = swapsResidueBot X X' Y Y' Z Z' := by
  ext
  have h1 : (threeBlockXiIsoA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')).hom ▷ (cyclicShiftThree X X' Y Y' Z Z') ≫ (swapTopBlockL X X' Y Y' Z Z').hom =
      𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockL X X' Y Y' Z Z').hom
            ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom :=
    congrArg Iso.hom (swapsResidue_tetra_left X X' Y Y' Z Z')
  have h23 : 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
        ⊗≫ (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ⊗≫ (swapTopBlockR X X' Y Y' Z Z').hom =
      𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
            ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom :=
    congrArg Iso.hom (swapsResidue_tetra_right_mid X X' Y Y' Z Z')
  have hK : 𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockL X X' Y Y' Z Z').hom
        ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom =
      (𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ ((swapBotBlockL X X' Y Y' Z Z').hom
            ≫ (swapBotBlockR X X' Y Y' Z Z').inv) ⊗≫ 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
            ≫
        (𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
              ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom) := by
    calc _ = 𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockL X X' Y Y' Z Z').hom
          ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (𝟙 (swapsResidueMidBot X X' Y Y' Z Z')) ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom := by bicategory
      _ = 𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockL X X' Y Y' Z Z').hom
            ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ ((swapBotBlockR X X' Y Y' Z Z').inv ≫ (swapBotBlockR X X' Y Y' Z Z').hom) ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom := by
          rw [Iso.inv_hom_id]
      _ = _ := by bicategory
  have hR : (𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
        ⊗≫ (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ⊗≫ (swapTopBlockR X X' Y Y' Z Z').hom) ≫ (swapTopBlockR X X' Y Y' Z Z').inv
        ≫
        (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).inv =
      𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
            ⊗≫ 𝟙 (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) := by
    calc _ = 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
          ⊗≫ (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ⊗≫ ((swapTopBlockR X X' Y Y' Z Z').hom ≫ (swapTopBlockR X X' Y Y' Z Z').inv)
          ⊗≫
          (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).inv := by bicategory
      _ = 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
            ⊗≫ (cyclicShiftThree Y Y' Z Z' X X') ◁ ((threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ≫ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).inv)
            ⊗≫ 𝟙 (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) := by
          rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc (swapsResidueTop X X' Y Y' Z Z').hom
      = ((threeBlockXiIsoA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')).hom ▷ (cyclicShiftThree X X' Y Y' Z Z') ≫ (swapTopBlockL X X' Y Y' Z Z').hom) ≫ (swapTopBlockR X X' Y Y' Z Z').inv
            ≫ (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).inv := by
        simp only [swapsResidueTop, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          swapTopBlock_hom_eq_halves, Category.assoc]
    _ = (𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ ((swapBotBlockL X X' Y Y' Z Z').hom
          ≫ (swapBotBlockR X X' Y Y' Z Z').inv) ⊗≫ 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
          ≫
          (𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
                ⊗≫ (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).hom ⊗≫ (swapTopBlockR X X' Y Y' Z Z').hom) ≫ (swapTopBlockR X X' Y Y' Z Z').inv
                ≫
          (cyclicShiftThree Y Y' Z Z' X X') ◁ (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).inv := by
        rw [h1, hK, h23]; simp only [Category.assoc]
    _ = (𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ ((swapBotBlockL X X' Y Y' Z Z').hom
          ≫ (swapBotBlockR X X' Y Y' Z Z').inv) ⊗≫ 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
          ≫ (𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlock Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
          ⊗≫ 𝟙 (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) := by
        rw [hR]
    _ = (swapsResidueBot X X' Y Y' Z Z').hom := by
        simp only [swapsResidueBot, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, swapBotBlock_hom_eq_halves X X' Y Y' Z Z']
        bicategory

end Cattrace.BraidedMonoidalBicategory
