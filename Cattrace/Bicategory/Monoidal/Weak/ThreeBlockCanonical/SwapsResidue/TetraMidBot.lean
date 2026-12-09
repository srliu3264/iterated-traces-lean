import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLR

/-!
# The residue (Σ), middle tetrahedron T3: region BOT (the lower route of the associativity square)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT, part `TetraMidBot`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §11, §12. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters, frame and cut links as in `SwapsResidue.TetraMidFrame`; `D = X' ⊗ Bx`;
`(A, B, C, D) = (Y, Z', Z, X' ⊗ Bx)` for the four-letter routes of `SwapsResidue.TetraMid.XiCoreLRDefs`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- **T3, region BOT** (DAG node `lem_three_block_swaps_residue_tetra_mid`, part BOT): the left half `swapBotBlockL Z Z' X X' Y Y'` of the
second bottom swap, the part of the right link `K2` before its `Ξ`, the lower route `xiAssocBot Y Z' Z D` of the associativity square of `Ξ` in
the frame and the frame shift are the right half `swapBotBlockR X X' Y Y' Z Z'` of the first bottom swap followed by the part of the left link
`K1` before its `Ξ` (`D = X' ⊗ Bx`). Proof: by region BL (`swapsResidue_tetraMid_bot_left`) the first two factors are the frame iso `F` and the
head of the four-letter left route in the frame; the head followed by `xiAssocBot` is `xiCoreLRLeft` (`xiCoreLRLeft_eq_head`), which is
`xiCoreLRRight` by the four-letter square `threeBlockXi_assocBot_coreLR Y Z' Z D`; `F`, `xiCoreLRRight` in the frame and the frame shift are the
right-hand side by region BR (`swapsResidue_tetraMid_bot_right`). Whiskering is functorial. -/
theorem swapsResidue_tetraMid_bot :
    (Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerRightIso (swapBotBlockL Z Z' X X' Y Y') (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        swapsResidueLinkRightPre X X' Y Y' Z Z') ≪≫
        whiskerLeftIso (swapsResidueFrameFront X X' Y Y' Z Z') (whiskerRightIso (xiAssocBot Y Z' Z (X' ⊗ (X ⊗ Y'))) (swapsResidueFrameTail X X' Y Y' Z Z')) ≪≫
        swapsResidueFrameShift X X' Y Y' Z Z' =
      Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerLeftIso (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (swapBotBlockR X X' Y Y' Z Z') ≪⊗≫
        swapsResidueLinkLeftPre X X' Y Y' Z Z' := by
  rw [swapsResidue_tetraMid_bot_right, swapsResidue_tetraMid_bot_left, ← threeBlockXi_assocBot_coreLR, xiCoreLRLeft_eq_head]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

end Cattrace.BraidedMonoidalBicategory
