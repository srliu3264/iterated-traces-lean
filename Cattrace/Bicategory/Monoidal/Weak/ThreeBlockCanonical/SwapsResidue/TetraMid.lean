import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMidBot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMidTop
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc

/-!
# The residue (Σ): the middle tetrahedron T3

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3, §9–§12, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).
Letters and cells as in `SwapsResidue.Halves`, `SwapsResidue.Links`, `SwapsResidue.LinksRight`, `SwapsResidue.TetraMidFrame`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- **T3, the middle tetrahedron of (Σ)** (DAG node `lem_three_block_swaps_residue_tetra_mid`): the two 2-cells
`b_{By,Bz⊗Bx} ⊙ a ⊙ P[2] ⊙ b_{Ez,Ex⊗Ey} ⊙ a ⇒ swapsResidueMidTop` agree — the right half of the first bottom swap cell followed by the left
link `K1`, and the left half of the second bottom swap cell followed by the right link `K2`. In the rotation reading: both are
`ρ[0;2] ρ[2;5] ρ[1;2] ⇒ ρ[0;3]`; the first splits `ρ[1;2] = ρ[1;1] ρ[2;1]` and cancels `ρ[2;5] ρ[1;1]`, the second splits
`ρ[0;2] = ρ[0;1] ρ[1;1]` and cancels `ρ[1;1] ρ[2;5]`.

Proof. Cut the two links at their `Ξ` (`swapsResidueLinkLeft_eq_pre_post`, `swapsResidueLinkRight_eq_pre_post`): `K1 = K1pre ; K1post`,
`K2 = K2pre ; K2post`. By region TOP (`swapsResidue_tetraMid_top`) `K2post` is the upper route `xiAssocTop Y Z' Z D` of the associativity square
of `Ξ` in the frame, the frame shift and `K1post` (`D = X' ⊗ Bx`); by the associativity of `Ξ` (`threeBlockXi_assoc Y Z' Z D`) the upper route is
the lower route `xiAssocBot Y Z' Z D`; by region BOT (`swapsResidue_tetraMid_bot`) the left half of the second bottom swap, `K2pre`, the lower
route in the frame and the frame shift are the right half of the first bottom swap followed by `K1pre`. The three steps are joined by the
associators of `⊙` (`bicategory`). -/
theorem swapsResidue_tetra_mid :
    Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerLeftIso (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (swapBotBlockR X X' Y Y' Z Z') ≪⊗≫
        swapsResidueLinkLeft X X' Y Y' Z Z' =
      Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerRightIso (swapBotBlockL Z Z' X X' Y Y') (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        swapsResidueLinkRight X X' Y Y' Z Z' := by
  have hK1 : (swapsResidueLinkLeft X X' Y Y' Z Z').hom = (swapsResidueLinkLeftPre X X' Y Y' Z Z').hom ≫ (swapsResidueLinkLeftPost X X' Y Y' Z Z').hom :=
    congrArg Iso.hom (swapsResidueLinkLeft_eq_pre_post X X' Y Y' Z Z')
  have hK2 : (swapsResidueLinkRight X X' Y Y' Z Z').hom = (swapsResidueLinkRightPre X X' Y Y' Z Z').hom ≫ (swapsResidueLinkRightPost X X' Y Y' Z Z').hom :=
    congrArg Iso.hom (swapsResidueLinkRight_eq_pre_post X X' Y Y' Z Z')
  have hTop : (swapsResidueLinkRightPost X X' Y Y' Z Z').hom = (swapsResidueFrameFront X X' Y Y' Z Z') ◁ (xiAssocBot Y Z' Z (X' ⊗ (X ⊗ Y'))).hom ▷ (swapsResidueFrameTail X X' Y Y' Z Z')
        ≫ (swapsResidueFrameShift X X' Y Y' Z Z').hom ≫ (swapsResidueLinkLeftPost X X' Y Y' Z Z').hom := by
    have h := congrArg Iso.hom (swapsResidue_tetraMid_top X X' Y Y' Z Z')
    rw [threeBlockXi_assoc Y Z' Z (X' ⊗ (X ⊗ Y'))] at h
    exact h
  have hBot : (𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
      ⊗≫ (swapBotBlockL Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
        ⊗≫ (swapsResidueLinkRightPre X X' Y Y' Z Z').hom) ≫
        (swapsResidueFrameFront X X' Y Y' Z Z') ◁ (xiAssocBot Y Z' Z (X' ⊗ (X ⊗ Y'))).hom ▷ (swapsResidueFrameTail X X' Y Y' Z Z') ≫ (swapsResidueFrameShift X X' Y Y' Z Z').hom
              =
      𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
            ⊗≫ (swapsResidueLinkLeftPre X X' Y Y' Z Z').hom :=
    congrArg Iso.hom (swapsResidue_tetraMid_bot X X' Y Y' Z Z')
  ext
  show 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
        ⊗≫ (swapsResidueLinkLeft X X' Y Y' Z Z').hom =
      𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockL Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
            ⊗≫ (swapsResidueLinkRight X X' Y Y' Z Z').hom
  rw [hK1, hK2, hTop]
  calc 𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
        ⊗≫ ((swapsResidueLinkLeftPre X X' Y Y' Z Z').hom ≫ (swapsResidueLinkLeftPost X X' Y Y' Z Z').hom)
      = (𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ◁ (swapBotBlockR X X' Y Y' Z Z').hom
            ⊗≫ (swapsResidueLinkLeftPre X X' Y Y' Z Z').hom) ≫ (swapsResidueLinkLeftPost X X' Y Y' Z Z').hom := by bicategory
    _ = ((𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ (swapBotBlockL Z Z' X X' Y Y').hom ▷ (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
          ⊗≫ (swapsResidueLinkRightPre X X' Y Y' Z Z').hom) ≫
          (swapsResidueFrameFront X X' Y Y' Z Z') ◁ (xiAssocBot Y Z' Z (X' ⊗ (X ⊗ Y'))).hom ▷ (swapsResidueFrameTail X X' Y Y' Z Z') ≫ (swapsResidueFrameShift X X' Y Y' Z Z').hom)
                ≫ (swapsResidueLinkLeftPost X X' Y Y' Z Z').hom := by rw [hBot]
    _ = _ := by bicategory

end Cattrace.BraidedMonoidalBicategory
