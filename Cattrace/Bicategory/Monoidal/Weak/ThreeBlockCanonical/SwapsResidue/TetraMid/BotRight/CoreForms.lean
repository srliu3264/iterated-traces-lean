import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Defs

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the two sides in core form

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/CoreForms`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters, frame and cut links as in `SwapsResidue.TetraMidFrame`,
`SwapsResidue.TetraMid.BotFrame`; `D = X' ⊗ Bx`, `V = Bx ⊗ Y`, `g = a_{X',Bx,Y} : D ⊗ Y ⟶ X' ⊗ V`, `f₂ = a_{Z,X',Bx}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- REGION BR-CF-L: the route side of region BR is its cells before the core, the core `cyclicShiftXiSyllepsisRCore Z (X' ⊗ V) Z'` of brick G″
between the words `swapsResidueTetraMidBRPreL` and `swapsResidueTetraMidBRPost`, and its cells after the core. Proof: `swapBotBlockR` unfolded,
its `Θ_R = cyclicShiftBraidR V X' Z Z'` in core form (`cyclicShiftBraidR_eq_core`, `SwapsResidue.TetraRight.CoreR`); the two chains have the
same cells in the same order (associators and unitors of `B`). -/
theorem swapsResidue_tetraMid_botRight_route_core :
    Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerLeftIso (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (swapBotBlockR X X' Y Y' Z Z') ≪⊗≫
        swapsResidueLinkLeftPre X X' Y Y' Z Z' =
      swapsResidueTetraMidBRRouteFront X X' Y Y' Z Z' ≪≫
        whiskerLeftIso (swapsResidueTetraMidBRPreL X X' Y Y' Z Z') (whiskerRightIso (cyclicShiftXiSyllepsisRCore Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z') (swapsResidueTetraMidBRPost X X' Y Y' Z Z')) ≪≫
        swapsResidueTetraMidBRRouteBack X X' Y Y' Z Z' := by
  ext
  simp only [swapBotBlockR, cyclicShiftBraidR_eq_core, swapsResidueTetraMidBRRouteFront, swapsResidueTetraMidBRRouteBack,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- REGION BR-CF-R: the frame side of region BR is its cells before the core, the core `cyclicShiftXiSyllepsisRCore Z (D ⊗ Y) Z'` between the
words `swapsResidueTetraMidBRPreR` and `(g ⊗ U_{Ez}) ⊙ swapsResidueTetraMidBRPost`, and its cells after the core. Proof: `xiCoreLRRight`
unfolded; the two chains have the same cells in the same order. -/
theorem swapsResidue_tetraMid_botRight_frame_core :
    swapsResidueTetraMidBotFrame X X' Y Y' Z Z' ≪≫
        whiskerLeftIso (swapsResidueFrameFront X X' Y Y' Z Z') (whiskerRightIso (xiCoreLRRight Y Z' Z (X' ⊗ (X ⊗ Y'))) (swapsResidueFrameTail X X' Y Y' Z Z')) ≪≫
        swapsResidueFrameShift X X' Y Y' Z Z' =
      swapsResidueTetraMidBRFrameFront X X' Y Y' Z Z' ≪≫
        whiskerLeftIso (swapsResidueTetraMidBRPreR X X' Y Y' Z Z') (whiskerRightIso (cyclicShiftXiSyllepsisRCore Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z') ((assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z')) ≪≫
        swapsResidueTetraMidBRFrameBack X X' Y Y' Z Z' := by
  ext
  simp only [xiCoreLRRight, swapsResidueTetraMidBRFrameFront, swapsResidueTetraMidBRFrameBack, swapsResidueFrameFront,
    swapsResidueFrameTail, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end Cattrace.BraidedMonoidalBicategory
