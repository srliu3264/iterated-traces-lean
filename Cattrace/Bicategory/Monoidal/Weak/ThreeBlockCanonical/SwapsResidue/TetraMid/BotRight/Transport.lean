import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Defs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.CoreTransport

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the transport of the core

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/Transport`: G2 hand sg, 2026-12-02; plan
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

/-- REGION BR-CT: the core of the frame side at `D ⊗ Y` is the core of the route side at `X' ⊗ V`, between the frame cells
`swapsResidueTetraMidBRFrameS`, `swapsResidueTetraMidBRFrameT`.

Proof. `cyclicShiftXiSyllepsisRCore_isModif (𝟙 Z) g (𝟙 Z')` (the modification axiom of the core in its second slot, along
`g = a_{X',Bx,Y} : D ⊗ Y ⟶ X' ⊗ V`) carried through the frame by t2's `isModif_frame_transport` with the post cell
`swapsResidueTetraMidBRPostIso` and the pre cell `swapsResidueTetraMidBRPreIso`: the two frame cells are, by definition, these cells around the
pseudonaturality cells of the source word, resp. of the target word, of the core. The rest is associators and unitors of `B`. -/
theorem swapsResidue_tetraMid_botRight_core_transport :
    whiskerLeftIso (swapsResidueTetraMidBRPreR X X' Y Y' Z Z') (whiskerRightIso (cyclicShiftXiSyllepsisRCore Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z') ((assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))
        ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z')) ≪≫
        swapsResidueTetraMidBRFrameT X X' Y Y' Z Z' =
      swapsResidueTetraMidBRFrameS X X' Y Y' Z Z' ≪≫
        whiskerLeftIso (swapsResidueTetraMidBRPreL X X' Y Y' Z Z') (whiskerRightIso (cyclicShiftXiSyllepsisRCore Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z') (swapsResidueTetraMidBRPost X X' Y Y' Z Z')) := by
  have h := isModif_frame_transport (pre := swapsResidueTetraMidBRPreR X X' Y Y' Z Z') (tail := swapsResidueTetraMidBRPost X X' Y Y' Z Z') _ _
    (cyclicShiftXiSyllepsisRCore_isModif (𝟙 Z) (assoc X' (X ⊗ Y') Y) (𝟙 Z')) (swapsResidueTetraMidBRPostIso X X' Y Y' Z Z') (swapsResidueTetraMidBRPreIso X X' Y Y' Z Z')
  ext
  simp only [swapsResidueTetraMidBRFrameS, swapsResidueTetraMidBRFrameT, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  exact Eq.trans (by bicategory) (Eq.trans h (by bicategory))

end Cattrace.BraidedMonoidalBicategory
