import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMidFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMidMatePasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMidTopPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellPentRev

/-!
# The residue (Σ), middle tetrahedron T3: region TOP (the upper route of the associativity square)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §10, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).
Letters, frame and cut links as in `SwapsResidue.TetraMidFrame`; `D = X' ⊗ Bx`.

* `pentRev_inv_eq_pentagonCell_inv_counit` — the mate relation of `pentRev` and `pentagonCell` read from the side of the counit of `a`
  (four letters, any weak monoidal bicategory): the instance of `pentRev_pentagonCell_mate_pasting` at the landed
  `pentRev_hom_eq_pentagonCell` and the triangle identity `assocCounit_inv_assocUnit_inv_right_id`.
* `swapsResidue_tetraMid_top` — region TOP: the instance of `swapsResidue_tetraMid_top_pasting` at the cells of the two links.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

/-- **`pentRev⁻¹` through `pentagonCell⁻¹`, from the side of the counit.** On `a•_{X,Y,Z⊗W}`: opening `(U_X ⊗ a•_{Y,Z,W}) ⊙ (U_X ⊗ a_{Y,Z,W})` in
front (the whiskered inverse counit of `a_{Y,Z,W}`) and applying `pentagonCell X Y Z W⁻¹` is opening `a•_{X⊗Y,Z,W} ⊙ a_{X⊗Y,Z,W}` behind (the
inverse counit of `a_{X⊗Y,Z,W}`) and applying `pentRev X Y Z W⁻¹`. Both sides:
`a•_{X,Y,Z⊗W} ⟶ (U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W}`. Proof: `pentRev_pentagonCell_mate_pasting` with the landed
`pentRev_hom_eq_pentagonCell X Y Z W` (`pentRev` is `pentagonCell` between the unit of `a_{X⊗Y,Z,W}` and the whiskered counit of
`a_{Y,Z,W}`) and the triangle identity `assocCounit_inv_assocUnit_inv_right_id (X ⊗ Y) Z W`; the whiskered unit built from the inverse
counit is the inverse of the whiskered counit (both are `⊗.mapId⁻¹`, `⊗` of `(1, ε⁻¹)`, `tensorLeftComp⁻¹`). -/
theorem pentRev_inv_eq_pentagonCell_inv_counit {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] (X Y Z W : B) :
    𝟙 (assocInv X Y (Z ⊗ W)) ⊗≫ (whiskerLeftEquivUnit X (assocCounit Y Z W).symm).hom ▷ assocInv X Y (Z ⊗ W) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (pentagonCell X Y Z W).inv ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) =
      𝟙 (assocInv X Y (Z ⊗ W)) ⊗≫ assocInv X Y (Z ⊗ W) ◁ (assocCounit (X ⊗ Y) Z W).inv ⊗≫
        (pentRev X Y Z W).inv ▷ assoc (X ⊗ Y) Z W ⊗≫
        𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) := by
  have hU : (whiskerLeftEquivUnit X (assocCounit Y Z W).symm).hom = (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv := by
    simp [whiskerLeftEquivUnit, whiskerLeftEquivCounit]
  rw [hU]
  exact Eq.trans (by bicategory) (Eq.trans
    (pentRev_pentagonCell_mate_pasting (whiskerLeftEquivCounit X (assocCounit Y Z W)) (pentagonCell X Y Z W) (pentRev X Y Z W)
      (assocUnit (X ⊗ Y) Z W) (assocCounit (X ⊗ Y) Z W).inv
      (by rw [pentRev_hom_eq_pentagonCell X Y Z W]; bicategory)
      (Eq.trans (by bicategory) (assocCounit_inv_assocUnit_inv_right_id (X ⊗ Y) Z W)))
    (by bicategory))

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- **T3, region TOP** (DAG node `lem_three_block_swaps_residue_tetra_mid`, part TOP): the part of the right link `K2` from its
`Ξ_{D,Y,Ez}` on is the upper route `xiAssocTop Y Z' Z D` of the associativity square of `Ξ` in the frame, the frame shift, and the part of
the left link `K1` from its `Ξ_{D,By,Z}` on (`D = X' ⊗ Bx`). No brick. Proof: `swapsResidue_tetraMid_top_pasting` at the cells of the two
links. Its four hypotheses: the front cell `swapsResidueLinkRightFront` is `swapsResidueFrameShiftFront` followed by
`pentagonCell By Z X' Bx⁻¹`, and the tail shift `swapsResidueLinkRightTailShift` is `pentagonCell D Y Z' Z⁻¹` followed by
`swapsResidueFrameShiftTail` (both by unfolding: the same cells); the triangle identity of `a` at `(By, Z, D)`
(`assocUnit_assocCounit_right_id`), which removes the unit `η` of the upper route against the counit of the frame shift; the mate
relation `pentRev_inv_eq_pentagonCell_inv_counit D Y Z' Z` between the route's `ε_a⁻¹ ; pentRev D Y Z' Z⁻¹` and the right link's whiskered
unit and `pentagonCell D Y Z' Z⁻¹`. In the pasting the `Ξ⁻¹_{D,By,Z}` that ends the upper route cancels the `Ξ_{D,By,Z}` of the left link once
the cells of the frame shift have passed it (exchanges). -/
theorem swapsResidue_tetraMid_top :
    swapsResidueLinkRightPost X X' Y Y' Z Z' =
      whiskerLeftIso (swapsResidueFrameFront X X' Y Y' Z Z')
          (whiskerRightIso (xiAssocTop Y Z' Z (X' ⊗ (X ⊗ Y'))) (swapsResidueFrameTail X X' Y Y' Z Z')) ≪≫
        swapsResidueFrameShift X X' Y Y' Z Z' ≪≫ swapsResidueLinkLeftPost X X' Y Y' Z Z' := by
  have hP := swapsResidue_tetraMid_top_pasting
    (threeBlockXiIso (X' ⊗ (X ⊗ Y')) Y (Z' ⊗ Z)).hom
    (whiskerLeftEquivUnit (X' ⊗ (X ⊗ Y')) (assocCounit Y Z' Z).symm).hom
    (braidNat (assocInv Y Z' Z) (𝟙 (X' ⊗ (X ⊗ Y')))).inv
    (swapsResidueLinkRightFront X X' Y Y' Z Z').hom
    (swapsResidueLinkRightTailShift X X' Y Y' Z Z').hom
    (swapsResidueLinkLeftTail X X' Y Y' Z Z').hom
    (assocCounit ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z).inv
    (pentRev (X' ⊗ (X ⊗ Y')) Y Z' Z).inv
    (assocUnit (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y'))).hom
    (threeBlockXiIso (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z)
    (swapsResidueFrameShiftFront X X' Y Y' Z Z').hom
    (assocCounit (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y'))).hom
    (swapsResidueFrameShiftTail X X' Y Y' Z Z').hom
    (pentagonCell (Y ⊗ Z') Z X' (X ⊗ Y')).inv
    (pentagonCell (X' ⊗ (X ⊗ Y')) Y Z' Z).inv
    (by
      simp only [swapsResidueLinkRightFront, swapsResidueFrameShiftFront, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
    (by
      simp only [swapsResidueLinkRightTailShift, swapsResidueFrameShiftTail, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory)
    (Eq.trans (by bicategory) (assocUnit_assocCounit_right_id (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y'))))
    (Eq.trans (by bicategory) (Eq.trans (pentRev_inv_eq_pentagonCell_inv_counit (X' ⊗ (X ⊗ Y')) Y Z' Z) (by bicategory)))
  ext
  simp only [swapsResidueLinkRightPost, swapsResidueFrameShift, swapsResidueLinkLeftPost, xiAssocTop, swapsResidueFrameFront,
    swapsResidueFrameTail, Iso.trans_hom, bicategoricalIsoComp, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (Eq.trans
    (congrArg (fun t => 𝟙 (swapsResidueFrameFront X X' Y Y' Z Z' ≫ xiAssocSrc Y Z' Z (X' ⊗ (X ⊗ Y')) ≫ swapsResidueFrameTail X X' Y Y' Z Z') ⊗≫ t ⊗≫
      𝟙 (swapsResidueMidTop X X' Y Y' Z Z')) hP) ?_)
  · bicategory
  · bicategory

end Cattrace.BraidedMonoidalBicategory
