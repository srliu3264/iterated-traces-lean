import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.BotCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.BotFormPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.CoreTransport
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.Tail

/-!
# The left tetrahedron T1 of (Σ): the lower side in four-letter form

DAG node `lem_three_block_swaps_residue_tetra_left`, part `TetraLeft/BotForm` (G2 hand t1, 2026-12-02). Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters as in `SwapsResidue.Halves`.
Text written by `lean/.sandbox/G2/tetra_left_t1/gen/gen_level1.py`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- The composition axiom of the braiding for `b_{(ρ,U_X')}`, `ρ = a•_{Bx,By,Z} ⊙ (f ⊗ U_Z)`, `f = a•_{Bx,Y,Z'}`, in the inverse direction: carrying
`U_X' ⊗ ρ` back across `b_{Bx⊗W,X'}` and splitting `ρ ⊗ U_X'` by the tensorator is splitting `U_X' ⊗ ρ` by the tensorator and carrying
the two factors back one after the other (`braidNat_tensorRightComp_split`). -/
theorem swapsResidue_tetra_left_braidNat_rho_split :
    (𝟙 ((braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ≫ (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)))) ⊗≫ (braidNat (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)) (𝟙 X')).inv ⊗≫ (tensorRightComp (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) X').inv ▷ ((braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X')) ⊗≫ 𝟙 ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ⊗ₘ 𝟙 X') ≫ (((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X') ≫ (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X')) : (braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ≫ (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z))) ⟶ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ⊗ₘ 𝟙 X') ≫ (((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X') ≫ (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X')) = 𝟙 ((braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ≫ (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)))) ⊗≫ ((braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X')) ◁ (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)).inv ⊗≫ (braidNat (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (𝟙 X')).inv ▷ ((𝟙 X' ⊗ₘ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z))) ⊗≫ ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ⊗ₘ 𝟙 X')) ◁ (braidNat ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) (𝟙 X')).inv ⊗≫ 𝟙 ((assocInv (X ⊗ Y') (Y ⊗ Z') Z ⊗ₘ 𝟙 X') ≫ (((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X') ≫ (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X')) := by
  have h := braidNat_tensorRightComp_split X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)
  have hs : (braidNat (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)) (𝟙 X')).inv ≫
        (tensorRightComp (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) X').inv ▷ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' =
      braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X' ◁ (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)).inv ≫
        (squarePaste (braidNat (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (𝟙 X')) (braidNat ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) (𝟙 X'))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun t => t ≫ (α_ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ⊗ₘ 𝟙 X') (((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X') (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X')).hom) hs) ?_)
  · bicategory
  · simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory

/-- REGION T1-bot (DAG node `lem_three_block_swaps_residue_tetra_left`): the lower side of the left tetrahedron is the lower route
`xiAssocSyllepsisBot By Z X' Bx` of the four-letter square with one full turn, whiskered by the inert word and conjugated by the tail
cell `swapsResidueTetraLeftTailIso`, followed by the inverse unit of `a` at `(X', Bx, W)`.

Proof (`f = a•_{Bx,Y,Z'}`, `ρ = a•_{Bx,By,Z} ⊙ (f ⊗ U_Z)`). (1) The lower side is the pasting of its nineteen cells
(`swapsResidue_tetra_left_bot_cells`: `swapBotBlockL` with `cyclicShiftThreeFirstIso⁻¹` and `rebracketPre⁻¹` unfolded and
`Θ_L = cyclicShiftBraidL V X' Z Z'` rewritten by brick G as the unit of `a` at `(Z, X', V⊗Z')` and the core
`cyclicShiftXiSyllepsisLCore Z X' (V ⊗ Z')`; then the factors of `swapsResidueLinkLeft` and `swapsResidueLinkLeftTail`). (2) The pasting
lemma `swapsResidue_tetra_left_bot_pasting` on the thirteen cells between the first one and the last five: `b_{(ρ,U_X')}⁻¹` and
`tensorRightComp⁻¹` split by the composition axiom of `b` (`swapsResidue_tetra_left_braidNat_rho_split`); the nine cells that carry `f`
across the word around the unit and the core at `V ⊗ Z'` are, by the slot transport `cyclicShiftXiSyllepsisLCore_transport Z X' f` (the
modification axiom of the core in its third slot), the naturality of `a•` at `(U_X', f, U_Z)`, the unit of `a` at `(Z, X', Bx⊗By)` and the
core at `Bx ⊗ By`; the other moves are exchanges of disjoint cells. (3) What is left before the cells of
`xiAssocSyllepsisBot By Z X' Bx` is the inverse of `swapsResidueTetraLeftTailIso`, what is left after them is
`swapsResidueTetraLeftTailIso` and the inverse unit of `a` at `(X', Bx, W)`; this end is matched with the definitions by `bicategory`. -/
theorem swapsResidue_tetra_left_bot_form :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (swapBotBlockL X X' Y Y' Z Z') ≪⊗≫
        swapsResidueLinkLeft X X' Y Y' Z Z' :
      threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z' ≅ swapsResidueMidTop X X' Y Y' Z Z') =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (xiAssocSrc (Y ⊗ Z') Z X' (X ⊗ Y') ≫ xiAssocSyllepsisMid (Y ⊗ Z') Z X' (X ⊗ Y'))
          (swapsResidueTetraLeftTailIso X X' Y Y' Z Z').symm ≪⊗≫
        whiskerRightIso (xiAssocSyllepsisBot (Y ⊗ Z') Z X' (X ⊗ Y')) (swapsResidueTetraLeftInert X X' Y Y' Z Z') ≪⊗≫
        whiskerLeftIso (xiAssocSyllepsisTgt (Y ⊗ Z') Z X' (X ⊗ Y')) (swapsResidueTetraLeftTailIso X X' Y Y' Z Z') ≪⊗≫
        whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')))
          (whiskerRightIso (assocUnit X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z)).symm ((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))) ≪⊗≫
        Iso.refl _ := by
  have key := swapsResidue_tetra_left_bot_pasting
      (braidNat (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)) (𝟙 X'))
      (tensorRightComp (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) X')
      (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z))
      (pentRev (X ⊗ Y') (Y ⊗ Z') Z X')
      (assocUnit (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X'))
      (braidNat (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (𝟙 X'))
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) (pentagonator Z X' (X ⊗ Y') (Y ⊗ Z')).symm ≪⊗≫ whiskerRightIso (braidNat (𝟙 (Y ⊗ Z')) (assoc Z X' (X ⊗ Y'))).symm (assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') ≫ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') (Y ⊗ Z'))) ≪⊗≫ Iso.refl _ : braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ assoc Z X' ((X ⊗ Y') ⊗ (Y ⊗ Z')) ≅ (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') ≫ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') (Y ⊗ Z')))
      (braidNat ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) (𝟙 X'))
      (assocInvNat (assocInv (X ⊗ Y') Y Z') (𝟙 Z) (𝟙 X'))
      (tensorIdRight (assocInv (X ⊗ Y') Y Z') Z X')
      (braidNat (𝟙 (Z ⊗ X')) (assocInv (X ⊗ Y') Y Z'))
      (assocUnit Z X' (((X ⊗ Y') ⊗ Y) ⊗ Z'))
      (cyclicShiftXiSyllepsisLCore Z X' (((X ⊗ Y') ⊗ Y) ⊗ Z'))
      (tensorIdLeft Z X' (assocInv (X ⊗ Y') Y Z'))
      (assocNat (𝟙 Z) (𝟙 X') (assocInv (X ⊗ Y') Y Z'))
      (braidNat (𝟙 Z) (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') Y Z')))
      (assocInvNat (𝟙 X') (assocInv (X ⊗ Y') Y Z') (𝟙 Z))
      (assocUnit Z X' ((X ⊗ Y') ⊗ (Y ⊗ Z')))
      (cyclicShiftXiSyllepsisLCore Z X' ((X ⊗ Y') ⊗ (Y ⊗ Z')))
      (swapsResidue_tetra_left_braidNat_rho_split X X' Y Y' Z Z')
      (cyclicShiftXiSyllepsisLCore_transport Z X' ((assocInv (X ⊗ Y') Y Z')))
  ext
  refine (swapsResidue_tetra_left_bot_cells X X' Y Y' Z Z').trans ?_
  refine Eq.trans (congrArg (fun t : (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ (assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ≫ (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z'))) ≫ (assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) ≫ (𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ (assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X') ≫ (braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ≫ (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z))) ≫ (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z) ⟶ (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y')))) ≫ (assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z')) ≫ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') (Y ⊗ Z')) ≫ (braid Z (X' ⊗ ((X ⊗ Y') ⊗ (Y ⊗ Z')))) ≫ ((𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') Y Z')) ⊗ₘ 𝟙 Z) =>
      𝟙 (threeBlockSrcA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z') ⊗≫ (𝟙 ((braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ (assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ≫ (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z'))) ≫ (assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) ≫ (𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ (assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X') ≫ (braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ≫ (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z)) ≫ ((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))) ⊗≫ ((braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ (assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) ≫ (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z'))) ≫ (assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) ≫ (𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ (assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X') ≫ (braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X')) ◁ (Iso.refl _ ≪⊗≫ (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z) ≪⊗≫ Iso.refl _ : (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z))) ≫ assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ ((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≅ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ ((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))).inv ⊗≫ (t) ▷ (((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z')) (braidNat (𝟙 Z) (assoc X' (X ⊗ Y') (Y ⊗ Z'))) ≪⊗≫ whiskerLeftIso (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) (whiskerRightIso (threeBlockXiIso (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z) (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z)) ≪⊗≫ whiskerRightIso (pentagonCell (Y ⊗ Z') Z X' (X ⊗ Y')).symm (braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z)) ≪⊗≫ whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z)) (assocUnit X' ((X ⊗ Y') ⊗ (Y ⊗ Z')) Z) ≪⊗≫ whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y'))) (whiskerRightIso (pentVar₂ X' (X ⊗ Y') (Y ⊗ Z') Z).symm (assocInv X' ((X ⊗ Y') ⊗ (Y ⊗ Z')) Z)) ≪⊗≫ Iso.refl _ : (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') ≫ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') (Y ⊗ Z')) ≫ braid Z (X' ⊗ ((X ⊗ Y') ⊗ (Y ⊗ Z'))) ≅ (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y'))) ≫ assoc X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z) ≫ assocInv X' ((X ⊗ Y') ⊗ (Y ⊗ Z')) Z).hom ▷ (((𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') Y Z')) ⊗ₘ 𝟙 Z) ≫ ((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ ((assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y'))) ≫ (assoc X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z)) ≫ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z)) ◁ ((assocInvNat (𝟙 X') (assocInv (X ⊗ Y') Y Z') (𝟙 Z)).inv ▷ (((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))) ⊗≫ ((assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y'))) ≫ (assoc X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z))) ◁ ((tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z)).hom ▷ ((assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z) ≫ ((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))) ⊗≫ ((assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y'))) ≫ (assoc X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z))) ◁ (Iso.refl _ ≪⊗≫ (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z) ≪⊗≫ Iso.refl _ : (𝟙 X' ⊗ₘ (assocInv (X ⊗ Y') (Y ⊗ Z') Z ≫ ((assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z))) ≫ assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ ((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≅ assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ ((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))).hom ⊗≫ ((assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')))) ◁ ((assocUnit X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z)).inv ▷ (((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))))) ⊗≫ 𝟙 ((assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y'))) ≫ ((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))))) ⊗≫ 𝟙 (swapsResidueMidTop X X' Y Y' Z Z')) key) ?_
  simp only [swapsResidueTetraLeftTailIso, xiAssocSyllepsisBot, cyclicShiftXiSyllepsisLCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Cattrace.BraidedMonoidalBicategory
