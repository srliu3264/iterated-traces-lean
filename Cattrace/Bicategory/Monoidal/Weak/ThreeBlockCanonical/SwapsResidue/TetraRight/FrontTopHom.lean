import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FrontTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.DPassLetters
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Ends.Windows
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FrontTopPastingChain

/-!
# The right tetrahedron T2 of (Σ), region F2: the upper front in normal form, as an equation of 2-cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/FrontTopHom`: G2 hand t1 for the paste owner G2 hand t2, 2026-12-02 (generated
by `lean/.sandbox/G2/tetra_left_t1/gen/gen_front_top.py`). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map"); the statement is
that of region T2-F2 (`tetraRight_front_top`, `TetraRight/FrontSides`, G2 hand t2) read on the underlying 2-cells.

The proof of region F2 is kept in this module, apart from `TetraRight/FrontSides`, so that each file compiles alone within the single-file
limit; `tetraRight_front_top` is `Iso.ext` of the theorem below. Letters and cells as in `TetraRight/FrontTopPasting1`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- REGION T2-F2 on 2-cells (DAG node `lem_three_block_swaps_residue_tetra_right`): the front of the upper side of T2 in the frame, followed
by the inverse front of the upper route of the four-letter square, and the normal form `tetraRightFrontOf` at the upper tail cell have the
same underlying 2-cell. Bookkeeping, no pentagon identity.

Proof. Both sides are unfolded to their cells (twenty-four on the left, thirteen on the right) and compared by the pasting lemma
`tetraRightFrontTop_pasting` (`TetraRight/FrontTopPastingChain`: bare bicategory; `whisker_exchange` moves and cancellations of `rebracketPre`, of the counit of `a` at
`(Ex, Ey, Ez)`, of the unit of `a` at `(Ey, Ez, Ex)` and of `Ξ_{Ex,Ey,Ez}` against their inverses), with two facts about the braiding:
(1) THE SECOND BRAIDING `b_{·,Ex}` (`tetraRightFrontTop_second_braiding`): the cell `b_{(rebr,U_{Ex})}`, then `U_{Ex} ⊗ pentagonCell Y' Y Z' Z` and the
inverse cells at `U_{Y'} ⊗ a_{Y,Z',Z}` and at `a•_{Y',Y,Ez}`, is `pentagonCell Y' Y Z' Z ⊗ U_{Ex}` in front of the braiding — the 2-naturality of `b`
(`braidNat_natural_fst_window`, `Weak/ThreeBlockXiAssoc/Ends/Windows`) and its composition axiom (`braidNat_tensorRightComp_hom`,
`Weak/ThreeBlockCells/BraidNatSlotComp`); (2) THE FULL TURN `b_{·,Y'}` (`tetraRightFrontTop_full_turn`): carrying
`κ' = ρ ⊙ a_{W,X',X} ⊙ (a_{Y,Z',Z} ⊗ U_{Ex})` in front of the braiding letter by letter and applying the five-strand cell `κ' ≅ κ` there is applying
it behind the braiding and carrying `κ` in front — both are the cell of `b` at `κ'` (`braidNat_comp₃_unit_eq_pass`,
`braidNat_conj_comp₃_unit_eq_pass`, `Weak/ThreeBlockXiAssoc/DPassLetters`). The two ends are `bicategory` after unfolding. -/
theorem tetraRight_front_top_hom :
    (tetraRightTopFront X X' Y Y' Z Z' ≪≫ tetraRightTopFrameS X X' Y Y' Z Z' ≪≫
        (whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (xiCoreAssocTopFront Y' Y (Z' ⊗ Z) (X' ⊗ X)) (tetraRightFrameTgt X X' Y Y' Z Z'))).symm).hom =
      (tetraRightFrontOf X X' Y Y' Z Z' (tetraRightFrontTailTop X X' Y Y' Z Z')).hom := by
  have hNat : (𝟙 (((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ⊗≫ (braidNat (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (𝟙 (X' ⊗ X))).hom ⊗≫ ((braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X))) ◁ (tensorLeftIso₁₁ (X' ⊗ X) (pentagonCell Y' Y Z' Z).symm).inv ⊗≫ 𝟙 ((braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)))) : ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ⟶ (braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)))) = 𝟙 (((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ⊗≫ (tensorRightIso₁₁ (pentagonCell Y' Y Z' Z) (X' ⊗ X)).hom ▷ ((braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ⊗≫ (braidNat ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) (𝟙 (X' ⊗ X))).hom ⊗≫ 𝟙 ((braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)))) := by
    have hc : (tensorLeftIso₁₁ (X' ⊗ X) (pentagonCell Y' Y Z' Z).symm).inv = (tensorLeftIso₁₁ (X' ⊗ X) (pentagonCell Y' Y Z' Z)).hom := rfl
    rw [hc]
    exact (braidNat_natural_fst_window (pentagonCell Y' Y Z' Z) (X' ⊗ X)).symm
  have hCmp : (𝟙 ((((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ⊗≫ (braidNat ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) (𝟙 (X' ⊗ X))).hom ⊗≫ 𝟙 ((braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)))) : (((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ⟶ (braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)))) = 𝟙 ((((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ⊗≫ (tensorRightComp (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (X' ⊗ X)).inv ▷ ((braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ⊗≫ (((𝟙 Y' ⊗ₘ assoc Y Z' Z) ⊗ₘ 𝟙 (X' ⊗ X))) ◁ (braidNat (assocInv Y' Y (Z' ⊗ Z)) (𝟙 (X' ⊗ X))).hom ⊗≫ (braidNat (𝟙 Y' ⊗ₘ assoc Y Z' Z) (𝟙 (X' ⊗ X))).hom ▷ ((𝟙 (X' ⊗ X) ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ⊗≫ ((braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X))) ◁ (tensorLeftComp (X' ⊗ X) (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))).hom ⊗≫ 𝟙 ((braid (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) (X' ⊗ X)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)))) := by
    rw [braidNat_tensorRightComp_hom (X := (X' ⊗ X)) (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)), squarePaste_hom]
    bicategory
  have hE : ∀ c : (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X)) ≅
      assoc Y Z' ((Z ⊗ X') ⊗ X) ≫ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ≫ assocInv Y (Z' ⊗ Z) (X' ⊗ X),
      (𝟙 ((((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ⊗ₘ 𝟙 Y') ≫ (braid ((Y ⊗ (Z' ⊗ Z)) ⊗ (X' ⊗ X)) Y')) ⊗≫ (tensorRightComp₃ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (assoc ((Y ⊗ Z') ⊗ Z) X' X) (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X)) Y').inv ▷ ((braid ((Y ⊗ (Z' ⊗ Z)) ⊗ (X' ⊗ X)) Y')) ⊗≫ (((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ⊗ₘ 𝟙 Y') ≫ (assoc ((Y ⊗ Z') ⊗ Z) X' X ⊗ₘ 𝟙 Y')) ◁ (braidNat (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X)) (𝟙 Y')).hom ⊗≫ (((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ⊗ₘ 𝟙 Y')) ◁ ((braidNat (assoc ((Y ⊗ Z') ⊗ Z) X' X) (𝟙 Y')).hom ▷ ((𝟙 Y' ⊗ₘ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))))) ⊗≫ (braidNat (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (𝟙 Y')).hom ▷ ((𝟙 Y' ⊗ₘ assoc ((Y ⊗ Z') ⊗ Z) X' X) ≫ (𝟙 Y' ⊗ₘ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X)))) ⊗≫ ((braid ((Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ X)) Y')) ◁ (tensorLeftComp₃ Y' (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (assoc ((Y ⊗ Z') ⊗ Z) X' X) (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))).hom ⊗≫ 𝟙 ((braid ((Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ X)) Y') ≫ (𝟙 Y' ⊗ₘ ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))))) : (((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ⊗ₘ 𝟙 Y') ≫ (braid ((Y ⊗ (Z' ⊗ Z)) ⊗ (X' ⊗ X)) Y') ⟶ (braid ((Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ X)) Y') ≫ (𝟙 Y' ⊗ₘ ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))))) = 𝟙 ((((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ⊗ₘ 𝟙 Y') ≫ (braid ((Y ⊗ (Z' ⊗ Z)) ⊗ (X' ⊗ X)) Y')) ⊗≫ (tensorRightIso₁₁ c Y').hom ▷ ((braid ((Y ⊗ (Z' ⊗ Z)) ⊗ (X' ⊗ X)) Y')) ⊗≫ (tensorRightComp₃ (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (assocInv Y (Z' ⊗ Z) (X' ⊗ X)) Y').inv ▷ ((braid ((Y ⊗ (Z' ⊗ Z)) ⊗ (X' ⊗ X)) Y')) ⊗≫ ((assoc Y Z' ((Z ⊗ X') ⊗ X) ⊗ₘ 𝟙 Y') ≫ ((𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ⊗ₘ 𝟙 Y')) ◁ (braidNat (assocInv Y (Z' ⊗ Z) (X' ⊗ X)) (𝟙 Y')).hom ⊗≫ ((assoc Y Z' ((Z ⊗ X') ⊗ X) ⊗ₘ 𝟙 Y')) ◁ ((braidNat (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (𝟙 Y')).hom ▷ ((𝟙 Y' ⊗ₘ assocInv Y (Z' ⊗ Z) (X' ⊗ X)))) ⊗≫ (braidNat (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y')).hom ▷ ((𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))) ≫ (𝟙 Y' ⊗ₘ assocInv Y (Z' ⊗ Z) (X' ⊗ X))) ⊗≫ ((braid ((Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ X)) Y')) ◁ (tensorLeftComp₃ Y' (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (assocInv Y (Z' ⊗ Z) (X' ⊗ X))).hom ⊗≫ ((braid ((Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ X)) Y')) ◁ (tensorLeftIso₁₁ Y' c).inv ⊗≫ 𝟙 ((braid ((Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ X)) Y') ≫ (𝟙 Y' ⊗ₘ ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))))) := by
    intro c
    have h := congrArg Iso.hom ((braidNat_comp₃_unit_eq_pass Y' (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (assoc ((Y ⊗ Z') ⊗ Z) X' X) (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))).symm.trans
      (braidNat_conj_comp₃_unit_eq_pass Y' c))
    have hc : (tensorLeftIso₁₁ Y' c.symm).hom = (tensorLeftIso₁₁ Y' c).inv := rfl
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hc] at h
    refine Eq.trans ?_ (Eq.trans h ?_)
    · bicategory
    · bicategory
  have key := tetraRightFrontTop_pasting
      (threeBlockXiIso (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) (assocCounit (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) (rebracketPostA Y' Y Z' Z X' X ≪≫ rebracketPostB Y' Y Z' Z X' X) (braidNat (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (𝟙 Y')) (rebracketPre (Y ⊗ Z') Z X' X Y') (assocUnit (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) (braidNat (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (𝟙 (X' ⊗ X))) (cyclicShiftPentR0 X X' ((Y ⊗ Z') ⊗ Z) Y') (braidNat (assoc ((Y ⊗ Z') ⊗ Z) X' X) (𝟙 Y')) (tensorLeftIso₁₁ (X' ⊗ X) (pentagonCell Y' Y Z' Z).symm) (tensorLeftComp (X' ⊗ X) (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))) (whiskerRightEquivCounit (assocCounit (X' ⊗ X) Y' Y) (Z' ⊗ Z)) (assocUnit ((X' ⊗ X) ⊗ Y') Y (Z' ⊗ Z)) (braidNat (𝟙 Y' ⊗ₘ assoc Y Z' Z) (𝟙 (X' ⊗ X))) (assocInvNat (𝟙 Y') (assoc Y Z' Z) (𝟙 (X' ⊗ X))) (braidNat (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X)) (𝟙 Y')) (tensorRightComp₃ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (assoc ((Y ⊗ Z') ⊗ Z) X' X) (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X)) Y') (tensorRightIso₁₁ (Iso.refl ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ≪⊗≫ tetraRightFiveStrand X X' Y Z Z') Y') (tensorRightComp₃ (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (assocInv Y (Z' ⊗ Z) (X' ⊗ X)) Y') (braidNat (assocInv Y' Y (Z' ⊗ Z)) (𝟙 (X' ⊗ X))) (tensorRightIso₁₁ (pentagonCell Y' Y Z' Z) (X' ⊗ X)) (tensorRightComp (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z)) (X' ⊗ X)) (tensorLeftComp₃ Y' (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (assoc ((Y ⊗ Z') ⊗ Z) X' X) (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) (tensorLeftIso₁₁ Y' (Iso.refl ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ≪⊗≫ tetraRightFiveStrand X X' Y Z Z')) (tensorLeftComp₃ Y' (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (assocInv Y (Z' ⊗ Z) (X' ⊗ X))) (braidNat (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y')) (braidNat (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (𝟙 Y')) (braidNat (assocInv Y (Z' ⊗ Z) (X' ⊗ X)) (𝟙 Y')) (braidNat ((𝟙 Y' ⊗ₘ assoc Y Z' Z) ≫ assocInv Y' Y (Z' ⊗ Z)) (𝟙 (X' ⊗ X)))
      hNat hCmp (hE (Iso.refl ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ≪⊗≫ tetraRightFiveStrand X X' Y Z Z'))
  refine Eq.trans ?_ (Eq.trans (congrArg (fun t : ((𝟙 (Y ⊗ Z') ⊗ₘ assocInv (Z ⊗ X') X Y') ≫ (assocInv (Y ⊗ Z') ((Z ⊗ X') ⊗ X) Y') ≫ (braid ((Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ X)) Y') ≫ (assocInv Y' (Y ⊗ Z') ((Z ⊗ X') ⊗ X)) ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 ((Z ⊗ X') ⊗ X)) ≫ (assoc (Y' ⊗ Y) Z' ((Z ⊗ X') ⊗ X)) ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ≫ (braid (Y' ⊗ Y) ((Z' ⊗ Z) ⊗ (X' ⊗ X))) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y)) ≫ (braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y))) ≫ (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ⟶
      ((𝟙 (Y ⊗ Z') ⊗ₘ assocInv (Z ⊗ X') X Y') ≫ (assocInv (Y ⊗ Z') ((Z ⊗ X') ⊗ X) Y') ≫ (assoc Y Z' ((Z ⊗ X') ⊗ X) ⊗ₘ 𝟙 Y') ≫ ((𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ⊗ₘ 𝟙 Y') ≫ (assocInv Y (Z' ⊗ Z) (X' ⊗ X) ⊗ₘ 𝟙 Y') ≫ (braid ((Y ⊗ (Z' ⊗ Z)) ⊗ (X' ⊗ X)) Y') ≫ (assocInv Y' (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ≫ (assocInv Y' Y (Z' ⊗ Z) ⊗ₘ 𝟙 (X' ⊗ X)) ≫ (assoc (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)) ≫ (braid (Y' ⊗ Y) ((Z' ⊗ Z) ⊗ (X' ⊗ X))) ≫ (assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y)) ≫ (braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y))) ≫ (assocInv (X' ⊗ X) Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ (assoc ((X' ⊗ X) ⊗ Y') Y (Z' ⊗ Z)) ≫ (assocInv ((X' ⊗ X) ⊗ Y') Y (Z' ⊗ Z)) ≫ (assoc (X' ⊗ X) Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) =>
    𝟙 (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ t ⊗≫
      𝟙 (tetraRightFrameSrc X X' Y Y' Z Z' ≫ xiCoreAssocSrc Y' Y (Z' ⊗ Z) (X' ⊗ X) ≫ tetraRightFrameTgt X X' Y Y' Z Z')) key) ?_)
  · simp only [tetraRightTopFront, tetraRightTopFrameS, tetraRightTopPostIso, tetraRightTopPreIso, xiCoreAssocTopFront,
      cyclicShiftThreeFirstIso, compNat, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
    bicategory
  · simp only [tetraRightFrontOf, tetraRightFrontTailTop, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory

end Cattrace.BraidedMonoidalBicategory
