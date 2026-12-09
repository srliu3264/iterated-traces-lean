import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellPentRevMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.F2BlockTailMirror
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.VerticalMate

/-!
# `pentagonCellMirror` opened with `pentRev` — the token mirror of the row `pentagonCell_hom` (round trip; G3 hand UE3 for G2, 2026-12-02)

Part of DAG node `lem_three_block_openings_residue_mirror_transcription` (R4°: the mirror of `lem_three_block_openings_residue_tail_pentagon`).
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`iterated_traces.tex` l. 1111), read for the upper side; the lemma is a formal
consequence of the triangle identities of the adjoint equivalence `a ⊣ a•` and has no counterpart in the paper's text.

The lower chain opens `pentagonCell X Y Z W` by lv's row `pentagonCell_hom` (OpeningsResidue/PentagonNormalFormsRows): the unit of `a_{X,Y,Z⊗W}`, `π⁻¹`, the
counits of `a_{X,Y,Z} ⊗ U_W` and `a_{X,Y⊗Z,W}` — an unfolding of the definition. Its mirror cell `pentagonCellMirror W Z Y X` is DEFINED from `pentagonator`
(Weak/Basic), not from `pentRev`, and the landed mirror row `pentagonCellMirror_hom` (OpeningsResidueMirror/PentagonNormalFormsRows) is stated with the Mirror
definition's own cells. The mirrored chain (TailPentagonPairY5G°) needs the TOKEN MIRROR of the lower row: `pentagonCellMirror W Z Y X` as the inverted counit of
`a_{W⊗Z,Y,X}`, `pentRev⁻¹`, and the inverted units of `U_W ⊗ a_{Z,Y,X}` and `a_{W,Z⊗Y,X}`. That is a theorem, not an unfolding: both this row and the definition
describe the same mate of the pentagonator, and they are compared through `pentagonator` itself —
`pentagonator_hom_eq_pentagonCellMirror` (PentagonCellPentRevMirror) writes `π` as `pentagonCellMirror` between the inverted counit of `a_{W,Z,Y⊗X}` and the
inverted unit of `a_{W,Z,Y} ⊗ U_X`; `pentRev_hom_eq_chain_mirror` (F2BlockTailMirror) writes `π` as the row below between the same two cells; whiskering by
`a_{W,Z,Y} ⊗ U_X` on the left and by `a_{W,Z,Y⊗X}` on the right is injective (`whiskerLeft_injective_of_counit`, `whiskerRight_injective_of_counit`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **Mirror of `pentagonCell_hom`** (`OpeningsResidue/PentagonNormalFormsRows`; the Lean text is its token mirror, parameter order kept, letters reversed
inside): `(pentagonCellMirror W Z Y X).hom` is the inverted counit of `a_{W⊗Z,Y,X}` at the end, `(pentRev W Z Y X)⁻¹`, the inverted unit of `U_W ⊗ a_{Z,Y,X}` and
the inverted unit of `a_{W,Z⊗Y,X}`. **Proof: NOT the mirror of the lower proof** (an unfolding of `pentagonCell`): the two sides, whiskered by `a_{W,Z,Y} ⊗ U_X`
and `a_{W,Z,Y⊗X}` and set between the inverted counit of `a_{W,Z,Y⊗X}` and the inverted unit of `a_{W,Z,Y} ⊗ U_X`, are both `(pentagonator W Z Y X).hom`
(`pentagonator_hom_eq_pentagonCellMirror`; `pentRev_hom_eq_chain_mirror`); the two outer cells are isomorphisms and the whiskerings are injective. -/
theorem pentagonCell_hom_mirror (X Y Z W : B) :
    (pentagonCellMirror W Z Y X).hom =
      𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ◁ (assocCounit (W ⊗ Z) Y X).inv ⊗≫
      ((assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (pentRev W Z Y X).inv) ▷ assoc (W ⊗ Z) Y X ⊗≫
      (assoc W (Z ⊗ Y) X ◁ ((whiskerLeftEquivCounit W (assocUnit Z Y X).symm).hom ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)))) ▷ assoc (W ⊗ Z) Y X ⊗≫
      ((assocUnit W (Z ⊗ Y) X).inv ▷ (assocInv W Z Y ⊗ₘ 𝟙 X)) ▷ assoc (W ⊗ Z) Y X ⊗≫
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) := by
  apply whiskerRight_injective_of_counit (assocUnit W Z (Y ⊗ X)).symm
  apply whiskerLeft_injective_of_counit (whiskerRightEquivCounit (assocCounit W Z Y) X)
  have h1 := pentagonator_hom_eq_pentagonCellMirror W Z Y X
  have h2 := pentRev_hom_eq_chain_mirror X Y Z W
  have hA : (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).hom ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X) ⟶ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).inv ⊗≫ 𝟙 _ : ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X)) = 𝟙 _ := by
    calc _ = (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ ((assocCounit W Z (Y ⊗ X)).hom ≫ (assocCounit W Z (Y ⊗ X)).inv) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X)) := by bicategory
      _ = 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
  have hC : (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X))) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).inv ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X)) = 𝟙 _ := by
    calc _ = (𝟙 _ ⊗≫ ((whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).inv) ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X)) := by bicategory
      _ = 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
  have h1' : (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).inv ⊗≫ 𝟙 _ : ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X)) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((pentagonCellMirror W Z Y X).hom ▷ assoc W Z (Y ⊗ X)) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X))) = (pentagonator W Z Y X).hom := by
    rw [h1]; bicategory
  have h2' : (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).inv ⊗≫ 𝟙 _ : ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X)) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ◁ (assocCounit (W ⊗ Z) Y X).inv ⊗≫
      ((assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (pentRev W Z Y X).inv) ▷ assoc (W ⊗ Z) Y X ⊗≫
      (assoc W (Z ⊗ Y) X ◁ ((whiskerLeftEquivCounit W (assocUnit Z Y X).symm).hom ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)))) ▷ assoc (W ⊗ Z) Y X ⊗≫
      ((assocUnit W (Z ⊗ Y) X).inv ▷ (assocInv W Z Y ⊗ₘ 𝟙 X)) ▷ assoc (W ⊗ Z) Y X ⊗≫
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X)) ▷ assoc W Z (Y ⊗ X)) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X))) = (pentagonator W Z Y X).hom := by
    rw [h2]; bicategory
  calc (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((pentagonCellMirror W Z Y X).hom ▷ assoc W Z (Y ⊗ X))
      = ((𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).hom ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X) ⟶ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).inv ⊗≫ 𝟙 _ : ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X))) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((pentagonCellMirror W Z Y X).hom ▷ assoc W Z (Y ⊗ X)) ≫ ((𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X))) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).inv ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X))) := by
        rw [hA, hC, Category.id_comp, Category.comp_id]
    _ = (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).hom ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X) ⟶ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ ((𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).inv ⊗≫ 𝟙 _ : ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X)) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((pentagonCellMirror W Z Y X).hom ▷ assoc W Z (Y ⊗ X)) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)))) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).inv ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X)) := by
        simp only [Category.assoc]
    _ = (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).hom ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X) ⟶ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ (pentagonator W Z Y X).hom ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).inv ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X)) := by
        rw [h1']
    _ = (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).hom ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X) ⟶ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ ((𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).inv ⊗≫ 𝟙 _ : ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X)) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ◁ (assocCounit (W ⊗ Z) Y X).inv ⊗≫
      ((assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (pentRev W Z Y X).inv) ▷ assoc (W ⊗ Z) Y X ⊗≫
      (assoc W (Z ⊗ Y) X ◁ ((whiskerLeftEquivCounit W (assocUnit Z Y X).symm).hom ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)))) ▷ assoc (W ⊗ Z) Y X ⊗≫
      ((assocUnit W (Z ⊗ Y) X).inv ▷ (assocInv W Z Y ⊗ₘ 𝟙 X)) ▷ assoc (W ⊗ Z) Y X ⊗≫
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X)) ▷ assoc W Z (Y ⊗ X)) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)))) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).inv ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X)) := by
        rw [h2']
    _ = ((𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).hom ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X) ⟶ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X))) ≫ (𝟙 _ ⊗≫ ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (assocCounit W Z (Y ⊗ X)).inv ⊗≫ 𝟙 _ : ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ≫ assoc W Z (Y ⊗ X))) ≫ (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ◁ (assocCounit (W ⊗ Z) Y X).inv ⊗≫
      ((assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (pentRev W Z Y X).inv) ▷ assoc (W ⊗ Z) Y X ⊗≫
      (assoc W (Z ⊗ Y) X ◁ ((whiskerLeftEquivCounit W (assocUnit Z Y X).symm).hom ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)))) ▷ assoc (W ⊗ Z) Y X ⊗≫
      ((assocUnit W (Z ⊗ Y) X).inv ▷ (assocInv W Z Y ⊗ₘ 𝟙 X)) ▷ assoc (W ⊗ Z) Y X ⊗≫
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X)) ▷ assoc W Z (Y ⊗ X)) ≫ ((𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).hom ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X) ⟶ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X))) ≫ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit W Z Y).symm X).inv ▷ (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⊗≫ 𝟙 _ : (assoc (W ⊗ Z) Y X ≫ assoc W Z (Y ⊗ X)) ⟶ (assoc W Z Y ⊗ₘ 𝟙 X) ≫ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X) ≫ assoc W Z (Y ⊗ X))) := by
        simp only [Category.assoc]
    _ = (assoc W Z Y ⊗ₘ 𝟙 X) ◁ ((𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X)) ◁ (assocCounit (W ⊗ Z) Y X).inv ⊗≫
      ((assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) ◁ (pentRev W Z Y X).inv) ▷ assoc (W ⊗ Z) Y X ⊗≫
      (assoc W (Z ⊗ Y) X ◁ ((whiskerLeftEquivCounit W (assocUnit Z Y X).symm).hom ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)))) ▷ assoc (W ⊗ Z) Y X ⊗≫
      ((assocUnit W (Z ⊗ Y) X).inv ▷ (assocInv W Z Y ⊗ₘ 𝟙 X)) ▷ assoc (W ⊗ Z) Y X ⊗≫
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Z) Y X)) ▷ assoc W Z (Y ⊗ X)) := by
        rw [hA, hC, Category.id_comp, Category.comp_id]

end Cattrace.MonoidalBicategory
