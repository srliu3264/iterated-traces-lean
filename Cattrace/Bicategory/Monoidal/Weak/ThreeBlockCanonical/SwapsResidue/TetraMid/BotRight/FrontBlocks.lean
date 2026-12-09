import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Defs

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the blocks of the frame iso and of the pre cell

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/FrontBlocks`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13, §14. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters, frame and cut links as in `SwapsResidue.TetraMidFrame`,
`SwapsResidue.TetraMid.BotFrame`; `D = X' ⊗ Bx`, `V = Bx ⊗ Y`, `g = a_{X',Bx,Y} : D ⊗ Y ⟶ X' ⊗ V`, `f₂ = a_{Z,X',Bx}`.

The frame iso `F = swapsResidueTetraMidBotFrame` (eighteen cells) is its first cell and four blocks, each on its own window; the pre cell
`swapsResidueTetraMidBRPreIso` (eleven cells) is two of the blocks inverted and two cells:

* `swapsResidueTetraMidBRFrontFace` — cells 2–6 of `F` (strands `Z' Z X' Bx Y`, between the braidings of `Z'` and of `Ez`);
* `swapsResidueTetraMidBRFrontCross` — cells 7–9 of `F` (the cell that carries `a•_{Bz,Bx,Y} ⊙ (f₂ ⊗ U_Y)` back across the braiding of `Z'`, between
  its tensorators);
* `swapsResidueTetraMidBRFrontH` — cells 10, 11 of `F` (`pentRev Bz Bx Y Z'`, the inverse unit of `a` at `(Bz, Bx, By)`);
* `swapsResidueTetraMidBRFrontG` — cells 12–18 of `F` (in front of the first braiding);
* `swapsResidue_tetraMid_botRight_frame_blocks`, `swapsResidue_tetraMid_botRight_preIso_blocks` — the two regroupings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- Cells 2–6 of the frame iso `F` on their window (strands `Z' Z X' Bx Y`): the two zigzags of `a`, the middle cell `swapsResidueLinkRightMid` of
the right link, the cell of `b` at `(U_{Ez}, g)`, the naturality cell of `a•` at `(U_{Z'}, f₂, U_Y)` inverted. -/
def swapsResidueTetraMidBRFrontFace :
    (assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)) ⟶
          (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)) ≫ (assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z
          (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y) ≫ (braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))) :=
  𝟙 _ ⊗≫ (whiskerLeftEquivUnit Z' (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm).hom ▷ ((assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y))
        ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y))) ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y)) ◁ ((assocCounit Z'
        ((Z ⊗ X') ⊗ (X ⊗ Y')) Y).inv ▷ ((𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y) ≫ (assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y))
        ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)))) ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ assocInv Z' ((Z ⊗ X') ⊗
        (X ⊗ Y')) Y) ◁ ((swapsResidueLinkRightMid X X' Y Y' Z Z').hom ▷ (braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)))) ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y)
        ≫ assocInv Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ ((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z)
        (X' ⊗ (X ⊗ Y')) Y) ◁ (braidNat (𝟙 (Z' ⊗ Z)) (assoc X' (X ⊗ Y') Y)).hom ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y)) ◁ ((assocInvNat (𝟙 Z')
        (assoc Z X' (X ⊗ Y')) (𝟙 Y)).inv ▷ ((assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y)
        ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)))) ⊗≫ 𝟙 _

/-- Cells 7–9 of the frame iso `F` on their window: the cell of `b` at `(a•_{Bz,Bx,Y} ⊙ (f₂ ⊗ U_Y), U_{Z'})` inverted, between the tensorators of
`U_{Z'} ⊗ −` and of `− ⊗ U_{Z'}`. -/
def swapsResidueTetraMidBRFrontCross :
    braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)) ⟶ (assocInv (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z')
          ≫ ((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z') ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' :=
  𝟙 (braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y))) ⊗≫ (braid ((Z ⊗ X') ⊗
        ((X ⊗ Y') ⊗ Y)) Z') ◁ (tensorLeftComp Z' (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)).hom ⊗≫ (braidNat (assocInv (Z ⊗ X')
        (X ⊗ Y') Y ≫ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)) (𝟙 Z')).inv ⊗≫ (tensorRightComp (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) Z').inv ▷
        (braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z') ⊗≫ 𝟙 ((assocInv (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z') ≫ ((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z') ≫ braid ((Z ⊗
        (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z')

/-- Cells 12–18 of the frame iso `F` on their window (in front of the first braiding): two naturality squares of `a•` at `f₂`, the cell of `b` at
`(U_{By}, f₂)` inverted, two unit constraints of `⊗`, the unit of `a` at `(Y, Z', Bz ⊗ Bx)` and the whiskered inverse counit of `a` at `(Z', Z, D)`. -/
def swapsResidueTetraMidBRFrontG :
    braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assocInv ((Z ⊗ X') ⊗ (X ⊗ Y')) Y Z' ≫ ((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z') ≅ (assoc Y Z' ((Z ⊗ X') ⊗
          (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assoc Z' Z (X' ⊗ (X ⊗ Y'))) ≫ assocInv Y Z'
          (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) ((assocInvNat (assoc Z X' (X ⊗ Y')) (𝟙 Y) (𝟙 Z')).symm) ≪⊗≫ whiskerLeftIso
        (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) (whiskerRightIso (tensorIdRight (assoc Z X' (X ⊗ Y')) Y Z') (assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z'))
        ≪⊗≫ whiskerRightIso ((braidNat (𝟙 (Y ⊗ Z')) (assoc Z X' (X ⊗ Y'))).symm) (assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z') ≪⊗≫ whiskerRightIso
        ((tensorIdLeft Y Z' (assoc Z X' (X ⊗ Y'))).symm) (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z') ≪⊗≫ whiskerRightIso
        (assocUnit Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y'))) (((𝟙 Y ⊗ₘ 𝟙 Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗
        (X ⊗ Y'))) Y Z') ≪⊗≫ whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y'))) (whiskerRightIso ((assocInvNat (𝟙 Y) (𝟙 Z') (assoc Z X' (X ⊗ Y'))).symm)
        (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z')) ≪⊗≫ whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ
        (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')))) (whiskerRightIso (whiskerLeftEquivUnit Y (assocCounit Z' Z (X' ⊗ (X ⊗ Y'))).symm) (assocInv Y Z' (Z ⊗ (X' ⊗
        (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z')) ≪⊗≫ Iso.refl _

/-- Cells 10, 11 of the frame iso `F` on their window: `pentRev Bz Bx Y Z'` and the inverse unit of `a` at `(Bz, Bx, By)`. -/
def swapsResidueTetraMidBRFrontH :
    assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z' ≫ (assocInv (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z') ≅ assocInv
          ((Z ⊗ X') ⊗ (X ⊗ Y')) Y Z' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (pentRev (Z ⊗ X') (X ⊗ Y') Y Z') ≪⊗≫ whiskerRightIso ((assocUnit (Z ⊗ X') (X ⊗ Y')
        (Y ⊗ Z')).symm) (assocInv ((Z ⊗ X') ⊗ (X ⊗ Y')) Y Z') ≪⊗≫ Iso.refl _

/-- The frame iso `F` in blocks: the cell of `b` at `(U_{Ez}, φ)`, then `swapsResidueTetraMidBRFrontFace`, `swapsResidueTetraMidBRFrontCross`,
`swapsResidueTetraMidBRFrontH`, `swapsResidueTetraMidBRFrontG`, each whiskered by the rest of the word. Proof: both sides unfolded are the same
eighteen cells in the same order (associators and unitors of `B`). -/
theorem swapsResidue_tetraMid_botRight_frame_blocks :
    (swapsResidueTetraMidBotFrame X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X')
            ((X ⊗ Y') ⊗ Y) Z' ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y))
            ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))) ◁ ((braidNat (𝟙 (Z' ⊗ Z)) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)).hom ▷
            (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv
            (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z' ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z') ◁ (swapsResidueTetraMidBRFrontFace X X' Y Y' Z Z' ▷
            (((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫
            (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X')
            ((X ⊗ Y') ⊗ Y) Z') ◁ (swapsResidueTetraMidBRFrontCross X X' Y Y' Z Z' ▷ ((assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗
            (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y) ≫ (braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
            ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫
            (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) ◁ ((swapsResidueTetraMidBRFrontH X X' Y Y' Z Z').hom ▷ (((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z')
            ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ (assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z)
            (X' ⊗ (X ⊗ Y')) Y) ≫ (braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ ((assocInv X' (X ⊗ Y') Y ≫
            (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ⊗≫ (swapsResidueTetraMidBRFrontG X X' Y Y' Z Z').hom ▷
            (braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ (assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z)
            (X' ⊗ (X ⊗ Y')) Y) ≫ (braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ ((assocInv X' (X ⊗ Y') Y ≫
            (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ 𝟙 _ := by
  simp only [swapsResidueTetraMidBotFrame, swapsResidueTetraMidBRFrontFace, swapsResidueTetraMidBRFrontCross, swapsResidueTetraMidBRFrontG,
    swapsResidueTetraMidBRFrontH, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The pre cell of the core transport in blocks: `swapsResidueTetraMidBRFrontG` inverted, `π(Z, X', Bx, Y) ⊗ U_{Z'}`,
`swapsResidueTetraMidBRFrontH` inverted, the whiskered counit of `a` at `(Bz, Bx, Y)`. Proof: both sides unfolded are the same eleven cells in
the same order (associators and unitors of `B`). -/
theorem swapsResidue_tetraMid_botRight_preIso_blocks :
    (swapsResidueTetraMidBRPreIso X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ (swapsResidueTetraMidBRFrontG X X' Y Y' Z Z').inv ▷ ((assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z') ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z')) ⊗≫
            (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assocInv ((Z ⊗ X') ⊗ (X ⊗ Y')) Y Z') ◁ (tensorRightIso₃₂ (pentagonator Z X' (X ⊗ Y') Y) Z').hom
            ⊗≫ (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y'))) ◁ ((swapsResidueTetraMidBRFrontH X X' Y Y' Z Z').inv ▷ ((assoc (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z')
            ≫ (assoc Z X' ((X ⊗ Y') ⊗ Y) ⊗ₘ 𝟙 Z'))) ⊗≫ (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv
            (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z') ◁ ((whiskerRightEquivUnit (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm Z').inv ▷
            ((assoc Z X' ((X ⊗ Y') ⊗ Y) ⊗ₘ 𝟙 Z'))) ⊗≫ 𝟙 _ := by
  simp only [swapsResidueTetraMidBRPreIso, swapsResidueTetraMidBRFrontG, swapsResidueTetraMidBRFrontH, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  bicategory

end Cattrace.BraidedMonoidalBicategory
