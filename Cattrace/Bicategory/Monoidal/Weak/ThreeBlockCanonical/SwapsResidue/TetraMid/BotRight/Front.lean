import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.PentR0Form
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Crossing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.FrontWindows
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.FrontPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.FrontCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.FrontBlocks

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the fronts

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/Front`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13, §14. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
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

/-- **REGION BR-FRONT** (DAG node `lem_three_block_swaps_residue_tetra_mid`, region BOT-BR; statement FROZEN 2026-12-02, G2 hand sg): the
cells of the frame side before its core, followed by the frame at the source of the cores, are the cells of the route side before its core.
2-cells `w_S ⟶ PreL ⊙ (b_{Z⊗(X'⊗V),Z'} ⊙ a•_{Z',Z,X'⊗V} ⊙ b_{Ez,X'⊗V}) ⊙ Post`. Contains face 1 (`tetraMid_face_1 Z' Z X' Bx Y`) and prism 1.

Proof. Cells of the left side: the eighteen cells of `F`, `pentagonCell Z' Z D Y`, the cell of `b` at `(a_{Z,D,Y}, U_{Z'})` inverted; then
`swapsResidueTetraMidBRFrameS`: the unit constraint `tensorIdRight g Z' Z` inverted, the three pseudonaturality cells of the source word of the
core at `g` inverted, the eleven cells of the pre cell. Cells of the right side: the cell of `b` at `(U_{Ez}, φ)`, R0⁻¹
`= pentagonCell Z' Z X' V` (`cyclicShiftPentR0_eq_pentagonCell_symm`), R1⁻¹ `=` the cell of `b` at `(a_{Z,X',V}, U_{Z'})` inverted.
(1) `F` is its first cell (the first cell of the right side) and four blocks (`swapsResidue_tetraMid_botRight_frame_blocks`,
`TetraMid/BotRight/FrontBlocks`): `Af = swapsResidueTetraMidBRFrontFace` (strands `Z' Z X' Bx Y`), `Tp = swapsResidueTetraMidBRFrontCross` (the
cell that carries `a•_{Bz,Bx,Y} ⊙ (f₂ ⊗ U_Y)` back across the braiding of `Z'`), `H = swapsResidueTetraMidBRFrontH` (`pentRev Bz Bx Y Z'`, the
inverse unit of `a` at `(Bz, Bx, By)`), `G = swapsResidueTetraMidBRFrontG` (in front of the first braiding). The pre cell is `G⁻¹`,
`π(Z, X', Bx, Y) ⊗ U_{Z'}`, `H⁻¹` and the whiskered counit of `a` at `(Bz, Bx, Y)` (`swapsResidue_tetraMid_botRight_preIso_blocks`). By the
pasting `swapsResidue_tetraMid_botRight_front_pasting` (exchanges) `G`, `G⁻¹` and `H`, `H⁻¹` cancel, and two facts remain.
(2) The face window (`swapsResidue_tetraMid_botRight_faceWindow_pasting`): `Af`, `pentagonCell Z' Z D Y`, the unit constraint and the
pseudonaturality cells of `b_{Ez,·}`, `a•_{Z',Z,·}` at `g` are `pentagonCell Z' Z X' V`, a zigzag of `U_{Z'} ⊗ a_{Bz,Bx,Y}` and
`U_{Z'} ⊗ π(Z, X', Bx, Y)⁻¹` — from `braidNat_unitLeft_inv_cancel`, `assocInvNat_inv_eq_unit_assocNat_counit` and face 1 of the associahedron
(`swapsResidue_tetraMid_botRight_face1_window`, i.e. `tetraMid_face_1 Z' Z X' Bx Y`).
(3) Prism 1 (`swapsResidue_tetraMid_botRight_prism_pasting`): the zigzag, `U_{Z'} ⊗ π⁻¹`, `Tp`, the cells of `b` at `(a_{Z,D,Y}, U_{Z'})` and at
`(U_Z ⊗ g, U_{Z'})` inverted, `π ⊗ U_{Z'}` and the whiskered counit are the cell of `b` at `(a_{Z,X',V}, U_{Z'})` inverted — from the three
crossing lemmas of `TetraMid/BotRight/Crossing` (`braidNat_inv_comp_split`, `braidNat_inv_iso₃₂` at `π(Z, X', Bx, Y)`,
`braidNat_inv_whiskered_unit` at the inverse counit of `a` at `(Bz, Bx, Y)`).
The rest is associators and unitors of `B` (`bicategory`, with the blocks of `F` and of the pre cell as single cells). -/
theorem swapsResidue_tetraMid_botRight_front :
    swapsResidueTetraMidBRFrameFront X X' Y Y' Z Z' ≪≫ swapsResidueTetraMidBRFrameS X X' Y Y' Z Z' = swapsResidueTetraMidBRRouteFront X X' Y Y' Z Z' := by
  -- prism 1
  have hT : 𝟙 (braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y))) ⊗≫ swapsResidueTetraMidBRFrontCross X X' Y Y' Z Z'
        ⊗≫ 𝟙 ((assocInv (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z') ≫ ((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z') ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z') =
      𝟙 (braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y))) ⊗≫ (braidNat
            (assocInv (Z ⊗ X') (X ⊗ Y') Y) (𝟙 Z')).inv ▷ ((𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y))) ⊗≫ ((assocInv (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z')) ◁
            (braidNat (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) (𝟙 Z')).inv ⊗≫ 𝟙 ((assocInv (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z') ≫ ((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z')
            ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z') := by
    unfold swapsResidueTetraMidBRFrontCross
    exact Eq.trans (by bicategory) (braidNat_inv_comp_split Z' (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y))
  have hPr := swapsResidue_tetraMid_botRight_prism_pasting
    ((whiskerLeftEquivUnit Z' (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm).hom) ((tensorLeftIso₃₂ Z' (pentagonator Z X' (X ⊗ Y') Y)).inv)
          (swapsResidueTetraMidBRFrontCross X X' Y Y' Z Z') ((braidNat (assoc Z (X' ⊗ (X ⊗ Y')) Y) (𝟙 Z')).inv) ((braidNat (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y)
          (𝟙 Z')).inv) ((tensorRightIso₃₂ (pentagonator Z X' (X ⊗ Y') Y) Z').hom) ((whiskerRightEquivUnit (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm Z').inv)
          ((braidNat (assoc Z X' ((X ⊗ Y') ⊗ Y)) (𝟙 Z')).inv) ((braidNat (assocInv (Z ⊗ X') (X ⊗ Y') Y) (𝟙 Z')).inv) ((braidNat (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)
          (𝟙 Z')).inv) ((braidNat (assoc (Z ⊗ X') (X ⊗ Y') Y) (𝟙 Z')).inv)
    hT (braidNat_inv_iso₃₂ Z' (pentagonator Z X' (X ⊗ Y') Y)) (braidNat_inv_whiskered_unit Z' (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm)
  -- the face window
  have hFWc := swapsResidue_tetraMid_botRight_faceWindow_pasting
    ((whiskerLeftEquivUnit Z' (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm).hom) (assocCounit Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y) ((swapsResidueLinkRightMid X X' Y Y' Z Z').hom)
          ((braidNat (𝟙 (Z' ⊗ Z)) (assoc X' (X ⊗ Y') Y)).hom) ((assocInvNat (𝟙 Z') (assoc Z X' (X ⊗ Y')) (𝟙 Y)).inv) ((pentagonCell Z' Z (X' ⊗ (X ⊗ Y')) Y).hom)
          ((tensorIdRight (assoc X' (X ⊗ Y') Y) Z' Z).inv) ((braidNat (𝟙 Z' ⊗ₘ 𝟙 Z) (assoc X' (X ⊗ Y') Y)).inv) ((assocInvNat (𝟙 Z') (𝟙 Z) (assoc X'
          (X ⊗ Y') Y)).inv) ((pentagonCell Z' Z X' ((X ⊗ Y') ⊗ Y)).hom) ((tensorLeftIso₃₂ Z' (pentagonator Z X' (X ⊗ Y') Y)).inv) ((tensorIdLeft Z' Z
          (assoc X' (X ⊗ Y') Y)).inv) ((assocUnit Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y).hom) (assocNat (𝟙 Z') (assoc Z X' (X ⊗ Y')) (𝟙 Y))
    (braidNat_unitLeft_inv_cancel (A := Z') (A' := Z) (assoc X' (X ⊗ Y') Y)) (assocInvNat_inv_eq_unit_assocNat_counit (𝟙 Z') (assoc Z X' (X ⊗ Y'))
          (𝟙 Y))
    (swapsResidue_tetraMid_botRight_face1_window X X' Y Y' Z Z')
  have hFW : 𝟙 ((assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z)
        (X' ⊗ ((X ⊗ Y') ⊗ Y))) ⊗≫ swapsResidueTetraMidBRFrontFace X X' Y Y' Z Z' ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X'
        (X ⊗ Y') ⊗ₘ 𝟙 Y))) ◁ ((pentagonCell Z' Z (X' ⊗ (X ⊗ Y')) Y).hom ▷ ((braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)))))
        ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ (X ⊗ Y')) Y)) ◁ (𝟙 (assocInv Z' Z
        ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ⊗≫ (assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y)
        ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y)) ◁ (tensorIdRight (assoc X' (X ⊗ Y') Y) Z' Z).inv ⊗≫ (assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y)) ◁
        (braidNat (𝟙 Z' ⊗ₘ 𝟙 Z) (assoc X' (X ⊗ Y') Y)).inv ⊗≫ (assocInvNat (𝟙 Z') (𝟙 Z) (assoc X' (X ⊗ Y') Y)).inv ▷ (braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)))
        ⊗≫ 𝟙 ((𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y)) ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)))) ⊗≫ 𝟙 ((𝟙 Z' ⊗ₘ assocInv
        (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ (X ⊗ Y')) Y) ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y))
        ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y))) =
      𝟙 ((assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗
            ((X ⊗ Y') ⊗ Y))) ⊗≫ (pentagonCell Z' Z X' ((X ⊗ Y') ⊗ Y)).hom ▷ (braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y))) ⊗≫ (whiskerLeftEquivUnit Z'
            (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm).hom ▷ ((𝟙 Z' ⊗ₘ assoc Z X' ((X ⊗ Y') ⊗ Y)) ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z)
            (X' ⊗ ((X ⊗ Y') ⊗ Y))) ⊗≫ ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y)) ◁ ((tensorLeftIso₃₂ Z' (pentagonator Z X' (X ⊗ Y') Y)).inv ▷
            (assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)))) ⊗≫ 𝟙 ((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ (𝟙 Z' ⊗ₘ
            (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ (X ⊗ Y')) Y) ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y)) ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y))
            ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y))) := by
    unfold swapsResidueTetraMidBRFrontFace
    exact Eq.trans (by bicategory) (Eq.trans hFWc (by bicategory))
  -- the front
  have hP := swapsResidue_tetraMid_botRight_front_pasting
    (s₁₁ := assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ((braidNat (𝟙 (Z' ⊗ Z)) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)).hom)
          (swapsResidueTetraMidBRFrontFace X X' Y Y' Z Z') (swapsResidueTetraMidBRFrontCross X X' Y Y' Z Z') (swapsResidueTetraMidBRFrontH X X' Y Y' Z Z')
          (swapsResidueTetraMidBRFrontG X X' Y Y' Z Z') ((pentagonCell Z' Z (X' ⊗ (X ⊗ Y')) Y).hom) ((braidNat (assoc Z (X' ⊗ (X ⊗ Y')) Y) (𝟙 Z')).inv)
          ((𝟙 (assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ⊗≫ (assocInv Z' Z
          ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y)) ◁ (tensorIdRight (assoc X' (X ⊗ Y') Y) Z' Z).inv ⊗≫ (assocInv Z' Z ((X' ⊗
          (X ⊗ Y')) ⊗ Y)) ◁ (braidNat (𝟙 Z' ⊗ₘ 𝟙 Z) (assoc X' (X ⊗ Y') Y)).inv ⊗≫ (assocInvNat (𝟙 Z') (𝟙 Z) (assoc X' (X ⊗ Y') Y)).inv ▷ (braid
          (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y))) ⊗≫ 𝟙 ((𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y)) ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗
          ((X ⊗ Y') ⊗ Y))))) ((braidNat (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) (𝟙 Z')).inv) ((tensorRightIso₃₂ (pentagonator Z X' (X ⊗ Y') Y) Z').hom)
          ((whiskerRightEquivUnit (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm Z').inv) ((pentagonCell Z' Z X' ((X ⊗ Y') ⊗ Y)).hom) ((braidNat (assoc Z X'
          ((X ⊗ Y') ⊗ Y)) (𝟙 Z')).inv) ((whiskerLeftEquivUnit Z' (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm).hom) ((tensorLeftIso₃₂ Z' (pentagonator Z X'
          (X ⊗ Y') Y)).inv)
    (Eq.trans (by bicategory) (Eq.trans hFW (by bicategory))) hPr
  ext
  simp only [swapsResidueTetraMidBRFrameFront, swapsResidueTetraMidBRFrameS, swapsResidueTetraMidBRRouteFront,
    swapsResidueTetraMidBRPostIso, compNat, cyclicShiftPentR0_eq_pentagonCell_symm, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [swapsResidue_tetraMid_botRight_frame_blocks, swapsResidue_tetraMid_botRight_preIso_blocks]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv
        (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z' ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫
        (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)) ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)
        ≫ assoc (X' ⊗ X) Y' Y)) ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ⟶
      braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
            ≫ (assoc Z X' ((X ⊗ Y') ⊗ Y) ⊗ₘ 𝟙 Z') ≫ braid (Z ⊗ (X' ⊗ ((X ⊗ Y') ⊗ Y))) Z' ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z)
            (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X)
            (Y' ⊗ Y) (Z' ⊗ Z)) =>
    𝟙 (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ⊗≫ t ⊗≫
      𝟙 (swapsResidueTetraMidBRPreL X X' Y Y' Z Z' ≫ (braid (Z ⊗ (X' ⊗ ((X ⊗ Y') ⊗ Y))) Z' ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z)
            (X' ⊗ ((X ⊗ Y') ⊗ Y))) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z')) hP) ?_)
  · bicategory
  · bicategory

end Cattrace.BraidedMonoidalBicategory
