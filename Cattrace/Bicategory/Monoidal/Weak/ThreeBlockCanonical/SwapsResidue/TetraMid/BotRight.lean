import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.CoreForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Transport
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Front
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Back

/-!
# The residue (Σ), middle tetrahedron T3, region BOT: the right side in the frame (region BR)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT, part `TetraMid/BotRight`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §11–§14. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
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

/-- **REGION BOT-BR of the middle tetrahedron** (DAG node `lem_three_block_swaps_residue_tetra_mid`; statement FROZEN 2026-12-02, G2 hand
sg): the right side of region BOT — the right half `swapBotBlockR X X' Y Y' Z Z'` of the first bottom swap followed by the part
`swapsResidueLinkLeftPre` of the left link before its `Ξ` — is the frame iso `F = swapsResidueTetraMidBotFrame`, the four-letter right route
`xiCoreLRRight Y Z' Z D` (the core of brick G″ at `(Z, D ⊗ Y, Z')` between pentagon cells) in the frame, and the frame shift. 2-cells
`w_S ⟶ swapsResidueLinkLeftMid`. This region carries the whole associator residue of the middle tetrahedron: the two associahedron faces
`tetraMid_face_1` at `(Z', Z, X', Bx, Y)` and `tetraMid_face_2` at `(Z, X', Bx, Y, Z')` (`SwapsResidue.TetraMid.Face1`, `Face2`) and two prisms.

Proof. `g = a_{X',Bx,Y} : D ⊗ Y ⟶ X' ⊗ V`, `f₂ = a_{Z,X',Bx}`, `V = Bx ⊗ Y`; the parts are the modules under `TetraMid/BotRight/`.
(1) Core forms (`BotRight/CoreForms`). The left-hand side is `swapsResidueTetraMidBRRouteFront`, the core
`cyclicShiftXiSyllepsisRCore Z (X' ⊗ V) Z'` of brick G″ between the words `swapsResidueTetraMidBRPreL` and `swapsResidueTetraMidBRPost`, and
`swapsResidueTetraMidBRRouteBack` (`swapsResidue_tetraMid_botRight_route_core`: `swapBotBlockR X X' Y Y' Z Z'` is `b_{(U_Ez,φ)}` and
`Θ_R = cyclicShiftBraidR V X' Z Z'`, in core form by `cyclicShiftBraidR_eq_core`, `SwapsResidue.TetraRight.CoreR`). The right-hand side is
`swapsResidueTetraMidBRFrameFront` (the eighteen cells of `F` and the first two of `xiCoreLRRight`), the core
`cyclicShiftXiSyllepsisRCore Z (D ⊗ Y) Z'` and `swapsResidueTetraMidBRFrameBack` (the last three cells of `xiCoreLRRight` and the frame shift;
`swapsResidue_tetraMid_botRight_frame_core`).
(2) Transport of the core along `g` in its second slot (`swapsResidue_tetraMid_botRight_core_transport`, `BotRight/Transport`:
`cyclicShiftXiSyllepsisRCore_isModif (𝟙 Z) g (𝟙 Z')` with t2's `isModif_frame_transport`): the core at `D ⊗ Y` followed by the frame
`swapsResidueTetraMidBRFrameT` is the frame `swapsResidueTetraMidBRFrameS` followed by the core at `X' ⊗ V`.
(3) In front of the cores (`swapsResidue_tetraMid_botRight_front`, `BotRight/Front`): `FrameFront ; FrameS = RouteFront`. On the strands
`Z' Z X' Bx Y` this is face 1 of the associahedron, `tetraMid_face_1 Z' Z X' Bx Y`, whose internal cell `U_Z' ⊗ π(Z, X', Bx, Y)` is carried back
across the braiding of `Z'` by the 2-naturality of `b` (prism 1, `BotRight/Crossing`).
(4) Behind the cores (`swapsResidue_tetraMid_botRight_back`, `BotRight/Back`): `FrameT ; RouteBack = FrameBack`. On the strands `Z X' Bx Y Z'`
this is face 2, `tetraMid_face_2 Z X' Bx Y Z'`, whose cell `U_Z ⊗ π(X', Bx, Y, Z')` is the cell of `swapsResidueFrameShiftTail` carried across the
braiding of `Z` (prism 2), and the zigzags in front of the first braiding.
(5) Assembly: both sides in core form (1); `RouteFront` is `FrameFront ; FrameS` (3) and `FrameBack` is `FrameT ; RouteBack` (4); what is
left between `FrameFront` and `RouteBack` is (2). -/
theorem swapsResidue_tetraMid_bot_right :
    Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerLeftIso (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (swapBotBlockR X X' Y Y' Z Z') ≪⊗≫
        swapsResidueLinkLeftPre X X' Y Y' Z Z' =
      swapsResidueTetraMidBotFrame X X' Y Y' Z Z' ≪≫
        whiskerLeftIso (swapsResidueFrameFront X X' Y Y' Z Z') (whiskerRightIso (xiCoreLRRight Y Z' Z (X' ⊗ (X ⊗ Y'))) (swapsResidueFrameTail X X' Y Y' Z Z')) ≪≫
        swapsResidueFrameShift X X' Y Y' Z Z' := by
  rw [swapsResidue_tetraMid_botRight_route_core, swapsResidue_tetraMid_botRight_frame_core,
    ← swapsResidue_tetraMid_botRight_front, ← swapsResidue_tetraMid_botRight_back]
  have h := congrArg Iso.hom (swapsResidue_tetraMid_botRight_core_transport X X' Y Y' Z Z')
  simp only [Iso.trans_hom] at h
  ext
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (whiskerLeftIso _ _).hom, h]
  simp only [Category.assoc]

end Cattrace.BraidedMonoidalBicategory
