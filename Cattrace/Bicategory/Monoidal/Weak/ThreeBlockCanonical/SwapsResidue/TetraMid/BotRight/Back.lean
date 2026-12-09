import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Defs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Back.P01
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotRight.Back.P11
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMidFrame

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the backs (STUB: statement frozen)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/Back`: G2 hand sg, 2026-12-02; plan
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

/-- **REGION BR-BACK** (DAG node `lem_three_block_swaps_residue_tetra_mid`, region BOT-BR; statement FROZEN 2026-12-02, G2 hand sg): the
frame at the target of the cores followed by the cells of the route side after its core are the cells of the frame side after its core.
2-cells `PreR ⊙ (a_{Z,D⊗Y,Z'} ⊙ b_{Z,(D⊗Y)⊗Z'} ⊙ a_{D⊗Y,Z',Z}) ⊙ (g ⊗ U_{Ez}) ⊙ Post ⟶ swapsResidueLinkLeftMid`. Contains face 2
(`tetraMid_face_2 Z X' Bx Y Z'`), prism 2 and the front zigzags.

Proof (in words; open). Cells of the left side: `swapsResidueTetraMidBRFrameT` (the unit constraint inverted, the three pseudonaturality cells
of the target word of the core at `g` inverted, the eleven cells of the pre cell), then R3 `= pentVar₂ Z X' V Z'⁻¹`
(`cyclicShiftPentR3_eq_pentVar₂_symm`), R8, and the six cells of `swapsResidueLinkLeftPre`. Cells of the right side: `pentVar₂ Z D Y Z'⁻¹`, the cell
of `b` at `(U_Z, a•_{D,Y,Z'})`, `pentagonCell Y Z' Z D⁻¹`, the eleven cells of the frame shift.
(1) In front of the first braiding: the first four cells of the pre cell (two zigzags, a naturality square) against `pentagonCell Y Z' Z D⁻¹`,
the front half of the frame shift and its counit: `pentRev` is the mate of `pentagonCell` (`pentRev_hom_eq_pentagonCell`), three triangle
identities of `a`; the cell of `b` at `(U_{By}, f₂)` of the pre cell cancels the fourth cell of `swapsResidueLinkLeftPre`.
(2) Between the braidings of `By` and of `Z` (strands `Z X' Bx Y Z'`): the last six cells of the pre cell, R3 and the first three cells of
`swapsResidueLinkLeftPre` against the naturality of `a` at `(U_Z, g, U_{Z'})` (inverted, from the frame) and `pentVar₂ Z D Y Z'⁻¹`: face 2 at
`(Z, X', Bx, Y, Z')` (`tetraMid_face_2`), up to its cell `U_Z ⊗ π(X', Bx, Y, Z')` (`pentVar₂ X' Bx Y Z'` with a unit of `a`).
(3) Prism 2: that cell, in front of the braiding of `Z`, against the cell `π(X', Bx, Y, Z') ⊗ U_Z` of `swapsResidueFrameShiftTail` behind it — the
cells of `b` at `(U_Z, ·)` between them are R8 and the last two cells of `swapsResidueLinkLeftPre` (left side), the cell at `a•_{D,Y,Z'}` (right
side) and at `g ⊗ U_{Z'}` (frame): `braidNat_natural` and the composition axiom of `b` (`braidNat_tensorLeftComp_split`).
(4) Behind the braiding of `Z`: the naturality of `a` at `(g, U_{Z'}, U_Z)` and the unit constraint of the frame are inverse to the first two
cells of `swapsResidueFrameShiftTail`. The rest: exchanges of cells at disjoint places (pastings on abstract letters). -/
theorem swapsResidue_tetraMid_botRight_back :
    swapsResidueTetraMidBRFrameT X X' Y Y' Z Z' ≪≫ swapsResidueTetraMidBRRouteBack X X' Y Y' Z Z' = swapsResidueTetraMidBRFrameBack X X' Y Y' Z Z' := by
  rw [swapsResidue_tetraMid_botRight_backT_left X X' Y Y' Z Z', swapsResidue_tetraMid_botRight_backT_right X X' Y Y' Z Z',
    swapsResidue_tetraMid_botRight_backT_sides X X' Y Y' Z Z']

end Cattrace.BraidedMonoidalBicategory
