import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.Hom

/-!
# The residue (Σ), middle tetrahedron T3, region BOT: the left side in the frame (region BL; STUB: statement frozen)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT, part `TetraMid/BotLeft`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §11, §12. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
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

/-- **REGION BOT-BL of the middle tetrahedron** (DAG node `lem_three_block_swaps_residue_tetra_mid`; statement FROZEN 2026-12-02, G2 hand
sg): the left side of region BOT before the lower route — the left half `swapBotBlockL Z Z' X X' Y Y'` of the second bottom swap followed by
the part `swapsResidueLinkRightPre` of the right link before its `Ξ` — is the frame iso `F = swapsResidueTetraMidBotFrame` followed by the head
`xiCoreLRLeftHead Y Z' Z D` of the four-letter left route (the core of brick G at `(Y, Z', Z ⊗ D)`, the cell of `b` at `(U_Y, a_{Z',Z,D})`, a
whiskered zigzag) in the frame. 2-cells `w_S ⟶ front ⊙ xiAssocSrc Y Z' Z D ⊙ tail`. No associahedron: the pentagon cells of the two sides are
the same (`swapsResidueLinkRightMid`; `pentRev Bz Bx Y Z'`, on the left inside `rebracketPre Bz X Y' Y Z'`).

Proof (in words; open). `f₁ = a•_{Bz,X,Y'} : Bz ⊗ Bx ⟶ U ⊗ Y'` (`U = Bz ⊗ X`), `f₂ = a_{Z,X',Bx} : Bz ⊗ Bx ⟶ Z ⊗ D`,
`ρ = a•_{Bz,Bx,Y} ⊙ (f₁ ⊗ U_Y)`.
(1) Cells of the left side (unfolding; t1's `swapsResidue_tetra_left_bot_cells` at the letters `(Z, Z', X, X', Y, Y')` is the model):
`swapBotBlockL Z Z' X X' Y Y'` is `cyclicShiftThreeFirstIso Z Z' X X' Y Y'⁻¹` — that is `(rebracketPostA ≪≫ rebracketPostB) Z' Z X' X Y' Y⁻¹`,
`b_{(ρ,U_Z')}⁻¹`, `rebracketPre Bz X Y' Y Z'⁻¹` —, the inverse unit of `a` at `(Bz, Bx, By)`, `b_{(U_By,f₁)}⁻¹`, and `Θ_L = cyclicShiftBraidL U Z' Y Y'`,
which by brick G (`cyclicShiftBraidL_eq_xi_syllepsis`) is the unit of `a` at `(Y, Z', U ⊗ Y')` and the core
`cyclicShiftXiSyllepsisLCore Y Z' (U ⊗ Y')`; then the thirteen cells of `swapsResidueLinkRightPre`.
(2) Slot transport of the core along `f₁` (`cyclicShiftXiSyllepsisLCore_transport Y Z' f₁`, `SwapsResidue.TetraLeft.CoreTransport`): the cells
that carry `f₁` to the left across the word (`b_{(ρ,U_Z')}⁻¹` split by `braidNat_tensorRightComp_split` into the cells at `a•_{Bz,Bx,Y}` and at
`f₁ ⊗ U_Y`; the naturality part of `rebracketPre⁻¹`; `b_{(U_By,f₁)}⁻¹`), the unit and the core at `U ⊗ Y'`, and the cells that carry it to the right
again (the first three cells of `swapsResidueLinkRightPre`) are the naturality of `a•` at `(U_Z', f₁, U_Y)`, the unit of `a` at
`(Y, Z', Bz ⊗ Bx)` and the core at `Bz ⊗ Bx`.
(3) The naturality cell of (2) is the inverse of the fifth cell of `swapsResidueLinkRightPre`; with the two units of `a` (its fourth and sixth
cells) and `tensorLeftComp`, the word `U_Z' ⊗ ρ` is rebuilt in front of the closing word and `(rebracketPostA ≪≫ rebracketPostB)⁻¹` of (1)
cancels the eighth cell `rebracketPostA ≪≫ rebracketPostB`; exchanges, two triangle identities of `a`.
(4) Slot transport of the core along `f₂` (the same lemma at `f₂`, read from `Bz ⊗ Bx` to `Z ⊗ D`): its cells are the twelfth cell
`b_{(U_Y,U_Z'⊗f₂)}⁻¹` of `swapsResidueLinkRightPre` and, on the side of `F`, `b_{(U_By,f₂)}⁻¹`, the naturality cells of `a•` at `(f₂, U_Y, U_Z')` and at
`(U_Y, U_Z', f₂)`, the cell of `b` at `(a•_{Bz,Bx,Y} ⊙ (f₂ ⊗ U_Y), U_Z')` split by the composition axiom, and the naturality of `a•` at `(U_Z', f₂, U_Y)`.
(5) What is left on both sides are the same cells — `pentRev Bz Bx Y Z'` (from `rebracketPre⁻¹`), the inverse unit of `a` at `(Bz, Bx, By)`,
`b_{(U_Ez,φ)}`, `swapsResidueLinkRightMid`, `b_{(U_Ez,a_{X',Bx,Y})}`, `b_{(U_Y,a•_{Z',Z,D})}⁻¹` against the cell of `b` at `(U_Y, a_{Z',Z,D})` and the whiskered
zigzag of the head — in orders that differ by exchanges of cells at disjoint places (`whisker_exchange`; pastings on abstract letters,
`lean/.sandbox/G2/swaps_residue_sg/absgen.py` or t1's `pathgen.py`) and zigzags of `a` (`Weak.ThreeBlockCells.AssocEquivTriangles`). -/
theorem swapsResidue_tetraMid_bot_left :
    (Iso.refl (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerRightIso (swapBotBlockL Z Z' X X' Y Y') (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        swapsResidueLinkRightPre X X' Y Y' Z Z') =
      swapsResidueTetraMidBotFrame X X' Y Y' Z Z' ≪≫
        whiskerLeftIso (swapsResidueFrameFront X X' Y Y' Z Z') (whiskerRightIso (xiCoreLRLeftHead Y Z' Z (X' ⊗ (X ⊗ Y'))) (swapsResidueFrameTail X X' Y Y' Z Z')) := by
  exact Iso.ext (swapsResidue_tetraMid_bot_left_hom X X' Y Y' Z Z')

end Cattrace.BraidedMonoidalBicategory
