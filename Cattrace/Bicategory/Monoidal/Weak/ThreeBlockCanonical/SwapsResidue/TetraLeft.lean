import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.BotForm
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.TopForm
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.XiSyllepsisAssoc

/-!
# The residue (Σ): the left tetrahedron T1

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3–§4, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).
Letters and cells as in `SwapsResidue.Halves`, `SwapsResidue.Links`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- **T1, the left tetrahedron of (Σ)** (DAG node `lem_three_block_swaps_residue_tetra_left`): the two 2-cells
`threeBlockSrcA Bx By Bz ≫ P[1] ⇒ swapsResidueMidTop` agree — `Ξ_A(Bx,By,Bz)` followed by the left half of the top swap cell, and the
left half of the bottom swap cell (whiskered by the swap word `b_{By,Bz⊗Bx} ⊙ a`) followed by the left link `K1`. In the rotation
reading (positions `0…5` of the word `Y Z' Z X' X Y'`): both are `ρ[0;2] ρ[2;2] ρ[4;5] ⇒ ρ[0;3]`.

Proof (in words). (1) Rewrite the two `Θ_L` by brick G (`cyclicShiftBraidL_eq_xi_syllepsis`, at `(X, X', W, Y')` inside `swapTopBlockL`
and at `(V, X', Z, Z')` inside `swapBotBlockL`): each is the unit of `a`, `Ξ⁻¹` at its triple (`Ξ⁻¹_{Bx,W,X'}`, resp. `Ξ⁻¹_{V⊗Z',Z,X'}`),
`ν` at its pair (`ν_{X',Bx⊗W}`, resp. `ν_{X',(V⊗Z')⊗Z}`) and the inverse unit of `a`. (2) Slot transport on the right side: carry
`Ξ_{V⊗Z',Z,X'}` to `Ξ_{Bx⊗By,Z,X'}` by the modification axiom of `Ξ` in its first slot along `a•_{Bx,Y,Z'}` (`threeBlockXi_naturality`
with identities in the other slots; the pseudonaturality cell of `b` at `(U_{Bz}, a•_{Bx,Y,Z'})` it produces is the third factor of
`swapBotBlockL`, the one at `(U_Z, U_X' ⊗ a•_{Bx,Y,Z'})` the fifth factor of `K1`), and carry `ν_{X',(V⊗Z')⊗Z}` to `ν_{X',Bx⊗W}` by
`syllepsis_naturality` at `(U_X', ρ)`, `ρ = a•_{Bx,By,Z} ⊙ (a•_{Bx,Y,Z'} ⊗ U_Z)` (the pseudonaturality cell of `b` at `(ρ, U_X')` is the
middle factor of `cyclicShiftThreeFirstIso X X' Y Y' Z Z'`, `cyclicShiftThreeFirstIso_hom_factor`; its `rebracketPostA ≪≫ rebracketPostB`
cancels the one in `swapsResidueLinkLeftTail`, its `rebracketPre` supplies `pentRev Bx By Z X'`). (3) The two `ν`'s are now the same cell
on the same two braidings; by `whisker_exchange` they commute with the cells on the first two rotations and cancel from the equation.
(4) What remains is `threeBlockXi_assoc By Z X' Bx` (brick TΞ, `(A, B, C, D) = (By, Z, X', Bx)`): the upper route is `Ξ_{Bx,By,Bz}`, the
counit of `a`, the pseudonaturality cell of `b` at `(a•_{By,Z,X'}, U_{Bx})` (first and second factors of `swapTopBlockL`), `Ξ⁻¹_{Bx,W,X'}`;
the lower route is `Ξ⁻¹_{Bx⊗By,Z,X'}`, then `pentagonator Z X' Bx By⁻¹`, the pseudonaturality cells of `b` at `(U_{By}, a_{Z,X',Bx})`,
`(U_Z, a_{X',Bx,By})`, `Ξ_{X'⊗Bx,By,Z}`, `pentVar₂ X' Bx By Z⁻¹`, `pentagonCell By Z X' Bx⁻¹` — the factors of `K1`. The four pentagon
cells of the brick occur once each (three in `K1`, `pentRev Bx By Z X'` in `rebracketPre`), so no pentagon identity beyond the triangle
identities of `a` (`AssocEquivTriangles`) and `tensorLeftComp`/`tensorIdLeft` bookkeeping is needed. The abstract form of steps (3)–(4)
is `p1_T1` of `lean/.sandbox/G2/swaps_residue_sg/probe/P1.lean`.

Proof as carried out (region split of G2 hand t1; parts under `SwapsResidue/TetraLeft/`). With `(A, B, C, D) = (By, Z, X', Bx)`: the
upper side is the upper route `xiAssocSyllepsisTop By Z X' Bx` of the four-letter square "`Ξ` is associative, with one full turn"
whiskered by the tail of the shift, then the inverse unit of `a` at `(X', Bx, W)` (`swapsResidue_tetra_left_top_form`, steps (1) and
(3)); the lower side is the lower route `xiAssocSyllepsisBot By Z X' Bx` whiskered by the inert word and conjugated by the tail cell
`swapsResidueTetraLeftTailIso`, then the same inverse unit (`swapsResidue_tetra_left_bot_form`, steps (1) and (2)); the two routes agree
(`threeBlockXi_assoc_syllepsis`, step (4): brick TΞ, the modification axiom of `ν` and two triangle identities of `a`); the tail cell
and its inverse cancel across the whiskered upper route (`whisker_sandwich_cancel_right`). -/
theorem swapsResidue_tetra_left :
    whiskerRightIso (threeBlockXiIsoA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (cyclicShiftThree X X' Y Y' Z Z') ≪≫
        swapTopBlockL X X' Y Y' Z Z' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')) (swapBotBlockL X X' Y Y' Z Z') ≪⊗≫
        swapsResidueLinkLeft X X' Y Y' Z Z' := by
  have key := whisker_sandwich_cancel_right (xiAssocSyllepsisTop (Y ⊗ Z') Z X' (X ⊗ Y')).hom
    (swapsResidueTetraLeftTailIso X X' Y Y' Z Z')
  rw [swapsResidue_tetra_left_top_form, swapsResidue_tetra_left_bot_form, ← threeBlockXi_assoc_syllepsis]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← key]
  bicategory

end Cattrace.BraidedMonoidalBicategory
