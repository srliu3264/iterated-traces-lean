import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells

/-!
# The residue (Σ): the swap cells split at their Mid words

DAG node `lem_three_block_swaps_residue_halves`, part (1) (region S1 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3–§4, G2 hand sg, 2026-12-02).
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the cells
are those of `def_three_block_compat_cells` (`Weak.ThreeBlockCanonical.CompatCells`) and of `lem_cyclic_shift_braiding_compat`
(`CyclicShiftBraiding`: `Θ_{R,S} = Θ_L ; Θ_R⁻¹` through `Mid`).

Letters: `Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `Bz = Z ⊗ X'`, `Ex = X' ⊗ X`, `Ey = Y' ⊗ Y`, `Ez = Z' ⊗ Z`, `W = (Y ⊗ Z') ⊗ Z`, `V = (X ⊗ Y') ⊗ Y`,
`rebr = a•_{Y',By,Z} ⊙ (a•_{Y',Y,Z'} ⊗ U_Z) ⊙ a_{Ey,Z',Z}`, `φ = a•_{X',Bx,Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙ a_{Ex,Y',Y}`.

The top swap cell `swapTopBlock` contains `Θ_{X,W} = cyclicShiftBraid X X' W Y'` and each bottom swap cell `swapBotBlock` contains
`Θ_{V,Z} = cyclicShiftBraid V X' Z Z'`; each `Θ` is `Θ_L ; Θ_R⁻¹` through its middle 1-cell. This module names the middle words of the
swap cells (`swapsResidueMidTop`, `swapsResidueMidBot`), the halves (`swapTopBlockL/R`, `swapBotBlockL/R`) and proves the two splits.
In the rotation reading of the plan the Mid words are single rotations of the cyclic word `X Y' Y Z' Z X'` (by `W`, resp. by `Z`), and
the three tetrahedra of (Σ) (`lem_three_block_swaps_residue_tetra_left`, `_right`, `_mid`) are stated between the halves.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- The Mid word of the top swap of (Σ): `a•_{By,Bz,Bx} ⊙ (a•_{By,Z,X'} ⊗ U_{Bx}) ⊙ Mid_{X,W} ⊙ (U_{Ex} ⊗ rebr)` with
`Mid_{X,W} = cyclicShiftMid X X' W Y'`, `W = (Y ⊗ Z') ⊗ Z`: the block `W` crosses `X' ⊗ (X ⊗ Y')` once (a rotation of the cyclic word
`Y Z' Z X' X Y'` by its first three strands). Common target of `swapTopBlockL` and `swapTopBlockR`. -/
abbrev swapsResidueMidTop : (Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫
    cyclicShiftMid X X' ((Y ⊗ Z') ⊗ Z) Y' ≫
    (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))

/-- The left half of `swapTopBlock`: its first two factors (the counit of `a`, the pseudonaturality cell of `b` at
`(a•_{Y⊗Z',Z,X'}, U_{X⊗Y'})`) and the left half `Θ_L = cyclicShiftBraidL X X' W Y'` of its third factor `Θ_{X,W}`, whiskered as there. -/
def swapTopBlockL :
    threeBlockTgtA (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z' ≅ swapsResidueMidTop X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ (Z ⊗ X')) (X ⊗ Y'))
      (whiskerRightIso (assocCounit (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (cyclicShiftThree X X' Y Y' Z Z')) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y'))
      (whiskerRightIso (braidNat (assocInv (Y ⊗ Z') Z X') (𝟙 (X ⊗ Y'))).symm
        (cyclicShift X X' ((Y ⊗ Z') ⊗ Z) Y' ≫
          (𝟙 (X' ⊗ X) ⊗ₘ
            (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')))
      (whiskerRightIso (cyclicShiftBraidL X X' ((Y ⊗ Z') ⊗ Z) Y')
        (𝟙 (X' ⊗ X) ⊗ₘ
          (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))) ≪⊗≫
    Iso.refl _

/-- The right half of `swapTopBlock`, read from its target towards the Mid: the last four factors of `swapTopBlock` inverted (the
counit of `a`, `cyclicShiftThreeFirstIso Y Y' Z Z' X X'`, the unit of `a`, the pseudonaturality cell of `b` at `(rebr, U_{X'⊗X})`), then
the right half `Θ_R = cyclicShiftBraidR X X' W Y'` of `Θ_{X,W}`, whiskered as there. -/
def swapTopBlockR :
    cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockTgtA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅ swapsResidueMidTop X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftThree Y Y' Z Z' X X' ≫ assocInv (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X) ≫
        braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))
      (assocCounit (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerRightIso (cyclicShiftThreeFirstIso Y Y' Z Z' X X').symm
      (assocInv (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X) ≫ braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫
        cyclicShift ((Y ⊗ Z') ⊗ Z) Y' X X' ≫
        ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X)))
      (whiskerRightIso (assocUnit (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)).symm
        (braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X))) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫
        cyclicShift ((Y ⊗ Z') ⊗ Z) Y' X X')
      (braidNat (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)
        (𝟙 (X' ⊗ X))) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')))
      (whiskerRightIso (cyclicShiftBraidR X X' ((Y ⊗ Z') ⊗ Z) Y')
        (𝟙 (X' ⊗ X) ⊗ₘ
          (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))) ≪⊗≫
    Iso.refl _

/-- REGION S1 of (Σ) (DAG node `lem_three_block_swaps_residue_halves` (1), top): `swapTopBlock` is its left half followed by the inverse
of its right half. Proof: `Θ_{X,W} = Θ_L ; Θ_R⁻¹` by definition (`cyclicShiftBraid`), whiskering is functorial, and the two `≪⊗≫`-chains
differ by associators and unitors of `B` only (`bicategory`). -/
theorem swapTopBlock_hom_eq_halves :
    (swapTopBlock X X' Y Y' Z Z').hom = (swapTopBlockL X X' Y Y' Z Z').hom ≫ (swapTopBlockR X X' Y Y' Z Z').inv := by
  simp only [swapTopBlock, swapTopBlockL, swapTopBlockR, cyclicShiftBraid, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

/-- The Mid word of a bottom swap of (Σ): `(U_{Bz} ⊗ a•_{Bx,Y,Z'}) ⊙ Mid_{V,Z} ⊙ (φ ⊗ U_{Ez}) ⊙ a_{Ex,Ey,Ez}` with
`Mid_{V,Z} = cyclicShiftMid V X' Z Z'`, `V = (X ⊗ Y') ⊗ Y`: the strand `Z` crosses `X' ⊗ (V ⊗ Z')` once (a rotation of the cyclic word
`Z X' X Y' Y Z'` by its first strand). Common target of `swapBotBlockL` and `swapBotBlockR`. -/
abbrev swapsResidueMidBot : (Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ (Y ⊗ Z')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ cyclicShiftMid ((X ⊗ Y') ⊗ Y) X' Z Z' ≫
    ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
    assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

/-- The left half of `swapBotBlock`: its first three factors (`cyclicShiftThreeFirstIso X X' Y Y' Z Z'⁻¹`, the inverse unit of `a`, the
pseudonaturality cell of `b` at `(U_{Z⊗X'}, a•_{X⊗Y',Y,Z'})`) and the left half `Θ_L = cyclicShiftBraidL V X' Z Z'` of its fourth factor
`Θ_{V,Z}`, whiskered as there. -/
def swapBotBlockL :
    braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z')) ≫ assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫
        cyclicShiftThree X X' Y Y' Z Z' ≅ swapsResidueMidBot X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z')) ≫ assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X'))
      (cyclicShiftThreeFirstIso X X' Y Y' Z Z').symm ≪⊗≫
    whiskerLeftIso (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z')))
      (whiskerRightIso (assocUnit (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')).symm
        ((assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫ cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z' ≫
          ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 (Z ⊗ X')) (assocInv (X ⊗ Y') Y Z')).symm
      (cyclicShift ((X ⊗ Y') ⊗ Y) X' Z Z' ≫
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z')
      (whiskerRightIso (cyclicShiftBraidL ((X ⊗ Y') ⊗ Y) X' Z Z')
        (((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The right half of `swapBotBlock`, read from its target towards the Mid: its last factor inverted (the pseudonaturality cell of `b`
at `(U_{Z'⊗Z}, φ)`), then the right half `Θ_R = cyclicShiftBraidR V X' Z Z'` of `Θ_{V,Z}`, whiskered as there. -/
def swapBotBlockR :
    cyclicShiftThree Z Z' X X' Y Y' ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅ swapsResidueMidBot X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ cyclicShift Z Z' ((X ⊗ Y') ⊗ Y) X')
      (whiskerRightIso
        (braidNat (𝟙 (Z' ⊗ Z))
          (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y))
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z')
      (whiskerRightIso (cyclicShiftBraidR ((X ⊗ Y') ⊗ Y) X' Z Z')
        (((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- REGION S1 of (Σ) (DAG node `lem_three_block_swaps_residue_halves` (1), bottom): `swapBotBlock` is its left half followed by the
inverse of its right half. Proof: as `swapTopBlock_hom_eq_halves`. -/
theorem swapBotBlock_hom_eq_halves :
    (swapBotBlock X X' Y Y' Z Z').hom = (swapBotBlockL X X' Y Y' Z Z').hom ≫ (swapBotBlockR X X' Y Y' Z Z').inv := by
  simp only [swapBotBlock, swapBotBlockL, swapBotBlockR, cyclicShiftBraid, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

end Cattrace.BraidedMonoidalBicategory
