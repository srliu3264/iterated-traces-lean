import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.LinksRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs

/-!
# The residue (Σ), middle tetrahedron T3: the frame of the associativity square and the two links cut at their `Ξ`

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §9, §10, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

Letters as in `SwapsResidue.Halves`, `SwapsResidue.Links`, `SwapsResidue.LinksRight`; `D = X' ⊗ Bx`. The middle tetrahedron is the
associativity square of `Ξ` (`lem_three_block_xi_associativity`) at `(A, B, C, D) = (Y, Z', Z, X' ⊗ Bx)`, whiskered into the words of (Σ) by

* `swapsResidueFrameFront : By ⊗ (Bz ⊗ Bx) ⟶ Y ⊗ (Ez ⊗ D)` — the associators in front of the square's source `xiAssocSrc Y Z' Z D`;
* `swapsResidueFrameTail : (D ⊗ Y) ⊗ Ez ⟶ Ex ⊗ (Ey ⊗ Ez)` — the closing word after it (`a_{X',Bx,Y} ⊗ U_{Ez}`, `φ ⊗ U_{Ez}`, `a`).

The two links are cut at their `Ξ`: `K2 = swapsResidueLinkRight` is `swapsResidueLinkRightPre` (the first thirteen factors, ending at
`front ≫ xiAssocSrc Y Z' Z D ≫ tail`, the rotation by `Y` then by `Ez` in the frame) followed by `swapsResidueLinkRightPost`
(`Ξ_{D,Y,Ez}` and what follows); `K1 = swapsResidueLinkLeft` is `swapsResidueLinkLeftPre` (the first six factors, ending at
`swapsResidueLinkLeftMid`, the rotation by `By` then by `Z` with `Ξ_{D,By,Z}`'s source in the middle) followed by
`swapsResidueLinkLeftPost` (`Ξ_{D,By,Z}`, `pentagonCell⁻¹`, the tail). The frame shift `swapsResidueFrameShift` identifies the square's
target in the frame, `front ≫ xiAssocTgt Y Z' Z D ≫ tail`, with `swapsResidueLinkLeftMid`: before the braidings `swapsResidueFrameShiftFront` (the first four cells of
`swapsResidueLinkRightFront`) and a counit of `a`, after them `swapsResidueFrameShiftTail` (the cells of
`swapsResidueLinkRightTailShift` without its first).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- The associators in front of the associativity square of `Ξ` at `(Y, Z', Z, X' ⊗ Bx)` in the words of (Σ):
`a_{Y,Z',Bz⊗Bx} ⊙ (U_Y ⊗ (U_Z' ⊗ a_{Z,X',Bx})) ⊙ (U_Y ⊗ a•_{Z',Z,X'⊗Bx})`. -/
abbrev swapsResidueFrameFront : (Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y')) ⟶ Y ⊗ ((Z' ⊗ Z) ⊗ (X' ⊗ (X ⊗ Y'))) :=
  assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y')))

/-- The closing word after the associativity square of `Ξ` at `(Y, Z', Z, X' ⊗ Bx)` in the words of (Σ):
`(a_{X',Bx,Y} ⊗ U_{Ez}) ⊙ (φ ⊗ U_{Ez}) ⊙ a_{Ex,Ey,Ez}`. -/
abbrev swapsResidueFrameTail : ((X' ⊗ (X ⊗ Y')) ⊗ Y) ⊗ (Z' ⊗ Z) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
      assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

/-- The word at which the left link `K1` applies its `Ξ_{X'⊗Bx,By,Z}`: `(U_{By} ⊗ a_{Z,X',Bx})`, the source
`b_{By,Z⊗D} ⊙ a_{Z,D,By} ⊙ b_{Z,D⊗By}` of that `Ξ`, and the closing word of the first-block form. -/
abbrev swapsResidueLinkLeftMid : (Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ threeBlockSrc (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z) ≫
      ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
      ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

/-- The first six factors of the left link `K1` (`swapsResidueLinkLeft`), up to the source of its `Ξ`. -/
def swapsResidueLinkLeftPre :
    stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ swapsResidueMidBot X X' Y Y' Z Z' ≅ swapsResidueLinkLeftMid X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z'))
      (whiskerRightIso (tensorIdLeft Z X' (assocInv (X ⊗ Y') Y Z')).symm (assoc Z X' (((X ⊗ Y') ⊗ Y) ⊗ Z') ≫
          braid Z (X' ⊗ (((X ⊗ Y') ⊗ Y) ⊗ Z')) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
          ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z'))
      (whiskerRightIso (assocNat (𝟙 Z) (𝟙 X') (assocInv (X ⊗ Y') Y Z')) (braid Z (X' ⊗ (((X ⊗ Y') ⊗ Y) ⊗ Z')) ≫
          (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫
          (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso (pentagonator Z X' (X ⊗ Y') (Y ⊗ Z')).symm ((𝟙 Z ⊗ₘ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z')) ≫
          braid Z (X' ⊗ (((X ⊗ Y') ⊗ Y) ⊗ Z')) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
          ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 (Y ⊗ Z')) (assoc Z X' (X ⊗ Y'))).symm
      (assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') ≫ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') (Y ⊗ Z')) ≫ (𝟙 Z ⊗ₘ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z')) ≫
          braid Z (X' ⊗ (((X ⊗ Y') ⊗ Y) ⊗ Z')) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
          ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') ≫
        (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') (Y ⊗ Z')))
      (whiskerRightIso (braidNat (𝟙 Z) (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z')) ((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
          assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z'))
      (whiskerRightIso (braidNat (𝟙 Z) (assoc X' (X ⊗ Y') (Y ⊗ Z'))) (((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫
          (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫
          (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The last three factors of the left link `K1`: `Ξ_{X'⊗Bx,By,Z}`, `pentagonCell By Z X' Bx⁻¹`, the tail. -/
def swapsResidueLinkLeftPost :
    swapsResidueLinkLeftMid X X' Y Y' Z Z' ≅ swapsResidueMidTop X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y'))
      (whiskerRightIso (threeBlockXiIso (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z)
        ((assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z) ≫ ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
            assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
            assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (pentagonCell (Y ⊗ Z') Z X' (X ⊗ Y')).symm
      (braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z) ≫
          ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
          ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫
        braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')))
      (swapsResidueLinkLeftTail X X' Y Y' Z Z') ≪⊗≫
    Iso.refl _

/-- The first thirteen factors of the right link `K2` (`swapsResidueLinkRight`), up to the source of its `Ξ`: the source
`xiAssocSrc Y Z' Z (X' ⊗ Bx)` of the associativity square in the frame. -/
def swapsResidueLinkRightPre :
    swapsResidueMidBot Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅
      swapsResidueFrameFront X X' Y Y' Z Z' ≫ xiAssocSrc Y Z' Z (X' ⊗ (X ⊗ Y')) ≫ swapsResidueFrameTail X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorIdLeft Y Z' (assocInv (Z ⊗ X') X Y')).symm
      (assoc Y Z' (((Z ⊗ X') ⊗ X) ⊗ Y') ≫ braid Y (Z' ⊗ (((Z ⊗ X') ⊗ X) ⊗ Y')) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫
          assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫
          assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 Y) (𝟙 Z') (assocInv (Z ⊗ X') X Y'))
      (braid Y (Z' ⊗ (((Z ⊗ X') ⊗ X) ⊗ Y')) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫
          ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫
          braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso (braidNat (𝟙 Y) (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y')) ((assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫
          assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫
          assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))))
      (whiskerRightIso (assocUnit Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y)
        (((𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') X Y') ⊗ₘ 𝟙 Y) ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫
            ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫
            assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y)
      (whiskerRightIso (assocInvNat (𝟙 Z') (assocInv (Z ⊗ X') X Y') (𝟙 Y)).symm ((assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫
          assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫
          assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y)
      (whiskerRightIso (whiskerLeftEquivUnit Z' (assocUnit (Z ⊗ X') (X ⊗ Y') Y))
        ((𝟙 Z' ⊗ₘ (assocInv (Z ⊗ X') X Y' ⊗ₘ 𝟙 Y)) ≫ assocInv Z' (((Z ⊗ X') ⊗ X) ⊗ Y') Y ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫
            assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫ ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫
            assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫ assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫
            assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫
        (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y))
      (whiskerRightIso (tensorLeftComp Z' (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assocInv (Z ⊗ X') X Y' ⊗ₘ 𝟙 Y))
        (assocInv Z' (((Z ⊗ X') ⊗ X) ⊗ Y') Y ≫ (assocInv Z' ((Z ⊗ X') ⊗ X) Y' ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ ((Z ⊗ X') ⊗ X)) Y' Y ≫
            ((assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X) ⊗ₘ 𝟙 (Y' ⊗ Y)) ≫
            assoc (Z' ⊗ Z) (X' ⊗ X) (Y' ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫
        (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y))
      (whiskerRightIso (rebracketPostA Z' Z X' X Y' Y ≪≫ rebracketPostB Z' Z X' X Y' Y) (braid (Z' ⊗ Z) ((X' ⊗ X) ⊗ (Y' ⊗ Y)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫
        (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y) ≫ assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫
        assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))
      (whiskerRightIso (braidNat (𝟙 (Z' ⊗ Z)) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
          assoc (X' ⊗ X) Y' Y)) (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))))
      (whiskerRightIso (swapsResidueLinkRightMid X X' Y Y' Z Z') (braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ ((assocInv X' (X ⊗ Y') Y ≫
          (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ braid Y (Z' ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y'))) ≫ ((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫
        (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y)
      (whiskerRightIso (braidNat (𝟙 (Z' ⊗ Z)) (assoc X' (X ⊗ Y') Y)) (((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
          assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso (braidNat (𝟙 Y) (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))).symm
        ((assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫
            (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
            assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))))
      (whiskerRightIso (braidNat (𝟙 Y) (assocInv Z' Z (X' ⊗ (X ⊗ Y')))).symm
        (assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
            ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
            assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The last six factors of the right link `K2`: `Ξ_{X'⊗Bx,Y,Ez}`, the pseudonaturality cell of `b` at `(a•_{Y,Z',Z}, U)` with its unit,
the front cell, the tail shift, the tail of the left link. -/
def swapsResidueLinkRightPost :
    swapsResidueFrameFront X X' Y Y' Z Z' ≫ xiAssocSrc Y Z' Z (X' ⊗ (X ⊗ Y')) ≫
        swapsResidueFrameTail X X' Y Y' Z Z' ≅ swapsResidueMidTop X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))))
      (whiskerRightIso (threeBlockXiIso (X' ⊗ (X ⊗ Y')) Y (Z' ⊗ Z)) ((assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫
          (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫
        assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ braid (Y ⊗ (Z' ⊗ Z)) (X' ⊗ (X ⊗ Y')))
      (whiskerRightIso (whiskerLeftEquivUnit (X' ⊗ (X ⊗ Y')) (assocCounit Y Z' Z).symm) (assocInv (X' ⊗ (X ⊗ Y')) Y (Z' ⊗ Z) ≫
          (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
          assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫
        assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')))
      (whiskerRightIso (braidNat (assocInv Y Z' Z) (𝟙 (X' ⊗ (X ⊗ Y')))).symm
        ((𝟙 (X' ⊗ (X ⊗ Y')) ⊗ₘ assoc Y Z' Z) ≫ assocInv (X' ⊗ (X ⊗ Y')) Y (Z' ⊗ Z) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
            ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
            assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (swapsResidueLinkRightFront X X' Y Y' Z Z')
      (braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ (𝟙 (X' ⊗ (X ⊗ Y')) ⊗ₘ assoc Y Z' Z) ≫ assocInv (X' ⊗ (X ⊗ Y')) Y (Z' ⊗ Z) ≫
          (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
          assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫
        braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')))
      (whiskerRightIso (swapsResidueLinkRightTailShift X X' Y Y' Z Z') (((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
          assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') ≫
        braid ((Y ⊗ Z') ⊗ Z) (X' ⊗ (X ⊗ Y')))
      (swapsResidueLinkLeftTail X X' Y Y' Z Z') ≪⊗≫
    Iso.refl _

/-- The front half of the frame shift: the associators in front of the braiding `b_{W,X'⊗Bx}` in the target of the upper route of the
associativity square, `front ⊙ a•_{Y,Ez,X'⊗Bx} ⊙ (a•_{Y,Z',Z} ⊗ U)`, are `(U_{By} ⊗ a_{Z,X',Bx}) ⊙ a•_{By,Z,X'⊗Bx}`: the naturality of `a` at
`(U_Y, U_Z', a_{Z,X',Bx})` with `tensorIdLeft`, `pentRev Y Z' Z (X' ⊗ Bx)`, the inverse unit of `a` at `(Y, Z', Z ⊗ (X' ⊗ Bx))` — the first four
cells of `swapsResidueLinkRightFront`. -/
def swapsResidueFrameShiftFront :
    assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫
        assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫
        (assocInv Y Z' Z ⊗ₘ 𝟙 (X' ⊗ (X ⊗ Y'))) ≅
      (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ assocInv (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 Y) (𝟙 Z') (assoc Z X' (X ⊗ Y'))).symm
      ((𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ (assocInv Y Z' Z ⊗ₘ 𝟙 (X' ⊗ (X ⊗ Y')))) ≪⊗≫
    whiskerRightIso (tensorIdLeft Y Z' (assoc Z X' (X ⊗ Y')))
      (assoc Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫
          (assocInv Y Z' Z ⊗ₘ 𝟙 (X' ⊗ (X ⊗ Y')))) ≪⊗≫
    whiskerLeftIso ((𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ assoc Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y')))) (pentRev Y Z' Z (X' ⊗ (X ⊗ Y'))) ≪⊗≫
    whiskerLeftIso (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y'))
      (whiskerRightIso (assocUnit Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y')))).symm (assocInv (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y')))) ≪⊗≫
    Iso.refl _

/-- The tail half of the frame shift: the associators after the braiding in the target of the upper route of the associativity square,
`(a•_{X'⊗Bx,Y,Z'} ⊗ U_Z) ⊙ a_{(X'⊗Bx)⊗Y,Z',Z} ⊙ (a_{X',Bx,Y} ⊗ U_{Ez})`, are the beginning
`(a_{X',Bx,By} ⊗ U_Z) ⊙ ((U_X' ⊗ a•_{Bx,Y,Z'}) ⊗ U_Z) ⊙ (a•_{X',V,Z'} ⊗ U_Z) ⊙ a_{X'⊗V,Z',Z}` of the closing word of the left link after its
`a•_{X'⊗Bx,By,Z}`: the naturality of `a` at `(a_{X',Bx,Y}, U_Z', U_Z)` with `tensorIdRight` and `pentVar₂ X' Bx Y Z'⁻¹` with a unit of `a` under
`− ⊗ U_Z` — the cells of `swapsResidueLinkRightTailShift` after its first, without their whiskering by `a•_{X'⊗Bx,By,Z}`. -/
def swapsResidueFrameShiftTail :
    (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≅
      (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z) ≫ ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
          assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z) ≫
        assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z) (tensorIdRight (assoc X' (X ⊗ Y') Y) Z' Z).symm ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z) (assocNat (assoc X' (X ⊗ Y') Y) (𝟙 Z') (𝟙 Z)).symm ≪⊗≫
    whiskerRightIso (tensorRightComp (assocInv (X' ⊗ (X ⊗ Y')) Y Z') (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 Z') Z) (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z) ≪⊗≫
    whiskerRightIso
      (tensorRightIso₁₁
        (Iso.refl (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 Z')) ≪⊗≫
            whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 Z')) (assocUnit X' ((X ⊗ Y') ⊗ Y) Z') ≪⊗≫
            whiskerRightIso (pentVar₂ X' (X ⊗ Y') Y Z').symm (assocInv X' ((X ⊗ Y') ⊗ Y) Z') ≪⊗≫
            Iso.refl (assoc X' (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv X' ((X ⊗ Y') ⊗ Y) Z')) Z)
      (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z) ≪⊗≫
    whiskerRightIso (tensorRightComp (assoc X' (X ⊗ Y') (Y ⊗ Z')) ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv X' ((X ⊗ Y') ⊗ Y) Z') Z).symm
      (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z) ≪⊗≫
    whiskerLeftIso (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z)
      (whiskerRightIso (tensorRightComp (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') (assocInv X' ((X ⊗ Y') ⊗ Y) Z') Z).symm (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)) ≪⊗≫
    Iso.refl _

/-- The frame shift: the target `xiAssocTgt Y Z' Z (X' ⊗ Bx)` of the associativity square in the frame is the word
`swapsResidueLinkLeftMid` at which `K1` applies its `Ξ`: the front half `swapsResidueFrameShiftFront` before the braidings, the counit of
`a` at `(By, Z, X' ⊗ Bx)`, the tail half `swapsResidueFrameShiftTail` after them. -/
def swapsResidueFrameShift :
    swapsResidueFrameFront X X' Y Y' Z Z' ≫ xiAssocTgt Y Z' Z (X' ⊗ (X ⊗ Y')) ≫
        swapsResidueFrameTail X X' Y Y' Z Z' ≅ swapsResidueLinkLeftMid X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (swapsResidueFrameShiftFront X X' Y Y' Z Z') (assoc (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y')) ≫
        threeBlockSrc (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z ≫
        swapsResidueFrameTail X X' Y Y' Z Z') ≪⊗≫
    whiskerLeftIso (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) (whiskerRightIso (assocCounit (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y'))) (threeBlockSrc (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫
        (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z ≫ swapsResidueFrameTail X X' Y Y' Z Z')) ≪⊗≫
    whiskerLeftIso ((𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫
        threeBlockSrc (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z) (whiskerRightIso (swapsResidueFrameShiftTail X X' Y Y' Z Z') (((assocInv X' (X ⊗ Y') Y ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The left link `K1` is its part before `Ξ` followed by its part from `Ξ` on. -/
theorem swapsResidueLinkLeft_eq_pre_post :
    swapsResidueLinkLeft X X' Y Y' Z Z' =
      swapsResidueLinkLeftPre X X' Y Y' Z Z' ≪≫ swapsResidueLinkLeftPost X X' Y Y' Z Z' := by
  ext
  simp only [swapsResidueLinkLeft, swapsResidueLinkLeftPre, swapsResidueLinkLeftPost, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The right link `K2` is its part before `Ξ` followed by its part from `Ξ` on. -/
theorem swapsResidueLinkRight_eq_pre_post :
    swapsResidueLinkRight X X' Y Y' Z Z' =
      swapsResidueLinkRightPre X X' Y Y' Z Z' ≪≫ swapsResidueLinkRightPost X X' Y Y' Z Z' := by
  ext
  simp only [swapsResidueLinkRight, swapsResidueLinkRightPre, swapsResidueLinkRightPost, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Cattrace.BraidedMonoidalBicategory
