import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.Halves

/-!
# The residue (Σ): the left link `K1` between the Mid words

DAG node `lem_three_block_swaps_residue_halves`, definitions (region S2 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3–§4, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

Letters as in `SwapsResidue.Halves`: `Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `Bz = Z ⊗ X'`, `V = Bx ⊗ Y`, `W = By ⊗ Z`, `Ex`, `Ey`, `Ez`.
In the rotation reading the Mid word of the bottom swap `swapsResidueMidBot X X' Y Y' Z Z'` is the rotation of the cyclic word
`Z X' X Y' Y Z'` by its first strand `Z`, the swap word `stbs_botWord Bz Bx By = b_{By,Bz⊗Bx} ⊙ a` the rotation of `Y Z' Z X' X Y'` by its
first block `By`, and the Mid word of the top swap `swapsResidueMidTop X X' Y Y' Z Z'` the rotation by `W = By ⊗ Z`. The link

  `K1 = swapsResidueLinkLeft : stbs_botWord Bz Bx By ≫ swapsResidueMidBot X X' Y Y' Z Z' ≅ swapsResidueMidTop X X' Y Y' Z Z'`

composes the two rotations into one: it is the three-block cell `Ξ_{X'⊗Bx,By,Z} = threeBlockXiIso (X' ⊗ Bx) By Z` between the cells the
bracketings force — before it `tensorIdLeft`, the naturality of `a` at `(U_Z, U_X', a•_{Bx,Y,Z'})`, the pentagonator at `(Z, X', Bx, By)`
and the pseudonaturality cells of `b` at `(U_{By}, a_{Z,X',Bx})`, `(U_Z, U_X' ⊗ a•_{Bx,Y,Z'})`, `(U_Z, a_{X',Bx,By})`; after it
`pentagonCell By Z X' Bx` and the tail cell `swapsResidueLinkLeftTail`, which carries the closing word of the first-block form of the shift
(with `φ`) to the closing word of the second-block form (with `rebr`) through the landed cell
`rebracketPostA ≪≫ rebracketPostB` of `cyclicShiftThreeFirstIso X X' Y Y' Z Z'`. With `(A, B, C, D) = (By, Z, X', Bx)` the four pentagon
cells around `Ξ_{C⊗D,A,B}` in the lower route `xiAssocBot` of the associativity of `Ξ` (`lem_three_block_xi_associativity`) are
`pentagonator B C D A`, `pentVar₂ C D A B`, `pentagonCell A B C D` — the three used here — and `pentRev D A B C`, the one inside
`rebracketPre` of the same First-iso: the left tetrahedron T1 (`lem_three_block_swaps_residue_tetra_left`) needs no further pentagon
identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- The tail of the left link: the closing word that `Ξ_{X'⊗Bx,By,Z}` leaves after the braiding `b_{W,X'⊗Bx}` — `a•_{X'⊗Bx,By,Z}`, then
`a_{X',Bx,By} ⊗ U_Z`, `(U_X' ⊗ a•_{Bx,Y,Z'}) ⊗ U_Z` and the closing word of the first-block form (`a•_{X',V,Z'} ⊗ U_Z`, `a`, `φ ⊗ U_{Ez}`,
`a_{Ex,Ey,Ez}`) — is the closing word of `swapsResidueMidTop` (`a•_{X',X,Y'} ⊗ U_W`, `a_{Ex,Y',W}`, `U_{Ex} ⊗ rebr`): the unit of `a` at
`(X', Bx ⊗ By, Z)`, `pentVar₂ X' Bx By Z⁻¹`, the naturality of `a•` at `(U_X', a•_{Bx,Y,Z'}, U_Z)`, `tensorLeftComp`, the landed cell
`rebracketPostA ≪≫ rebracketPostB` at `(X', X, Y', Y, Z', Z)`, and the inverse unit of `a` at `(X', Bx, W)`. -/
def swapsResidueLinkLeftTail :
    assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z) ≫ ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫
        (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
        assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅
      (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫
          (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z))
      (whiskerRightIso (assocUnit X' ((X ⊗ Y') ⊗ (Y ⊗ Z')) Z) (((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫
          (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫
          (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso (pentVar₂ X' (X ⊗ Y') (Y ⊗ Z') Z).symm
      (assocInv X' ((X ⊗ Y') ⊗ (Y ⊗ Z')) Z ≫ ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
          assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assoc X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') (Y ⊗ Z') Z))
      (whiskerRightIso (assocInvNat (𝟙 X') (assocInv (X ⊗ Y') Y Z') (𝟙 Z)).symm ((assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
          assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
          assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z))
      (whiskerRightIso (tensorLeftComp X' (assocInv (X ⊗ Y') (Y ⊗ Z') Z) (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 Z))
        (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
            ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
            assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assoc X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z))
      (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z) ≪⊗≫
    whiskerRightIso (assocUnit X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z)).symm
      ((assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫
          (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))) ≪⊗≫
    Iso.refl _

/-- **The left link `K1`** (DAG node `lem_three_block_swaps_residue_halves`): the rotation by `By` followed by the rotation by `Z` is the
rotation by `W = By ⊗ Z` — the three-block cell `Ξ_{X'⊗Bx,By,Z}` between the Mid word of the bottom swap after the swap word
`b_{By,Bz⊗Bx} ⊙ a` and the Mid word of the top swap. The factors, in order: `tensorIdLeft Z X' (a•_{Bx,Y,Z'})⁻¹`; the naturality of `a` at
`(U_Z, U_X', a•_{Bx,Y,Z'})`; `pentagonator Z X' Bx By⁻¹`; the pseudonaturality cell of `b` at `(U_{By}, a_{Z,X',Bx})` (inverse), bringing the
first braiding to `b_{By,Z⊗(X'⊗Bx)}`; those at `(U_Z, U_X' ⊗ a•_{Bx,Y,Z'})` and at `(U_Z, a_{X',Bx,By})`, bringing the second braiding to
`b_{Z,(X'⊗Bx)⊗By}`; `Ξ_{X'⊗Bx,By,Z}`; `pentagonCell By Z X' Bx⁻¹`; the tail cell `swapsResidueLinkLeftTail`. -/
def swapsResidueLinkLeft :
    stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ swapsResidueMidBot X X' Y Y' Z Z' ≅ swapsResidueMidTop X X' Y Y' Z Z' :=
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

end Cattrace.BraidedMonoidalBicategory
