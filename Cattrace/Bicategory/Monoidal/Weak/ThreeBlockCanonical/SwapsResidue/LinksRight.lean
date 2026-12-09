import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.Links

/-!
# The residue (Σ): the right link `K2` between the Mid words

DAG node `lem_three_block_swaps_residue_halves`, definitions (region S2 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3, §8, §9, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

Letters as in `SwapsResidue.Halves`, `SwapsResidue.Links`: `Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `Bz = Z ⊗ X'`, `V = Bx ⊗ Y`, `W = By ⊗ Z`,
`U = Bz ⊗ X`, `Ex`, `Ey`, `Ez`; `φ = a•_{X',Bx,Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙ a_{Ex,Y',Y}`, `ψ = a•_{Z',Bz,X} ⊙ (a•_{Z',Z,X'} ⊗ U_X) ⊙ a_{Ez,X',X}`.
In the rotation reading the Mid word `swapsResidueMidBot Z Z' X X' Y Y'` of the second bottom swap is the rotation of the cyclic word
`Y Z' Z X' X Y'` by its first strand `Y`, the swap word `stbs_botWord Ex Ey Ez = b_{Ez,Ex⊗Ey} ⊙ a` the rotation by `Ez = Z' ⊗ Z`, and
`swapsResidueMidTop X X' Y Y' Z Z'` the rotation by `W = (Y ⊗ Z') ⊗ Z`. The link

  `K2 = swapsResidueLinkRight : swapsResidueMidBot Z Z' X X' Y Y' ≫ stbs_botWord Ex Ey Ez ≅ swapsResidueMidTop X X' Y Y' Z Z'`

composes the two rotations into one: it is `Ξ_{X'⊗Bx,Y,Ez} = threeBlockXiIso (X' ⊗ Bx) Y Ez` between the cells the bracketings force. Its
associator cells are chosen among the cells the middle tetrahedron T3 (`lem_three_block_swaps_residue_tetra_mid`) already contains, so that
they cancel there against their inverses: the landed cell `rebracketPostA ≪≫ rebracketPostB` at `(Z', Z, X', X, Y', Y)` (the one inside
`cyclicShiftThreeFirstIso Z Z' X X' Y Y'`, a factor of `swapBotBlockL Z Z' X X' Y Y'`), the pseudonaturality cell of `b` at `(U_{Ez}, φ)`
(the first factor of `swapBotBlockR X X' Y Y' Z Z'`), and the tail `swapsResidueLinkLeftTail` of the left link. The three cells that
remain are associator cells on five letters, defined here: `swapsResidueLinkRightMid`, `swapsResidueLinkRightFront`,
`swapsResidueLinkRightTailShift`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- The middle cell of the right link: between the two braidings of `Ξ_{X'⊗Bx,Y,Ez}` the word
`a_{Z',Bz⊗Bx,Y} ⊙ (U_Z' ⊗ a_{Bz,Bx,Y}) ⊙ a•_{Z',Bz,V} ⊙ (a•_{Z',Z,X'} ⊗ U_V) ⊙ a_{Ez,X',V}` (what `rebracketPostA ≪≫ rebracketPostB` at
`(Z', Z, X', X, Y', Y)` leaves there) is `((U_Z' ⊗ a_{Z,X',Bx}) ⊗ U_Y) ⊙ (a•_{Z',Z,X'⊗Bx} ⊗ U_Y) ⊙ a_{Ez,X'⊗Bx,Y} ⊙ (U_{Ez} ⊗ a_{X',Bx,Y})`: the
first two factors go back across `b_{Y,·}`, the last forward across `b_{Ez,·}`. Five letters `Z', Z, X', Bx, Y`: `pentVar₁ Z' Bz Bx Y⁻¹`,
the naturality of `a` at `(a•_{Z',Z,X'}, U_{Bx}, U_Y)` with `tensorIdRight`, `pentagonator Ez X' Bx Y⁻¹`, and `pentagonCell Z' Z X' Bx`
under `− ⊗ U_Y` (`tensorRightComp`, `tensorRightIso₁₁`). -/
def swapsResidueLinkRightMid :
    assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y) ≫ assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫
        (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y) ≅
      ((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫
          (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentVar₁ Z' (Z ⊗ X') (X ⊗ Y') Y).symm ((assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)) ≪⊗≫
    whiskerLeftIso ((assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ (Z ⊗ X')) (X ⊗ Y') Y)
      (whiskerRightIso (tensorIdRight (assocInv Z' Z X') (X ⊗ Y') Y).symm (assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))) ≪⊗≫
    whiskerLeftIso (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y)
      (whiskerRightIso (assocNat (assocInv Z' Z X') (𝟙 (X ⊗ Y')) (𝟙 Y)).symm (assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))) ≪⊗≫
    whiskerLeftIso ((assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y) ≫ ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ⊗ₘ 𝟙 Y))
      (pentagonator (Z' ⊗ Z) X' (X ⊗ Y') Y).symm ≪⊗≫
    whiskerLeftIso (assocInv Z' (Z ⊗ X') (X ⊗ Y') ⊗ₘ 𝟙 Y)
      (whiskerRightIso (tensorRightComp (assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) (assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y) (assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫
          (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y))) ≪⊗≫
    whiskerRightIso
      (tensorRightComp (assocInv Z' (Z ⊗ X') (X ⊗ Y')) ((assocInv Z' Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc (Z' ⊗ Z) X' (X ⊗ Y')) Y)
      (assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y)) ≪⊗≫
    whiskerRightIso (tensorRightIso₁₁ (pentagonCell Z' Z X' (X ⊗ Y')) Y) (assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫
        (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y)) ≪⊗≫
    whiskerRightIso (tensorRightComp (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) (assocInv Z' Z (X' ⊗ (X ⊗ Y'))) Y).symm (assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫
        (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y)) ≪⊗≫
    Iso.refl _

/-- The front cell of the right link: the associators in front of the braiding `b_{W,X'⊗Bx}` — after `Ξ_{X'⊗Bx,Y,Ez}` they are
`a_{Y,Z',Bz⊗Bx} ⊙ (U_Y ⊗ (U_Z' ⊗ a_{Z,X',Bx})) ⊙ (U_Y ⊗ a•_{Z',Z,X'⊗Bx}) ⊙ a•_{Y,Ez,X'⊗Bx} ⊙ (a•_{Y,Z',Z} ⊗ U)`, in `swapsResidueMidTop` they are
`a•_{By,Bz,Bx} ⊙ (a•_{By,Z,X'} ⊗ U_{Bx}) ⊙ a_{W,X',Bx}`. Five letters `Y, Z', Z, X', Bx`: the naturality of `a` at
`(U_Y, U_Z', a_{Z,X',Bx})` with `tensorIdLeft`, `pentRev Y Z' Z (X' ⊗ Bx)`, the inverse unit of `a` at `(Y, Z', Z ⊗ (X' ⊗ Bx))`, and
`pentagonCell By Z X' Bx⁻¹` (the cell of the left link `swapsResidueLinkLeft`). -/
def swapsResidueLinkRightFront :
    assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫
        assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ (assocInv Y Z' Z ⊗ₘ 𝟙 (X' ⊗ (X ⊗ Y'))) ≅
      assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' (X ⊗ Y') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 Y) (𝟙 Z') (assoc Z X' (X ⊗ Y'))).symm
      ((𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫ (assocInv Y Z' Z ⊗ₘ 𝟙 (X' ⊗ (X ⊗ Y')))) ≪⊗≫
    whiskerRightIso (tensorIdLeft Y Z' (assoc Z X' (X ⊗ Y')))
      (assoc Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ assocInv Y (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) ≫
          (assocInv Y Z' Z ⊗ₘ 𝟙 (X' ⊗ (X ⊗ Y')))) ≪⊗≫
    whiskerLeftIso ((𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ assoc Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y')))) (pentRev Y Z' Z (X' ⊗ (X ⊗ Y'))) ≪⊗≫
    whiskerLeftIso (𝟙 (Y ⊗ Z') ⊗ₘ assoc Z X' (X ⊗ Y'))
      (whiskerRightIso (assocUnit Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y')))).symm (assocInv (Y ⊗ Z') Z (X' ⊗ (X ⊗ Y')))) ≪⊗≫
    (pentagonCell (Y ⊗ Z') Z X' (X ⊗ Y')).symm ≪⊗≫
    Iso.refl _

/-- The tail shift of the right link: after `Ξ_{X'⊗Bx,Y,Ez}` the closing word begins
`(U ⊗ a_{Y,Z',Z}) ⊙ a•_{X'⊗Bx,Y,Ez} ⊙ (a_{X',Bx,Y} ⊗ U_{Ez})`; this is the beginning
`a•_{X'⊗Bx,By,Z} ⊙ (a_{X',Bx,By} ⊗ U_Z) ⊙ ((U_X' ⊗ a•_{Bx,Y,Z'}) ⊗ U_Z) ⊙ (a•_{X',V,Z'} ⊗ U_Z) ⊙ a_{X'⊗V,Z',Z}` of the closing word that
`swapsResidueLinkLeftTail` takes to the closing word of `swapsResidueMidTop`. Five letters `X', Bx, Y, Z', Z`:
`pentagonCell (X' ⊗ Bx) Y Z' Z⁻¹`, the naturality of `a` at `(a_{X',Bx,Y}, U_Z', U_Z)` with `tensorIdRight`, and `pentVar₂ X' Bx Y Z'⁻¹` with a
unit of `a`, under `− ⊗ U_Z` (`tensorRightComp`, `tensorRightIso₁₁`). -/
def swapsResidueLinkRightTailShift :
    (𝟙 (X' ⊗ (X ⊗ Y')) ⊗ₘ assoc Y Z' Z) ≫ assocInv (X' ⊗ (X ⊗ Y')) Y (Z' ⊗ Z) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≅
      assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z) ≫ ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ⊗ₘ 𝟙 Z) ≫
          (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonCell (X' ⊗ (X ⊗ Y')) Y Z' Z).symm (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z) ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z)
      (tensorIdRight (assoc X' (X ⊗ Y') Y) Z' Z).symm ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z))
      (assocNat (assoc X' (X ⊗ Y') Y) (𝟙 Z') (𝟙 Z)).symm ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z)
      (whiskerRightIso (tensorRightComp (assocInv (X' ⊗ (X ⊗ Y')) Y Z') (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 Z') Z) (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)) ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z)
      (whiskerRightIso
        (tensorRightIso₁₁
          (Iso.refl (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 Z')) ≪⊗≫
          whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 Z')) (assocUnit X' ((X ⊗ Y') ⊗ Y) Z') ≪⊗≫
          whiskerRightIso (pentVar₂ X' (X ⊗ Y') Y Z').symm (assocInv X' ((X ⊗ Y') ⊗ Y) Z') ≪⊗≫
          Iso.refl (assoc X' (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv X' ((X ⊗ Y') ⊗ Y) Z')) Z)
        (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)) ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z)
      (whiskerRightIso
        (tensorRightComp (assoc X' (X ⊗ Y') (Y ⊗ Z')) ((𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv X' ((X ⊗ Y') ⊗ Y) Z') Z).symm
        (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)) ≪⊗≫
    whiskerLeftIso (assocInv (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') Z ≫ (assoc X' (X ⊗ Y') (Y ⊗ Z') ⊗ₘ 𝟙 Z))
      (whiskerRightIso (tensorRightComp (𝟙 X' ⊗ₘ assocInv (X ⊗ Y') Y Z') (assocInv X' ((X ⊗ Y') ⊗ Y) Z') Z).symm (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)) ≪⊗≫
    Iso.refl _

/-- **The right link `K2`**: the rotation by `Y` followed by the rotation by `Ez = Z' ⊗ Z` is the rotation by `W = (Y ⊗ Z') ⊗ Z` — the
three-block cell `Ξ_{X'⊗Bx,Y,Ez} = threeBlockXiIso (X' ⊗ Bx) Y Ez` between the Mid word of the second bottom swap followed by the swap word
`b_{Ez,Ex⊗Ey} ⊙ a` and the Mid word of the top swap. The factors, in order: `tensorIdLeft⁻¹`, the naturality of `a` at
`(U_Y, U_Z', a•_{Bz,X,Y'})` and the pseudonaturality cell of `b` at `(U_Y, U_Z' ⊗ a•_{Bz,X,Y'})`, bringing the first braiding to
`b_{Y,Z'⊗(Bz⊗Bx)}`; a unit of `a`, the naturality of `a•` at `(U_Z', a•_{Bz,X,Y'}, U_Y)`, a whiskered unit of `a` and `tensorLeftComp`, bringing
the closing word of the first-block form of `P[2]` (with `ψ`) to the source of the landed cell `rebracketPostA ≪≫ rebracketPostB` at
`(Z', Z, X', X, Y', Y)`; that cell; the pseudonaturality cell of `b` at `(U_{Ez}, φ)` (the first factor of `swapBotBlockR X X' Y Y' Z Z'`);
the middle cell `swapsResidueLinkRightMid`; the pseudonaturality cells of `b` at `(U_{Ez}, a_{X',Bx,Y})`, `(U_Y, U_Z' ⊗ a_{Z,X',Bx})` (inverse),
`(U_Y, a•_{Z',Z,X'⊗Bx})` (inverse); `Ξ_{X'⊗Bx,Y,Ez}`; a whiskered unit of `a` and the pseudonaturality cell of `b` at `(a•_{Y,Z',Z}, U)` (inverse),
bringing the braiding to `b_{W,X'⊗Bx}`; the front cell `swapsResidueLinkRightFront`; the tail shift `swapsResidueLinkRightTailShift`; the tail
`swapsResidueLinkLeftTail` of the left link. With `(A, B, C, D) = (Y, Z', Z, X' ⊗ Bx)` this `Ξ` is `Ξ_{D,A,B⊗C}`, the first factor of the upper
route `xiAssocTop` of `lem_three_block_xi_associativity`, the pseudonaturality cell at `(a•_{Y,Z',Z}, U)` is that route's, and the left link
is its `Ξ_{D,A⊗B,C}`. -/
def swapsResidueLinkRight :
    swapsResidueMidBot Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅ swapsResidueMidTop X X' Y Y' Z Z' :=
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

end Cattrace.BraidedMonoidalBicategory
