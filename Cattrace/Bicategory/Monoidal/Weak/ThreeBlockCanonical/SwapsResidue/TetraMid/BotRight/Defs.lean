import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotFrame

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the two sides around their cores, and the frame cells of the core transport

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/Defs`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters, frame and cut links as in `SwapsResidue.TetraMidFrame`,
`SwapsResidue.TetraMid.BotFrame`; `D = X' ⊗ Bx`, `V = Bx ⊗ Y`, `g = a_{X',Bx,Y} : D ⊗ Y ⟶ X' ⊗ V`, `f₂ = a_{Z,X',Bx}`.

Region BR compares the route side `(botWord ◁ botR(X,…)) ; K1pre` with the frame side `F ; (front ◁ xiCoreLRRight Y Z' Z D ▷ tail) ; Sh`. Each
side contains one three-object core of brick G″ (`cyclicShiftXiSyllepsisRCore`, `SwapsResidue.TetraRight.CoreR`): the route side at
`(Z, X' ⊗ V, Z')`, the frame side at `(Z, D ⊗ Y, Z')`. This module names

* the words around the cores: `swapsResidueTetraMidBRPreL` (route), `swapsResidueTetraMidBRPreR` (frame) in front, `swapsResidueTetraMidBRPost`
  behind;
* the cells of each side before and after its core: `swapsResidueTetraMidBRRouteFront`, `…RouteBack`, `…FrameFront`, `…FrameBack`;
* the frame cells of the transport of the core along `g` in its second slot (the shape of t2's `SwapsResidue.TetraRight.Frames`): the pre
  cell `swapsResidueTetraMidBRPreIso` (eleven cells; contains `pentRev Bz Bx Y Z'` and the internal cell `π(Z, X', Bx, Y) ⊗ U_{Z'}` of face 2),
  the post cell `swapsResidueTetraMidBRPostIso` (a unit constraint of `⊗`), and the frames `swapsResidueTetraMidBRFrameS`, `…FrameT` at the
  source and at the target of the cores (post cell, the pseudonaturality cells of the core word at `(U_Z, g, U_{Z'})`, pre cell).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- The word in front of the core of the route side: `b_{By,Bz⊗Bx} ⊙ a_{Bz,Bx,By} ⊙ (U_{Bz} ⊗ a•_{Bx,Y,Z'}) ⊙ a•_{Bz,V,Z'} ⊙ (a_{Z,X',V} ⊗ U_{Z'})`. -/
abbrev swapsResidueTetraMidBRPreL : (Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y')) ⟶ (Z ⊗ (X' ⊗ ((X ⊗ Y') ⊗ Y))) ⊗ Z' :=
  braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
      ≫ (assoc Z X' ((X ⊗ Y') ⊗ Y) ⊗ₘ 𝟙 Z')

/-- The word in front of the core of the frame side: `front`, the first four factors of `xiCoreLRSrc Y Z' Z D`, and `a_{Z,D,Y} ⊗ U_{Z'}`. -/
abbrev swapsResidueTetraMidBRPreR : (Y ⊗ Z') ⊗ ((Z ⊗ X') ⊗ (X ⊗ Y')) ⟶ (Z ⊗ ((X' ⊗ (X ⊗ Y')) ⊗ Y)) ⊗ Z' :=
  assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assoc Z' Z (X' ⊗ (X ⊗ Y')))
      ≫ assocInv Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ (assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z')

/-- The word behind the cores: `(φ ⊗ U_{Ez}) ⊙ a_{Ex,Ey,Ez}`. -/
abbrev swapsResidueTetraMidBRPost : (X' ⊗ ((X ⊗ Y') ⊗ Y)) ⊗ (Z' ⊗ Z) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

/-- The route side before its core: the cell of `b` at `(U_{Ez}, φ)`, R0⁻¹ and R1⁻¹ of `Θ_R(V, X', Z, Z')`. -/
def swapsResidueTetraMidBRRouteFront :
    stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅
      swapsResidueTetraMidBRPreL X X' Y Y' Z Z' ≫ (braid (Z ⊗ (X' ⊗ ((X ⊗ Y') ⊗ Y))) Z' ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)))
          ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the cell of `b` at `(U_{Ez}, φ)` (the first factor of `swapBotBlockR X X' Y Y' Z Z'`)
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))
      (whiskerRightIso (braidNat (𝟙 (Z' ⊗ Z)) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y))
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- R0 of `Θ_R(V, X', Z, Z')`, inverse
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z')
      (whiskerRightIso ((cyclicShiftPentR0 ((X ⊗ Y') ⊗ Y) X' Z Z').symm)
        (braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- R1: the cell of `b` at `(a_{Z,X',V}, U_{Z'})`, inverse
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z')
      (whiskerRightIso ((braidNat (assoc Z X' ((X ⊗ Y') ⊗ Y)) (𝟙 Z')).symm)
        (assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)
            ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The route side after its core: R3 and R8 of `Θ_R(V, X', Z, Z')`, then the part `swapsResidueLinkLeftPre` of the left link before its `Ξ`. -/
def swapsResidueTetraMidBRRouteBack :
    swapsResidueTetraMidBRPreL X X' Y Y' Z Z' ≫ (assoc Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ braid Z ((X' ⊗ ((X ⊗ Y') ⊗ Y)) ⊗ Z') ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)
        ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' ≅
      swapsResidueLinkLeftMid X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- R3 of `Θ_R(V, X', Z, Z')`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z'))
      (whiskerRightIso (cyclicShiftPentR3 ((X ⊗ Y') ⊗ Y) X' Z Z')
        (braid Z ((X' ⊗ ((X ⊗ Y') ⊗ Y)) ⊗ Z') ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)
            ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- R8: the cell of `b` at `(U_Z, a•_{X',V,Z'})`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assoc Z X' (((X ⊗ Y') ⊗ Y) ⊗ Z'))
      (whiskerRightIso (braidNat (𝟙 Z) (assocInv X' ((X ⊗ Y') ⊗ Y) Z'))
        (assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
            ≪⊗≫
    -- the part of the left link before its `Ξ`
    swapsResidueLinkLeftPre X X' Y Y' Z Z'

/-- The frame side before its core: the frame iso `F` and the first two cells of `xiCoreLRRight Y Z' Z D` in the frame. -/
def swapsResidueTetraMidBRFrameFront :
    stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅
      swapsResidueTetraMidBRPreR X X' Y Y' Z Z' ≫ (braid (Z ⊗ ((X' ⊗ (X ⊗ Y')) ⊗ Y)) Z' ≫ assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y))
          ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the frame iso `F`
    swapsResidueTetraMidBotFrame X X' Y Y' Z Z' ≪⊗≫
    -- `pentagonCell Z' Z D Y` (the first cell of `xiCoreLRRight Y Z' Z D`)
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assoc Z' Z (X' ⊗ (X ⊗ Y')))
        ≫ assocInv Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z')
      (whiskerRightIso (pentagonCell Z' Z (X' ⊗ (X ⊗ Y')) Y)
        (braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)
            ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the cell of `b` at `(a_{Z,D,Y}, U_{Z'})`, inverse (the second cell of `xiCoreLRRight`)
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assoc Z' Z (X' ⊗ (X ⊗ Y')))
        ≫ assocInv Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z')
      (whiskerRightIso ((braidNat (assoc Z (X' ⊗ (X ⊗ Y')) Y) (𝟙 Z')).symm)
        (assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y
            ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The frame side after its core: the last three cells of `xiCoreLRRight Y Z' Z D` in the frame, then the frame shift. -/
def swapsResidueTetraMidBRFrameBack :
    swapsResidueTetraMidBRPreR X X' Y Y' Z Z' ≫ (assoc Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' ≫ braid Z (((X' ⊗ (X ⊗ Y')) ⊗ Y) ⊗ Z') ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z)
        ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' ≅
      swapsResidueLinkLeftMid X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- `pentVar₂ Z D Y Z'⁻¹` (the fourth cell of `xiCoreLRRight`)
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assoc Z' Z (X' ⊗ (X ⊗ Y')))
        ≫ assocInv Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))))
      (whiskerRightIso ((pentVar₂ Z (X' ⊗ (X ⊗ Y')) Y Z').symm)
        (braid Z (((X' ⊗ (X ⊗ Y')) ⊗ Y) ⊗ Z') ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y
            ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the cell of `b` at `(U_Z, a•_{D,Y,Z'})` (the fifth cell of `xiCoreLRRight`)
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assoc Z' Z (X' ⊗ (X ⊗ Y')))
        ≫ assocInv Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z'))
      (whiskerRightIso (braidNat (𝟙 Z) (assocInv (X' ⊗ (X ⊗ Y')) Y Z'))
        (assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- `pentagonCell Y Z' Z D⁻¹` (the last cell of `xiCoreLRRight`)
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))) ≫ (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ (X ⊗ Y'))))
      (whiskerRightIso ((pentagonCell Y Z' Z (X' ⊗ (X ⊗ Y'))).symm)
        (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assoc Z (X' ⊗ (X ⊗ Y')) (Y ⊗ Z') ≫ braid Z ((X' ⊗ (X ⊗ Y')) ⊗ (Y ⊗ Z')) ≫ (assocInv (X' ⊗ (X ⊗ Y')) Y Z' ⊗ₘ 𝟙 Z)
            ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)
            ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the frame shift
    swapsResidueFrameShift X X' Y Y' Z Z'

/-- The pre cell of the core transport: the frame prefix followed by `(U_Z ⊗ g) ⊗ U_{Z'}` is the route prefix. Eleven cells: two zigzags and
a naturality square of `a•` in front of the first braiding, the cell of `b` at `(U_{By}, a_{Z,X',Bx})`, a naturality square of `a•`,
`π(Z, X', Bx, Y) ⊗ U_{Z'}` (`tensorRightIso₃₂`), a unit of `a`, `pentRev Bz Bx Y Z'⁻¹`, a whiskered counit of `a`. -/
def swapsResidueTetraMidBRPreIso :
    swapsResidueTetraMidBRPreR X X' Y Y' Z Z' ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z') ≅ swapsResidueTetraMidBRPreL X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the whiskered counit of `a` at `(Z', Z, D)` under `U_Y ⊗ −`
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))))
      (whiskerRightIso ((whiskerLeftEquivUnit Y (assocCounit Z' Z (X' ⊗ (X ⊗ Y'))).symm).symm)
        (assocInv Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ (assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z')
            ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z'))) ≪⊗≫
    -- the naturality of `a•` at `(U_Y, U_{Z'}, a_{Z,X',Bx})`
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso (assocInvNat (𝟙 Y) (𝟙 Z') (assoc Z X' (X ⊗ Y')))
        (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ (assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z') ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z')))
            ≪⊗≫
    -- the inverse unit of `a` at `(Y, Z', Bz ⊗ Bx)`
    whiskerRightIso ((assocUnit Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y'))).symm)
        (((𝟙 Y ⊗ₘ 𝟙 Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ (assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z')
            ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z')) ≪⊗≫
    -- unit constraint of ⊗
    whiskerRightIso (tensorIdLeft Y Z' (assoc Z X' (X ⊗ Y')))
        (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ (assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z') ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z'))
            ≪⊗≫
    -- the cell of `b` at `(U_{By}, a_{Z,X',Bx})`
    whiskerRightIso (braidNat (𝟙 (Y ⊗ Z')) (assoc Z X' (X ⊗ Y')))
        (assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ (assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z') ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z')) ≪⊗≫
    -- unit constraint of ⊗, inverse
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso ((tensorIdRight (assoc Z X' (X ⊗ Y')) Y Z').symm)
        (assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ (assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z') ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z'))) ≪⊗≫
    -- the naturality of `a•` at `(a_{Z,X',Bx}, U_Y, U_{Z'})`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso (assocInvNat (assoc Z X' (X ⊗ Y')) (𝟙 Y) (𝟙 Z'))
        ((assoc Z (X' ⊗ (X ⊗ Y')) Y ⊗ₘ 𝟙 Z') ≫ ((𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) ⊗ₘ 𝟙 Z'))) ≪⊗≫
    -- `π(Z, X', Bx, Y) ⊗ U_{Z'}` (the internal cell of face 2, `g1`)
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assocInv ((Z ⊗ X') ⊗ (X ⊗ Y')) Y Z')
      (tensorRightIso₃₂ (pentagonator Z X' (X ⊗ Y') Y) Z') ≪⊗≫
    -- the unit of `a` at `(Bz, Bx, By)`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso (assocUnit (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z'))
        (assocInv ((Z ⊗ X') ⊗ (X ⊗ Y')) Y Z' ≫ (assoc (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z') ≫ (assoc Z X' ((X ⊗ Y') ⊗ Y) ⊗ₘ 𝟙 Z'))) ≪⊗≫
    -- `pentRev Bz Bx Y Z'⁻¹` (face 2's `g4`)
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z'))
      (whiskerRightIso ((pentRev (Z ⊗ X') (X ⊗ Y') Y Z').symm)
        ((assoc (Z ⊗ X') (X ⊗ Y') Y ⊗ₘ 𝟙 Z') ≫ (assoc Z X' ((X ⊗ Y') ⊗ Y) ⊗ₘ 𝟙 Z'))) ≪⊗≫
    -- the whiskered counit of `a` at `(Bz, Bx, Y)` under `− ⊗ U_{Z'}`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z')
      (whiskerRightIso ((whiskerRightEquivUnit (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm Z').symm)
        ((assoc Z X' ((X ⊗ Y') ⊗ Y) ⊗ₘ 𝟙 Z'))) ≪⊗≫
    Iso.refl _

/-- The post cell of the core transport: the unit constraint `g ⊗ (U_{Z'} ⊗ U_Z) ≅ g ⊗ U_{Ez}` in front of the common post word. -/
def swapsResidueTetraMidBRPostIso :
    (assoc X' (X ⊗ Y') Y ⊗ₘ (𝟙 Z' ⊗ₘ 𝟙 Z)) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' ≅ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' :=
  whiskerRightIso (tensorIdRight (assoc X' (X ⊗ Y') Y) Z' Z) (swapsResidueTetraMidBRPost X X' Y Y' Z Z')

/-- The frame at the source of the cores: the post cell (inverse), the pseudonaturality cells of `b_{Z⊗·,Z'} ⊙ a•_{Z',Z,·} ⊙ b_{Z'⊗Z,·}` at `g`
(inverse), the pre cell. -/
def swapsResidueTetraMidBRFrameS :
    swapsResidueTetraMidBRPreR X X' Y Y' Z Z' ≫ (braid (Z ⊗ ((X' ⊗ (X ⊗ Y')) ⊗ Y)) Z' ≫ assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y))
        ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' ≅
      swapsResidueTetraMidBRPreL X X' Y Y' Z Z' ≫ (braid (Z ⊗ (X' ⊗ ((X ⊗ Y') ⊗ Y))) Z' ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)))
          ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the post cell, inverse
    whiskerLeftIso (swapsResidueTetraMidBRPreR X X' Y Y' Z Z' ≫ braid (Z ⊗ ((X' ⊗ (X ⊗ Y')) ⊗ Y)) Z' ≫ assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y)
        ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y))
      (swapsResidueTetraMidBRPostIso X X' Y Y' Z Z').symm ≪⊗≫
    -- the naturality cells of the source word of the core, inverse
    whiskerLeftIso (swapsResidueTetraMidBRPreR X X' Y Y' Z Z')
      (whiskerRightIso (compNat (braidNat (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y) (𝟙 Z')) (compNat (assocInvNat (𝟙 Z') (𝟙 Z) (assoc X' (X ⊗ Y') Y)) (braidNat (𝟙 Z' ⊗ₘ 𝟙 Z) (assoc X' (X ⊗ Y') Y)))).symm
        (swapsResidueTetraMidBRPost X X' Y Y' Z Z')) ≪⊗≫
    -- the pre cell
    whiskerRightIso (swapsResidueTetraMidBRPreIso X X' Y Y' Z Z')
      (braid (Z ⊗ (X' ⊗ ((X ⊗ Y') ⊗ Y))) Z' ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z')
          ≪⊗≫
    Iso.refl _

/-- The frame at the target of the cores: the post cell (inverse), the pseudonaturality cells of `a_{Z,·,Z'} ⊙ b_{Z,·⊗Z'} ⊙ a_{·,Z',Z}` at `g`
(inverse), the pre cell. -/
def swapsResidueTetraMidBRFrameT :
    swapsResidueTetraMidBRPreR X X' Y Y' Z Z' ≫ (assoc Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' ≫ braid Z (((X' ⊗ (X ⊗ Y')) ⊗ Y) ⊗ Z') ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z)
        ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' ≅
      swapsResidueTetraMidBRPreL X X' Y Y' Z Z' ≫ (assoc Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ braid Z ((X' ⊗ ((X ⊗ Y') ⊗ Y)) ⊗ Z') ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)
          ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the post cell, inverse
    whiskerLeftIso (swapsResidueTetraMidBRPreR X X' Y Y' Z Z' ≫ assoc Z ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' ≫ braid Z (((X' ⊗ (X ⊗ Y')) ⊗ Y) ⊗ Z')
        ≫ assoc ((X' ⊗ (X ⊗ Y')) ⊗ Y) Z' Z)
      (swapsResidueTetraMidBRPostIso X X' Y Y' Z Z').symm ≪⊗≫
    -- the naturality cells of the target word of the core, inverse
    whiskerLeftIso (swapsResidueTetraMidBRPreR X X' Y Y' Z Z')
      (whiskerRightIso (compNat (assocNat (𝟙 Z) (assoc X' (X ⊗ Y') Y) (𝟙 Z')) (compNat (braidNat (𝟙 Z) (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 Z')) (assocNat (assoc X' (X ⊗ Y') Y) (𝟙 Z') (𝟙 Z)))).symm
        (swapsResidueTetraMidBRPost X X' Y Y' Z Z')) ≪⊗≫
    -- the pre cell
    whiskerRightIso (swapsResidueTetraMidBRPreIso X X' Y Y' Z Z')
      (assoc Z (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ braid Z ((X' ⊗ ((X ⊗ Y') ⊗ Y)) ⊗ Z') ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ swapsResidueTetraMidBRPost X X' Y Y' Z Z')
          ≪⊗≫
    Iso.refl _

end Cattrace.BraidedMonoidalBicategory
