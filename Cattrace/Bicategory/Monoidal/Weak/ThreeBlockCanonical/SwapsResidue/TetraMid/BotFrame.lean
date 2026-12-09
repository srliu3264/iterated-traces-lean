import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMidFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRDefs

/-!
# The residue (Σ), middle tetrahedron T3, region BOT: the frame iso and the head of the left route

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT, part `TetraMid/BotFrame`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §11, §12. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111). Letters, frame and cut links as in `SwapsResidue.TetraMidFrame`; `D = X' ⊗ Bx`;
`(A, B, C, D) = (Y, Z', Z, X' ⊗ Bx)` for the four-letter routes of `SwapsResidue.TetraMid.XiCoreLRDefs`.

* `xiCoreLRLeftHead A B C D : xiCoreLRSrc A B C D ≅ xiAssocSrc A B C D` — the first three cells of `xiCoreLRLeft` (the core of brick G at
  `(A, B, C ⊗ D)`, the cell of `b` at `(U_A, a_{B,C,D})`, a whiskered zigzag); `xiCoreLRLeft_eq_head`: the left route is this head followed by
  `xiAssocBot`.
* `swapsResidueTetraMidBotFrame : w_S ≅ front ⊙ xiCoreLRSrc Y Z' Z D ⊙ tail` — the frame iso `F` of region BOT, from the source word
  `w_S = botWord(Bz,Bx,By) ⊙ P[2] ⊙ botWord(Ex,Ey,Ez)` of the middle tetrahedron to the source of the two four-letter routes in the frame of
  the associativity square. Eighteen cells, in four windows: behind the last braiding (`b_{(U_Ez,φ)}`); between the braidings of `Z'` and of
  `Ez` (strands `Z' Z X' Bx Y`: two zigzags of `a`, the landed middle cell `swapsResidueLinkRightMid`, `b_{(U_Ez,a_{X',Bx,Y})}`, a naturality
  square of `a•`, and the cell of `b` that carries `a•_{Bz,Bx,Y} ⊙ (a_{Z,X',Bx} ⊗ U_Y)` back across the braiding of `Z'`); between the braidings of
  `By` and of `Z'` (strands `Z X' Bx Y Z'`: `pentRev Bz Bx Y Z'`, a zigzag, a naturality square); in front of the first braiding
  (`b_{(U_By,a_{Z,X',Bx})}`, a naturality square, two zigzags). Its pentagon cells are those of the LEFT side of region BOT
  (`swapsResidueLinkRightMid`, the `pentRev` of `rebracketPre Bz X Y' Y Z'`): region BL (`TetraMid/BotLeft`) is free of the associahedron and
  region BR (`TetraMid/BotRight`) carries both faces (`tetraMid_face_1`, `tetraMid_face_2`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Head

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (A B₁ C D : B)

/-- The head of the left route `xiCoreLRLeft`: the core `cyclicShiftXiSyllepsisLCore A B (C ⊗ D)` of brick G, the pseudonaturality cell of `b`
at `(U_A, a_{B,C,D})`, the inverse of the whiskered unit of `a` at `(B, C, D)`; it ends at the source `xiAssocSrc A B C D` of the associativity
square of `Ξ`. -/
def xiCoreLRLeftHead : xiCoreLRSrc A B₁ C D ≅ xiAssocSrc A B₁ C D :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ assoc B₁ C D)
      (whiskerRightIso (cyclicShiftXiSyllepsisLCore A B₁ (C ⊗ D))
        ((assocInv B₁ C D ⊗ₘ 𝟙 A) ≫ assoc (B₁ ⊗ C) D A ≫ braid (B₁ ⊗ C) (D ⊗ A))) ≪⊗≫
    whiskerRightIso (braidNat (𝟙 A) (assoc B₁ C D))
      ((assocInv B₁ C D ⊗ₘ 𝟙 A) ≫ assoc (B₁ ⊗ C) D A ≫ braid (B₁ ⊗ C) (D ⊗ A)) ≪⊗≫
    whiskerLeftIso (braid A ((B₁ ⊗ C) ⊗ D))
      (whiskerRightIso (whiskerRightEquivUnit (assocUnit B₁ C D) A).symm (assoc (B₁ ⊗ C) D A ≫ braid (B₁ ⊗ C) (D ⊗ A))) ≪⊗≫
    Iso.refl _

/-- The left route is its head followed by the lower route of the associativity square of `Ξ` (by definition; associators and unitors
of `B` only). -/
theorem xiCoreLRLeft_eq_head : xiCoreLRLeft A B₁ C D = xiCoreLRLeftHead A B₁ C D ≪≫ xiAssocBot A B₁ C D := by
  ext
  simp only [xiCoreLRLeft, xiCoreLRLeftHead, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end Head

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- **The frame iso `F` of region BOT**: from the source word of the middle tetrahedron to
`front ⊙ xiCoreLRSrc Y Z' Z D ⊙ tail`, the source of the two four-letter routes in the frame of the associativity square of `Ξ` at
`(Y, Z', Z, X' ⊗ Bx)`. The eighteen factors, in order: see the comments (and the module docstring for the four windows). -/
def swapsResidueTetraMidBotFrame :
    stbs_botWord (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅
      swapsResidueFrameFront X X' Y Y' Z Z' ≫ xiCoreLRSrc Y Z' Z (X' ⊗ (X ⊗ Y')) ≫ swapsResidueFrameTail X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- the cell of `b` at `(U_{Ez}, φ)` (the first factor of `swapBotBlockR X X' Y Y' Z Z'`)
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))
      (whiskerRightIso (braidNat (𝟙 (Z' ⊗ Z)) (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y))
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the whiskered inverse counit of `a` at `(Bz, Bx, Y)` under `U_{Z'} ⊗ −`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z')
      (whiskerRightIso (whiskerLeftEquivUnit Z' (assocCounit (Z ⊗ X') (X ⊗ Y') Y).symm)
        (assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y) ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y))
            ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
            ≪⊗≫
    -- the inverse counit of `a` at `(Z', Bz ⊗ Bx, Y)`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y))
      (whiskerRightIso ((assocCounit Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y).symm)
        ((𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y) ≫ assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y)
            ≫ braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the middle cell of the right link (five letters `Z', Z, X', Bx, Y`: the left cells of face 1)
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ assocInv Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y)
      (whiskerRightIso (swapsResidueLinkRightMid X X' Y Y' Z Z')
        (braid (Z' ⊗ Z) (X' ⊗ ((X ⊗ Y') ⊗ Y)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the cell of `b` at `(U_{Ez}, a_{X',Bx,Y})`
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y) ≫ assocInv Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ ((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y)
        ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y)
      (whiskerRightIso (braidNat (𝟙 (Z' ⊗ Z)) (assoc X' (X ⊗ Y') Y))
        (((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the naturality of `a•` at `(U_{Z'}, a_{Z,X',Bx}, U_Y)`, inverse
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z' ≫ (𝟙 Z' ⊗ₘ assocInv (Z ⊗ X') (X ⊗ Y') Y))
      (whiskerRightIso ((assocInvNat (𝟙 Z') (assoc Z X' (X ⊗ Y')) (𝟙 Y)).symm)
        ((assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
            ≪⊗≫
    -- tensorator
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z'
        ≫ braid ((Z ⊗ X') ⊗ ((X ⊗ Y') ⊗ Y)) Z')
      (whiskerRightIso (tensorLeftComp Z' (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y))
        (assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y)
            ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the cell of `b` at `(a•_{Bz,Bx,Y} ⊙ (a_{Z,X',Bx} ⊗ U_Y), U_{Z'})`, inverse
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z')
      (whiskerRightIso ((braidNat (assocInv (Z ⊗ X') (X ⊗ Y') Y ≫ (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y)) (𝟙 Z')).symm)
        (assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y)
            ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- tensorator, inverse
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z') ≫ (𝟙 (Z ⊗ X') ⊗ₘ assocInv (X ⊗ Y') Y Z') ≫ assocInv (Z ⊗ X') ((X ⊗ Y') ⊗ Y) Z')
      (whiskerRightIso ((tensorRightComp (assocInv (Z ⊗ X') (X ⊗ Y') Y) (assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) Z').symm)
        (braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y
            ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)
            ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- `pentRev Bz Bx Y Z'` (the pentagon cell of `rebracketPre Bz X Y' Y Z'`; face 2's `g4`)
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ assoc (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z'))
      (whiskerRightIso (pentRev (Z ⊗ X') (X ⊗ Y') Y Z')
        (((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z') ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)
            ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y
            ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the inverse unit of `a` at `(Bz, Bx, By)` (the second cell of `swapBotBlockL Z Z' X X' Y Y'`)
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso ((assocUnit (Z ⊗ X') (X ⊗ Y') (Y ⊗ Z')).symm)
        (assocInv ((Z ⊗ X') ⊗ (X ⊗ Y')) Y Z' ≫ ((assoc Z X' (X ⊗ Y') ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z') ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y
            ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
            ≪⊗≫
    -- the naturality of `a•` at `(a_{Z,X',Bx}, U_Y, U_{Z'})`, inverse
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso ((assocInvNat (assoc Z X' (X ⊗ Y')) (𝟙 Y) (𝟙 Z')).symm)
        (braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y
            ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y)
            ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- unit constraint of ⊗
    whiskerLeftIso (braid (Y ⊗ Z') ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso (tensorIdRight (assoc Z X' (X ⊗ Y')) Y Z')
        (assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)
            ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y
            ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- the cell of `b` at `(U_{By}, a_{Z,X',Bx})`, inverse
    whiskerRightIso ((braidNat (𝟙 (Y ⊗ Z')) (assoc Z X' (X ⊗ Y'))).symm)
        (assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y)
            ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y
            ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    -- unit constraint of ⊗, inverse
    whiskerRightIso ((tensorIdLeft Y Z' (assoc Z X' (X ⊗ Y'))).symm)
        (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y
            ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
            ≪⊗≫
    -- the unit of `a` at `(Y, Z', Bz ⊗ Bx)`
    whiskerRightIso (assocUnit Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')))
        (((𝟙 Y ⊗ₘ 𝟙 Z') ⊗ₘ assoc Z X' (X ⊗ Y')) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z'
            ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y)
            ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
    -- the naturality of `a•` at `(U_Y, U_{Z'}, a_{Z,X',Bx})`, inverse
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')))
      (whiskerRightIso ((assocInvNat (𝟙 Y) (𝟙 Z') (assoc Z X' (X ⊗ Y'))).symm)
        (braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z' ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y
            ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y) ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)))
            ≪⊗≫
    -- the whiskered inverse counit of `a` at `(Z', Z, D)` under `U_Y ⊗ −`
    whiskerLeftIso (assoc Y Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) ≫ (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y'))))
      (whiskerRightIso (whiskerLeftEquivUnit Y (assocCounit Z' Z (X' ⊗ (X ⊗ Y'))).symm)
        (assocInv Y Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ braid (Y ⊗ Z') (Z ⊗ (X' ⊗ (X ⊗ Y'))) ≫ assocInv (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y Z' ≫ braid ((Z ⊗ (X' ⊗ (X ⊗ Y'))) ⊗ Y) Z'
            ≫ assocInv Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ braid (Z' ⊗ Z) ((X' ⊗ (X ⊗ Y')) ⊗ Y)
            ≫ (assoc X' (X ⊗ Y') Y ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z))
            ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

end Cattrace.BraidedMonoidalBicategory
