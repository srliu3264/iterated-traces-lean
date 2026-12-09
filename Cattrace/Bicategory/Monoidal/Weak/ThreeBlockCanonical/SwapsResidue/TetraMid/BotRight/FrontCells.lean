import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.LinksRight
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.Face1

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the three facts of the face window of FRONT

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/FrontCells`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13, §14. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

The hypotheses of `swapsResidue_tetraMid_botRight_faceWindow_pasting` (`TetraMid/BotRight/FrontPasting`), each in the form the pasting takes:

* `assocInvNat_inv_eq_unit_assocNat_counit` (generic, `[MonoidalBicategoryWeak B]`) — the naturality cell of `a•` at `(f, g, h)`, inverted, is the
  unit of `a` at the target, the naturality cell of `a` and the counit of `a` at the source (the landed `assocInvNat_symm_eq_vmate_weak`,
  unfolded by `vmate_hom`);
* `braidNat_unitLeft_inv_cancel` (generic) — the cell of `b` at `(U_{A⊗A'}, k)`, the unit constraint of `⊗` inverted and the cell of `b` at
  `(U_A ⊗ U_{A'}, k)` inverted are a unit constraint of `⊗` (the landed `braidNat_unitLeft`);
* `swapsResidue_tetraMid_botRight_face1_window` — face 1 of the associahedron (`tetraMid_face_1`, proved by G3's GR) at
  `(Z', Z, X', X ⊗ Y', Y)`, with the first eight cells of its left side folded to the landed middle cell `swapsResidueLinkRightMid` of the
  right link.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The naturality cell of `a•` at `(f, g, h)`, inverted, in terms of the naturality cell of `a`: open `a_{X',Y',Z'} ⊙ a•_{X',Y',Z'}` behind
(unit of `a`), apply the naturality cell of `a` at `(f, g, h)`, close `a•_{X,Y,Z} ⊙ a_{X,Y,Z}` in front (counit of `a`). Proof: the landed
`assocInvNat_symm_eq_vmate_weak f g h` and `vmate_hom` (`Cattrace.Bicategory.VerticalMate`); the rest is associators and unitors. -/
theorem assocInvNat_inv_eq_unit_assocNat_counit {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫ (assocInvNat f g h).inv ⊗≫ 𝟙 ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') =
      𝟙 (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ⊗≫ (assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h)) ◁ (assocUnit X' Y' Z').hom ⊗≫ (assocInv X Y Z) ◁ ((assocNat f g h).hom ▷
            (assocInv X' Y' Z')) ⊗≫ (assocCounit X Y Z).hom ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫ 𝟙 ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') := by
  have e := congrArg Iso.hom (assocInvNat_symm_eq_vmate_weak f g h)
  rw [vmate_hom] at e
  simp only [Iso.symm_hom, Iso.symm_inv] at e
  rw [e]
  bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The cells of `b` at `(U_{A⊗A'}, k)` and at `(U_A ⊗ U_{A'}, k)` differ by the unit constraints of `⊗`: the first, the unit constraint
`tensorIdRight k A A'` inverted behind the braiding and the second inverted are the unit constraint `tensorIdLeft A A' k` inverted in front of
it. Proof: the landed `braidNat_unitLeft k`; the two inverse pairs cancel. -/
theorem braidNat_unitLeft_inv_cancel {A A' K K' : B} (k : K ⟶ K') :
    𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (braidNat (𝟙 (A ⊗ A')) k).hom ⊗≫ (braid (A ⊗ A') K) ◁ (tensorIdRight k A A').inv ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).inv
          ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') =
      𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') := by
  have h : 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).hom ⊗≫
        (braid (A ⊗ A') K) ◁ (tensorIdRight k A A').hom ⊗≫ (braid (A ⊗ A') K) ◁ (tensorIdRight k A A').inv ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).inv ⊗≫ 𝟙
        (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') =
      𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') := by
    calc 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).hom ⊗≫ (braid
          (A ⊗ A') K) ◁ (tensorIdRight k A A').hom ⊗≫ (braid (A ⊗ A') K) ◁ (tensorIdRight k A A').inv ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).inv ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k)
          ≫ braid (A ⊗ A') K')
        = 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).hom ⊗≫ (braid
              (A ⊗ A') K) ◁ (tensorIdRight k A A').hom ⊗≫ (braid (A ⊗ A') K) ◁ (tensorIdRight k A A').inv ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).inv ⊗≫ 𝟙
              (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') := rfl
      _ = 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).hom ⊗≫
            ((braid (A ⊗ A') K) ◁ ((tensorIdRight k A A').hom ≫ (tensorIdRight k A A').inv)) ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).inv ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k)
            ≫ braid (A ⊗ A') K') := by bicategory
      _ = 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).hom ⊗≫
            ((braid (A ⊗ A') K) ◁ 𝟙 ((k ⊗ₘ (𝟙 A ⊗ₘ 𝟙 A')))) ⊗≫ (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).inv ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') := by rw [Iso.hom_inv_id]
      _ = 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ (((braidNat (𝟙 A ⊗ₘ 𝟙 A') k).hom ≫
            (braidNat (𝟙 A ⊗ₘ 𝟙 A') k).inv)) ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') := by bicategory
      _ = 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ (𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K'))
            ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') := by rw [Iso.hom_inv_id]
      _ = 𝟙 ((𝟙 (A ⊗ A') ⊗ₘ k) ≫ braid (A ⊗ A') K') ⊗≫ (tensorIdLeft A A' k).inv ▷ (braid (A ⊗ A') K') ⊗≫ 𝟙 (((𝟙 A ⊗ₘ 𝟙 A') ⊗ₘ k) ≫ braid (A ⊗ A') K') := by bicategory
  rw [braidNat_unitLeft]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  exact Eq.trans (by bicategory) h

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (X X' Y Y' Z Z' : B)

/-- Face 1 of the associahedron in the window of region BR-FRONT (strands `Z' Z X' Bx Y`; `D = X' ⊗ Bx`, `V = Bx ⊗ Y`, `f₂ = a_{Z,X',Bx}`,
`g = a_{X',Bx,Y}`): the middle cell `swapsResidueLinkRightMid` of the right link, the unit of `a` at `(Z', Z ⊗ D, Y)`, `pentagonCell Z' Z D Y`, the
unit constraint `tensorIdLeft Z' Z g` inverted and the naturality cell of `a•` at `(U_{Z'}, U_Z, g)` inverted are `pentagonCell Z' Z X' V`,
`U_{Z'} ⊗ π(Z, X', Bx, Y)⁻¹` and the naturality cell of `a` at `(U_{Z'}, f₂, U_Y)` inverted. Proof: `tetraMid_face_1 Z' Z X' (X ⊗ Y') Y`
(`TetraMid/Face1`), both sides unfolded; the first eight cells of its left side are the cells of `swapsResidueLinkRightMid`
(`SwapsResidue.LinksRight`, with `tensorRightIso₁₁` unfolded); the rest is associators and unitors. -/
theorem swapsResidue_tetraMid_botRight_face1_window :
    𝟙 (assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y) ≫ (assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 ((X ⊗ Y') ⊗ Y))
          ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))) ⊗≫ (swapsResidueLinkRightMid X X' Y Y' Z Z').hom ⊗≫ (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y)) ◁
          ((assocUnit Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y).hom ▷ ((assocInv Z' Z (X' ⊗ (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc (Z' ⊗ Z) (X' ⊗ (X ⊗ Y')) Y ≫ (𝟙 (Z' ⊗ Z) ⊗ₘ assoc X'
          (X ⊗ Y') Y))) ⊗≫ (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y) ◁ ((pentagonCell Z' Z (X' ⊗ (X ⊗ Y')) Y).hom ▷
          ((𝟙 (Z' ⊗ Z) ⊗ₘ assoc X' (X ⊗ Y') Y))) ⊗≫ (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (𝟙 Z' ⊗ₘ assoc Z
          (X' ⊗ (X ⊗ Y')) Y) ≫ assocInv Z' Z ((X' ⊗ (X ⊗ Y')) ⊗ Y)) ◁ (tensorIdLeft Z' Z (assoc X' (X ⊗ Y') Y)).inv ⊗≫ (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y)
          ≫ assoc Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ (X ⊗ Y')) Y)) ◁ (assocInvNat (𝟙 Z') (𝟙 Z) (assoc X' (X ⊗ Y') Y)).inv ⊗≫ 𝟙
          (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc Z' (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ (X ⊗ Y')) Y) ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assoc X'
          (X ⊗ Y') Y)) ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y))) =
      𝟙 (assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y) ≫ (assocInv Z' (Z ⊗ X') ((X ⊗ Y') ⊗ Y) ≫ (assocInv Z' Z X' ⊗ₘ 𝟙
            ((X ⊗ Y') ⊗ Y)) ≫ assoc (Z' ⊗ Z) X' ((X ⊗ Y') ⊗ Y))) ⊗≫ (assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y ≫ (𝟙 Z' ⊗ₘ assoc (Z ⊗ X') (X ⊗ Y') Y)) ◁
            (pentagonCell Z' Z X' ((X ⊗ Y') ⊗ Y)).hom ⊗≫ (assoc Z' ((Z ⊗ X') ⊗ (X ⊗ Y')) Y) ◁ ((tensorLeftIso₃₂ Z' (pentagonator Z X' (X ⊗ Y') Y)).inv ▷
            (assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y)))) ⊗≫ (assocNat (𝟙 Z') (assoc Z X' (X ⊗ Y')) (𝟙 Y)).inv ▷ ((𝟙 Z' ⊗ₘ assoc Z (X' ⊗ (X ⊗ Y')) Y) ≫
            (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y)) ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y))) ⊗≫ 𝟙 (((𝟙 Z' ⊗ₘ assoc Z X' (X ⊗ Y')) ⊗ₘ 𝟙 Y) ≫ assoc Z'
            (Z ⊗ (X' ⊗ (X ⊗ Y'))) Y ≫ (𝟙 Z' ⊗ₘ assoc Z (X' ⊗ (X ⊗ Y')) Y) ≫ (𝟙 Z' ⊗ₘ (𝟙 Z ⊗ₘ assoc X' (X ⊗ Y') Y)) ≫ assocInv Z' Z (X' ⊗ ((X ⊗ Y') ⊗ Y))) := by
  have h := congrArg Iso.hom (tetraMid_face_1 Z' Z X' (X ⊗ Y') Y)
  simp only [tetraMidFace1Top, tetraMidFace1Bot, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h
  simp only [swapsResidueLinkRightMid, tensorRightIso₁₁, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  exact Eq.trans (by bicategory) (Eq.trans h (by bicategory))

end Cattrace.BraidedMonoidalBicategory
