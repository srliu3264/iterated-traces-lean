import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.BraidCancel

/-!
# Region R2 of the residue (O): the left side in the tail slot (`lem_three_block_openings_residue_left_tail`)

Part of `lem_three_block_cyclic_shift_compat_weak`'s instance (O) = `threeBlockOpeningsResidue_weak` (`Weak/ThreeBlockCanonical/OpeningsResidue`),
proved DIRECTLY from Stay's axioms region by region (the maintainer's re-ruling of 2026-11-17; su's `RESIDUE_O_PLAN.md` v1.1 §1(c), §2 R2). G2 hand su.

The left side of (O) after `topTailShift⁻¹` is `topTailShift ≪≫ topAssembly : closingSkeletonTop ≅ cyclicShiftThree`. Both words are the common
PREFIX `(U_Bx ⊗ a•_{By,Z,X'}) ⊙ a•_{Bx,W,X'} ⊙ b_{Bx⊗W,X'}` (`openingsResiduePrefix`, cb's R1 module) followed by a TAIL after the braiding —
`openingsResidueTailTop` for `closingSkeletonTop`, `openingsResidueTailShift` for `cyclicShiftThree` — and every cell of `topTailShift` and
`topAssembly` is whiskered on the left by that prefix (Strands l. 175-240). Removing the whisker gives `openingsResidueLeftTail :
openingsResidueTailTop ≅ openingsResidueTailShift`, the same eight cells read in the tail slot: the pentagonator `k15` at the compound `W`
(`pentagonInvPair X' X Y' W`), the naturality of `a_{X',X,·}` past the inner closing a-part and past the regrouping (`assocNat` with the unit
constraints `tensorIdLeft`), the unit of `a` at `(X', X, Ey ⊗ Ez)`, the merge of the two cells on `Ex` (`tensorLeftComp`), and `closeRebracket`
(`pentagonInvPair Y' Y Z' Z` with the unit of `a` at `(Y', Y, Ez)`) under `U_Ex ⊗ −`. R2 is the factorization
`(topTailShift ≪≫ topAssembly).hom = 𝟙 _ ⊗≫ openingsResiduePrefix ◁ openingsResidueLeftTail.hom ⊗≫ 𝟙 _` — with the `⊗≫` glue, since in the
weak class `closingSkeletonTop = prefix ⊙ TAIL_top` holds only up to the associators of `⊙` (cb's finding at R1's typecheck). Letters as in R1:
`Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `W = By ⊗ Z`, `Ex = X' ⊗ X`, `Ey = Y' ⊗ Y`, `Ez = Z' ⊗ Z`, `rebr = a•_{Y',By,Z} ⊙ (a•_{Y',Y,Z'} ⊗ U_Z) ⊙ a_{Ey,Z',Z}`.
Imports cb's `OpeningsResidue/BraidCancel` for the three words; lands after it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section Regions

variable (X X' Y Y' Z Z' : B)

/-- **The left tail of (O)**: the cells of `topTailShift` (Strands l. 175) and `topAssembly` (l. 221) with their common left whisker
`openingsResiduePrefix` removed, read in the tail slot after the braiding `b_{Bx⊗W,X'}`:
(t1) `k15`, the pentagonator at the closing a-part of the pair `Y` read at the compound `W` (`pentagonInvPair X' X Y' W`);
(t2) `a_{X',X,Y'⊗W}` past the inner closing a-part `U_X ⊗ (U_Y' ⊗ a_{Y,Z',Z})` (`assocNat` at identities, `tensorIdLeft`);
(t3) `a_{X',X,Y'⊗(Y⊗Ez)}` past the regrouping `U_X ⊗ a•_{Y',Y,Ez}` (`assocNat`, `tensorIdLeft`);
(t4) the unit of `a` at `(X', X, Ey ⊗ Ez)` cancelling `a ⊙ a•`;
(a1) the two cells on `Ex` merged (`tensorLeftComp`);
(a2) `closeRebracket Y Y' Z Z'` under `U_Ex ⊗ −` (the pentagonator at the pair `Z` and the unit of `a` at `(Y', Y, Ez)`), turning the closing a-part
and the regrouping into `rebr`. -/
def openingsResidueLeftTail : openingsResidueTailTop X X' Y Y' Z Z' ≅ openingsResidueTailShift X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- (t1) k15: the pentagonator at the closing a-part of the pair `Y`, read at the compound `W`
    whiskerRightIso (pentagonInvPair X' X Y' ((Y ⊗ Z') ⊗ Z))
      ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
        assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    -- (t2) `a_{X',X,Y'⊗W}` past the inner closing a-part
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (whiskerRightIso (assocNat (𝟙 X') (𝟙 X) (𝟙 Y' ⊗ₘ assoc Y Z' Z)).symm
        ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (whiskerRightIso (tensorIdLeft X' X (𝟙 Y' ⊗ₘ assoc Y Z' Z))
        (assoc X' X (Y' ⊗ (Y ⊗ (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- (t3) `a_{X',X,Y'⊗(Y⊗(Z'⊗Z))}` past the regrouping
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
      (whiskerRightIso (assocNat (𝟙 X') (𝟙 X) (assocInv Y' Y (Z' ⊗ Z))).symm
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
      (whiskerRightIso (tensorIdLeft X' X (assocInv Y' Y (Z' ⊗ Z)))
        (assoc X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- (t4) the unit of `a` at `(X', X, Ey ⊗ Ez)`
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))
      (assocUnit X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))).symm ≪⊗≫
    -- (a1) topAssembly: the two cells on `Ex` merged
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (tensorLeftComp (X' ⊗ X) (𝟙 Y' ⊗ₘ assoc Y Z' Z) (assocInv Y' Y (Z' ⊗ Z))) ≪⊗≫
    -- (a2) the pentagonator at the closing a-part of the pair `Z` (`closeOpen`), under `U_Ex ⊗ −`
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫
        (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (X' ⊗ X))) (closeRebracket Y Y' Z Z'))) ≪⊗≫
    Iso.refl _

/-- **R2 (`openingsResidue_left_tail`)**: the left side of (O) after `topTailShift⁻¹` is the prefix whiskered on the left tail.
PROOF: `topTailShift` and `topAssembly` are the `≪⊗≫`-composites of the same eight cells, each whiskered on the left by
`openingsResiduePrefix` followed by the tail word reached so far (Strands l. 175-240), and `openingsResidueLeftTail` is the same composite with
the prefix removed; unfolding the glue on both sides, `whiskerLeft_comp` and the coherence of `⊙` (`bicategory`) identify them — no axiom of the
monoidal structure is used. -/
theorem openingsResidue_left_tail :
    (topTailShift X X' Y Y' Z Z' ≪≫ topAssembly X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ openingsResiduePrefix X X' Y Y' Z Z' ◁ (openingsResidueLeftTail X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  simp only [topTailShift, topAssembly, openingsResidueLeftTail, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

end Regions

end Cattrace.BraidedMonoidalBicategory
