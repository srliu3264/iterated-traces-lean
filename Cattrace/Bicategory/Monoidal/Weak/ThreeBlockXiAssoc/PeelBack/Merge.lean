import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.MergeCore

/-!
# Junction PEEL-BACK of brick TΞ, part `Merge`: the merge region (the tensorators of `− ⊗ D`)

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
Closing input: the merge region on the trimmed window, `xiBack_merge_core` (`…PeelBack.MergeCore`: the fully split transport `fstR D` of `xiHalf₂ X Y Z`, G1 hand LA's `…CyclicShiftSyllepsisMate.BrickTransportR3` with the atoms of `…BrickBlockSlideSnda`, all landed); then two framing coherence steps. No axiom of the braiding.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- tx's `xiBackTgt` (its chain, verbatim) is its first three cells followed by its tensorator (coherence only). -/
theorem xiBackTgt_open_merge (X Y Z D : B) :
    (Iso.refl _ ≪⊗≫
    -- R_1(Y⊗Z, X, D): the block Y ⊗ Z passes X, then D
    whiskerLeftIso (assocInv Y Z (X ⊗ D))
      (whiskerRightIso (hexRVar₁ (Y ⊗ Z) X D)
        (assocInv (X ⊗ D) Y Z)) ≪⊗≫
    -- π•⁻¹_{Y,Z,X,D}
    whiskerRightIso ((pentRev Y Z X D).symm)
        ((braid (Y ⊗ Z) X ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z) ≪⊗≫
    -- (ε_{a,(X,Y,Z)} ⊗ D)⁻¹
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 D))
      (whiskerRightIso ((whiskerRightEquivCounit (assocCounit X Y Z) D).symm)
        (assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) ≪⊗≫
    -- the tensorator
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D)
      (whiskerRightIso (tensorRightComp₃ (assocInv Y Z X) (braid (Y ⊗ Z) X) (assocInv X Y Z) D)
        ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) ≪⊗≫
    Iso.refl _ :
      (threeBlockTgt (X ⊗ D) Y Z) ≅
      ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (threeBlockTgt X Y Z ⊗ₘ 𝟙 D) ≫
      (assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫
        (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) =
      xiBackTgtOpen X Y Z D ≪≫ xiBackTgtMerge X Y Z D := by
  ext
  simp only [xiBackTgtOpen, xiBackTgtMerge, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  bicategory

/-- **Merge region of the junction PEEL-BACK.** The tensorators of tx's segment D followed by `xiHalf₂ X Y Z` under `− ⊗ D` (tx's `xiBackIso D (xiHalf₂ X Y Z)`, written out) are the four steps of `xiHalf₂ X Y Z` under `− ⊗ D` at letter level followed by the tensorator of `xiBackTgt`.

Proof (the statement is the agent's; `− ⊗ D` is a pseudofunctor, Stay, `ccb.tex` l. 690-702). On the nine letters of `xiMid X Y Z` under `− ⊗ D` this is `xiBack_merge_core` (`…PeelBack.MergeCore`): the fully split transport `fstR D` of `xiHalf₂ X Y Z` is the chain of the four letter-level steps (`fstR_xiHalf₂`), tx's tensorators are the canonical splitting of `xiMid X Y Z`, and `fstR D θ = siso ≪≫ (θ ⊗ D) ≪≫ siso⁻¹` by definition. The two sides of the statement are the two sides of the core whiskered by the frame (two framing coherence steps). -/
theorem xiBack_letters_merge (X Y Z D : B) :
    (Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 D) ≫ (assoc Z Y X ⊗ₘ 𝟙 D) ≫
        ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 D) ≫ (assocInv Z X Y ⊗ₘ 𝟙 D) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 D))
      (whiskerRightIso (tensorRightComp₃ (assoc X Z Y) (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z) D)
        ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 D) ≫ (assoc Z Y X ⊗ₘ 𝟙 D) ≫
        ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 D))
      (whiskerRightIso (tensorRightComp₃ (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z) D)
        ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 D))
      (whiskerRightIso (tensorRightComp₃ (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z) D)
        ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D)
      (whiskerRightIso (tensorRightComp₃ (assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X) (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z) D)
        ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) ≪⊗≫
    Iso.refl _ :
      ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 D) ≫ (assoc Z Y X ⊗ₘ 𝟙 D) ≫
        ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 D) ≫ (assocInv Z X Y ⊗ₘ 𝟙 D) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 D) ≫ (assoc X Z Y ⊗ₘ 𝟙 D) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 D) ≫
        (assocInv X Y Z ⊗ₘ 𝟙 D) ≫ (assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z) ≅
      ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (xiMid X Y Z ⊗ₘ 𝟙 D) ≫
      (assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫
        (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)) ≪≫
      (whiskerLeftIso (𝟙 Y ⊗ₘ assocInv Z X D)
        (whiskerLeftIso (assocInv Y (Z ⊗ X) D)
        (whiskerRightIso (tensorRightIso₁₁ (xiHalf₂ X Y Z) D)
          ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)))) =
      xiBackLetHex X Y Z D ≪≫ xiBackLetUnits X Y Z D ≪≫ xiBackLetPass X Y Z D ≪≫ xiBackLetKill X Y Z D ≪≫ xiBackTgtMerge X Y Z D := by
  have K := xiBack_merge_core X Y Z D
  ext
  calc _ = 𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D) ◁ ((xiBackMergeWin X Y Z D).hom ≫ (tensorRightIso₁₁ (xiHalf₂ X Y Z) D).hom) ▷
          ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z) ⊗≫ 𝟙 _ := by
        simp only [xiBackMergeWin, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D) ◁ ((xiBackLetWin X Y Z D).hom ≫ (tensorRightComp₃ (assocInv Y Z X) (braid (Y ⊗ Z) X) (assocInv X Y Z) D).hom) ▷
          ((assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z) ⊗≫ 𝟙 _ := by
        rw [K]
    _ = _ := by
        simp only [xiBackLetWin, xiBackLetHex, xiBackLetUnits, xiBackLetPass, xiBackLetKill, xiBackTgtMerge, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      bicategoricalIsoComp]
        bicategory

end BraidedMonoidalBicategory

end Cattrace
