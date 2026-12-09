import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.HalfSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.MergeCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Halves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# Junction PEEL-FRONT of brick TΞ, part `Merge`: the merge region (the tensorators of `D ⊗ −`)

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront` (DAG node `lem_three_block_xi_peel_front`; statement by G2 hand tx, 2026-12-02, after G2 hand pb's
PEEL-BACK; the letter-level words, vertex isomorphisms and letter cells are those of `…PeelFront.Cells`).
Closing input: the functoriality of `D ⊗ −` on chains (`…ThreeBlockXiAssoc.TensorChainLetters`: `tensorLeftIso₁₁_trans`,
`tensorLeftIso₁₁_whiskerLeftIso/_whiskerRightIso`, `tensorLeftIso₁₁_associator/_leftUnitor/_rightUnitor`,
`whiskerLeftEquivUnit/Counit_eq_tensorLeftIso₁₁`; `…TensorChainLetters2`: `tensorLeftIso₁₁_assocTwoIso` for a step that opens a word while two
letters stand to its right; or the split transport `fstL D`). No axiom of the braiding. The import of `…HalfSteps` is for `xiHalf₂_eq_steps`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The head's `xiFrontTgt` (its chain, verbatim) is its first four cells followed by its tensorator (coherence only). -/
theorem xiFrontTgt_open_merge (X Y Z D : B) :
    (Iso.refl _ ≪⊗≫
    -- R_1(Y⊗Z, D, X): the block Y ⊗ Z passes D, then X
    whiskerLeftIso (assocInv Y Z (D ⊗ X))
      (whiskerRightIso (hexRVar₁ (Y ⊗ Z) D X)
        (assocInv (D ⊗ X) Y Z)) ≪⊗≫
    -- π•⁻¹_{Y,Z,D,X}
    whiskerRightIso ((pentRev Y Z D X).symm)
        ((braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ braid (Y ⊗ Z) X) ≫ assocInv D X (Y ⊗ Z) ≫ assocInv (D ⊗ X) Y Z) ≪⊗≫
    -- π•⁻¹_{D,X,Y,Z}
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫
        (𝟙 D ⊗ₘ braid (Y ⊗ Z) X))
      ((pentRev D X Y Z).symm) ≪⊗≫
    -- D ⊗ η_{a,(Y,Z,X)}
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X)
      (whiskerRightIso (whiskerLeftEquivUnit D (assocUnit Y Z X))
        ((𝟙 D ⊗ₘ braid (Y ⊗ Z) X) ≫ (𝟙 D ⊗ₘ assocInv X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    -- the tensorator
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X))
      (whiskerRightIso (tensorLeftComp₃ D (assocInv Y Z X) (braid (Y ⊗ Z) X) (assocInv X Y Z))
        (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    Iso.refl _ :
      (threeBlockTgt (D ⊗ X) Y Z) ≅
      ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫
        (𝟙 D ⊗ₘ assoc Y Z X) ≫
      (𝟙 D ⊗ₘ threeBlockTgt X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) =
      xiFrontTgtOpen X Y Z D ≪≫ xiFrontTgtMerge X Y Z D := by
  ext
  simp only [xiFrontTgtOpen, xiFrontTgtMerge, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  bicategory

/-- **Merge region of the junction PEEL-FRONT.** The tensorators of the head's segment D followed by `xiHalf₂ X Y Z` under `D ⊗ −` (the head's `xiFrontIso
D (xiHalf₂ X Y Z)`, written out) are the four steps of `xiHalf₂ X Y Z` under `D ⊗ −` at letter level followed by the tensorator of `xiFrontTgt`.

Proof (in words; the statement is the agent's; `D ⊗ −` is a pseudofunctor, Stay, `ccb.tex` l. 690-702). By `xiHalf₂_eq_steps` and the functoriality of
`tensorLeftIso₁₁` (`tensorLeftIso₁₁_trans`) the image of `xiHalf₂ X Y Z` is the composite of the images of its four steps. The image of a step `u ◁ c
▷ v` (a cell `c` on consecutive letters, whiskered by the letters in front and behind, with the associators of `B`) is `(D ⊗ u) ◁ (D ⊗ c) ▷ (D ⊗ v)`
between the tensorators (`tensorLeftIso₁₁_whiskerLeftIso`, `tensorLeftIso₁₁_whiskerRightIso`, `tensorLeftIso₁₁_associator`,
`tensorLeftIso₁₁_leftUnitor` for a step that removes two letters), and `D ⊗ c` between the tensorators of its own letters is the letter-level cell:
`tensorLeftIso₃₃` by definition, `whiskerLeftEquivUnit`/`whiskerLeftEquivCounit` by `whiskerLeftEquivUnit/Counit_eq_tensorLeftIso₁₁`, `whiskerNatLeft
(𝟙 D) n` by `whiskerNatLeft_id_hom`. The tensorators between consecutive steps cancel (segment D merges the nine letters from the right, as the
tensorators of the steps do), and the last one is `xiFrontTgtMerge`. -/
theorem xiFront_letters_merge (X Y Z D : B) :
    (Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X) ≫
        (𝟙 D ⊗ₘ assocInv Y Z X) ≫ (𝟙 D ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 D ⊗ₘ assoc Z Y X) ≫ (𝟙 D ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 D ⊗ₘ assocInv Z X Y) ≫
        (𝟙 D ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)))
      (whiskerRightIso (tensorLeftComp₃ D (assoc X Z Y) (𝟙 X ⊗ₘ braid Z Y) (assocInv X Y Z))
        (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X) ≫
        (𝟙 D ⊗ₘ assocInv Y Z X) ≫ (𝟙 D ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 D ⊗ₘ assoc Z Y X) ≫ (𝟙 D ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)))
      (whiskerRightIso (tensorLeftComp₃ D (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z))
        (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X) ≫
        (𝟙 D ⊗ₘ assocInv Y Z X) ≫ (𝟙 D ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)))
      (whiskerRightIso (tensorLeftComp₃ D (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z))
        (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X))
      (whiskerRightIso (tensorLeftComp₃ D (assocInv Y Z X) (braid Y Z ⊗ₘ 𝟙 X) (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z))
        (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    Iso.refl _ :
      ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X) ≫
        (𝟙 D ⊗ₘ assocInv Y Z X) ≫ (𝟙 D ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 D ⊗ₘ assoc Z Y X) ≫ (𝟙 D ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 D ⊗ₘ assocInv Z X Y) ≫
        (𝟙 D ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 D ⊗ₘ assoc X Z Y) ≫ (𝟙 D ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 D ⊗ₘ assocInv X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫
        (assocInv D X Y ⊗ₘ 𝟙 Z)) ≅
      ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫
        (𝟙 D ⊗ₘ assoc Y Z X) ≫
      (𝟙 D ⊗ₘ xiMid X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))) ≪≫
      (whiskerLeftIso (𝟙 Y ⊗ₘ assocInv Z D X)
    (whiskerLeftIso (assocInv Y (Z ⊗ D) X)
    (whiskerLeftIso (assocInv Y Z D ⊗ₘ 𝟙 X)
    (whiskerLeftIso (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X)
    (whiskerLeftIso (assoc D (Y ⊗ Z) X)
    (whiskerLeftIso (𝟙 D ⊗ₘ assoc Y Z X)
    (whiskerRightIso (tensorLeftIso₁₁ D (xiHalf₂ X Y Z)) (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))))))))) =
      xiFrontLetHex X Y Z D ≪≫ xiFrontLetUnits X Y Z D ≪≫ xiFrontLetPass X Y Z D ≪≫ xiFrontLetKill X Y Z D ≪≫ xiFrontTgtMerge X Y Z D := by
  have K := xiFront_merge_core X Y Z D
  ext
  calc _ = 𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X)) ◁ ((xiFrontMergeWin X Y Z D).hom ≫ (tensorLeftIso₁₁ D (xiHalf₂ X Y Z)).hom) ▷
          (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z)) ⊗≫ 𝟙 _ := by
        simp only [xiFrontMergeWin, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ assoc Y Z X)) ◁ ((xiFrontLetWin X Y Z D).hom ≫ (tensorLeftComp₃ D (assocInv Y Z X) (braid (Y ⊗ Z) X) (assocInv X Y Z)).hom) ▷
          (assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z)) ⊗≫ 𝟙 _ := by
        rw [K]
    _ = _ := by
        simp only [xiFrontLetWin, xiFrontLetHex, xiFrontLetUnits, xiFrontLetPass, xiFrontLetKill, xiFrontTgtMerge, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        bicategoricalIsoComp]
        bicategory

end BraidedMonoidalBicategory

end Cattrace
