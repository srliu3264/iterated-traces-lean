import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseTopGrouped
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseBotExchange
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkSkeleton

/-!
# The evaluation link, part L0: the two routes cut at their crossing, θ, and the skeleton link after the braiding

For `lem_three_block_openings_eval_link` (EVAL_LINK_PLAN.md §5). Each grouped route (`evalCloseTop_hom_grouped`, et's
`evalCloseBot_hom_grouped`) is cut into PRE ≫ CROSS ≫ POST at its composite crossing `braidNat (closingComp…) U_{R'}`: `preTop`/`preBot`
act before the braiding (`… ▷ b ▷ E'_R`), `postTop`/`postBot` after it, stated on the strand `(U_{R'} ⊗ c) ⊙ E'_R` alone (the common prefix
`Π ◁ a• ◁ b ◁` stripped). `closeInterchange` is the 2-cell θ : cT ⟶ ρ ⊙ cB carrying the S-closing out of P's slot (the bare cells under bc's
`slotToCarried`/`boxPastClose`). The link is then (I) `pre_link`: preBot = preTop ≫ (θ ⊗ U_{R'}) ≫ … ≫ rebracketPre⁻¹; (II) `post_link`:
postTop ≫ (skeletonLink's cells after the braid) = (U_{R'} ⊗ θ) ≫ … ≫ postBot; (III) the glue by `braidNat_natural` and `braidNat_comp`.
Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] (X X' Y Y' Z Z' : B)

/-- The three associators of `cyclicShift V X' Z Z'` after its braiding (`V = (X ⊗ Y') ⊗ Y`): the strand `U_{X'} ⊗ V ⊗ …` regrouped. -/
abbrev shiftTailBot : X' ⊗ ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) ⟶ (X' ⊗ ((X ⊗ Y') ⊗ Y)) ⊗ (Z' ⊗ Z) :=
  assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫ assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z

/-- `botAssembly` after the braiding: the same two cells (the pentagonator `closePhi` of the pair `Y` under `− ⊗ U_{Ez}`, the cancelled
`(a ⊗ U) ⊙ (a• ⊗ U)`) whiskered by `shiftTailBot` alone; `botAssembly = whiskerLeftIso (prefix ⊙ a• ⊙ b) botAssemblyAfter` (`botAssembly_hom_after`). -/
def botAssemblyAfter :
    shiftTailBot X X' Y Y' Z Z' ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≅
      shiftTailBot X X' Y Y' Z Z' ≫
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (shiftTailBot X X' Y Y' Z Z')
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (closePhi X X' Y Y') (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorRightComp (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)
            (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
        ((assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (shiftTailBot X X' Y Y' Z Z' ≫
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso
        (tensorRightComp (assoc X' X (Y' ⊗ Y)) (assocInv X' X (Y' ⊗ Y)) (Z' ⊗ Z) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocUnit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorFun B).mapId ((X' ⊗ X) ⊗ (Y' ⊗ Y), Z' ⊗ Z))
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- The three associators of `cyclicShift X X' W Y'` after its braiding (`W = (Y ⊗ Z') ⊗ Z`). -/
abbrev shiftTailTop : X' ⊗ ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) ⟶ (X' ⊗ X) ⊗ (Y' ⊗ ((Y ⊗ Z') ⊗ Z)) :=
  assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z)

/-- `closingSkeletonTop` after its braiding: the unassembled closing a-parts of the top route. -/
abbrev closingTailTop : X' ⊗ ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 X' ⊗ₘ assoc X Y' ((Y ⊗ Z') ⊗ Z)) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫
    (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))

/-- `closingSkeletonBot` after its braiding: the unassembled closing a-parts of the bottom route. -/
abbrev closingTailBot : X' ⊗ ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
    (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))

/-- `topTailShift` after the braiding (its six cells whiskered by the shift's associators alone). -/
def topTailShiftAfter :
    closingTailTop X X' Y Y' Z Z' ≅
      shiftTailTop X X' Y Y' Z Z' ≫ (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ assocInv Y' Y (Z' ⊗ Z)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonInvPair X' X Y' ((Y ⊗ Z') ⊗ Z))
      ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
        assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (whiskerRightIso (assocNat (𝟙 X') (𝟙 X) (𝟙 Y' ⊗ₘ assoc Y Z' Z)).symm
        ((𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
      (whiskerRightIso (tensorIdLeft X' X (𝟙 Y' ⊗ₘ assoc Y Z' Z))
        (assoc X' X (Y' ⊗ (Y ⊗ (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
      (whiskerRightIso (assocNat (𝟙 X') (𝟙 X) (assocInv Y' Y (Z' ⊗ Z))).symm
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
      (whiskerRightIso (tensorIdLeft X' X (assocInv Y' Y (Z' ⊗ Z)))
        (assoc X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫ assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
        (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))
      (assocUnit X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))).symm ≪⊗≫
    Iso.refl _

/-- `closingLink`'s first two cells after the braiding (the top closing a-parts merged on `X'`, `fiveStrand⁻¹`, the bottom a-parts split):
`closingTailTop ≅ (U_{X'} ⊗ ρ) ⊙ closingTailBot`. -/
def closingLinkAfter :
    closingTailTop X X' Y Y' Z Z' ≅ (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') ≫ closingTailBot X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso
        (tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z)) (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
        (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≪≫
        tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
          (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))
      (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    whiskerRightIso
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (fiveStrand X Y Y' Z Z').symm) ≪≫
        (tensorLeftComp X' (openRebracket X Y Y' Z Z') (openTailBot X Y Y' Z Z')).symm ≪≫
        whiskerLeftIso (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z')
          ((tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)))
              (assoc X (Y' ⊗ Y) (Z' ⊗ Z))).symm ≪≫
            whiskerRightIso
              (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))).symm
              (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z))))
      (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- `botTailShift` after the braiding (its six cells whiskered by the shift's associators alone). -/
def botTailShiftAfter :
    closingTailBot X X' Y Y' Z Z' ≅
      shiftTailBot X X' Y Y' Z Z' ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonInvPair X' ((X ⊗ Y') ⊗ Y) Z' Z)
      ((𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
        assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)
      (whiskerRightIso (assocNat (𝟙 X') (assoc X Y' Y) (𝟙 (Z' ⊗ Z))).symm
        ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso
        (((tensorFun B).mapId (X' ⊗ (X ⊗ (Y' ⊗ Y)), Z' ⊗ Z)).symm ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocCounit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorRightComp (assocInv X' X (Y' ⊗ Y)) (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
        (assoc X' (X ⊗ (Y' ⊗ Y)) (Z' ⊗ Z) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso (pentShiftRight X' X (Y' ⊗ Y) (Z' ⊗ Z))
        ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≫ assoc X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))
      (whiskerRightIso
        (tensorLeftComp X' (assocInv X (Y' ⊗ Y) (Z' ⊗ Z)) (assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (assocCounit X (Y' ⊗ Y) (Z' ⊗ Z))) ≪≫
          (tensorFun B).mapId (X', X ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))))
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
      (assocUnit X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))).symm ≪⊗≫
    Iso.refl _

/-- `topTailShift` is `topTailShiftAfter` under the prefix and the braiding. -/
theorem topTailShift_hom_after :
    (topTailShift X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ◁ (topTailShiftAfter X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  simp only [topTailShift, topTailShiftAfter, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `botTailShift` is `botTailShiftAfter` under the prefix and the braiding. -/
theorem botTailShift_hom_after :
    (botTailShift X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X') ◁ (botTailShiftAfter X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  simp only [botTailShift, botTailShiftAfter, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `closingLink` is `closingLinkAfter` under the prefix and the braiding, then the braiding crossing `ρ` and `rebracketPre⁻¹`. -/
theorem closingLink_hom_after :
    (closingLink X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
          braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ◁ (closingLinkAfter X X' Y Y' Z Z').hom ⊗≫
        ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X') ◁
          ((braidNat (openRebracket X Y Y' Z Z') (𝟙 X')).inv ▷ closingTailBot X X' Y Y' Z Z') ⊗≫
        (rebracketPre (X ⊗ Y') Y Z' Z X').inv ▷ (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' ≫ closingTailBot X X' Y Y' Z Z') ⊗≫ 𝟙 _ := by
  simp only [closingLink, closingLinkAfter, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `botAssembly` is `botAssemblyAfter` under the prefix and the braiding (hom form). -/
theorem botAssembly_hom_after :
    (botAssembly X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X') ◁ (botAssemblyAfter X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  simp only [botAssembly, botAssemblyAfter, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `botAssembly` as an isomorphism: `botAssemblyAfter` under the prefix and the braiding. -/
theorem botAssembly_eq_after :
    botAssembly X X' Y Y' Z Z' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X') (botAssemblyAfter X X' Y Y' Z Z') ≪⊗≫ Iso.refl _ := by
  ext
  rw [botAssembly_hom_after]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
  bicategory

/-- The inverse form (TEST of `bicategory` on the inverse of a glued iso). -/
theorem botAssembly_inv_after :
    (botAssembly X X' Y Y' Z Z').inv =
      𝟙 _ ⊗≫ (assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
        assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X') ◁ (botAssemblyAfter X X' Y Y' Z Z').inv ⊗≫ 𝟙 _ := by
  rw [botAssembly_eq_after]
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv]
  bicategory

/-- The inverse form of `topTailShift_hom_after`. -/
theorem topTailShift_inv_after :
    (topTailShift X X' Y Y' Z Z').inv =
      𝟙 _ ⊗≫ ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') ◁ (topTailShiftAfter X X' Y Y' Z Z').inv ⊗≫ 𝟙 _ := by
  have e : topTailShift X X' Y Y' Z Z' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
        braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X') (topTailShiftAfter X X' Y Y' Z Z') ≪⊗≫ Iso.refl _ := by
    ext
    rw [topTailShift_hom_after]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]
    bicategory
  rw [e]
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv]
  bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **θ, the closing interchange**: the S-closing carried out of P's slot past the P-closing, `cT ≅ ρ ⊙ cB` on the five strands
(no `U_{R'}`, no braiding): the S-word split (`tensorLeftComp₃`), the pentagonator at the slot's `a_{P,S',S}` (`pentagonInvPair (R⊗P') P S' S`,
whose first two letters are `ρ`), `a_{R⊗P',P,S'⊗S} ⊙ (U ⊗ (U_P ⊗ E'_S))` read as `(U_V ⊗ E'_S) ⊙ a_{R⊗P',P,I}` (`k16Gen`), the triangle
`rightTwoUnitor (R⊗P') P`, the naturality of `R` at `bcP` (`runitNat`), the interchange of `E'_S` with `bcP` (`blockInterchange`), the
naturality of `a` at `(bcP, U_{S'}, U_S)` with `tensorIdRight` — the bare cells under bc's `slotToCarried` and `boxPastClose`. -/
def closeInterchange :
    closingCompTop dS dP ≅ openRebracket R P dP.dual S dS.dual ≫ closingCompBot dS dP :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ (R ⊗ dP.dual) (assoc P dS.dual S) (𝟙 P ⊗ₘ dS.ev) (runit P)).symm (blockClose dP R) ≪⊗≫
    whiskerRightIso (pentagonInvPair (R ⊗ dP.dual) P dS.dual S)
      ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R) ≪⊗≫
    whiskerLeftIso (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)
      (whiskerRightIso (k16Gen (R ⊗ dP.dual) P dS.ev) ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ≫ blockClose dP R)) ≪⊗≫
    whiskerLeftIso (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
        (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))
      (whiskerRightIso (rightTwoUnitor (R ⊗ dP.dual) P).symm (blockClose dP R)) ≪⊗≫
    whiskerLeftIso (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
        (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev))
      (runitNat (blockClose dP R)).symm ≪⊗≫
    whiskerLeftIso (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)
      (whiskerRightIso (blockInterchange (blockClose dP R) dS.ev) (runit R)) ≪⊗≫
    whiskerLeftIso (openRebracket R P dP.dual S dS.dual)
      (whiskerRightIso
        (whiskerLeftIso (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (tensorIdRight (blockClose dP R) dS.dual S).symm ≪≫
          (assocNat (blockClose dP R) (𝟙 dS.dual) (𝟙 S)).symm)
        ((𝟙 R ⊗ₘ dS.ev) ≫ runit R)) ≪⊗≫
    Iso.refl _

/-- The top route before its composite crossing: the P-word split, `assocInvNat` at the S-word, the P-word merged, `χ⁻¹` and `λ`. -/
def preTop :
    closingWord dR dS dP ⟶
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ (closingCompTop dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev :=
  𝟙 _ ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷ ((((assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ≫ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual)) ◁ (((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev)) ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (((tensorFun B).mapComp ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ×ₘ 𝟙 dR.dual) (blockClose dP R ×ₘ 𝟙 dR.dual)).inv ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorFun B).map₂ (𝟙 (closingCompTop dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual ▷ dR.ev)) ⊗≫
      𝟙 _

/-- The top route after its composite crossing, on the strand `(U_{R'} ⊗ cT) ⊙ E'_R` (the prefix `Π_T ◁ a• ◁ b ◁` stripped): `λ⁻¹`, `χ'`,
k15–k20 at the pair P under the carried S-word, the S-word carried through the shift's associators, `closeOpen dP dS` and the readback. -/
def postTop :
    (𝟙 dR.dual ⊗ₘ closingCompTop dS dP) ≫ dR.ev ⟶
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S)) ≫
        ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) :=
  𝟙 _ ⊗≫
      (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ▷ dR.ev ⊗≫
      ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom ▷ dR.ev ⊗≫
      (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) ◁ (((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫ ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv) ⊗≫
      (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
      assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
      assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      (assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ≫ assoc (dR.dual ⊗ R) dP.dual ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      𝟙 _

/-- The bottom route before its composite crossing: bc's `slotCloseSplit`, `slotToCarried`, `boxPastClose`, `prefixRegroup`, et's S1/S2, `χ⁻¹`, `λ`. -/
def preBot :
    closingWord dR dS dP ⟶
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ≫ (closingCompBot dS dP ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev :=
  𝟙 _ ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((slotCloseSplit dR dS dP).hom ▷ (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((slotToCarried dR dS dP).hom ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((boxPastClose dR dS dP).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
      (prefixRegroup dR dS dP).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((tensorIdRight (blockClose dP R ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat (blockClose dP R ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom) ▷ ((((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev)) ⊗≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev)) ⊗≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((tensorFun B).mapComp (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ×ₘ 𝟙 dR.dual) (blockClose dS R ×ₘ 𝟙 dR.dual)).inv ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ (((tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
      𝟙 _

/-- The bottom route after its composite crossing, on the strand `(U_{R'} ⊗ cB) ⊙ E'_R`: `λ⁻¹`, `χ'`, k15–k20 at the pair S under the carried
P-word, the P-word carried through the shift's associators, `closeOpen dR dP`, `evalTail`, and `botAssembly⁻¹` after the braid. -/
def postBot :
    (𝟙 dR.dual ⊗ₘ closingCompBot dS dP) ≫ dR.ev ⟶
      shiftTailBot R dR.dual P dP.dual S dS.dual ≫ ((𝟙 dR.dual ⊗ₘ assoc R dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
        (assocInv dR.dual R (dP.dual ⊗ P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) :=
  𝟙 _ ⊗≫
      (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBot dS dP)) ▷ dR.ev ⊗≫
      ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ×ₘ blockClose dS R)).hom ▷ dR.ev ⊗≫
      (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ ((tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv ▷ dR.ev) ⊗≫
      (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
      (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ⊗≫
      (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev)) ⊗≫
      (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (k18 dR).hom) ⊗≫
      (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B))) ⊗≫
      (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv) ⊗≫
      ((assocInvNat (𝟙 dR.dual) ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S)).hom ▷ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
      assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (((tensorRightComp (𝟙 dR.dual ⊗ₘ ((blockClose dP R) ⊗ₘ 𝟙 dS.dual)) (assocInv dR.dual R dS.dual) S).hom ≫ (tensorFun B).map₂ ((assocInvNat (𝟙 dR.dual) (blockClose dP R) (𝟙 dS.dual)).hom ×ₘ 𝟙 (𝟙 S)) ≫ (tensorRightComp (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual) ((𝟙 dR.dual ⊗ₘ (blockClose dP R)) ⊗ₘ 𝟙 dS.dual) S).inv) ▷ assoc (dR.dual ⊗ R) dS.dual S) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
      assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ◁ ((assocNat (𝟙 dR.dual ⊗ₘ (blockClose dP R)) (𝟙 dS.dual) (𝟙 S)).hom ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ◁ (tensorIdRight (𝟙 dR.dual ⊗ₘ (blockClose dP R)) dS.dual S).hom) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S) ◁ ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S) ◁ ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S) ◁ (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P) ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫ (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B)) ⊗≫
      (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S) ◁ ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷ (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S) ◁ ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom ⊗≫
      (botAssemblyAfter R dR.dual P dP.dual S dS.dual).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
      𝟙 _

/-- The top route cut at its crossing. -/
theorem evalCloseTop_hom_split :
    (evalCloseTop dR dS dP).hom =
      preTop dR dS dP ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ postTop dR dS dP)) ⊗≫ 𝟙 _ := by
  rw [evalCloseTop_hom_grouped]
  simp only [preTop, postTop]
  bicategory

/-- The bottom route cut at its crossing. -/
theorem evalCloseBot_hom_split :
    (evalCloseBot dR dS dP).hom =
      preBot dR dS dP ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom ▷ dR.ev) ⊗≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ postBot dR dS dP) ⊗≫ 𝟙 _ := by
  rw [evalCloseBot_hom_grouped, botAssembly_inv_after]
  simp only [preBot, postBot]
  bicategory

/-- **The crossings linked.** `braidNat cT U_{R'}` followed by `U_{R'} ⊗ θ`, the split and `braidNat ρ U_{R'}⁻¹` is `θ ⊗ U_{R'}`, the split and
`braidNat cB U_{R'}` under `ρ ⊗ U_{R'}`: `braidNat_natural` at θ and `braidNat_comp` at `(ρ, cB)` with the unit cells `λ_{U_{R'}}` cancelled against the
tensorators (`braidNat_id_unit_hom`). -/
theorem cross_link :
    (braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (closeInterchange dS dP).hom) ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv ≫
        (α_ _ _ _).inv ≫ (braidNat (openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual)).inv ▷ (𝟙 dR.dual ⊗ₘ closingCompBot dS dP) ≫ (α_ _ _ _).hom =
      (tensorFun B).map₂ ((closeInterchange dS dP).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ braid R dR.dual ≫
        (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv ▷ braid R dR.dual ≫
        (α_ _ _ _).hom ≫ (openRebracket R P dP.dual S dS.dual ⊗ₘ 𝟙 dR.dual) ◁ (braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom := by
  have n := braidNat_natural (closeInterchange (R := R) dS dP).hom (𝟙 (𝟙 dR.dual))
  have tl : (tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP)).inv =
      (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (openRebracket R P dP.dual S dS.dual ≫ closingCompBot dS dP)) ≫
        ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ openRebracket R P dP.dual S dS.dual) (𝟙 dR.dual ×ₘ closingCompBot dS dP)).hom := by
    simp [tensorLeftComp]
  have tr : (tensorRightComp (openRebracket R P dP.dual S dS.dual) (closingCompBot dS dP) dR.dual).inv =
      (tensorFun B).map₂ (𝟙 (openRebracket R P dP.dual S dS.dual ≫ closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ≫
        ((tensorFun B).mapComp (openRebracket R P dP.dual S dS.dual ×ₘ 𝟙 dR.dual) (closingCompBot dS dP ×ₘ 𝟙 dR.dual)).hom := by
    simp [tensorRightComp]
  have e1 : ((tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (openRebracket R P dP.dual S dS.dual ≫ closingCompBot dS dP)) ≫
        (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (openRebracket R P dP.dual S dS.dual ≫ closingCompBot dS dP)) :
        (tensorFun B).map ((𝟙 dR.dual ≫ 𝟙 dR.dual) ×ₘ (openRebracket R P dP.dual S dS.dual ≫ closingCompBot dS dP)) ⟶
          (tensorFun B).map ((𝟙 dR.dual ≫ 𝟙 dR.dual) ×ₘ (openRebracket R P dP.dual S dS.dual ≫ closingCompBot dS dP))) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id]
  rw [← Category.assoc, ← n, Category.assoc, braidNat_id_unit_hom, braidNat_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom, Category.assoc, tl, tr,
    whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 9 12 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, reassoc_of% e1, Iso.inv_hom_id, whiskerLeft_id]
  simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
  slice_lhs 7 8 => rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  simp only [Category.id_comp]
  erw [Iso.inv_hom_id, Category.comp_id]


end Cattrace.ShadowDatum
