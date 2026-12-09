import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The evaluation link, upper side: the mirror cells in `hom` form

For `lem_three_block_openings_eval_link_upper` (the mirror of EvalLinkBraidGrouping/CloseTop/Skeleton): `k14Mirror` (`ShadowRearrangementUpper`),
`strandShiftSecondMirror` (`ShadowThreeBlockOpeningCellsUpper`) and `closingLinkMirror` (`Strands`) read as `⊗≫`-chains of their whiskered cells —
the parts of the upper proof that need only the landed library (the level isos `evalLevelTopMirror`/`evalLevelBotMirror` and bc's mirror
sub-isos follow with `UpperLevels`). Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `k14Mirror` in `hom` form: the triple tensorator in front, `braidNat U_{R'} (blockCloseMirror dS R)` (the mirror crossing), the triple
tensorator behind. -/
theorem k14Mirror_hom {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) :
    (k14Mirror dR dS).hom =
      𝟙 _ ⊗≫ (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R)).hom ▷ braid dR.dual R ⊗≫
        (braidNat (𝟙 dR.dual) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R)).hom ⊗≫
        braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).inv ⊗≫ 𝟙 _ := by
  simp only [k14Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `strandShiftSecondMirror` in `hom` form (the mirror of `strandShiftSecond_hom`). -/
theorem strandShiftSecondMirror_hom (X X' Y Y' Z : B) (f : Z ⟶ Y) :
    (strandShiftSecondMirror X X' Y Y' Z f).hom =
      𝟙 _ ⊗≫
        (assocNat (𝟙 X') f (𝟙 (Y' ⊗ X))).hom ▷
          (braid X' (Y ⊗ (Y' ⊗ X)) ≫ assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X')) ⊗≫
        assoc X' Z (Y' ⊗ X) ◁
          ((braidNat (𝟙 X') (f ⊗ₘ 𝟙 (Y' ⊗ X))).hom ▷
            (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ⊗≫
        assoc X' Z (Y' ⊗ X) ◁ braid X' (Z ⊗ (Y' ⊗ X)) ◁
          (((assocNat f (𝟙 (Y' ⊗ X)) (𝟙 X')).hom ≫ assoc Z (Y' ⊗ X) X' ◁ (tensorIdRight f (Y' ⊗ X) X').hom) ▷
            ((𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ⊗≫
        assoc X' Z (Y' ⊗ X) ◁ braid X' (Z ⊗ (Y' ⊗ X)) ◁ assoc Z (Y' ⊗ X) X' ◁
          ((blockInterchange f (assoc Y' X X')).inv ▷ assocInv Y Y' (X ⊗ X')) ⊗≫
        assoc X' Z (Y' ⊗ X) ◁ braid X' (Z ⊗ (Y' ⊗ X)) ◁ assoc Z (Y' ⊗ X) X' ◁ (𝟙 Z ⊗ₘ assoc Y' X X') ◁
          ((tensorIdRight f Y' (X ⊗ X')).inv ▷ assocInv Y Y' (X ⊗ X') ≫ (assocInvNat f (𝟙 Y') (𝟙 (X ⊗ X'))).hom) ⊗≫ 𝟙 _ := by
  simp only [strandShiftSecondMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- `closingLinkMirror` in `hom` form (the mirror of `closingLink_hom`). -/
theorem closingLinkMirror_hom (X X' Y Y' Z Z' : B) :
    (closingLinkMirror X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫
        ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
            braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X))) ◁
          ((((tensorRightComp (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X) ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X) X').hom ▷
                ((assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X')) ≫
              (tensorRightComp (assocInv (Z ⊗ (Z' ⊗ Y)) Y' X ≫ ((assocInv Z Z' Y ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 X))
                (assoc (Z ⊗ Z') Y Y' ⊗ₘ 𝟙 X) X').hom) ▷
            assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ⊗≫
        ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X) ≫
            braid X' ((Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X))) ◁
          (((tensorFun B).map₂ ((fiveStrandMirror X Y Y' Z Z').inv ×ₘ 𝟙 (𝟙 X')) ≫
              (tensorRightComp (openRebracketMirror X Y Y' Z Z') (openTailBotMirror X Y Y' Z Z') X').inv ≫
              (openRebracketMirror X Y Y' Z Z' ⊗ₘ 𝟙 X') ◁
                ((tensorRightComp (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ≫ (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X))
                    (assocInv (Z ⊗ Z') (Y ⊗ Y') X) X').inv ≫
                  (tensorRightComp (assocInv Z Z' (Y ⊗ (Y' ⊗ X))) (𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) X').inv ▷
                    (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X'))) ▷
            assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ⊗≫
        ((assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ assoc X' (Z ⊗ (Z' ⊗ Y)) (Y' ⊗ X)) ◁
          ((braidNat (𝟙 X') (openRebracketMirror X Y Y' Z Z')).inv ▷
            ((assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ⊗ₘ 𝟙 X') ≫ ((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫
              (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X')) ⊗≫
        (rebracketPreMirror (Y' ⊗ X) Y Z' Z X').inv ▷
          (braid X' (Z ⊗ (Z' ⊗ (Y ⊗ (Y' ⊗ X)))) ≫
            (assocInv Z Z' (Y ⊗ (Y' ⊗ X)) ⊗ₘ 𝟙 X') ≫ ((𝟙 (Z ⊗ Z') ⊗ₘ assocInv Y Y' X) ⊗ₘ 𝟙 X') ≫
            (assocInv (Z ⊗ Z') (Y ⊗ Y') X ⊗ₘ 𝟙 X') ≫ assoc ((Z ⊗ Z') ⊗ (Y ⊗ Y')) X X') ⊗≫ 𝟙 _ := by
  simp only [closingLinkMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `strandShiftFirstMirror` in `hom` form (the mirror of `strandShiftFirst`). -/
theorem strandShiftFirstMirror_hom (X X' Y Y' Z : B) (f : Z ⟶ X) :
    (strandShiftFirstMirror X X' Y Y' Z f).hom =
      𝟙 _ ⊗≫
        ((tensorIdLeft X' Y (𝟙 Y' ⊗ₘ f)).inv ▷ assoc X' Y (Y' ⊗ X) ≫ (assocNat (𝟙 X') (𝟙 Y) (𝟙 Y' ⊗ₘ f)).hom) ▷
          (braid X' (Y ⊗ (Y' ⊗ X)) ≫ assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X')) ⊗≫
        assoc X' Y (Y' ⊗ Z) ◁
          ((braidNat (𝟙 X') (𝟙 Y ⊗ₘ (𝟙 Y' ⊗ₘ f))).hom ▷
            (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ⊗≫
        assoc X' Y (Y' ⊗ Z) ◁ braid X' (Y ⊗ (Y' ⊗ Z)) ◁
          ((assocNat (𝟙 Y) (𝟙 Y' ⊗ₘ f) (𝟙 X')).hom ▷ ((𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))) ⊗≫
        assoc X' Y (Y' ⊗ Z) ◁ braid X' (Y ⊗ (Y' ⊗ Z)) ◁ assoc Y (Y' ⊗ Z) X' ◁
          (((tensorLeftComp Y ((𝟙 Y' ⊗ₘ f) ⊗ₘ 𝟙 X') (assoc Y' X X')).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (assocNat (𝟙 Y') f (𝟙 X')).hom) ≫
              (tensorLeftComp Y (assoc Y' Z X') (𝟙 Y' ⊗ₘ (f ⊗ₘ 𝟙 X'))).inv) ▷ assocInv Y Y' (X ⊗ X')) ⊗≫
        assoc X' Y (Y' ⊗ Z) ◁ braid X' (Y ⊗ (Y' ⊗ Z)) ◁ assoc Y (Y' ⊗ Z) X' ◁ (𝟙 Y ⊗ₘ assoc Y' Z X') ◁
          ((assocInvNat (𝟙 Y) (𝟙 Y') (f ⊗ₘ 𝟙 X')).hom ≫ assocInv Y Y' (Z ⊗ X') ◁ (tensorIdLeft Y Y' (f ⊗ₘ 𝟙 X')).hom) ⊗≫ 𝟙 _ := by
  simp only [strandShiftFirstMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaTopTailMirror dR dS dP` in `hom` form (the mirror of `omegaTopTail_hom`). -/
theorem omegaTopTailMirror_hom {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) :
    (omegaTopTailMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        (strandShiftSecondMirror R dR.dual P dP.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P)).hom ▷
          ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁
          ((tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁
          ((tensorFun B).map₂ ((closeOpenMirror dP dS).hom ×ₘ 𝟙 dR.ev) ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁
          ((tensorIdCompRight dR.ev (assoc S (dS.dual ⊗ P) dP.dual)
            ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷
            runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
          ((tensorIdCompRight dR.ev (𝟙 S ⊗ₘ assoc dS.dual P dP.dual)
            (assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
          ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
            ((tensorIdCompRight dR.ev (assocInv S dS.dual (P ⊗ dP.dual)) ((dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv ▷
              runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁ (assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
          ((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
            ((compTensorRightId dR.ev (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁
          ((tensorRightComp₃ (assoc S (dS.dual ⊗ P) dP.dual) (𝟙 S ⊗ₘ assoc dS.dual P dP.dual)
              (assocInv S dS.dual (P ⊗ dP.dual)) (R ⊗ dR.dual)).hom ▷
            (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopTailMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaBotTailMirror dR dS dP` in `hom` form (the mirror of `omegaBotTail_hom`). -/
theorem omegaBotTailMirror_hom {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) :
    (omegaBotTailMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        (strandShiftFirstMirror R dR.dual S dS.dual (P ⊗ (dP.dual ⊗ R)) (blockCloseMirror dP R)).hom ▷
          ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ◁
          ((tensorIdCompLeft dS.ev (blockCloseMirror dP R ⊗ₘ 𝟙 dR.dual) dR.ev).hom ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ (𝟙 dS.ev ×ₘ (closeOpenMirror dR dP).hom) ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ◁
          (((tensorIdCompLeft dS.ev (assoc P (dP.dual ⊗ R) dR.dual)
                ((𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫ assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫
              (𝟙 (S ⊗ dS.dual) ⊗ₘ assoc P (dP.dual ⊗ R) dR.dual) ◁
                ((tensorIdCompLeft dS.ev (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)
                    (assocInv P dP.dual (R ⊗ dR.dual) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫
                  (𝟙 (S ⊗ dS.dual) ⊗ₘ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)) ◁
                    ((tensorIdCompLeft dS.ev (assocInv P dP.dual (R ⊗ dR.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫
                      (𝟙 (S ⊗ dS.dual) ⊗ₘ assocInv P dP.dual (R ⊗ dR.dual)) ◁
                        (compTensorLeftId dS.ev (dP.ev ⊗ₘ dR.ev) (runit (unitObj B))).inv))) ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ◁
          ((tensorLeftComp₃ (S ⊗ dS.dual) (assoc P (dP.dual ⊗ R) dR.dual) (𝟙 P ⊗ₘ assoc dP.dual R dR.dual)
              (assocInv P dP.dual (R ⊗ dR.dual))).hom ▷
            ((dS.ev ⊗ₘ (dP.ev ⊗ₘ dR.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B))) ⊗≫
        cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ◁
          (𝟙 (S ⊗ dS.dual) ⊗ₘ (assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫
            assocInv P dP.dual (R ⊗ dR.dual))) ◁ (evalTailMirror dR dS dP).hom ⊗≫ 𝟙 _ := by
  simp only [omegaBotTailMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

end Cattrace.ShadowDatum
