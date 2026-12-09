import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels

/-!
# The evaluation link, upper side: bc's bottom closing isomorphism and its sub-isos in `hom` form

For `lem_three_block_openings_eval_link_upper` (the mirror of `EvalLinkCloseBot`): `evalCloseBotMirror` (bc's `UpperLevels` 5aed4ff3) and its
four mirrored sub-isos `slotCloseSplitMirror`, `slotToCarriedMirror`, `boxPastCloseMirror`, `prefixRegroupMirror` as `⊗≫`-chains of their cells.
Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- `slotCloseSplitMirror` in `hom` form (two `tensorLeftComp⁻¹` in the slot, read through `tensorRightComp⁻¹`). -/
theorem slotCloseSplitMirror_hom :
    (slotCloseSplitMirror dR dS dP).hom =
      (tensorFun B).map₂ ((tensorLeftComp dR.dual (assocInv S dS.dual P) ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P)).inv ×ₘ 𝟙 (𝟙 (dP.dual ⊗ R))) ≫
        (tensorRightComp (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) (𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ≫ lunit P)) (dP.dual ⊗ R)).inv ≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((tensorFun B).map₂ ((tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 P) (lunit P)).inv ×ₘ 𝟙 (𝟙 (dP.dual ⊗ R))) ≫
            (tensorRightComp (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) (𝟙 dR.dual ⊗ₘ lunit P) (dP.dual ⊗ R)).inv) := by
  simp only [slotCloseSplitMirror, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]

/-- `slotToCarriedMirror` in `hom` form (the mirror of `slotToCarried_hom`). -/
theorem slotToCarriedMirror_hom :
    (slotToCarriedMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (k8MirrorGen dR.dual (lunit P) (dP.dual ⊗ R)).inv ⊗≫
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((k8MirrorGen dR.dual (dS.ev ⊗ₘ 𝟙 P) (dP.dual ⊗ R)).inv ▷ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        (k8MirrorGen dR.dual (assocInv S dS.dual P) (dP.dual ⊗ R)).inv ▷
          ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (pentagonInvPairMirror S dS.dual P (dP.dual ⊗ R)).hom) ≫
              (tensorLeftComp dR.dual (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))
                ((𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫
                  assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).inv ≫
              (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁
                ((tensorLeftComp dR.dual (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))
                    (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R)) ≫ assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).inv ≫
                  (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁
                    (tensorLeftComp dR.dual (assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R))).inv)) ▷
            ((𝟙 dR.dual ⊗ₘ ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁
          (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁
            (((tensorLeftComp dR.dual (assocInv (S ⊗ dS.dual) P (dP.dual ⊗ R)) ((dS.ev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
                (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (k6Gen dS.ev P (dP.dual ⊗ R)).hom) ≫
                (tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R))) (assocInv (unitObj B) P (dP.dual ⊗ R))).inv) ▷
              (𝟙 dR.dual ⊗ₘ (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R)))) ⊗≫
        assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁
          (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁
            (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ◁
              ((tensorLeftComp dR.dual (assocInv (unitObj B) P (dP.dual ⊗ R)) (lunit P ⊗ₘ 𝟙 (dP.dual ⊗ R))).hom ≫
                (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (leftTwoUnitorAssocInv P (dP.dual ⊗ R)).hom)) ⊗≫ 𝟙 _ := by
  simp only [slotToCarriedMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `boxPastCloseMirror` in `hom` form: `k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen` at `blockCloseMirror dP R`. -/
theorem boxPastCloseMirror_hom :
    (boxPastCloseMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 (P ⊗ (dP.dual ⊗ R)))) ◁
          (k9MirrorGen dR.dual (blockCloseMirror dP R)).hom ⊗≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ (dP.dual ⊗ R))) ◁
          ((k10MirrorGen dR.dual dS.ev (blockCloseMirror dP R)).hom ▷ (𝟙 dR.dual ⊗ₘ lunit R)) ⊗≫
        (k11MirrorGen dR.dual S dS.dual (blockCloseMirror dP R)).hom ▷ ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R)) ⊗≫ 𝟙 _ := by
  simp only [boxPastCloseMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `prefixRegroupMirror` in `hom` form: `pentShiftRight`, the cancelled `(U ⊗ a•) ⊙ (U ⊗ a)` (`assocCounit`, `mapId`), `k16Gen` twice. -/
theorem prefixRegroupMirror_hom :
    (prefixRegroupMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        (pentShiftRight dR.dual S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom ▷
          ((𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫
            (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))) ⊗≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ assoc dR.dual S ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)) ◁
          (((tensorLeftComp dR.dual (assocInv S (dS.dual ⊗ P) (dP.dual ⊗ R)) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R))).hom ≫
              (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (assocCounit S (dS.dual ⊗ P) (dP.dual ⊗ R)).hom) ≫
              ((tensorFun B).mapId (dR.dual, S ⊗ ((dS.dual ⊗ P) ⊗ (dP.dual ⊗ R)))).hom) ▷
            ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ≫
              (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))))) ⊗≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁
          ((k16Gen dR.dual S (assoc dS.dual P (dP.dual ⊗ R))).hom ▷
            (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)))) ⊗≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
          (k16Gen dR.dual S (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).hom ⊗≫ 𝟙 _ := by
  simp only [prefixRegroupMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `evalCloseBotMirror` in `hom` form (its seven glued cells; the mirror of `evalCloseBot_hom`). -/
theorem evalCloseBotMirror_hom :
    (evalCloseBotMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((slotCloseSplitMirror dR dS dP).hom ▷
            (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          ((slotToCarriedMirror dR dS dP).hom ▷ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dP R) ≫ braid dR.dual R ≫ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁
          (𝟙 dR.dual ⊗ₘ assoc S (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R))) ◁
            ((boxPastCloseMirror dR dS dP).hom ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
        (prefixRegroupMirror dR dS dP).hom ▷
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) ⊗≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
          (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ◁ (evalTailUpper dR dS).hom ⊗≫
        assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ◁ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁
          (omegaBotTailMirror dR dS dP).hom ⊗≫
        (botAssemblyMirror R dR.dual P dP.dual S dS.dual).inv ▷
          (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
  simp only [evalCloseBotMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

end Cattrace.ShadowDatum
