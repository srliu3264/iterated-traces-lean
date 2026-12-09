import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels

/-!
# The evaluation link, upper side: bc's top closing isomorphism in `hom` form

For `lem_three_block_openings_eval_link_upper`: `evalCloseTopMirror` (bc's `UpperLevels`, the mirror of `evalCloseTop`) read as a `⊗≫`-chain of its
six whiskered cells — the `P`-closing word split in the slot (two `tensorLeftComp⁻¹`), `evalTailUpper dR dP` (k14°-k20° at the pair `P`),
`omegaTopTailMirror`, the readback (`closeRebracketMirror⁻¹` in the slot, `tensorRightComp⁻¹`). Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- `evalCloseTopMirror` in `hom` form (the mirror of `evalCloseTop_hom`). -/
theorem evalCloseTopMirror_hom :
    (evalCloseTopMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          assoc dR.dual P (dP.dual ⊗ R) ◁
            ((tensorLeftComp dR.dual (assocInv P dP.dual R) ((dP.ev ⊗ₘ 𝟙 R) ≫ lunit R)).inv ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          assoc dR.dual P (dP.dual ⊗ R) ◁ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual R) ◁
            ((tensorLeftComp dR.dual (dP.ev ⊗ₘ 𝟙 R) (lunit R)).inv ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁
          (evalTailUpper dR dP).hom ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (omegaTopTailMirror dR dS dP).hom ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁
          ((tensorFun B).map₂ ((closeRebracketMirror P dP.dual S dS.dual).inv ×ₘ 𝟙 (𝟙 (R ⊗ dR.dual))) ▷
            (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁
          ((tensorRightComp (assocInv S dS.dual P ⊗ₘ 𝟙 dP.dual) (assoc (S ⊗ dS.dual) P dP.dual) (R ⊗ dR.dual)).inv ▷
            (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [evalCloseTopMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `evalTailUpper dR dS` (k14°-k20° at the pair `S` inside `R`) in `hom` form (the mirror of `evalTailLower_hom`). -/
theorem evalTailUpper_hom {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) :
    (evalTailUpper dR dS).hom =
      𝟙 _ ⊗≫
        assoc dR.dual S (dS.dual ⊗ R) ◁ ((k14Mirror dR dS).hom ▷ dR.ev) ⊗≫
        assoc dR.dual S (dS.dual ⊗ R) ◁ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁
          ((pentagonInvPairMirror S dS.dual R dR.dual).hom ▷ (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
        assoc dR.dual S (dS.dual ⊗ R) ◁ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ assoc S (dS.dual ⊗ R) dR.dual ◁
          (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁
            ((k16Mirror dR dS).hom ▷ ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)) ⊗≫
        assoc dR.dual S (dS.dual ⊗ R) ◁ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ assoc S (dS.dual ⊗ R) dR.dual ◁
          (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
            ((leftTwoUnitorAssocInv R dR.dual).hom ▷ dR.ev) ⊗≫
        assoc dR.dual S (dS.dual ⊗ R) ◁ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ assoc S (dS.dual ⊗ R) dR.dual ◁
          (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (k18Mirror dR).hom ⊗≫
        assoc dR.dual S (dS.dual ⊗ R) ◁ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ assoc S (dS.dual ⊗ R) dR.dual ◁
          (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁
            ((blockUnitMerge dS.ev dR.ev).hom ▷ lunit (unitObj B)) ⊗≫
        assoc dR.dual S (dS.dual ⊗ R) ◁ braid dR.dual (S ⊗ (dS.dual ⊗ R)) ◁ assoc S (dS.dual ⊗ R) dR.dual ◁
          (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) ◁ assocInv S dS.dual (R ⊗ dR.dual) ◁ (dS.ev ⊗ₘ dR.ev) ◁ unitorsAgreeIso.hom ⊗≫ 𝟙 _ := by
  simp only [evalTailUpper, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

end Cattrace.ShadowDatum
