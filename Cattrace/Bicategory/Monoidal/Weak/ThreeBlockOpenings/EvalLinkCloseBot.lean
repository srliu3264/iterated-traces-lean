import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseTop

/-!
# The evaluation link, part 3: the bottom closing isomorphism in `hom` form

For `lem_three_block_openings_eval_link` (step B3 of EVAL_LINK_PLAN.md): bc's `evalCloseBot` (`LowerLevels`, 2026-11-14 11:4xZ) read as a
`⊗≫`-chain of its seven whiskered cells — `slotCloseSplit`, `slotToCarried`, `boxPastClose`, `prefixRegroup`, `evalTailLower dR dS` (k14-k20 at the
pair `S`: the `S`-closing word crosses the braiding FIRST), `omegaBotTail`, `botAssembly⁻¹`. Over `[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- `evalCloseBot` in `hom` form (its seven glued cells). -/
theorem evalCloseBot_hom :
    (evalCloseBot dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotCloseSplit dR dS dP).hom ▷
            (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotToCarried dR dS dP).hom ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            ((boxPastClose dR dS dP).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (prefixRegroup dR dS dP).hom ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (evalTailLower dR dS).hom ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (omegaBotTail dR dS dP).hom ⊗≫
        (botAssembly R dR.dual P dP.dual S dS.dual).inv ▷
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
  simp only [evalCloseBot, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `slotCloseSplit` in `hom` form (two `tensorRightComp⁻¹` in the slot, each read through `tensorLeftComp⁻¹`). -/
theorem slotCloseSplit_hom :
    (slotCloseSplit dR dS dP).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ dP.dual)) ×ₘ (tensorRightComp (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P) dR.dual).inv) ≫
        (tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) (((𝟙 P ⊗ₘ dS.ev) ≫ runit P) ⊗ₘ 𝟙 dR.dual)).inv ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ dP.dual)) ×ₘ (tensorRightComp (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).inv) ≫
            (tensorLeftComp (R ⊗ dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit P ⊗ₘ 𝟙 dR.dual)).inv) := by
  simp only [slotCloseSplit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]

/-- `slotToCarried` in `hom` form: `k8Gen⁻¹` three times, the pentagonator at the slot's `a_{P,S',S}` split under `− ⊗ U_{R'}`, `k16Gen`,
`rightTwoUnitor⁻¹`. -/
theorem slotToCarried_hom :
    (slotToCarried dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).inv ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).inv ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).inv ▷
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (((tensorFun B).map₂ ((pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
              (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)
                ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
                  assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv ≫
              (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁
                ((tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)
                    (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv ≫
                  ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
                    (tensorRightComp (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv)) ▷
            (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
            (((tensorRightComp (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) dR.dual).hom ≫
                (tensorFun B).map₂ ((k16Gen (R ⊗ dP.dual) P dS.ev).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
                (tensorRightComp (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B)) dR.dual).inv) ▷
              ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
            ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
              ((tensorRightComp (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
                (tensorFun B).map₂ ((rightTwoUnitor (R ⊗ dP.dual) P).inv ×ₘ 𝟙 (𝟙 dR.dual))) ⊗≫ 𝟙 _ := by
  simp only [slotToCarried, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `boxPastClose` in `hom` form: SB's `k9Gen`, `k10Gen`, `k11Gen` at `blockClose dP R`. -/
theorem boxPastClose_hom :
    (boxPastClose dR dS dP).hom =
      𝟙 _ ⊗≫
        (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
          (k9Gen (blockClose dP R) dR.dual).hom ⊗≫
        (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
          ((k10Gen dS.ev (blockClose dP R) dR.dual).hom ▷ (runit R ⊗ₘ 𝟙 dR.dual)) ⊗≫
        (k11Gen dS.dual S (blockClose dP R) dR.dual).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := by
  simp only [boxPastClose, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `prefixRegroup` in `hom` form: `pentShiftLeft`, the cancelled `(a ⊗ U) ⊙ (a• ⊗ U)` (`assocUnit⁻¹`, `mapId`), `k6Gen`, `k12Gen`. -/
theorem prefixRegroup_hom :
    (prefixRegroup dR dS dP).hom =
      𝟙 _ ⊗≫
        (pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷
          ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
            (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁
          (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫
              (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫
              ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷
            (((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
              (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁
          ((k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ▷
            (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (k12Gen dS.dual S (blockClose dP R) dR.dual).hom ⊗≫ 𝟙 _ := by
  simp only [prefixRegroup, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaBotTail dR dS dP` in `hom` form: `strandShiftFirst` at `blockClose dP R`, the closing word isolated inside `(−) ⊗ E'_S`
(`tensorIdCompRight`), closed there (`closeOpen dR dP` in the slot), distributed (`tensorIdCompRight⁻¹` ×3, `compTensorRightId⁻¹`,
`tensorRightComp₃`), then `evalTail dR dS dP`. -/
theorem omegaBotTail_hom :
    (omegaBotTail dR dS dP).hom =
      𝟙 _ ⊗≫
        (strandShiftFirst R dR.dual S dS.dual ((R ⊗ dP.dual) ⊗ P) (blockClose dP R)).hom ▷
          ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
                ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
              (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                    (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                  ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                      (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                        (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
              (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷
            (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ
            𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom ⊗≫ 𝟙 _ := by
  simp only [omegaBotTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `strandShiftFirst` in `hom` form: the five crossings of the cyclic shift's factors by the box `f ⊗ U_{Y'}` in the first block. -/
theorem strandShiftFirst_hom (X X' Y Y' Z : B) (f : Z ⟶ X) :
    (strandShiftFirst X X' Y Y' Z f).hom =
      𝟙 _ ⊗≫
        ((tensorIdRight (f ⊗ₘ 𝟙 Y') Y X').inv ▷ assocInv (X ⊗ Y') Y X' ≫ (assocInvNat (f ⊗ₘ 𝟙 Y') (𝟙 Y) (𝟙 X')).hom) ▷
          (braid ((X ⊗ Y') ⊗ Y) X' ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗≫
        assocInv (Z ⊗ Y') Y X' ◁
          ((braidNat ((f ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) (𝟙 X')).hom ▷
            (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ⊗≫
        assocInv (Z ⊗ Y') Y X' ◁ braid ((Z ⊗ Y') ⊗ Y) X' ◁
          ((assocInvNat (𝟙 X') (f ⊗ₘ 𝟙 Y') (𝟙 Y)).hom ▷ ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ⊗≫
        assocInv (Z ⊗ Y') Y X' ◁ braid ((Z ⊗ Y') ⊗ Y) X' ◁ assocInv X' (Z ⊗ Y') Y ◁
          (((tensorRightComp (𝟙 X' ⊗ₘ (f ⊗ₘ 𝟙 Y')) (assocInv X' X Y') Y).hom ≫
              (tensorFun B).map₂ ((assocInvNat (𝟙 X') f (𝟙 Y')).hom ×ₘ 𝟙 (𝟙 Y)) ≫
              (tensorRightComp (assocInv X' Z Y') ((𝟙 X' ⊗ₘ f) ⊗ₘ 𝟙 Y') Y).inv) ▷ assoc (X' ⊗ X) Y' Y) ⊗≫
        assocInv (Z ⊗ Y') Y X' ◁ braid ((Z ⊗ Y') ⊗ Y) X' ◁ assocInv X' (Z ⊗ Y') Y ◁ (assocInv X' Z Y' ⊗ₘ 𝟙 Y) ◁
          ((assocNat (𝟙 X' ⊗ₘ f) (𝟙 Y') (𝟙 Y)).hom ≫ assoc (X' ⊗ Z) Y' Y ◁ (tensorIdRight (𝟙 X' ⊗ₘ f) Y' Y).hom) ⊗≫ 𝟙 _ := by
  simp only [strandShiftFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `omegaBotTail dR dS dP` with `strandShiftFirst` inlined (`strandShiftFirst_hom`): the crossing
`braidNat ((blockClose dP R ⊗ U_{S'}) ⊗ U_S) U_{R'}` exposed among the shift's five crossings, then the closing and the distribution and `evalTail`. -/
theorem omegaBotTail_hom_flat :
    (omegaBotTail dR dS dP).hom =
      𝟙 _ ⊗≫
        (((tensorIdRight ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom) ▷
          (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁
          ((braidNat (((blockClose dP R) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)).hom ▷
            (assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((assocInvNat (𝟙 dR.dual) ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S)).hom ▷ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁
          (((tensorRightComp (𝟙 dR.dual ⊗ₘ ((blockClose dP R) ⊗ₘ 𝟙 dS.dual)) (assocInv dR.dual R dS.dual) S).hom ≫
              (tensorFun B).map₂ ((assocInvNat (𝟙 dR.dual) (blockClose dP R) (𝟙 dS.dual)).hom ×ₘ 𝟙 (𝟙 S)) ≫
              (tensorRightComp (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual) ((𝟙 dR.dual ⊗ₘ (blockClose dP R)) ⊗ₘ 𝟙 dS.dual) S).inv) ▷ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ◁
          ((assocNat (𝟙 dR.dual ⊗ₘ (blockClose dP R)) (𝟙 dS.dual) (𝟙 S)).hom ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ◁ (tensorIdRight (𝟙 dR.dual ⊗ₘ (blockClose dP R)) dS.dual S).hom)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
                ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
              (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                    (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                  ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                      (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                        (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B)) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
              (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷
            (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ
            𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom ⊗≫ 𝟙 _ := by
  rw [omegaBotTail_hom, strandShiftFirst_hom]
  bicategory

set_option maxHeartbeats 1600000 in
/-- `evalCloseBot` fully flattened: every atomic cell of the bottom route in its whisker context (34 cells) — the chain on which B3
(the two crossings brought together) is performed. Pieces 0-13: slotCloseSplit (one cell), slotToCarried (6), boxPastClose (3), prefixRegroup (4);
14-22: evalTailLower dR dS flattened (k14's χ₃, the crossing `braidNat (blockClose dS R) U_{R'}`, χ₃'⁻¹, k15-k20); 23-32: omegaBotTail flattened
(strandShiftFirst's five crossings — 23 = S1 (tensorIdRight⁻¹, assocInvNat), 24 = S2 the crossing `braidNat ((blockClose dP R ⊗ U) ⊗ U) U_{R'}` —
then the closing and the distribution and evalTail); 33: botAssembly⁻¹. -/
theorem evalCloseBot_hom_flat :
    (evalCloseBot dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (((tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ dP.dual)) ×ₘ (tensorRightComp (assoc P dS.dual S) ((𝟙 P ⊗ₘ dS.ev) ≫ runit P) dR.dual).inv) ≫
        (tensorLeftComp (R ⊗ dP.dual) (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) (((𝟙 P ⊗ₘ dS.ev) ≫ runit P) ⊗ₘ 𝟙 dR.dual)).inv ≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ dP.dual)) ×ₘ (tensorRightComp (𝟙 P ⊗ₘ dS.ev) (runit P) dR.dual).inv) ≫
            (tensorLeftComp (R ⊗ dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (runit P ⊗ₘ 𝟙 dR.dual)).inv)) ▷
            (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁
          (k8Gen (R ⊗ dP.dual) (runit P) dR.dual).inv) ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
          ((k8Gen (R ⊗ dP.dual) (𝟙 P ⊗ₘ dS.ev) dR.dual).inv ▷ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))) ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (((k8Gen (R ⊗ dP.dual) (assoc P dS.dual S) dR.dual).inv ▷
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))) ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (((tensorFun B).map₂ ((pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
              (tensorRightComp (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)
                ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
                  assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv ≫
              (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁
                ((tensorRightComp (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)
                    (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv ≫
                  ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
                    (tensorRightComp (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) dR.dual).inv)) ▷
            (((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual)))) ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
            (((tensorRightComp (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 P ⊗ₘ dS.ev)) dR.dual).hom ≫
                (tensorFun B).map₂ ((k16Gen (R ⊗ dP.dual) P dS.ev).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫
                (tensorRightComp (𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) (assoc (R ⊗ dP.dual) P (unitObj B)) dR.dual).inv) ▷
              ((𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) ⊗ₘ 𝟙 dR.dual))) ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
            ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
              ((tensorRightComp (assoc (R ⊗ dP.dual) P (unitObj B)) (𝟙 (R ⊗ dP.dual) ⊗ₘ runit P) dR.dual).hom ≫
                (tensorFun B).map₂ ((rightTwoUnitor (R ⊗ dP.dual) P).inv ×ₘ 𝟙 (𝟙 dR.dual)))) ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            (((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 ((R ⊗ dP.dual) ⊗ P) ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁
          (k9Gen (blockClose dP R) dR.dual).hom) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            (((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
          ((k10Gen dS.ev (blockClose dP R) dR.dual).hom ▷ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            (((k11Gen dS.dual S (blockClose dP R) dR.dual).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        ((pentShiftLeft (R ⊗ dP.dual) (P ⊗ dS.dual) S dR.dual).hom ▷
          ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ≫ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
            (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ assocInv ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) S dR.dual ◁
          (((tensorRightComp (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) dR.dual).hom ≫
              (tensorFun B).map₂ ((assocUnit (R ⊗ dP.dual) (P ⊗ dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫
              ((tensorFun B).mapId (((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ S, dR.dual)).hom) ▷
            (((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
              (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)))) ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁
          ((k6Gen (assocInv (R ⊗ dP.dual) P dS.dual) S dR.dual).hom ▷
            (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (k12Gen dS.dual S (blockClose dP R) dR.dual).hom) ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁
          (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ ((braidNat (blockClose dS R) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁
          ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv) ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
            ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁
            ((rightTwoUnitor dR.dual R).inv ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (k18 dR).hom) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
            ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((((tensorIdRight ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom) ▷
          (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁
          ((braidNat (((blockClose dP R) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)).hom ▷
            (assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((assocInvNat (𝟙 dR.dual) ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S)).hom ▷ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁
          (((tensorRightComp (𝟙 dR.dual ⊗ₘ ((blockClose dP R) ⊗ₘ 𝟙 dS.dual)) (assocInv dR.dual R dS.dual) S).hom ≫
              (tensorFun B).map₂ ((assocInvNat (𝟙 dR.dual) (blockClose dP R) (𝟙 dS.dual)).hom ×ₘ 𝟙 (𝟙 S)) ≫
              (tensorRightComp (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual) ((𝟙 dR.dual ⊗ₘ (blockClose dP R)) ⊗ₘ 𝟙 dS.dual) S).inv) ▷ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ◁
          ((assocNat (𝟙 dR.dual ⊗ₘ (blockClose dP R)) (𝟙 dS.dual) (𝟙 S)).hom ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ◁ (tensorIdRight (𝟙 dR.dual ⊗ₘ (blockClose dP R)) dS.dual S).hom)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
                ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
              (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                    (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                  ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                      (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                        (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
              (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷
            (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
          (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ
            𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom) ⊗≫
        (botAssembly R dR.dual P dP.dual S dS.dual).inv ▷
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
  rw [evalCloseBot_hom, slotCloseSplit_hom, slotToCarried_hom, boxPastClose_hom, prefixRegroup_hom, evalTailLower_hom_flat,
    omegaBotTail_hom_flat]
  bicategory

end Cattrace.ShadowDatum
