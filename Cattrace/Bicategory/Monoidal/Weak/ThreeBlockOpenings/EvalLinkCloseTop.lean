import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkBraidGrouping

/-!
# The evaluation link, part 2: the top closing isomorphism and its cells in `hom` form

For `lem_three_block_openings_eval_link` (steps T1-T3 of EVAL_LINK_PLAN.md): the `≪⊗≫`-glued isomorphisms `evalCloseTop` (bc's `LowerLevels`),
`strandShiftSecond` (`ShadowThreeBlockOpeningCells`) read as `⊗≫`-chains of their whiskered cells (`bicategoricalIsoComp` unfolded, the coherence
cells normalized by `bicategory`) — the forms the comparison with the bottom order rewrites. Needs only the top side and the words. Over
`[SymmetricMonoidalBicategoryWeak B]`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- `strandShiftSecond` in `hom` form: the five crossings of the cyclic shift's factors (`assocInvNat`, `braidNat`, `assocInvNat` with
`tensorIdLeft`, `blockInterchange`, `assocNat` with `tensorIdLeft⁻¹`) as a `⊗≫`-chain. -/
theorem strandShiftSecond_hom (X X' Y Y' Z : B) (f : Z ⟶ Y) :
    (strandShiftSecond X X' Y Y' Z f).hom =
      𝟙 _ ⊗≫
        (assocInvNat (𝟙 (X ⊗ Y')) f (𝟙 X')).hom ▷
          (braid ((X ⊗ Y') ⊗ Y) X' ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗≫
        assocInv (X ⊗ Y') Z X' ◁
          ((braidNat (𝟙 (X ⊗ Y') ⊗ₘ f) (𝟙 X')).hom ▷
            (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ⊗≫
        assocInv (X ⊗ Y') Z X' ◁ braid ((X ⊗ Y') ⊗ Z) X' ◁
          (((assocInvNat (𝟙 X') (𝟙 (X ⊗ Y')) f).hom ≫ assocInv X' (X ⊗ Y') Z ◁ (tensorIdLeft X' (X ⊗ Y') f).hom) ▷
            ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ⊗≫
        assocInv (X ⊗ Y') Z X' ◁ braid ((X ⊗ Y') ⊗ Z) X' ◁ assocInv X' (X ⊗ Y') Z ◁
          ((blockInterchange (assocInv X' X Y') f).hom ▷ assoc (X' ⊗ X) Y' Y) ⊗≫
        assocInv (X ⊗ Y') Z X' ◁ braid ((X ⊗ Y') ⊗ Z) X' ◁ assocInv X' (X ⊗ Y') Z ◁ (assocInv X' X Y' ⊗ₘ 𝟙 Z) ◁
          ((tensorIdLeft (X' ⊗ X) Y' f).inv ▷ assoc (X' ⊗ X) Y' Y ≫ (assocNat (𝟙 (X' ⊗ X)) (𝟙 Y') f).hom) ⊗≫ 𝟙 _ := by
  simp only [strandShiftSecond, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `evalCloseTop` in `hom` form: the closing word of `P` split (two `tensorRightComp⁻¹`), `evalTailLower dR dP` (k14-k20 at the pair `P`),
`omegaTopTail dR dS dP` (the closing word of `S` through the shift, closed), and the regrouping read back as the skeleton's cells
(`closeRebracket⁻¹` in the slot, `tensorLeftComp⁻¹`), as a `⊗≫`-chain of the whiskered cells. -/
theorem evalCloseTop_hom :
    (evalCloseTop dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          assocInv (R ⊗ dP.dual) P dR.dual ◁
            ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁
            ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (evalTailLower dR dP).hom ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (omegaTopTail dR dS dP).hom ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [evalCloseTop, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `evalTailLower dR dS` (k14-k20 at the pair `S` inside `R`) in `hom` form: a `⊗≫`-chain of the seven whiskered cells
k14, k15 (`pentagonInvPair`), k16, k17 (`rightTwoUnitor⁻¹`), k18, k19 (`unitBlockMerge`), k20 (`unitorsAgreeIso⁻¹`). -/
theorem evalTailLower_hom {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) :
    (evalTailLower dR dS).hom =
      𝟙 _ ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ ((k14 dR dS).hom ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
            ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁
            ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (k18 dR).hom ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
            ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B)) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ := by
  simp only [evalTailLower, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `omegaTopTail dR dS dP` in `hom` form: `strandShiftSecond` at `blockClose dS P`, the closing word isolated inside `E'_R ⊗ (−)`
(`tensorIdCompLeft`), closed there (`closeOpen dP dS` in the slot), and distributed (`tensorIdCompLeft⁻¹` three times, `compTensorLeftId⁻¹`,
`tensorLeftComp₃`), as a `⊗≫`-chain. -/
theorem omegaTopTail_hom :
    (omegaTopTail dR dS dP).hom =
      𝟙 _ ⊗≫
        (strandShiftSecond R dR.dual P dP.dual ((P ⊗ dS.dual) ⊗ S) (blockClose dS P)).hom ▷
          ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S)
            ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷
            lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
            (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
            ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷
              lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁
            ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
              (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `evalTailLower dR dS` with k14 inlined (`k14_hom`): the crossing `braidNat (blockClose dS R) U_{R'}` exposed between its two triple
tensorators, then k15-k20 — the form in which the two crossings of a route are brought together (T3 of EVAL_LINK_PLAN.md). -/
theorem evalTailLower_hom_flat {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) :
    (evalTailLower dR dS).hom =
      𝟙 _ ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁
          (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ ((braidNat (blockClose dS R) (𝟙 dR.dual)).hom ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁
          ((braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv) ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
            ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁
            ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (k18 dR).hom ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
            ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B)) ⊗≫
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
          (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ := by
  rw [evalTailLower_hom, k14_hom]
  bicategory

/-- `omegaTopTail dR dS dP` with `strandShiftSecond` inlined (`strandShiftSecond_hom`): the crossing
`braidNat (U_{R⊗P'} ⊗ blockClose dS P) U_{R'}` exposed among the shift's five crossings, then the closing and the distribution. -/
theorem omegaTopTail_hom_flat :
    (omegaTopTail dR dS dP).hom =
      𝟙 _ ⊗≫
        ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷
          (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
            assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)).hom ▷
            (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷
          ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫
              assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷
            ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁
            ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P)) ▷
          ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
        (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁
            ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫
              (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S)
            ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷
            lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
            (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
            ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷
              lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁
            ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
              (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  rw [omegaTopTail_hom, strandShiftSecond_hom]
  bicategory

/-- `evalCloseTop` fully flattened: every atomic cell of the top route in its whisker context (`evalCloseTop_hom` with `evalTailLower_hom_flat`
at the pair `P` and `omegaTopTail_hom_flat` inlined), 25 cells — the chain on which T3 (the two crossings brought together) is performed. -/
theorem evalCloseTop_hom_flat :
    (evalCloseTop dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          assocInv (R ⊗ dP.dual) P dR.dual ◁
            ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁
            ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁
          (((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ ((braidNat (blockClose dP R) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁
          ((braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv) ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁
          ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁
          (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁
            ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁
          (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁
            ((rightTwoUnitor dR.dual R).inv ▷ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁
          (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁
          (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁
            ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁
          (assocInv (R ⊗ dP.dual) P dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁
          (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷
          (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
            assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)).hom ▷
            (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷
          ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫
              assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷
            ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁
            ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P)) ▷
          ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁
            ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫
              (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S)
            ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷
            lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
            (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
            ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷
              lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
          (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁
            ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)
              (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
          ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  rw [evalCloseTop_hom, evalTailLower_hom_flat, omegaTopTail_hom_flat]
  bicategory

set_option maxHeartbeats 1600000 in
/-- T3, step 1: in `evalCloseTop_hom_flat` the cell S1 = `assocInvNat (U_{R⊗P'}, blockClose dS P, U_{R'})` (the first cell of
`strandShiftSecond`, acting on the factors BEFORE `a•_{R⊗P',P,R'}`) is moved in front of Ψ = k14's three cells and k15-k20 at the pair `P`
(acting on the factors after `a•`): `whisker_exchange` once, after regrouping Ψ as `(pre₂ ≫ a•) ◁ Ψ''`. -/
theorem evalCloseTop_hom_s1 :
    (evalCloseTop dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷ ((((assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ≫
            (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual)) ◁
              ((((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
              ((braidNat (blockClose dP R) (𝟙 dR.dual)).hom ▷ dR.ev) ⊗≫
              ((braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv) ▷ dR.ev) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)).hom ▷ (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  calc (evalCloseTop dR dS dP).hom
      = 𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          (((𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (R ⊗ dP.dual) P dR.dual) ◁
              ((((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
              ((braidNat (blockClose dP R) (𝟙 dR.dual)).hom ▷ dR.ev) ⊗≫
              ((braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ (tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv) ▷ dR.ev) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫
              braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv) ≫
            (assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷ (braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫ assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)).hom ▷ (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [evalCloseTop_hom_flat]
        bicategory
    _ = _ := by
        rw [whisker_exchange]

set_option maxHeartbeats 1600000 in
/-- T3, step 2: the second crossing S2 = `braidNat (U_{R⊗P'} ⊗ blockClose dS P) U_{R'}` (acting on `((U ⊗ bcS) ⊗ U) ⊙ b_{(R⊗P')⊗P,R'}`) is moved
in front of Ψ₂ = χ₃'⁻¹ and k15-k20 at the pair `P` (acting after that braid): `whisker_exchange` once more, after regrouping Ψ₂ as
`(((U ⊗ bcS) ⊗ U) ≫ b) ◁ Φ`. Now the two crossings and k14's first tensorator are adjacent. -/
theorem evalCloseTop_hom_s2 :
    (evalCloseTop dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷ ((((assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ≫
            (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual)) ◁ ((((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev) ⊗≫ ((braidNat (blockClose dP R) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
            assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
              ((braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)).hom ▷ ((𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ≫ (𝟙 R ⊗ₘ dP.ev) ≫ runit R)) ≫ dR.ev) ≫
              (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P))) ◁
                (((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫
                ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
  calc (evalCloseTop dR dS dP).hom
      = 𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ ((tensorRightComp (assoc R dP.dual P) ((𝟙 R ⊗ₘ dP.ev) ≫ runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ◁ assocInv (R ⊗ dP.dual) P dR.dual ◁ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((assocInvNat (𝟙 (R ⊗ dP.dual)) (blockClose dS P) (𝟙 dR.dual)).hom ▷ ((((assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev) ≫
            (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual)) ◁ ((((tensorRightComp₃ (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev) ⊗≫ ((braidNat (blockClose dP R) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
            assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
              ((((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ⊗ₘ 𝟙 dR.dual) ≫ braid ((R ⊗ dP.dual) ⊗ P) dR.dual) ◁
                (((tensorLeftComp₃ dR.dual (assoc R dP.dual P) (𝟙 R ⊗ₘ dP.ev) (runit R)).inv ▷ dR.ev) ⊗≫
                ((pentagonInvPair dR.dual R dP.dual P).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dP.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((k16 dR dP).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.ev) ◁ (k18 dR).hom ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ ((unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B)) ⊗≫
                assocInv dR.dual (R ⊗ dP.dual) P ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁ assoc (dR.dual ⊗ R) dP.dual P ◁ (dR.ev ⊗ₘ dP.ev) ◁ unitorsAgreeIso.inv) ≫
              (braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)).hom ▷ (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (((assocInvNat (𝟙 dR.dual) (𝟙 (R ⊗ dP.dual)) (blockClose dS P)).hom ≫ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (tensorIdLeft dR.dual (R ⊗ dP.dual) (blockClose dS P)).hom) ▷ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P))) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ ((blockInterchange (assocInv dR.dual R dP.dual) (blockClose dS P)).hom ▷ assoc (dR.dual ⊗ R) dP.dual P)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ ((assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ assocInv dR.dual (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) ◁ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S)) ◁ ((tensorIdLeft (dR.dual ⊗ R) dP.dual (blockClose dS P)).inv ▷ assoc (dR.dual ⊗ R) dP.dual P ≫ (assocNat (𝟙 (dR.dual ⊗ R)) (𝟙 dP.dual) (blockClose dS P)).hom)) ▷ ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ blockClose dS P) dP.ev).hom ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ (closeOpen dP dS).hom) ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((tensorIdCompLeft dR.ev (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ ((tensorIdCompLeft dR.ev (assoc (dP.dual ⊗ P) dS.dual S) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ◁ ((compTensorLeftId dR.ev (dP.ev ⊗ₘ dS.ev) (lunit (unitObj B))).inv ▷ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp₃ (dR.dual ⊗ R) (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (closeRebracket P dP.dual S dS.dual).inv) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ ((tensorLeftComp (dR.dual ⊗ R) (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [evalCloseTop_hom_s1]
        bicategory
    _ = _ := by
        rw [whisker_exchange]

end Cattrace.ShadowDatum
