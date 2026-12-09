import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The evaluation link, upper side, part 1: the braiding at the composite closing 1-cell, P-grouping (top order) — the mirror of `EvalLinkBraidGrouping`

For `lem_three_block_openings_eval_link_upper`: the token-level mirror (CANONICAL_FORMS.md §5: tensor factors reversed, `a ↔ a•`, `L ↔ R`,
`b_{X,Y} ↔ b_{Y,X}`, slot `(−) ⊗ U ↔ U ⊗ (−)`, `blockClose ↦ blockCloseMirror`, `k14 ↦ k14Mirror`, `braidNat f g ↦ braidNat g f`,
`tensorRightComp₃ a b c W ↦ tensorLeftComp₃ W a b c`) of the landed `EvalLinkBraidGrouping` (md5 866d573d), declaration by declaration, the names
lower + `Mirror` (abbrevs, hom forms of mirrored isos) / `_mirror` (the generic lemma). In the top order the two closing words
`blockCloseMirror dP R` (k14° of `evalTailUpper dR dP`) and `blockCloseMirror dS P ⊗ U_{P'⊗R}` (`strandShiftSecondMirror`'s `braidNat`) cross the
braiding `b_{R',−}` one after the other; the pseudonaturality 2-cell of `b` at the COMPOSITE closing 1-cell
`(blockCloseMirror dS P ⊗ U_{P'⊗R}) ⊙ blockCloseMirror dP R` (with `U_{R'}` in the FIRST slot) is their pasting (`squarePaste`) with the tensorator
constraints in front and behind (`braidNat_comp`, `braidNat_natural` for the unit `U_{R'} = U_{R'} ⊙ U_{R'}`). Needs only the words; over
`[SymmetricMonoidalBicategoryWeak B]`, no cast. `k14_hom`'s mirror `k14Mirror_hom` is landed in `EvalLinkMirrorHoms` and is not restated here.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)
  (dP : ShadowDatum .upper P)

/-- Mirror of `closingCompTop` (`EvalLinkBraidGrouping` l. 29, md5 866d573d) under the dictionary of CANONICAL_FORMS.md §5. The composite closing 1-cell of the top order, P-grouping: `(blockCloseMirror dS P ⊗ U_{P'⊗R}) ⊙ blockCloseMirror dP R : (S ⊗ (S' ⊗ P)) ⊗ (P' ⊗ R) ⟶ R`. -/
abbrev closingCompTopMirror :
    (S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R) ⟶
      R :=
  (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ blockCloseMirror dP R

/-- Mirror of `braidNat_id_unit_hom` (`EvalLinkBraidGrouping` l. 34, md5 866d573d) under the dictionary of CANONICAL_FORMS.md §5. `braidNat` at a composite with `U_{R'}` in the other (FIRST) slot is `braidNat` at the composite with `U_{R'} ⊙ U_{R'}`, the unit `λ_{U_{R'}}`
carried through (`braidNat_natural` at `(λ_{U_{R'}}, 𝟙)`). Generic (no eval_link cell). -/
theorem braidNat_id_unit_hom_mirror {X X' : B} (f : X ⟶ X') (W : B) :
    (braidNat (𝟙 W) f).hom =
      (tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 f) ▷ braid W X' ≫ (braidNat (𝟙 W ≫ 𝟙 W) f).hom ≫ braid W X ◁ (tensorFun B).map₂ (𝟙 f ×ₘ (λ_ (𝟙 W)).hom) := by
  have n := braidNat_natural (λ_ (𝟙 W)).hom (𝟙 f)
  rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]

/-- Mirror of `braidNat_closingCompTop_hom` (`EvalLinkBraidGrouping` l. 45, md5 866d573d) under the dictionary of CANONICAL_FORMS.md §5. **The braiding at the composite closing 1-cell (P-grouping), upper side.** `braidNat U_{R'} (closingCompTopMirror)` is the pasting of
`braidNat U_{R'} (blockCloseMirror dS P ⊗ U_{P'⊗R})` (the cell of `strandShiftSecondMirror`) and `braidNat U_{R'} (blockCloseMirror dP R)` (the cell of k14° at the
pair `P`), with the constraints `λ_{U_{R'}}⁻¹` and the tensorator `χ` of `⊗` in front and `χ⁻¹`, `λ_{U_{R'}}` behind. -/
theorem braidNat_closingCompTopMirror_hom :
    (braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom =
      (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTopMirror dS dP)) ▷ braid dR.dual R ≫ ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (𝟙 dR.dual ×ₘ blockCloseMirror dP R)).hom ▷ braid dR.dual R ≫ (squarePaste (braidNat (𝟙 dR.dual) (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (braidNat (𝟙 dR.dual) (blockCloseMirror dP R))).hom ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).inv ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) := by
  rw [braidNat_id_unit_hom_mirror, braidNat_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]

-- the mirror of `k14_hom` is the landed `EvalLinkMirrorHoms.k14Mirror_hom`: cited, not restated.

/-- Mirror of `closingCompBot` (`EvalLinkBraidGrouping` l. 70, md5 866d573d) under the dictionary of CANONICAL_FORMS.md §5. The composite closing 1-cell of the bottom order, S-grouping (bc's `evalCloseBotMirror` after `prefixRegroupMirror`): the P-word in the carried
position, then the S-word carrying `R`: `(U_S ⊗ (U_{S'} ⊗ blockCloseMirror dP R)) ⊙ blockCloseMirror dS R : S ⊗ (S' ⊗ (P ⊗ (P' ⊗ R))) ⟶ R`. -/
abbrev closingCompBotMirror :
    S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) ⟶
      R :=
  (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ blockCloseMirror dS R

/-- Mirror of `braidNat_closingCompBot_hom` (`EvalLinkBraidGrouping` l. 76, md5 866d573d) under the dictionary of CANONICAL_FORMS.md §5. **The braiding at the composite closing 1-cell (S-grouping), upper side.** `braidNat U_{R'} (closingCompBotMirror)` is the pasting of
`braidNat U_{R'} (U_S ⊗ (U_{S'} ⊗ blockCloseMirror dP R))` (the cell of `strandShiftFirstMirror` in `omegaBotTailMirror`) and `braidNat U_{R'} (blockCloseMirror dS R)`
(the cell of k14° at the pair `S`, `evalTailUpper dR dS`), with the constraints in front and behind. -/
theorem braidNat_closingCompBotMirror_hom :
    (braidNat (𝟙 dR.dual) (closingCompBotMirror dS dP)).hom =
      (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBotMirror dS dP)) ▷ braid dR.dual R ≫ ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (𝟙 dR.dual ×ₘ blockCloseMirror dS R)).hom ▷ braid dR.dual R ≫ (squarePaste (braidNat (𝟙 dR.dual) (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (braidNat (𝟙 dR.dual) (blockCloseMirror dS R))).hom ≫ braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ ((tensorFun B).mapComp ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dS R ×ₘ 𝟙 dR.dual)).inv ≫ braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (tensorFun B).map₂ (𝟙 (closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) := by
  rw [braidNat_id_unit_hom_mirror, braidNat_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]

/-- Mirror of `squarePaste_closingCompTop_hom` (`EvalLinkBraidGrouping` l. 92, md5 866d573d) under the dictionary of CANONICAL_FORMS.md §5. The pasting of the top route's two crossings (`squarePaste` of `braidNat U_{R'} (bcS° ⊗ U)` and `braidNat U_{R'} bcP°`, the order of the route)
IS the crossing of the composite closing word `closingCompTopMirror`, conjugated by the two-factor tensorator `χ` and the unit `λ_{U_{R'}}` on both sides
(`braidNat_closingCompTopMirror_hom` solved for the pasting). -/
theorem squarePaste_closingCompTopMirror_hom :
    (squarePaste (braidNat (𝟙 dR.dual) (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (braidNat (𝟙 dR.dual) (blockCloseMirror dP R))).hom =
      ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R))) (𝟙 dR.dual ×ₘ blockCloseMirror dP R)).inv ▷ braid dR.dual R ≫ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompTopMirror dS dP)) ▷ braid dR.dual R ≫ (braidNat (𝟙 dR.dual) (closingCompTopMirror dS dP)).hom ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ ((tensorFun B).mapComp ((blockCloseMirror dS P ⊗ₘ 𝟙 (dP.dual ⊗ R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dP R ×ₘ 𝟙 dR.dual)).hom := by
  rw [braidNat_closingCompTopMirror_hom]
  have e1 : ((tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompTopMirror dS dP)) ▷ braid dR.dual R ≫ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTopMirror dS dP)) ▷ braid dR.dual R : ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompTopMirror dS dP)) ≫ braid dR.dual R ⟶ ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompTopMirror dS dP)) ≫ braid dR.dual R) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight]
  have e2 : (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ≫ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (tensorFun B).map₂ (𝟙 (closingCompTopMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) : braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ≫ ((closingCompTopMirror dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual)) ⟶ braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ≫ ((closingCompTopMirror dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, whiskerLeft_id]
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, reassoc_of% e2, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

/-- Mirror of `squarePaste_closingCompBot_hom` (`EvalLinkBraidGrouping` l. 118, md5 866d573d) under the dictionary of CANONICAL_FORMS.md §5. The bottom route's twin: the pasting of `braidNat U_{R'} (U ⊗ (U ⊗ bcP°))` and `braidNat U_{R'} (blockCloseMirror dS R)` is the crossing of
`closingCompBotMirror`, conjugated by `χ` and `λ_{U_{R'}}`. -/
theorem squarePaste_closingCompBotMirror_hom :
    (squarePaste (braidNat (𝟙 dR.dual) (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (braidNat (𝟙 dR.dual) (blockCloseMirror dS R))).hom =
      ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R))) (𝟙 dR.dual ×ₘ blockCloseMirror dS R)).inv ▷ braid dR.dual R ≫ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompBotMirror dS dP)) ▷ braid dR.dual R ≫ (braidNat (𝟙 dR.dual) (closingCompBotMirror dS dP)).hom ≫ braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (tensorFun B).map₂ (𝟙 (closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ ((tensorFun B).mapComp ((𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ×ₘ 𝟙 dR.dual) (blockCloseMirror dS R ×ₘ 𝟙 dR.dual)).hom := by
  rw [braidNat_closingCompBotMirror_hom]
  have e1 : ((tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompBotMirror dS dP)) ▷ braid dR.dual R ≫ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBotMirror dS dP)) ▷ braid dR.dual R : ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompBotMirror dS dP)) ≫ braid dR.dual R ⟶ ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompBotMirror dS dP)) ≫ braid dR.dual R) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight]
  have e2 : (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (tensorFun B).map₂ (𝟙 (closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ≫ braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ◁ (tensorFun B).map₂ (𝟙 (closingCompBotMirror dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) : braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ ((closingCompBotMirror dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual)) ⟶ braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ ((closingCompBotMirror dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, whiskerLeft_id]
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, reassoc_of% e2, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end Cattrace.ShadowDatum
