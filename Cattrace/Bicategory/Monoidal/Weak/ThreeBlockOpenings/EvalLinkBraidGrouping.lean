import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Lower
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# The evaluation link, part 1: the braiding at the composite closing 1-cell, P-grouping (top order)

For `lem_three_block_openings_eval_link` (design CANONICAL_FORMS.md v3.3 §3 row 3; proof step (1)): in the top order the two closing words
`blockClose dP R` (k14 of `evalTailLower dR dP`) and `U_{R⊗P'} ⊗ blockClose dS P` (`strandShiftSecond`'s `braidNat`) cross the braiding
`b_{−,R'}` one after the other; the pseudonaturality 2-cell of `b` at the COMPOSITE closing 1-cell `(U_{R⊗P'} ⊗ blockClose dS P) ⊙ blockClose dP R`
(with `U_{R'}`) is their pasting (`squarePaste`) with the tensorator constraints in front and behind (`braidNat_comp`, `braidNat_natural` for the
unit `U_{R'} = U_{R'} ⊙ U_{R'}`). Needs only the words; over `[SymmetricMonoidalBicategoryWeak B]`, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- The composite closing 1-cell of the top order, P-grouping: `(U_{R⊗P'} ⊗ blockClose dS P) ⊙ blockClose dP R : (R ⊗ P') ⊗ ((P ⊗ S') ⊗ S) ⟶ R`. -/
abbrev closingCompTop : (R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S) ⟶ R :=
  (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ≫ blockClose dP R

/-- `braidNat` at a composite with `U_{R'}` in the other slot is `braidNat` at the composite with `U_{R'} ⊙ U_{R'}`, the unit `λ_{U_{R'}}`
carried through (`braidNat_natural` at `(𝟙, λ_{U_{R'}})`). -/
theorem braidNat_id_unit_hom {X X' : B} (f : X ⟶ X') (W : B) :
    (braidNat f (𝟙 W)).hom =
      (tensorFun B).map₂ (𝟙 f ×ₘ (λ_ (𝟙 W)).inv) ▷ braid X' W ≫ (braidNat f (𝟙 W ≫ 𝟙 W)).hom ≫
        braid X W ◁ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 f) := by
  have n := braidNat_natural (𝟙 f) (λ_ (𝟙 W)).hom
  rw [← n, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id,
    Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]

/-- **The braiding at the composite closing 1-cell (P-grouping).** `braidNat (closingCompTop) U_{R'}` is the pasting of
`braidNat (U_{R⊗P'} ⊗ blockClose dS P) U_{R'}` (the cell of `strandShiftSecond`) and `braidNat (blockClose dP R) U_{R'}` (the cell of k14 at the
pair `P`), with the constraints `λ_{U_{R'}}⁻¹` and the tensorator `χ` of `⊗` in front and `χ⁻¹`, `λ_{U_{R'}}` behind. -/
theorem braidNat_closingCompTop_hom :
    (braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom =
      (tensorFun B).map₂ (𝟙 (closingCompTop dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ braid R dR.dual ≫
        ((tensorFun B).mapComp ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ×ₘ 𝟙 dR.dual) (blockClose dP R ×ₘ 𝟙 dR.dual)).hom ▷
          braid R dR.dual ≫
        (squarePaste (braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)) (braidNat (blockClose dP R) (𝟙 dR.dual))).hom ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).inv ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompTop dS dP)) := by
  rw [braidNat_id_unit_hom, braidNat_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]

/-- k14 at the pair `S` inside `R` in `hom` form: the triple tensorator in front, `braidNat (blockClose dS R) U_{R'}` (the crossing of the closing
word), the triple tensorator behind — glued by the coherence `⊗≫` (its definition read through `bicategoricalIsoComp`). -/
theorem k14_hom :
    (k14 dR dS).hom =
      𝟙 _ ⊗≫ (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual ⊗≫
        (braidNat (blockClose dS R) (𝟙 dR.dual)).hom ⊗≫
        braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv ⊗≫ 𝟙 _ := by
  simp only [k14, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The composite closing 1-cell of the bottom order, S-grouping (bc's `evalCloseBot` after `prefixRegroup`): the P-word in the carried
position, then the S-word carrying `R`: `((blockClose dP R ⊗ U_{S'}) ⊗ U_S) ⊙ blockClose dS R : (((R ⊗ P') ⊗ P) ⊗ S') ⊗ S ⟶ R`. -/
abbrev closingCompBot : (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S ⟶ R :=
  ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ≫ blockClose dS R

/-- **The braiding at the composite closing 1-cell (S-grouping).** `braidNat (closingCompBot) U_{R'}` is the pasting of
`braidNat ((blockClose dP R ⊗ U_{S'}) ⊗ U_S) U_{R'}` (the cell of `strandShiftFirst` in `omegaBotTail`) and `braidNat (blockClose dS R) U_{R'}`
(the cell of k14 at the pair `S`, `evalTailLower dR dS`), with the constraints in front and behind. -/
theorem braidNat_closingCompBot_hom :
    (braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom =
      (tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ braid R dR.dual ≫
        ((tensorFun B).mapComp (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ×ₘ 𝟙 dR.dual) (blockClose dS R ×ₘ 𝟙 dR.dual)).hom ▷
          braid R dR.dual ≫
        (squarePaste (braidNat ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)) (braidNat (blockClose dS R) (𝟙 dR.dual))).hom ≫
        braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ×ₘ blockClose dS R)).inv ≫
        braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompBot dS dP)) := by
  rw [braidNat_id_unit_hom, braidNat_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]

/-- The pasting of the top route's two crossings (`squarePaste` of `braidNat (U ⊗ bcS) U_{R'}` and `braidNat bcP U_{R'}`, the order of the route)
IS the crossing of the composite closing word `closingCompTop`, conjugated by the two-factor tensorator `χ` and the unit `λ_{U_{R'}}` on both sides
(`braidNat_closingCompTop_hom` solved for the pasting). -/
theorem squarePaste_closingCompTop_hom :
    (squarePaste (braidNat (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) (𝟙 dR.dual)) (braidNat (blockClose dP R) (𝟙 dR.dual))).hom =
      ((tensorFun B).mapComp ((𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P) ×ₘ 𝟙 dR.dual) (blockClose dP R ×ₘ 𝟙 dR.dual)).inv ▷ braid R dR.dual ≫
        (tensorFun B).map₂ (𝟙 (closingCompTop dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual ≫
        (braidNat (closingCompTop dS dP) (𝟙 dR.dual)).hom ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ (𝟙 (R ⊗ dP.dual) ⊗ₘ blockClose dS P)) (𝟙 dR.dual ×ₘ blockClose dP R)).hom := by
  rw [braidNat_closingCompTop_hom]
  have e1 : ((tensorFun B).map₂ (𝟙 (closingCompTop dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual ≫
        (tensorFun B).map₂ (𝟙 (closingCompTop dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ braid R dR.dual :
        ((closingCompTop dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual)) ≫ braid R dR.dual ⟶ ((closingCompTop dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual)) ≫ braid R dR.dual) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id,
      PrelaxFunctor.map₂_id, id_whiskerRight]
  have e2 : (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompTop dS dP)) ≫
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompTop dS dP)) :
        braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ≫ ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompTop dS dP)) ⟶ braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ≫ ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompTop dS dP))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id,
      PrelaxFunctor.map₂_id, whiskerLeft_id]
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    reassoc_of% e2, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

/-- The bottom route's twin: the pasting of `braidNat ((bcP ⊗ U) ⊗ U) U_{R'}` and `braidNat (blockClose dS R) U_{R'}` is the crossing of
`closingCompBot`, conjugated by `χ` and `λ_{U_{R'}}`. -/
theorem squarePaste_closingCompBot_hom :
    (squarePaste (braidNat ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)) (braidNat (blockClose dS R) (𝟙 dR.dual))).hom =
      ((tensorFun B).mapComp (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ×ₘ 𝟙 dR.dual) (blockClose dS R ×ₘ 𝟙 dR.dual)).inv ▷ braid R dR.dual ≫
        (tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual ≫
        (braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom ≫
        braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBot dS dP)) ≫
        braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ×ₘ blockClose dS R)).hom := by
  rw [braidNat_closingCompBot_hom]
  have e1 : ((tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual ≫
        (tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).inv) ▷ braid R dR.dual :
        ((closingCompBot dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual)) ≫ braid R dR.dual ⟶ ((closingCompBot dS dP) ⊗ₘ (𝟙 dR.dual ≫ 𝟙 dR.dual)) ≫ braid R dR.dual) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id,
      PrelaxFunctor.map₂_id, id_whiskerRight]
  have e2 : (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).hom ×ₘ 𝟙 (closingCompBot dS dP)) ≫
        braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBot dS dP)) :
        braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompBot dS dP)) ⟶ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ ((𝟙 dR.dual ≫ 𝟙 dR.dual) ⊗ₘ (closingCompBot dS dP))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id,
      PrelaxFunctor.map₂_id, whiskerLeft_id]
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    reassoc_of% e2, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end Cattrace.ShadowDatum
