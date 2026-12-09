import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdNatural
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells

/-!
# The evaluation link, part L2b: the evaluation of `R` as a function of its slot

For `lem_three_block_openings_eval_link_post` (EVAL_LINK_PLAN.md §5d). The cells k16–k20 of the lower opening evaluate `R` against
`R'` with a block `g : A ⟶ I` in the slot `U_{R'} ⊗ (U_R ⊗ g)`: `evalSlot dR g : a_{R',R,A} ⊙ (U_{R'} ⊗ (U_R ⊗ g)) ⊙ (U_{R'} ⊗ r_R) ⊙ E'_R ⟶ (E'_R ⊗ g) ⊙ L_I`
(the naturality of `a` at `(U_{R'}, U_R, g)` with `U_{R'} ⊗ U_R` normalised, Stay's `ρ`, the naturality of `R` at `E'_R`, `unitBlockMerge`,
`υ_I⁻¹`). It is natural in the slot's 2-cell (`evalSlot_natural`) and S2 at a composite slot `g₁ ⊙ g₂`: the slot split, the
naturality of `a` at `g₁`, the evaluation at `g₂` under `U_{R'⊗R} ⊗ g₁`, and `tensorIdCompLeft E'_R g₁ g₂` (`evalSlot_comp`, with the
merged form `evalSlot_comp'`). `innerS dS dP` is the S-pair evaluated against `P'` with its a-parts rebracketed (`closeOpen`, then
`closeRebracket⁻¹`), the 2-cell `post_top_inner` carries into the slot; `innerS_eq` spells its structural glue.
Over `[SymmetricMonoidalBicategoryWeak B]`. G2 hand rightB, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B} (dR : ShadowDatum .lower R)

/-- The evaluation of `R` against `R'` with the block `g` in the slot: k16 (`k16Gen`), Stay's `ρ_{R',R}` read backwards,
k18, `unitBlockMerge E'_R g`, `υ_I⁻¹`. -/
def evalSlot {A : B} (g : A ⟶ unitObj B) :
    assoc dR.dual R A ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶
      (dR.ev ⊗ₘ g) ≫ lunit (unitObj B) :=
  𝟙 _ ⊗≫ (k16Gen dR.dual R g).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
    (𝟙 (dR.dual ⊗ R) ⊗ₘ g) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
    (𝟙 (dR.dual ⊗ R) ⊗ₘ g) ◁ (k18 dR).hom ⊗≫
    (unitBlockMerge dR.ev g).hom ▷ runit (unitObj B) ⊗≫
    (dR.ev ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _

/-- `evalSlot` is natural in the slot's 2-cell: `(a ◁ ((U_{R'} ⊗ (U_R ⊗ ψ)) ▷ −)) ; evalSlot g' = evalSlot g ; ((E'_R ⊗ ψ) ▷ L_I)`
(`k16Gen_natural`, two whisker exchanges, `unitBlockMerge_natural_right`). -/
theorem evalSlot_natural {A : B} {g g' : A ⟶ unitObj B} (ψ : g ⟶ g') :
    assoc dR.dual R A ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ)) ▷
        ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ≫ evalSlot dR g' =
      evalSlot dR g ≫ (tensorFun B).map₂ (𝟙 dR.ev ×ₘ ψ) ▷ lunit (unitObj B) := by
  have e1 := k16Gen_natural dR.dual R ψ
  have e2 : (𝟙 (dR.dual ⊗ R) ⊗ₘ g) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ψ) ▷ ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) =
      (tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ψ) ▷ ((assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ runit R)) ≫ dR.ev) ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ g') ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) :=
    whisker_exchange _ _
  have e3 := unitBlockMerge_natural_right dR.ev ψ
  have e4 : (dR.ev ⊗ₘ g) ◁ unitorsAgreeIso.inv ≫ (tensorFun B).map₂ (𝟙 dR.ev ×ₘ ψ) ▷ lunit (unitObj B) =
      (tensorFun B).map₂ (𝟙 dR.ev ×ₘ ψ) ▷ runit (unitObj B) ≫ (dR.ev ⊗ₘ g') ◁ unitorsAgreeIso.inv :=
    whisker_exchange _ _
  simp only [evalSlot]
  calc _ = 𝟙 _ ⊗≫
          ((assoc dR.dual R A ◁ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ψ)) ≫
            (k16Gen dR.dual R g').hom) ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g') ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) ⊗≫
          (unitBlockMerge dR.ev g').hom ▷ runit (unitObj B) ⊗≫ (dR.ev ⊗ₘ g') ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen dR.dual R g).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ψ) ▷ ((assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ runit R)) ≫ dR.ev) ≫
            (𝟙 (dR.dual ⊗ R) ⊗ₘ g') ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom)) ⊗≫
          (unitBlockMerge dR.ev g').hom ▷ runit (unitObj B) ⊗≫ (dR.ev ⊗ₘ g') ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ := by
        rw [e1]; bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen dR.dual R g).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ψ) ▷ (dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ (unitBlockMerge dR.ev g').hom) ▷
            runit (unitObj B) ⊗≫
          (dR.ev ⊗ₘ g') ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _ := by
        rw [← e2]; bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen dR.dual R g).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) ⊗≫
          (unitBlockMerge dR.ev g).hom ▷ runit (unitObj B) ⊗≫
          ((tensorFun B).map₂ (𝟙 dR.ev ×ₘ ψ) ▷ runit (unitObj B) ≫ (dR.ev ⊗ₘ g') ◁ unitorsAgreeIso.inv) ⊗≫ 𝟙 _ := by
        rw [e3]; bicategory
    _ = _ := by rw [← e4]; bicategory

/-- S2 for `evalSlot` at a composite slot `g₁ ⊙ g₂`: the slot split (`tensorLeftComp` twice behind `a`), the naturality of `a`
at `g₁` (`k16Gen`), the evaluation at `g₂` under `U_{R'⊗R} ⊗ g₁`, and `tensorIdCompLeft E'_R g₁ g₂` (`k16Gen_comp`,
`unitBlockMerge_comp_right`, two whisker exchanges). -/
theorem evalSlot_comp {A A' : B} (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    evalSlot dR (g₁ ≫ g₂) =
      assoc dR.dual R A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).inv) ≫
          (tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).inv) ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
        (k16Gen dR.dual R g₁).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₂)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ◁ evalSlot dR g₂ ⊗≫
        (tensorIdCompLeft dR.ev g₁ g₂).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
  have e1 : ((𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ g₂)) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) ≫
      (tensorLeftComp (dR.dual ⊗ R) g₁ g₂).hom ▷ ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) =
      (tensorLeftComp (dR.dual ⊗ R) g₁ g₂).hom ▷ ((assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ runit R)) ≫ dR.ev) ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ (g₁ ≫ g₂)) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) :=
    whisker_exchange _ _
  have e2 : ((𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ≫ (dR.ev ⊗ₘ g₂)) ◁ unitorsAgreeIso.inv ≫
      (tensorIdCompLeft dR.ev g₁ g₂).hom ▷ lunit (unitObj B) =
      (tensorIdCompLeft dR.ev g₁ g₂).hom ▷ runit (unitObj B) ≫ (dR.ev ⊗ₘ (g₁ ≫ g₂)) ◁ unitorsAgreeIso.inv :=
    whisker_exchange _ _
  simp only [evalSlot]
  rw [k16Gen_comp, unitBlockMerge_comp_right]
  calc _ = assoc dR.dual R A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).inv) ≫
            (tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).inv) ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (k16Gen dR.dual R g₁).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₂)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ◁ ((k16Gen dR.dual R g₂).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          ((tensorLeftComp (dR.dual ⊗ R) g₁ g₂).hom ▷ ((assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ runit R)) ≫ dR.ev) ≫
            (𝟙 (dR.dual ⊗ R) ⊗ₘ (g₁ ≫ g₂)) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom)) ⊗≫
          (tensorLeftComp (dR.dual ⊗ R) g₁ g₂).inv ▷ ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ◁ ((unitBlockMerge dR.ev g₂).hom ▷ runit (unitObj B)) ⊗≫
          ((tensorIdCompLeft dR.ev g₁ g₂).hom ▷ runit (unitObj B) ≫ (dR.ev ⊗ₘ (g₁ ≫ g₂)) ◁ unitorsAgreeIso.inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = assoc dR.dual R A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).inv) ≫
            (tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).inv) ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (k16Gen dR.dual R g₁).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₂)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ◁ ((k16Gen dR.dual R g₂).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          ((𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ g₂)) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev ≫ (k18 dR).hom) ⊗≫
          ((tensorLeftComp (dR.dual ⊗ R) g₁ g₂).hom ≫ (tensorLeftComp (dR.dual ⊗ R) g₁ g₂).inv) ▷
            ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ◁ ((unitBlockMerge dR.ev g₂).hom ▷ runit (unitObj B)) ⊗≫
          ((𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ≫ (dR.ev ⊗ₘ g₂)) ◁ unitorsAgreeIso.inv ⊗≫
          (tensorIdCompLeft dR.ev g₁ g₂).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [← e1, ← e2]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, id_whiskerRight]; bicategory

/-- `evalSlot_comp` read from the split: `k16Gen` at `g₁`, the evaluation at `g₂` under `U_{R'⊗R} ⊗ g₁` and `tensorIdCompLeft`
are the slot MERGED (`tensorLeftComp` twice behind `a`) followed by the evaluation at `g₁ ⊙ g₂`. -/
theorem evalSlot_comp' {A A' : B} (g₁ : A ⟶ A') (g₂ : A' ⟶ unitObj B) :
    ((k16Gen dR.dual R g₁).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₂)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ◁ evalSlot dR g₂ ⊗≫
        (tensorIdCompLeft dR.ev g₁ g₂).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ :
      (assoc dR.dual R A ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₁))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₂)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶
        (dR.ev ⊗ₘ (g₁ ≫ g₂)) ≫ lunit (unitObj B)) =
      (𝟙 _ ⊗≫ assoc dR.dual R A ◁ (((tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).hom)) ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
        evalSlot dR (g₁ ≫ g₂) :
      (assoc dR.dual R A ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₁))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₂)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev ⟶
        (dR.ev ⊗ₘ (g₁ ≫ g₂)) ≫ lunit (unitObj B)) := by
  have c : (tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).hom) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).inv) ≫
      (tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).inv = 𝟙 _ := by
    slice_lhs 2 3 => rw [← map₂_fst_id_comp, Iso.hom_inv_id]
    rw [show (𝟙 (𝟙 dR.dual) ×ₘ 𝟙 ((𝟙 R ⊗ₘ g₁) ≫ (𝟙 R ⊗ₘ g₂)) :
        (𝟙 dR.dual, (𝟙 R ⊗ₘ g₁) ≫ (𝟙 R ⊗ₘ g₂)) ⟶ (𝟙 dR.dual, (𝟙 R ⊗ₘ g₁) ≫ (𝟙 R ⊗ₘ g₂))) =
        𝟙 (𝟙 dR.dual, (𝟙 R ⊗ₘ g₁) ≫ (𝟙 R ⊗ₘ g₂)) from rfl,
      PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]
  rw [evalSlot_comp]
  symm
  calc _ = 𝟙 _ ⊗≫ assoc dR.dual R A ◁ (((tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).hom) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp R g₁ g₂).inv) ≫
            (tensorLeftComp dR.dual (𝟙 R ⊗ₘ g₁) (𝟙 R ⊗ₘ g₂)).inv) ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
          (k16Gen dR.dual R g₁).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ g₂)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
          (𝟙 (dR.dual ⊗ R) ⊗ₘ g₁) ◁ evalSlot dR g₂ ⊗≫
          (tensorIdCompLeft dR.ev g₁ g₂).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [c, id_whiskerRight, whiskerLeft_id]; bicategory

variable {S P : B} (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- The S-pair evaluated against `P'` with the a-parts rebracketed: `closeOpen dP dS` then `closeRebracket⁻¹`,
`(U_{P'} ⊗ bcS) ⊙ E'_P ⟶ (U_{P'} ⊗ a_{P,S',S}) ⊙ a•_{P',P,S'⊗S} ⊙ (E'_P ⊗ E'_S) ⊙ L_I`. -/
def innerS :
    (𝟙 dP.dual ⊗ₘ blockClose dS P) ≫ dP.ev ⟶
      (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) ≫ assocInv dP.dual P (dS.dual ⊗ S) ≫ (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  (closeOpen dP dS).hom ⊗≫ (closeRebracket P dP.dual S dS.dual).inv ▷ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _

/-- `innerS` with its structural glue spelled: the two associators regrouping `closeOpen`'s target to the source of
`closeRebracket⁻¹ ▷ −`, and the associator after it. -/
theorem innerS_eq :
    innerS dS dP =
      (closeOpen dP dS).hom ≫
        assocInv dP.dual (P ⊗ dS.dual) S ◁ (α_ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)
          ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫
        (α_ (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S)
          ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫
        (closeRebracket P dP.dual S dS.dual).inv ▷ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
        (α_ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S)) ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom := by
  simp only [innerS]
  bicategory

/-- `innerS` in the slot `U_{R'} ⊗ (U_R ⊗ −)` is `closeOpen` in the slot followed by its glue `ψ` in the slot. -/
theorem innerS_slot_eq :
    (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ innerS dS dP)) =
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (closeOpen dP dS).hom)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ
          (assocInv dP.dual (P ⊗ dS.dual) S ◁ (α_ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)
              ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫
            (α_ (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S)
              ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).inv ≫
            (closeRebracket P dP.dual S dS.dual).inv ▷ ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
            (α_ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))
              ((dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))).hom))) :
        (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((𝟙 dP.dual ⊗ₘ blockClose dS P) ≫ dP.ev))) ⟶
          (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S) ≫ assocInv dP.dual P (dS.dual ⊗ S) ≫
            (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) := by
  rw [innerS_eq, map₂_fst_id_comp, map₂_fst_id_comp]

end Cattrace.ShadowDatum
