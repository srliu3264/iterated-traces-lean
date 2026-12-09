import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp

/-!
# `evalGen` at a composite evaluator `ℓ ⊙ u`: the evaluator shifts

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, the evaluator-shift bricks). `evalGen (ℓ ≫ u) g` for any 1-cell `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`
between the pairs is `σ ▷ u`, then `(ℓ ⊗ U_A) ◁ evalGen u g`, then the merge `tensorIdCompRight g ℓ u`, where `σ` carries the slot block
`a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X)` past `ℓ` and is compatible with the evaluation of the slot up to the unit of the pair
(`evalWindow⁻¹`: `k16Gen` then `ρ⁻¹`; `evalWindow` is rightB's name and definition, shared with its consumers) and the unit merges
(`evalGen_comp_evaluator_of_shift`). The canonical such `σ` is `shiftCell ℓ g` (`evalWindow⁻¹`, `runitNat ℓ⁻¹`, `blockInterchange ℓ g`, `evalWindow`), compatible by the definition of `blockInterchange`
(`evalGen_comp_evaluator_shift`, proved for every `ℓ`). The content of each shift brick is then the reading of `shiftCell ℓ g` in
structural letters for the letter `ℓ` at hand: `EvalGenShiftLetters.lean` (`ℓ = a•_{X',M,W}`, `f ⊗ U_W`, `a_{N,Z,W}`).
Binder `MonoidalBicategoryWeak`. G2 hand et, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The first two steps of `evalGen` (`k16Gen`, `ρ⁻¹`) as one iso, read backwards: the slot block `(U_{X'⊗X} ⊗ g) ⊙ R_{X'⊗X}` of the pair
as a whole is the window `a ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ R_X)` of its factors (rightB's definition, `bricks_e`; one notion for all
consumers). -/
def evalWindow (X' X : B) {A : B} (g : A ⟶ unitObj B) :
    (𝟙 (X' ⊗ X) ⊗ₘ g) ≫ runit (X' ⊗ X) ≅ assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X) :=
  whiskerLeftIso (𝟙 (X' ⊗ X) ⊗ₘ g) (rightTwoUnitor X' X) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (k16Gen X' X g).symm (𝟙 X' ⊗ₘ runit X) ≪≫ α_ _ _ _

/-- `evalWindow⁻¹` letter by letter: `k16Gen X' X g` then `ρ_{X',X}⁻¹` (the first two steps of `evalGen`). -/
theorem evalWindow_inv (X' X : B) {A : B} (g : A ⟶ unitObj B) :
    (evalWindow X' X g).inv =
      (α_ _ _ _).inv ≫ (k16Gen X' X g).hom ▷ (𝟙 X' ⊗ₘ runit X) ≫ (α_ _ _ _).hom ≫
        (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (rightTwoUnitor X' X).inv := by
  simp [evalWindow]

/-- `evalGen u g` is `evalWindow⁻¹` followed by `R`'s naturality at `u` and the merge `unitBlockMerge u g`. -/
theorem evalGen_eq_evalWindow {X' X T A : B} (u : X' ⊗ X ⟶ T) (g : A ⟶ unitObj B) :
    evalGen u g =
      𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ u ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat u).inv ⊗≫
        (unitBlockMerge u g).hom ▷ runit T ⊗≫ 𝟙 _ := by
  simp only [evalGen, evalWindow_inv]
  bicategory

/-- **The evaluator shift, reduced to its content.** For `ℓ : X' ⊗ X ⟶ Y' ⊗ Y` and a 2-cell `σ` carrying the slot block past `ℓ`,
compatible with the windows (`hσ`: both ways from the slot block followed by `ℓ` to `(ℓ ⊗ g) ⊙ r_{Y'⊗Y}` agree),
`evalGen (ℓ ⊙ u) g` is `σ ▷ u`, `(ℓ ⊗ U_A) ◁ evalGen u g` and the merge `tensorIdCompRight g ℓ u`. -/
theorem evalGen_comp_evaluator_of_shift {X' X Y' Y T A : B} (ℓ : X' ⊗ X ⟶ Y' ⊗ Y) (u : Y' ⊗ Y ⟶ T) (g : A ⟶ unitObj B)
    (σ : (assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ ⟶
      (ℓ ⊗ₘ 𝟙 A) ≫ (assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)))
    (hσ : 𝟙 ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ) ⊗≫ (evalWindow X' X g).inv ▷ ℓ ⊗≫
        (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat ℓ).inv ⊗≫ (unitBlockMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫
        𝟙 ((ℓ ⊗ₘ g) ≫ runit (Y' ⊗ Y)) =
      𝟙 ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ) ⊗≫ σ ⊗≫ (ℓ ⊗ₘ 𝟙 A) ◁ (evalWindow Y' Y g).inv ⊗≫
        (blockUnitMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫ 𝟙 ((ℓ ⊗ₘ g) ≫ runit (Y' ⊗ Y))) :
    evalGen (ℓ ≫ u) g =
      𝟙 _ ⊗≫ σ ▷ u ⊗≫ (ℓ ⊗ₘ 𝟙 A) ◁ evalGen u g ⊗≫ (tensorIdCompRight g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
  have hT := blockUnitMerge_compTensorRightId ℓ u g
  rw [evalGen_eq_evalWindow, evalGen_eq_evalWindow, runitNat_comp_inv, unitBlockMerge_comp_left]
  calc _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ (ℓ ≫ u) ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((runitNat ℓ).inv ▷ u) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((ℓ ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat u).inv) ⊗≫
          (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (((tensorRightComp ℓ u (unitObj B)).hom ≫ (tensorRightComp ℓ u (unitObj B)).inv) ▷ runit T) ⊗≫
          (unitBlockMerge ℓ g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ▷ runit T ⊗≫ (compTensorRightId g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ (ℓ ≫ u) ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((runitNat ℓ).inv ▷ u) ⊗≫
          (((𝟙 (X' ⊗ X) ⊗ₘ g) ≫ (ℓ ⊗ₘ 𝟙 (unitObj B))) ◁ (runitNat u).inv ≫
            (unitBlockMerge ℓ g).hom ▷ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ runit T)) ⊗≫
          (compTensorRightId g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ (ℓ ≫ u) ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ ((runitNat ℓ).inv ▷ u) ⊗≫
          ((unitBlockMerge ℓ g).hom ▷ (runit (Y' ⊗ Y) ≫ u) ≫ (ℓ ⊗ₘ g) ◁ (runitNat u).inv) ⊗≫
          (compTensorRightId g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (unitBlockMerge ℓ g).hom (runitNat u).inv]
    _ = 𝟙 _ ⊗≫ (𝟙 ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ) ⊗≫ (evalWindow X' X g).inv ▷ ℓ ⊗≫
            (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat ℓ).inv ⊗≫ (unitBlockMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫
            𝟙 ((ℓ ⊗ₘ g) ≫ runit (Y' ⊗ Y))) ▷ u ⊗≫
          (ℓ ⊗ₘ g) ◁ (runitNat u).inv ⊗≫ (compTensorRightId g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ) ⊗≫ σ ⊗≫
            (ℓ ⊗ₘ 𝟙 A) ◁ (evalWindow Y' Y g).inv ⊗≫ (blockUnitMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫
            𝟙 ((ℓ ⊗ₘ g) ≫ runit (Y' ⊗ Y))) ▷ u ⊗≫
          (ℓ ⊗ₘ g) ◁ (runitNat u).inv ⊗≫ (compTensorRightId g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [hσ]
    _ = 𝟙 _ ⊗≫ σ ▷ u ⊗≫ (ℓ ⊗ₘ 𝟙 A) ◁ ((evalWindow Y' Y g).inv ▷ u) ⊗≫
          ((blockUnitMerge ℓ g).hom ▷ (runit (Y' ⊗ Y) ≫ u) ≫ (ℓ ⊗ₘ g) ◁ (runitNat u).inv) ⊗≫
          (compTensorRightId g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ σ ▷ u ⊗≫ (ℓ ⊗ₘ 𝟙 A) ◁ ((evalWindow Y' Y g).inv ▷ u) ⊗≫
          (((ℓ ⊗ₘ 𝟙 A) ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ g)) ◁ (runitNat u).inv ≫
            (blockUnitMerge ℓ g).hom ▷ ((u ⊗ₘ 𝟙 (unitObj B)) ≫ runit T)) ⊗≫
          (compTensorRightId g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (blockUnitMerge ℓ g).hom (runitNat u).inv]
    _ = 𝟙 _ ⊗≫ σ ▷ u ⊗≫ (ℓ ⊗ₘ 𝟙 A) ◁ ((evalWindow Y' Y g).inv ▷ u) ⊗≫
          (ℓ ⊗ₘ 𝟙 A) ◁ ((𝟙 (Y' ⊗ Y) ⊗ₘ g) ◁ (runitNat u).inv) ⊗≫
          ((α_ _ _ _).inv ≫ (blockUnitMerge ℓ g).hom ▷ (u ⊗ₘ 𝟙 (unitObj B)) ≫ (compTensorRightId g ℓ u).hom) ▷ runit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]
        bicategory

/-- The canonical carrying cell of the slot block past `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`: `evalWindow⁻¹` at `(X', X)`, `R`'s naturality at `ℓ`,
`blockInterchange ℓ g`, `evalWindow` at `(Y', Y)`. -/
def shiftCell {X' X Y' Y A : B} (ℓ : X' ⊗ X ⟶ Y' ⊗ Y) (g : A ⟶ unitObj B) :
    (assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ ⟶
      (ℓ ⊗ₘ 𝟙 A) ≫ (assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) :=
  𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ ℓ ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat ℓ).inv ⊗≫
    (blockInterchange ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫ (ℓ ⊗ₘ 𝟙 A) ◁ (evalWindow Y' Y g).hom ⊗≫ 𝟙 _

/-- `shiftCell ℓ g` is compatible with the windows: the hypothesis of `evalGen_comp_evaluator_of_shift`. -/
theorem shiftCell_compat {X' X Y' Y A : B} (ℓ : X' ⊗ X ⟶ Y' ⊗ Y) (g : A ⟶ unitObj B) :
    𝟙 ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ) ⊗≫ (evalWindow X' X g).inv ▷ ℓ ⊗≫
        (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat ℓ).inv ⊗≫ (unitBlockMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫
        𝟙 ((ℓ ⊗ₘ g) ≫ runit (Y' ⊗ Y)) =
      𝟙 ((assoc X' X A ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ g)) ≫ (𝟙 X' ⊗ₘ runit X)) ≫ ℓ) ⊗≫ shiftCell ℓ g ⊗≫
        (ℓ ⊗ₘ 𝟙 A) ◁ (evalWindow Y' Y g).inv ⊗≫ (blockUnitMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫
        𝟙 ((ℓ ⊗ₘ g) ≫ runit (Y' ⊗ Y)) := by
  symm
  simp only [shiftCell, blockInterchange, Iso.trans_hom, Iso.symm_hom]
  calc _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ ℓ ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat ℓ).inv ⊗≫
          (unitBlockMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫ (blockUnitMerge ℓ g).inv ▷ runit (Y' ⊗ Y) ⊗≫
          (ℓ ⊗ₘ 𝟙 A) ◁ ((evalWindow Y' Y g).hom ≫ (evalWindow Y' Y g).inv) ⊗≫
          (blockUnitMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindow X' X g).inv ▷ ℓ ⊗≫ (𝟙 (X' ⊗ X) ⊗ₘ g) ◁ (runitNat ℓ).inv ⊗≫
          (unitBlockMerge ℓ g).hom ▷ runit (Y' ⊗ Y) ⊗≫
          ((blockUnitMerge ℓ g).inv ≫ (blockUnitMerge ℓ g).hom) ▷ runit (Y' ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        bicategory

/-- **The evaluator shift, generic.** `evalGen (ℓ ⊙ u) g` is `shiftCell ℓ g ▷ u`, `(ℓ ⊗ U_A) ◁ evalGen u g` and the merge
`tensorIdCompRight g ℓ u`, for every `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`. -/
theorem evalGen_comp_evaluator_shift {X' X Y' Y T A : B} (ℓ : X' ⊗ X ⟶ Y' ⊗ Y) (u : Y' ⊗ Y ⟶ T) (g : A ⟶ unitObj B) :
    evalGen (ℓ ≫ u) g =
      𝟙 _ ⊗≫ shiftCell ℓ g ▷ u ⊗≫ (ℓ ⊗ₘ 𝟙 A) ◁ evalGen u g ⊗≫ (tensorIdCompRight g ℓ u).hom ▷ runit T ⊗≫ 𝟙 _ :=
  evalGen_comp_evaluator_of_shift ℓ u g (shiftCell ℓ g) (shiftCell_compat ℓ g)

end Cattrace.MonoidalBicategory
