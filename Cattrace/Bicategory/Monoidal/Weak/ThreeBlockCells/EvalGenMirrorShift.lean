import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorComp

/-!
# `evalGenMirror` at a composite evaluator `ℓ ⊙ u`: the evaluator shifts

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, the evaluator-shift bricks). `evalGenMirror (ℓ ≫ u) g` for any 1-cell `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`
between the pairs is `σ ▷ u`, then `(ℓ ⊗ U_A) ◁ evalGenMirror u g`, then the merge `tensorIdCompLeft g ℓ u`, where `σ` carries the slot block
`a_{X',X,A} ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ r_X)` past `ℓ` and is compatible with the evaluation of the slot up to the unit of the pair
(`evalWindowMirror⁻¹`: `k6Gen` then `ρ⁻¹`; `evalWindowMirror` is rightB's name and definition, shared with its consumers) and the unit merges
(`evalGen_comp_evaluator_of_shift_mirror`). The canonical such `σ` is `shiftCellMirror ℓ g` (`evalWindowMirror⁻¹`, `lunitNat ℓ⁻¹`, `blockInterchange ℓ g`, `evalWindowMirror`), compatible by the definition of `blockInterchange`
(`evalGen_comp_evaluator_shift_mirror`, proved for every `ℓ`). The content of each shift brick is then the reading of `shiftCellMirror ℓ g` in
structural letters for the letter `ℓ` at hand: `EvalGenShiftLetters.lean` (`ℓ = a•_{X',M,W}`, `f ⊗ U_W`, `a_{N,Z,W}`).
Binder `MonoidalBicategoryWeak`. G2 hand et, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The first two steps of `evalGenMirror` (`k6Gen`, `ρ⁻¹`) as one iso, read backwards: the slot block `(U_{X'⊗X} ⊗ g) ⊙ R_{X'⊗X}` of the pair
as a whole is the window `a ⊙ (U_{X'} ⊗ (U_X ⊗ g)) ⊙ (U_{X'} ⊗ R_X)` of its factors (rightB's definition, `bricks_e`; one notion for all
consumers). -/
def evalWindowMirror (X' X : B) {A : B} (g : A ⟶ unitObj B) :
    (g ⊗ₘ 𝟙 (X ⊗ X')) ≫ lunit (X ⊗ X') ≅ assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X') :=
  whiskerLeftIso (g ⊗ₘ 𝟙 (X ⊗ X')) (leftTwoUnitorAssocInv X X').symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (k6Gen g X X').symm (lunit X ⊗ₘ 𝟙 X') ≪≫ α_ _ _ _

/-- `evalWindowMirror⁻¹` letter by letter: `k6Gen X' X g` then `ρ_{X',X}⁻¹` (the first two steps of `evalGenMirror`). -/
theorem evalWindow_inv_mirror (X' X : B) {A : B} (g : A ⟶ unitObj B) :
    (evalWindowMirror X' X g).inv =
      (α_ _ _ _).inv ≫ (k6Gen g X X').hom ▷ (lunit X ⊗ₘ 𝟙 X') ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (leftTwoUnitorAssocInv X X').hom := by
  simp [evalWindowMirror]

/-- `evalGenMirror u g` is `evalWindowMirror⁻¹` followed by `R`'s naturality at `u` and the merge `blockUnitMerge u g`. -/
theorem evalGen_eq_evalWindow_mirror {X' X T A : B} (u : X ⊗ X' ⟶ T) (g : A ⟶ unitObj B) :
    evalGenMirror u g =
      𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ u ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat u).inv ⊗≫
        (blockUnitMerge g u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
  simp only [evalGenMirror, evalWindow_inv_mirror]
  bicategory

/-- **The evaluator shift, reduced to its content.** For `ℓ : X' ⊗ X ⟶ Y' ⊗ Y` and a 2-cell `σ` carrying the slot block past `ℓ`,
compatible with the windows (`hσ`: both ways from the slot block followed by `ℓ` to `(ℓ ⊗ g) ⊙ r_{Y'⊗Y}` agree),
`evalGenMirror (ℓ ⊙ u) g` is `σ ▷ u`, `(ℓ ⊗ U_A) ◁ evalGenMirror u g` and the merge `tensorIdCompLeft g ℓ u`. -/
theorem evalGen_comp_evaluator_of_shift_mirror {X' X Y' Y T A : B} (ℓ : X ⊗ X' ⟶ Y ⊗ Y') (u : Y ⊗ Y' ⟶ T) (g : A ⟶ unitObj B)
    (σ : (assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ ⟶
      (𝟙 A ⊗ₘ ℓ) ≫ (assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')))
    (hσ : 𝟙 ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ) ⊗≫ (evalWindowMirror X' X g).inv ▷ ℓ ⊗≫
        (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat ℓ).inv ⊗≫ (blockUnitMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫
        𝟙 ((g ⊗ₘ ℓ) ≫ lunit (Y ⊗ Y')) =
      𝟙 ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ) ⊗≫ σ ⊗≫ (𝟙 A ⊗ₘ ℓ) ◁ (evalWindowMirror Y' Y g).inv ⊗≫
        (unitBlockMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫ 𝟙 ((g ⊗ₘ ℓ) ≫ lunit (Y ⊗ Y'))) :
    evalGenMirror (ℓ ≫ u) g =
      𝟙 _ ⊗≫ σ ▷ u ⊗≫ (𝟙 A ⊗ₘ ℓ) ◁ evalGenMirror u g ⊗≫ (tensorIdCompLeft g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
  have hT := blockUnitMerge_compTensorRightId_mirror ℓ u g
  rw [evalGen_eq_evalWindow_mirror, evalGen_eq_evalWindow_mirror, runitNat_comp_inv_mirror, blockUnitMerge_comp_right]
  calc _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ (ℓ ≫ u) ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((lunitNat ℓ).inv ▷ u) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((𝟙 (unitObj B) ⊗ₘ ℓ) ◁ (lunitNat u).inv) ⊗≫
          (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (((tensorLeftComp (unitObj B) ℓ u).hom ≫ (tensorLeftComp (unitObj B) ℓ u).inv) ▷ lunit T) ⊗≫
          (blockUnitMerge g ℓ).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ▷ lunit T ⊗≫ (compTensorLeftId g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ (ℓ ≫ u) ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((lunitNat ℓ).inv ▷ u) ⊗≫
          (((g ⊗ₘ 𝟙 (X ⊗ X')) ≫ (𝟙 (unitObj B) ⊗ₘ ℓ)) ◁ (lunitNat u).inv ≫
            (blockUnitMerge g ℓ).hom ▷ ((𝟙 (unitObj B) ⊗ₘ u) ≫ lunit T)) ⊗≫
          (compTensorLeftId g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ (ℓ ≫ u) ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ ((lunitNat ℓ).inv ▷ u) ⊗≫
          ((blockUnitMerge g ℓ).hom ▷ (lunit (Y ⊗ Y') ≫ u) ≫ (g ⊗ₘ ℓ) ◁ (lunitNat u).inv) ⊗≫
          (compTensorLeftId g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (blockUnitMerge g ℓ).hom (lunitNat u).inv]
    _ = 𝟙 _ ⊗≫ (𝟙 ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ) ⊗≫ (evalWindowMirror X' X g).inv ▷ ℓ ⊗≫
            (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat ℓ).inv ⊗≫ (blockUnitMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫
            𝟙 ((g ⊗ₘ ℓ) ≫ lunit (Y ⊗ Y'))) ▷ u ⊗≫
          (g ⊗ₘ ℓ) ◁ (lunitNat u).inv ⊗≫ (compTensorLeftId g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ) ⊗≫ σ ⊗≫
            (𝟙 A ⊗ₘ ℓ) ◁ (evalWindowMirror Y' Y g).inv ⊗≫ (unitBlockMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫
            𝟙 ((g ⊗ₘ ℓ) ≫ lunit (Y ⊗ Y'))) ▷ u ⊗≫
          (g ⊗ₘ ℓ) ◁ (lunitNat u).inv ⊗≫ (compTensorLeftId g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [hσ]
    _ = 𝟙 _ ⊗≫ σ ▷ u ⊗≫ (𝟙 A ⊗ₘ ℓ) ◁ ((evalWindowMirror Y' Y g).inv ▷ u) ⊗≫
          ((unitBlockMerge g ℓ).hom ▷ (lunit (Y ⊗ Y') ≫ u) ≫ (g ⊗ₘ ℓ) ◁ (lunitNat u).inv) ⊗≫
          (compTensorLeftId g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ σ ▷ u ⊗≫ (𝟙 A ⊗ₘ ℓ) ◁ ((evalWindowMirror Y' Y g).inv ▷ u) ⊗≫
          (((𝟙 A ⊗ₘ ℓ) ≫ (g ⊗ₘ 𝟙 (Y ⊗ Y'))) ◁ (lunitNat u).inv ≫
            (unitBlockMerge g ℓ).hom ▷ ((𝟙 (unitObj B) ⊗ₘ u) ≫ lunit T)) ⊗≫
          (compTensorLeftId g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (unitBlockMerge g ℓ).hom (lunitNat u).inv]
    _ = 𝟙 _ ⊗≫ σ ▷ u ⊗≫ (𝟙 A ⊗ₘ ℓ) ◁ ((evalWindowMirror Y' Y g).inv ▷ u) ⊗≫
          (𝟙 A ⊗ₘ ℓ) ◁ ((g ⊗ₘ 𝟙 (Y ⊗ Y')) ◁ (lunitNat u).inv) ⊗≫
          ((α_ _ _ _).inv ≫ (unitBlockMerge g ℓ).hom ▷ (𝟙 (unitObj B) ⊗ₘ u) ≫ (compTensorLeftId g ℓ u).hom) ▷ lunit T ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]
        bicategory

/-- The canonical carrying cell of the slot block past `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`: `evalWindowMirror⁻¹` at `(X', X)`, `R`'s naturality at `ℓ`,
`blockInterchange ℓ g`, `evalWindowMirror` at `(Y', Y)`. -/
def shiftCellMirror {X' X Y' Y A : B} (ℓ : X ⊗ X' ⟶ Y ⊗ Y') (g : A ⟶ unitObj B) :
    (assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ ⟶
      (𝟙 A ⊗ₘ ℓ) ≫ (assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) :=
  𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ ℓ ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat ℓ).inv ⊗≫
    (blockInterchange g ℓ).inv ▷ lunit (Y ⊗ Y') ⊗≫ (𝟙 A ⊗ₘ ℓ) ◁ (evalWindowMirror Y' Y g).hom ⊗≫ 𝟙 _

/-- `shiftCellMirror ℓ g` is compatible with the windows: the hypothesis of `evalGen_comp_evaluator_of_shift_mirror`. -/
theorem shiftCell_compat_mirror {X' X Y' Y A : B} (ℓ : X ⊗ X' ⟶ Y ⊗ Y') (g : A ⟶ unitObj B) :
    𝟙 ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ) ⊗≫ (evalWindowMirror X' X g).inv ▷ ℓ ⊗≫
        (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat ℓ).inv ⊗≫ (blockUnitMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫
        𝟙 ((g ⊗ₘ ℓ) ≫ lunit (Y ⊗ Y')) =
      𝟙 ((assocInv A X X' ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X') ≫ (lunit X ⊗ₘ 𝟙 X')) ≫ ℓ) ⊗≫ shiftCellMirror ℓ g ⊗≫
        (𝟙 A ⊗ₘ ℓ) ◁ (evalWindowMirror Y' Y g).inv ⊗≫ (unitBlockMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫
        𝟙 ((g ⊗ₘ ℓ) ≫ lunit (Y ⊗ Y')) := by
  symm
  simp only [shiftCellMirror, blockInterchange, Iso.trans_inv, Iso.symm_inv]
  calc _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ ℓ ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat ℓ).inv ⊗≫
          (blockUnitMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫ (unitBlockMerge g ℓ).inv ▷ lunit (Y ⊗ Y') ⊗≫
          (𝟙 A ⊗ₘ ℓ) ◁ ((evalWindowMirror Y' Y g).hom ≫ (evalWindowMirror Y' Y g).inv) ⊗≫
          (unitBlockMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindowMirror X' X g).inv ▷ ℓ ⊗≫ (g ⊗ₘ 𝟙 (X ⊗ X')) ◁ (lunitNat ℓ).inv ⊗≫
          (blockUnitMerge g ℓ).hom ▷ lunit (Y ⊗ Y') ⊗≫
          ((unitBlockMerge g ℓ).inv ≫ (unitBlockMerge g ℓ).hom) ▷ lunit (Y ⊗ Y') ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        bicategory

/-- **The evaluator shift, generic.** `evalGenMirror (ℓ ⊙ u) g` is `shiftCellMirror ℓ g ▷ u`, `(ℓ ⊗ U_A) ◁ evalGenMirror u g` and the merge
`tensorIdCompLeft g ℓ u`, for every `ℓ : X' ⊗ X ⟶ Y' ⊗ Y`. -/
theorem evalGen_comp_evaluator_shift_mirror {X' X Y' Y T A : B} (ℓ : X ⊗ X' ⟶ Y ⊗ Y') (u : Y ⊗ Y' ⟶ T) (g : A ⟶ unitObj B) :
    evalGenMirror (ℓ ≫ u) g =
      𝟙 _ ⊗≫ shiftCellMirror ℓ g ▷ u ⊗≫ (𝟙 A ⊗ₘ ℓ) ◁ evalGenMirror u g ⊗≫ (tensorIdCompLeft g ℓ u).hom ▷ lunit T ⊗≫ 𝟙 _ :=
  evalGen_comp_evaluator_of_shift_mirror ℓ u g (shiftCellMirror ℓ g) (shiftCell_compat_mirror ℓ g)

end Cattrace.MonoidalBicategory
