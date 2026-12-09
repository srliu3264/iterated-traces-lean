import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsHead
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotBoxDecomp

/-!
# Sorting the bottom opening, part 2 (flat): the composite box decomposed, the merge cancelled

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; PLAN.md §3 item 2). Part 1 left the head of the left side as
`mergeGUnder⁻¹ ; coevSAtM ; boxGUnder ; k13Under ; tailUnder`. Here, at the hom level:
* `qMoves_at_box_hom`: MS's `qMoves dR dS G` at the composite box `G = N ⊙ (T_P ⊙ Q)` is SB's decomposition (S2, `SortBotBoxDecomp`):
  the split of `G ⊗ 1` into `(N, T_P, Q)` at `R'` (`splitPairW`), the four flat cells `k9FlatPair⁻¹ … k12FlatPair⁻¹` (the `S`-closing passing
  the three pieces), the merge `splitPairRR S' (S⊗R')⁻¹` at the strand `S'`; the three intermediate merge/split pairs cancel (`cancel₃/₂/₁`).
* `coevSPrefix`, `coevSAtM_hom_prefix`: (k2)–(k8) at `M` act on the prefix `C'_R ⊙ (M⊗1) ⊙ … ⊙ (R_S⊗1)` alone — `coevSAtM.hom` is one cell
  on the prefix whiskered by the untouched suffix `(G⊗1) ⊙ b ⊙ E'_R`.
* `w1Gen_inv_comp_splitPairW`: the merge `w1Gen⁻¹` followed by SB's split is the structural `flatPairInv` (`w1Gen_hom_eq`).
* `head_flat_hom`: the head of the left side, with the merge exchanged past `coevSPrefix` (`whisker_exchange`) and cancelled against the split:
  `𝟙 W1 ⊗≫ coevSPrefix ▷ (sevenP ⊙ b ⊙ E'_R) ⊗≫ [k9FlatPair⁻¹ … k12FlatPair⁻¹, the merge at S'] ⊗≫ k13Under ⊗≫ tailUnder ⊗≫ 𝟙 B5`.
Words: PLAN.md §1a. Every cell is a landed cell; the glue is `⊗≫`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Cancel

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e₁ e₂ : B}

/-- An inverse pair under three left whiskers and one right whisker cancels. -/
theorem whisker_cancel₃ (p₁ : a ⟶ b) (p₂ : b ⟶ c) (p₃ : c ⟶ d) {x y : d ⟶ e₁} (X : x ≅ y) (q : e₁ ⟶ e₂) :
    p₁ ◁ (p₂ ◁ (p₃ ◁ (X.inv ▷ q))) ≫ p₁ ◁ (p₂ ◁ (p₃ ◁ (X.hom ▷ q))) = 𝟙 _ := by
  simp [← whiskerLeft_comp, ← comp_whiskerRight]

theorem whisker_cancel₂ (p₁ : a ⟶ b) (p₂ : b ⟶ d) {x y : d ⟶ e₁} (X : x ≅ y) (q : e₁ ⟶ e₂) :
    p₁ ◁ (p₂ ◁ (X.inv ▷ q)) ≫ p₁ ◁ (p₂ ◁ (X.hom ▷ q)) = 𝟙 _ := by
  simp [← whiskerLeft_comp, ← comp_whiskerRight]

theorem whisker_cancel₁ (p₁ : a ⟶ d) {x y : d ⟶ e₁} (X : x ≅ y) (q : e₁ ⟶ e₂) :
    p₁ ◁ (X.inv ▷ q) ≫ p₁ ◁ (X.hom ▷ q) = 𝟙 _ := by
  simp [← whiskerLeft_comp, ← comp_whiskerRight]

end Cancel

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The inverse of SB's `flatPair` (the reassociation of the five `T`-factors after `M ⊗ 1`), written out. -/
abbrev flatPairInv (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (M ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≫ ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc Y dY.dual Y ⊗ₘ 𝟙 W) ≫
        ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W) ≫ (N ⊗ₘ 𝟙 W) ⟶
      (M ⊗ₘ 𝟙 W) ≫ (triFive W dY ≫ (N ⊗ₘ 𝟙 W)) :=
  (M ⊗ₘ 𝟙 W) ◁ ((lunitInv Y ⊗ₘ 𝟙 W) ◁ (((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ ((assoc Y dY.dual Y ⊗ₘ 𝟙 W) ◁
      (α_ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) (runit Y ⊗ₘ 𝟙 W) (N ⊗ₘ 𝟙 W)).inv ≫
    (α_ (assoc Y dY.dual Y ⊗ₘ 𝟙 W) (((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) (N ⊗ₘ 𝟙 W)).inv) ≫
    (α_ ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ((assoc Y dY.dual Y ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W)) (N ⊗ₘ 𝟙 W)).inv) ≫
    (α_ (lunitInv Y ⊗ₘ 𝟙 W) (((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc Y dY.dual Y ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 W) ≫ (runit Y ⊗ₘ 𝟙 W))
      (N ⊗ₘ 𝟙 W)).inv)

/-- `w1Gen⁻¹` (the merge of the seven factors into the box) followed by SB's split at the pair word is the structural `flatPairInv`. -/
theorem w1Gen_inv_comp_splitPairW (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (w1Gen W dY M N).inv ≫ (splitPairW W dY M N).hom = flatPairInv W dY M N := by
  rw [Iso.inv_comp_eq, w1Gen_hom_eq]
  simp only [flatPair, flattenFive, flatPairInv]
  bicategory

/-- MS's `qMoves` at the composite box `G`, flat: SB's S2 decomposition with the three intermediate merge/split pairs cancelled. -/
theorem qMoves_at_box_hom :
    (qMoves dR dS (N ≫ (dP.T ≫ Q))).hom =
      assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairW dR.dual dP N Q).hom ▷ (braid R dR.dual ≫ dR.ev))))) ⊗≫
      assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev)))) ⊗≫
      assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫
      assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
      (k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
  simp only [qMoves, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [k9_at_box, k10_at_box, k11_at_box, k12_at_box]
  calc _ = assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairW dR.dual dP N Q).hom ▷ (braid R dR.dual ≫ dR.ev))))) ⊗≫
      assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev)))) ⊗≫
      (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairRR (unitObj B) dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≫ assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairRR (unitObj B) dR.dual dP N Q).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫
      (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairRR (dS.dual ⊗ S) dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫ assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairRR (dS.dual ⊗ S) dR.dual dP N Q).hom ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
      (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((splitPairRRR dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ◁ ((splitPairRRR dS.dual S dR.dual dP N Q).hom ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫
      (k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
        bicategory
    _ = _ := by
        rw [whisker_cancel₃, whisker_cancel₂, whisker_cancel₁]
        bicategory

/-- (k2)–(k8) of `kappaBot` on the prefix `C'_R ⊙ (M⊗1) ⊙ (L•_S⊗1) ⊙ ((C'_S⊗U)⊗1) ⊙ (a⊗1) ⊙ ((U⊗E'_S)⊗1) ⊙ (R_S⊗1)` alone (the suffix
`(G⊗1) ⊙ b ⊙ E'_R` of `coevSAtM` dropped): `B1-prefix ≅ B2-prefix`. -/
def coevSPrefix :
    dR.coev ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso dR.coev (whiskerRightIso (k2 dR M) (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual) (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual))) ≪⊗≫ whiskerRightIso (k5 dR) (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev) (whiskerRightIso (k6 dR dS) (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev) (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual))) ≪⊗≫ whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (whiskerRightIso (k8 dR dS M) ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)))) ≪⊗≫
    Iso.refl _

/-- `coevSAtM` is `coevSPrefix` whiskered by the untouched suffix. -/
theorem coevSAtM_hom_prefix :
    (coevSAtM dR dS dP M N Q).hom =
      𝟙 (dR.coev ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        (coevSPrefix dR dS M).hom ▷ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        𝟙 (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual) ≫
          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) := by
  simp only [coevSAtM, coevSPrefix, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
/-- The head of the left side (part 1), flat: the merge `w1Gen⁻¹` exchanged past `coevSPrefix` and cancelled against SB's split,
the four flat `S`-closing cells at the pieces `(N, T_P, Q)`, the merge at `S'`, then `k13Under`, `tailUnder`. -/
theorem head_flat_hom :
    ((mergeGUnder dR dS dP M N Q ≪⊗≫ Iso.refl _).symm ≪≫
      (Iso.refl _ ≪⊗≫ coevSAtM dR dS dP M N Q ≪⊗≫ boxGUnder dR dS dP M N Q ≪⊗≫ k13Under dR dS dP M N Q ≪⊗≫
        tailUnder dR dS dP M N Q ≪⊗≫ Iso.refl _)).hom =
      𝟙 (splitWord dR dS dP M N Q) ⊗≫
      (coevSPrefix dR dS M).hom ▷ ((N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (tailUnder dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBot dR dS dP M N Q) := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, mergeGUnder,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, boxGUnder, Category.id_comp, Category.comp_id, Category.assoc]
  rw [coevSAtM_hom_prefix, qMoves_at_box_hom]
  calc _ = 𝟙 (splitWord dR dS dP M N Q) ⊗≫
      ((dR.coev ≫ (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ◁ ((w1Gen dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev)) ≫ (coevSPrefix dR dS M).hom ▷ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairW dR.dual dP N Q).hom ▷ (braid R dR.dual ≫ dR.ev)))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (tailUnder dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBot dR dS dP M N Q) := by
        bicategory
    _ = 𝟙 (splitWord dR dS dP M N Q) ⊗≫
      ((coevSPrefix dR dS M).hom ▷ (((N ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual ≫ dR.ev) ≫ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ◁ ((w1Gen dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((runit S ⊗ₘ 𝟙 dR.dual) ◁ ((splitPairW dR.dual dP N Q).hom ▷ (braid R dR.dual ≫ dR.ev)))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (tailUnder dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBot dR dS dP M N Q) := by
        rw [whisker_exchange]
    _ = 𝟙 (splitWord dR dS dP M N Q) ⊗≫
      (coevSPrefix dR dS M).hom ▷ (((N ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ◁ (((w1Gen dR.dual dP N Q).inv ≫ (splitPairW dR.dual dP N Q).hom) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (tailUnder dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBot dR dS dP M N Q) := by
        bicategory
    _ = 𝟙 (splitWord dR dS dP M N Q) ⊗≫
      (coevSPrefix dR dS M).hom ▷ (((N ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv P ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ◁ (flatPairInv dR.dual dP N Q ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (tailUnder dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBot dR dS dP M N Q) := by
        rw [w1Gen_inv_comp_splitPairW]
    _ = _ := by
        simp only [flatPairInv]
        bicategory

end Cattrace.ShadowDatum
