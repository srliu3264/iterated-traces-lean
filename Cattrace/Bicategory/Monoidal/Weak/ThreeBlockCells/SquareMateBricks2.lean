import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SquareMateBricks
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.TailPentagonPairY6

/-!
# The first-slot a-square as the mate of the a•-square, and its slot form (bricks for R4a, Phase C)

G1 hand LA, 2026-11-18. Two generic identities about `assocNatFirst g A W : ((g ⊗ U_A) ⊗ U_W) ⊙ a_{Y,A,W} ≅ a_{X,A,W} ⊙ (g ⊗ U_{A⊗W})`
(PentagonInvPairNatural: `assocNat g 𝟙 𝟙` with the unit constraint `tensorIdRight` behind it).

* `assocNatFirst_eq_k6Gen_mate`: the a-square is the mate of the a•-square `k6Gen g A W` — the converse of BB's `k6Gen_eq_assocNatFirst_mate`
  (SquareMateBricks): the unit `η_{X,A,W}` inserted in front, `k6Gen` under `a_X ◁ (− ▷ a_Y)`, the counit `ε_{Y,A,W}` behind. Proof: substitute
  `k6Gen_eq_assocNatFirst_mate`; the unit `η_{Y,A,W}` it inserts and the counit `ε_{Y,A,W}` are a borrow around the a-square's input `a_Y`
  (`borrow_unit_back`, TailPentagonPairY6, with the left zigzag `assocUnit_assocCounit_left Y A W`), the unit `η_{X,A,W}` and the counit
  `ε_{X,A,W}` a borrow around its output `a_X` (`borrow_unit_front`, left zigzag at `X`); one `whisker_exchange` orders the two counits.
* `assocNatFirst_tensorRight_mate`: the first identity pushed through the slot `− ⊗ U_V` (lv's pipeline; Lean's normal form, 23 atoms).
* `assocNatFirst_tensorRight_hom`: the a-square in the slot `− ⊗ U_V` followed by the tensorator that splits its target is the slot of
  `assocNat g 𝟙 𝟙`, the tensorator, the slot of `tensorIdRight g A W` under `a_{X,A,W} ⊗ U_V` (`tensorRight_map₂_comp_slot`,
  `tensorRight_map₂_whiskerLeft_weak`) — the form lv's `chiSimp_tensorRight_hom` carries the square in.

USE in R4a Phase C: the right side's `chiSimp X' X Y' Y Z' ⊗ U_Z` (TailPentagonPairY7C) carries `assocNat (a•_{X',X,Y'}) U U ⊗ U_Z`,
`tensorIdRight ⊗ U_Z` = `(assocNatFirst (a•_{X',X,Y'}) Y Z').hom` in the slot `− ⊗ U_Z` (folded by the second lemma); the left side L⁵ carries the
a•-square `(k6GenRight (a•_{X',X,Y'}) Y Z' Z).inv` = the slot of `(k6Gen (a•_{X',X,Y'}) Y Z').hom` (its definition). The first lemma with
`g := a•_{X',X,Y'}`, `A := Y`, `W := Z'` turns the right side's a-square into the left side's a•-square plus the unit `η_{X'⊗Bx,Y,Z'}` (whose `a`
feeds the pentagon `π_{X',Bx,Y,Z'} ⊗ U_Z`, as the left side's borrowed `a` does) and the counit `ε_{Ex⊗Y',Y,Z'}` (which cancels
`pentShiftRight`'s `a_{Ex⊗Y',Y,Z'}`, as the left side's `[pentShiftRight ; ε] ⊗ U_Z` does).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The first-slot a-square as the mate of the a•-square** (converse of `k6Gen_eq_assocNatFirst_mate`): `(assocNatFirst g A W).hom` —
`((g ⊗ U_A) ⊗ U_W) ⊙ a_{Y,A,W} ⟶ a_{X,A,W} ⊙ (g ⊗ U_{A⊗W})` — is the unit `η_{X,A,W}` inserted in front, the a•-square `k6Gen g A W` under
`a_{X,A,W} ◁ (− ▷ a_{Y,A,W})`, the counit `ε_{Y,A,W}` behind. -/
theorem assocNatFirst_eq_k6Gen_mate {X Y : B} (g : X ⟶ Y) (A W : B) :
    (assocNatFirst g A W).hom =
      (𝟙 _ ⊗≫ (assocUnit X A W).hom ▷ (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W) ⊗≫
        assoc X A W ◁ ((k6Gen g A W).hom ▷ assoc Y A W) ⊗≫
        (assoc X A W ≫ (g ⊗ₘ 𝟙 (A ⊗ W))) ◁ (assocCounit Y A W).hom ⊗≫ 𝟙 _ :
        ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W ⟶ assoc X A W ≫ (g ⊗ₘ 𝟙 (A ⊗ W))) := by
  have hY := Cattrace.Bicategory.borrow_unit_back (assoc Y A W) (assocInv Y A W) (assocUnit Y A W) (assocCounit Y A W)
    (assocUnit_assocCounit_left Y A W) (P := (g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assocNatFirst g A W).hom
  have hX := Cattrace.Bicategory.borrow_unit_front (assoc X A W) (assocInv X A W) (assocUnit X A W) (assocCounit X A W)
    (assocUnit_assocCounit_left X A W) (Q := ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W) (assocNatFirst g A W).hom
  rw [k6Gen_eq_assocNatFirst_mate]
  conv_lhs => rw [← hX]
  conv_lhs => rw [← hY]
  calc _ = 𝟙 _ ⊗≫ (assocUnit X A W).hom ▷ (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W) ⊗≫
        assoc X A W ◁ (assocInv X A W ◁ (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (λ_ (assoc Y A W)).inv ≫
          ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ ((assocUnit Y A W).hom ▷ assoc Y A W) ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
          (assocNatFirst g A W).hom ▷ (assocInv Y A W ≫ assoc Y A W))) ⊗≫
        assoc X A W ◁ ((assocInv X A W ≫ assoc X A W) ◁ ((g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (assocCounit Y A W).hom) ≫
          (assocCounit X A W).hom ▷ ((g ⊗ₘ 𝟙 (A ⊗ W)) ≫ 𝟙 _)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit X A W).hom ▷ (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W) ⊗≫
        assoc X A W ◁ (assocInv X A W ◁ (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (λ_ (assoc Y A W)).inv ≫
          ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ ((assocUnit Y A W).hom ▷ assoc Y A W) ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
          (assocNatFirst g A W).hom ▷ (assocInv Y A W ≫ assoc Y A W))) ⊗≫
        assoc X A W ◁ ((assocCounit X A W).hom ▷ ((g ⊗ₘ 𝟙 (A ⊗ W)) ≫ (assocInv Y A W ≫ assoc Y A W)) ≫
          𝟙 _ ◁ ((g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (assocCounit Y A W).hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocCounit X A W).hom ((g ⊗ₘ 𝟙 (A ⊗ W)) ◁ (assocCounit Y A W).hom)]
    _ = _ := by
        bicategory

/-- **The first-slot a-square in the slot `− ⊗ U_V`, split**: the slot of `(assocNatFirst g A W).hom` followed by the tensorator splitting its
target `a_{X,A,W} ⊙ (g ⊗ U_{A⊗W})` is the slot of `assocNat g 𝟙 𝟙`, the tensorator splitting `a_{X,A,W} ⊙ (g ⊗ (U_A ⊗ U_W))`, the slot of
`tensorIdRight g A W` under `a_{X,A,W} ⊗ U_V` (the form of lv's pushed rows). -/
theorem assocNatFirst_tensorRight_hom {X Y : B} (g : X ⟶ Y) (A W V : B) :
    (tensorFun B).map₂ ((assocNatFirst g A W).hom ×ₘ 𝟙 (𝟙 V) :
        (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W) ×ₘ 𝟙 V ⟶ (assoc X A W ≫ (g ⊗ₘ 𝟙 (A ⊗ W))) ×ₘ 𝟙 V) ≫
      (tensorRightComp (assoc X A W) (g ⊗ₘ 𝟙 (A ⊗ W)) V).inv =
    (tensorFun B).map₂ ((assocNat g (𝟙 A) (𝟙 W)).hom ×ₘ 𝟙 (𝟙 V) :
        (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W) ×ₘ 𝟙 V ⟶ (assoc X A W ≫ (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W))) ×ₘ 𝟙 V) ≫
      (tensorRightComp (assoc X A W) (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) V).inv ≫
      (assoc X A W ⊗ₘ 𝟙 V) ◁ (tensorFun B).map₂ ((tensorIdRight g A W).hom ×ₘ 𝟙 (𝟙 V) :
        (g ⊗ₘ (𝟙 A ⊗ₘ 𝟙 W)) ×ₘ 𝟙 V ⟶ (g ⊗ₘ 𝟙 (A ⊗ W)) ×ₘ 𝟙 V) := by
  have h₁ := tensorRight_map₂_comp_slot (assocNat g (𝟙 A) (𝟙 W)).hom (assoc X A W ◁ (tensorIdRight g A W).hom) V
  have h₂ := tensorRight_map₂_whiskerLeft_weak (assoc X A W) (tensorIdRight g A W).hom V
  simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom]
  rw [h₁, h₂]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The first-slot a-square in the slot `− ⊗ U_V`, as the mate of the a•-square**: `assocNatFirst_eq_k6Gen_mate` pushed through the slot
(`tensorRight_map₂_comp_slot`, the `tensorRight_map₂_*` whisker/associator/unitor lemmas, Lean's normal form): the unit `η_{X,A,W} ⊗ U_V` and the
counit `ε_{Y,A,W} ⊗ U_V` as `(tensorFun B).map₂ (− ×ₘ 𝟙 (𝟙 V))` atoms, the a•-square as the slot `(tensorFun B).map₂ ((k6Gen g A W).hom ×ₘ 𝟙 (𝟙 V))`
between the tensorators `tensorRightComp`, the unit constraints `mapId` of the slot. -/
theorem assocNatFirst_tensorRight_mate {X Y : B} (g : X ⟶ Y) (A W V : B) :
    (tensorFun B).map₂ ((assocNatFirst g A W).hom ×ₘ 𝟙 (𝟙 V) :
        (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W) ×ₘ 𝟙 V ⟶ (assoc X A W ≫ (g ⊗ₘ 𝟙 (A ⊗ W))) ×ₘ 𝟙 V) =
      (λ_ (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc (Y) A W ⊗ₘ 𝟙 V)).inv ≫
      ((tensorFun B).mapId (((X) ⊗ A) ⊗ W, V)).inv ▷
      (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc (Y) A W ⊗ₘ 𝟙 V) ≫
      (tensorFun B).map₂ ((assocUnit (X) A W).hom ×ₘ 𝟙 (𝟙 V)) ▷
      (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc (Y) A W ⊗ₘ 𝟙 V) ≫
      (tensorRightComp (assoc (X) A W) (assocInv (X) A W) V).inv ▷
      (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc (Y) A W ⊗ₘ 𝟙 V) ≫
      (α_ (assoc (X) A W ⊗ₘ 𝟙 V) (assocInv (X) A W ⊗ₘ 𝟙 V)
      (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc (Y) A W ⊗ₘ 𝟙 V)).hom ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      (assocInv (X) A W ⊗ₘ 𝟙 V) ◁
      (tensorRightComp ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (assoc (Y) A W) V).inv ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      (α_ (assocInv (X) A W ⊗ₘ 𝟙 V) (((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V)
      (assoc (Y) A W ⊗ₘ 𝟙 V)).inv ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      (tensorRightComp (assocInv (X) A W) ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) V).hom ▷
      (assoc (Y) A W ⊗ₘ 𝟙 V) ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      (tensorFun B).map₂ ((k6Gen (g) A W).hom ×ₘ 𝟙 (𝟙 V)) ▷
      (assoc (Y) A W ⊗ₘ 𝟙 V) ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      (tensorRightComp (g ⊗ₘ 𝟙 (A ⊗ W)) (assocInv (Y) A W) V).inv ▷
      (assoc (Y) A W ⊗ₘ 𝟙 V) ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      (α_ ((g ⊗ₘ 𝟙 (A ⊗ W)) ⊗ₘ 𝟙 V) (assocInv (Y) A W ⊗ₘ 𝟙 V)
      (assoc (Y) A W ⊗ₘ 𝟙 V)).hom ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      ((g ⊗ₘ 𝟙 (A ⊗ W)) ⊗ₘ 𝟙 V) ◁
      (tensorRightComp (assocInv (Y) A W) (assoc (Y) A W) V).hom ≫
      (α_ (assoc (X) A W ⊗ₘ 𝟙 V) ((g ⊗ₘ 𝟙 (A ⊗ W)) ⊗ₘ 𝟙 V)
      (assocInv (Y) A W ≫ assoc (Y) A W ⊗ₘ 𝟙 V)).inv ≫
      (tensorRightComp (assoc (X) A W) (g ⊗ₘ 𝟙 (A ⊗ W)) V).hom ▷
      (assocInv (Y) A W ≫ assoc (Y) A W ⊗ₘ 𝟙 V) ≫
      (assoc (X) A W ≫ (g ⊗ₘ 𝟙 (A ⊗ W)) ⊗ₘ 𝟙 V) ◁
      (tensorFun B).map₂ ((assocCounit (Y) A W).hom ×ₘ 𝟙 (𝟙 V)) ≫
      (tensorRightComp (assoc (X) A W) (g ⊗ₘ 𝟙 (A ⊗ W)) V).inv ▷
      (𝟙 ((Y) ⊗ A ⊗ W) ⊗ₘ 𝟙 V) ≫
      (α_ (assoc (X) A W ⊗ₘ 𝟙 V) ((g ⊗ₘ 𝟙 (A ⊗ W)) ⊗ₘ 𝟙 V)
      (𝟙 ((Y) ⊗ A ⊗ W) ⊗ₘ 𝟙 V)).hom ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      ((g ⊗ₘ 𝟙 (A ⊗ W)) ⊗ₘ 𝟙 V) ◁
      ((tensorFun B).mapId ((Y) ⊗ A ⊗ W, V)).hom ≫
      (assoc (X) A W ⊗ₘ 𝟙 V) ◁
      (ρ_ ((g ⊗ₘ 𝟙 (A ⊗ W)) ⊗ₘ 𝟙 V)).hom ≫
      (tensorRightComp (assoc (X) A W) (g ⊗ₘ 𝟙 (A ⊗ W))
      V).hom := by
  rw [assocNatFirst_eq_k6Gen_mate]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat (first
    | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_whiskerRight_weak]
    | rw [tensorRight_map₂_associator] | rw [tensorRight_map₂_associator_inv]
    | rw [tensorRight_map₂_leftUnitor_inv] | rw [tensorRight_map₂_rightUnitor])
  simp only [Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end Cattrace.MonoidalBicategory
