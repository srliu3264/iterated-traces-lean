import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsOpen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConv

/-!
# Sorting the bottom opening, part 5 (renest, first half): the `Conv`/`LowerLevels` bridges and the Flat re-cut

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; PLAN.md §3 item 6, first half).
* `slotCloseSplit_eq_gen`, `slotToCarried_eq_gen`: bc's `LowerLevels` cells are the `Bx`-generic twins of `SortBotLevelsConv` at `Bx := R ⊗ P'`,
  `eS := dS.ev` (rfl: the twins were generated from the same text).
* `prefixRegroup_eq`: `LowerLevels.prefixRegroup` is `prefixRegroupNoF` (whiskered by the `P`-closing factor) followed by `k12Gen` at `f' = blockClose dP R`.
* `coevSPrefix_hom_eq`, `head_flat_hom_extract`: the Flat re-cut — part 2's `coevSPrefix` is lv's `coevExtract dR.coev dS.coev M` whiskered by the
  three remaining `S`-closing factors, and `head_flat_hom` restated through `coevExtract` (ONE NOTION; `coevSPrefix` is retired at the next re-land of Flat).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `LowerLevels.slotCloseSplit` is the generic twin at `Bx := R ⊗ P'`, `eS := dS.ev`. -/
theorem slotCloseSplit_eq_gen :
    slotCloseSplit dR dS dP = slotCloseSplitGen (Bx := R ⊗ dP.dual) (P := P) (R' := dR.dual) dS.ev := rfl

/-- `LowerLevels.slotToCarried` is the generic twin at `Bx := R ⊗ P'`, `eS := dS.ev`. -/
theorem slotToCarried_eq_gen :
    slotToCarried dR dS dP = slotToCarriedGen (Bx := R ⊗ dP.dual) (P := P) (R' := dR.dual) dS.ev := rfl

/-- `LowerLevels.prefixRegroup` = `prefixRegroupNoF` (under nothing, whiskered by the `P`-closing factor `((f' ⊗ 1_S') ⊗ 1_S) ⊗ 1_R'`)
followed by `k12Gen` at `f' = blockClose dP R` (the `a•_{Bx⊗By,S,R'}` past the `P`-closing). -/
theorem prefixRegroup_eq :
    prefixRegroup dR dS dP =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (prefixRegroupNoF (Bx := R ⊗ dP.dual) (P := P) (S := S) (S' := dS.dual) (R' := dR.dual))
          (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≪⊗≫
        whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (k12Gen dS.dual S (blockClose dP R) dR.dual)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [prefixRegroup, prefixRegroupNoF, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- Part 2's `coevSPrefix` is `coevExtract dR.coev dS.coev M` whiskered by the three remaining `S`-closing factors. -/
theorem coevSPrefix_hom_eq :
    (coevSPrefix dR dS M).hom =
      𝟙 _ ⊗≫ (coevExtract dR.coev dS.coev M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := by
  simp only [coevSPrefix, coevExtract, k2_eq_k2Gen, k3_eq_k3Gen, k5_eq_lunitInvNaturalityWeak, k6_eq_k6Gen, k8_eq_k8Gen,
    bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
/-- `head_flat_hom` through `coevExtract` (the Flat re-cut): the head of the left side is `coevExtract dR.coev dS.coev M` whiskered by
`a_S⊗1 ⊙ (U⊗E'_S)⊗1 ⊙ R_S⊗1 ⊙ (N, T_P, Q)⊙ b ⊙ E'_R`, then the four flat `S`-closing cells at the pieces, the merge at `S'`, `k13Under`, `tailUnder`. -/
theorem head_flat_hom_extract :
    ((mergeGUnder dR dS dP M N Q ≪⊗≫ Iso.refl _).symm ≪≫
      (Iso.refl _ ≪⊗≫ coevSAtM dR dS dP M N Q ≪⊗≫ boxGUnder dR dS dP M N Q ≪⊗≫ k13Under dR dS dP M N Q ≪⊗≫
        tailUnder dR dS dP M N Q ≪⊗≫ Iso.refl _)).hom =
      𝟙 (splitWord dR dS dP M N Q) ⊗≫
      (coevExtract dR.coev dS.coev M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (triFive dR.dual dP ≫ (Q ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ ((k9FlatPair dR.dual dP N Q).inv ▷ (braid R dR.dual ≫ dR.ev))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ ((k10FlatPair dS.ev dR.dual dP N Q).inv ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (assocInv (S ⊗ dS.dual) S dR.dual ◁ ((k11FlatPair dS.dual S dR.dual dP N Q).inv ▷ (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((k12FlatPair dS.dual S dR.dual dP N Q).inv ▷ ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      lunitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dR.coev) ◁ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫
      (k13Under dR dS dP M N Q).hom ⊗≫
      (tailUnder dR dS dP M N Q).hom ⊗≫
      𝟙 (passengerBot dR dS dP M N Q) := by
  rw [head_flat_hom, coevSPrefix_hom_eq]
  simp only [bicategoricalComp]
  bicategory

end Cattrace.ShadowDatum
