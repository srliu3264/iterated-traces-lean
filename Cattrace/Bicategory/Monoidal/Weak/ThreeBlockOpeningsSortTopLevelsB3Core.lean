import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Slot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3Open
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3WalkRead

/-!
# Sorting the top opening, Part B3a (the core): `slotLift` between `mergeSlot` and the slot split is `slotS ≪⊗≫ slotN` (hand MS)

The slot identity of Part B3, in `Hom(I ⊗ I, U_{P⊗P'} ⊗ (P ⊗ R'))`: the merge of the seven slot factors into `U ⊗ (F ⊗ 1)` (`mergeSlot`,
LevelsA) under `C'_P ⊗ C'_R`, then κ's `slotLift` (`innerOpen` lifted into the slot `dP.coev ⊗ (−)`, Kappa), then the split of the slot
`U ⊗ (A ⊙ B ⊙ C)` into its three factors (`tensorLeftComp₃⁻¹`), equals bc's fifteen slot cells `slotS ≪⊗≫ slotN` (B3Slot). Proof route
(STATUS.md 15:11Z): `innerOpen`'s fourteen cells pass out of `dP.coev ⊗ (−)` one by one — the cells under `C'_R ◁` by
`compTensorLeftId_natural`, `k5` by `compTensorLeftId_comp` then `compTensorLeftId_natural_left`, the cells under `L•_I ◁` by
`tensorIdCompLeft_comp`/`tensorIdCompLeft_natural`, the join by `compTensorLeftId_natural_left` — and inside the slot `U ⊗ (−)` each
whiskered cell is its slot lift by `map₂_word_cell` (WordSplitCell) with `tensorLeft_mapComp_eq`, the glue by `wordSplitIso_assoc`, the
splits telescoping; `w1` against `mergeSlot` by `wordSplitIso_comp_pseudofunctor`, `w9`-`w12` against `k9Gen`-`k12Gen` by the rfl bridges of
`LowerCellsComp`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P)

set_option backward.isDefEq.respectTransparency false

local notation "f₁" => (M ⊗ₘ 𝟙 dR.dual)
local notation "f₂" => (lunitInv S ⊗ₘ 𝟙 dR.dual)
local notation "f₃" => ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
local notation "f₄" => (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
local notation "f₅" => ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
local notation "f₆" => (runit S ⊗ₘ 𝟙 dR.dual)
local notation "f₇" => (N ⊗ₘ 𝟙 dR.dual)
local notation "g₁" => (lunitInv R ⊗ₘ 𝟙 dR.dual)
local notation "g₂" => ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)
local notation "h₁" => ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)
local notation "h₂" => ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)
local notation "LRR" => lunitInv (R ⊗ dR.dual)
local notation "aIRR" => assocInv (unitObj B) R dR.dual
local notation "pI" => lunitInv (unitObj B)
local notation "qR" => (𝟙 (unitObj B) ⊗ₘ dR.coev)
local notation "cS1" => (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))
local notation "aSRR" => assocInv (S ⊗ dS.dual) R dR.dual
local notation "CCS" => (dS.coev ⊗ₘ dR.coev)
local notation "m₁" => (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
local notation "aSSR" => assocInv (S ⊗ dS.dual) S dR.dual
local notation "n₀" => ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)
local notation "rP" => (runit P ⊗ₘ 𝟙 dR.dual)
local notation "n₁" => ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual)
local notation "eP" => ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
local notation "n₂" => (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
local notation "aP" => (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)
local notation "n₃" => ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))
local notation "aPSR" => assocInv (P ⊗ dS.dual) S dR.dual
local notation "Abox" => ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
local notation "Cbox" => (blockClose dS P ⊗ₘ 𝟙 dR.dual)
local notation "UP" => (P ⊗ dP.dual)


/-- `⊗.map₂ (𝟙, e) ≫ ⊗.map₂ (𝟙, e⁻¹) ≫ h = h`. -/
private theorem map₂_prod_id_hom_inv_assoc {X Y Y' : B} {u v : Y ⟶ Y'} (e : u ≅ v) {c : X ⊗ Y ⟶ X ⊗ Y'} (h : (𝟙 X ⊗ₘ u) ⟶ c) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.hom) ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.inv) ≫ h = h := by
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  have k : (𝟙 (𝟙 X) ×ₘ e.hom) ≫ (𝟙 (𝟙 X) ×ₘ e.inv) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [k, PrelaxFunctor.map₂_id, Category.id_comp]

/-- bc's `mergeS` (the last cell of `coevMoveS`) and `splitS` (the first of `boxMoveN`) cancel in their common whisker context:
`X ≫ ⊗.map₂ (𝟙, e)` then `⊗.map₂ (𝟙, e⁻¹) ≫ X⁻¹`, whiskered. -/
private theorem cancel_lift₄ {a₀ a₁ a₂ a₃ : B} (p : a₀ ⟶ a₁) (q : a₁ ⟶ a₂) (a : a₂ ⟶ a₃)
    {Z Y Y' a₅ : B} (b : a₃ ⟶ Z ⊗ Y) {x : Z ⊗ Y ⟶ Z ⊗ Y'} {u v : Y ⟶ Y'} (X : x ≅ 𝟙 Z ⊗ₘ u) (e : u ≅ v) (r : Z ⊗ Y' ⟶ a₅)
    {c : a₀ ⟶ a₅} (h : p ≫ q ≫ a ≫ b ≫ x ≫ r ⟶ c) :
    p ◁ (q ◁ (a ◁ (b ◁ (X.hom ▷ r)))) ≫ p ◁ (q ◁ (a ◁ (b ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ e.hom) ▷ r)))) ≫
      p ◁ (q ◁ (a ◁ (b ◁ ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ e.inv) ▷ r)))) ≫ p ◁ (q ◁ (a ◁ (b ◁ (X.inv ▷ r)))) ≫ h = h := by
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight]
  erw [map₂_prod_id_hom_inv_assoc, Iso.hom_inv_id]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]

/-- The front: `mergeSlot` under `C'_P ⊗ C'_R`, the tensorator at the box and the lift of `w1` are the carrier at the chain word
(DS's `mergeSlot_w1_split`). -/
theorem frontCarrier :
    (dP.coev ⊗ₘ dR.coev) ◁ (mergeSlot dR dS dP M N).hom ≫
      (compTensorLeftId dP.coev dR.coev ((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual)).hom ≫
      (tensorFun B).map₂ (𝟙 dP.coev ×ₘ (dR.coev ◁ (w1 dR dS M N).hom)) =
    tensorCarrier dP.coev dR.coev (slotChainWord dR dS M N) := by
  have h := mergeSlot_w1_split dR dS dP M N
  rw [← Category.assoc] at h
  rw [← compTensorLeftId_natural, ← whiskerLeft_comp_assoc, (Iso.comp_hom_eq_id _).mp h]
  rfl

/-- The end: the two-level carrier at the final slot word against `slotLift`'s two inverse tensorators and the slot split. -/
theorem endCarrier :
    tensorCarrier₂ dP.coev pI CCS (swB₂₀ dR dS M N) ≫
      (tensorIdCompLeft dP.coev pI (CCS ≫ Abox ≫ aPSR ≫ Cbox)).inv ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ (compTensorLeftId dP.coev CCS (Abox ≫ aPSR ≫ Cbox)).inv ≫
      (𝟙 (unitObj B) ⊗ₘ pI) ◁ ((dP.coev ⊗ₘ CCS) ◁ (tensorLeftComp₃ UP Abox aPSR Cbox).inv) = 𝟙 _ := by
  erw [reassoc_of% tensorCarrier₂_end dP.coev pI CCS (swB₂₀ dR dS M N), splitLeft_three_inv]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]

/-- PART B3a, the slot identity: `(C'_P ⊗ C'_R) ◁ mergeSlot`, then `slotLift`, then the slot split `U ⊗ (A ⊙ B ⊙ C) ≅ (U ⊗ A) ⊙ (U ⊗ B) ⊙ (U ⊗ C)`
equal bc's slot cells `slotS ≪⊗≫ slotN` (`slotW1a ≅ slotW3`). -/
theorem matchB3core :
    whiskerLeftIso (dP.coev ⊗ₘ dR.coev) (mergeSlot dR dS dP M N) ≪⊗≫ slotLift dR dS dP M N ≪⊗≫
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))
        (tensorLeftComp₃ (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dS.dual) S dR.dual)
          (blockClose dS P ⊗ₘ 𝟙 dR.dual)).symm) =
      Iso.refl _ ≪⊗≫ slotS dR dS dP M N ≪⊗≫ slotN dR dS dP M N ≪⊗≫ Iso.refl _ := by
  ext
  simp only [slotLift, slotS, slotN, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp,
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  rw [map₂_innerOpen_hom]
  simp only [Category.assoc]
  simp only [reassoc_of% frontCarrier dR dS dP M N, reassoc_of% walkA' dR dS dP M N, reassoc_of% walkB₁' dR dS dP M N,
    reassoc_of% walkB₂' dR dS dP M N, reassoc_of% walkB₃' dR dS dP M N, endCarrier dR dS dP M N]
  rw [cancel_lift₄]
  bicategory

end Cattrace.ShadowDatum
