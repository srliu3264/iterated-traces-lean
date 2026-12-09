import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Slot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3Open
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperLevelsB3WalkRead

/-!
# Sorting the upper top opening, Part B3a° (the core): `slotLift` between `mergeSlotMirror` and the slot split is `slotS ≪⊗≫ slotN` (G3 hand MF, the mirror of MS's landed module)

The slot identity of Part B3, in `Hom(I ⊗ I, U_{P⊗P'} ⊗ (P ⊗ R'))`: the merge of the seven slot factors into `(1 ⊗ F) ⊗ U` (`mergeSlotMirror`,
LevelsA) under `C'_R ⊗ C'_P`, then κ's `slotLift` (`innerOpen` lifted into the slot `dP.coev ⊗ (−)`, Kappa), then the split of the slot
`U ⊗ (A ⊙ B ⊙ C)` into its three factors (`tensorRightComp₃⁻¹`), equals bc's fifteen slot cells `slotS ≪⊗≫ slotN` (B3Slot). Proof route
(STATUS.md 15:11Z): `innerOpen`'s fourteen cells pass out of `dP.coev ⊗ (−)` one by one — the cells under `C'_R ◁` by
`compTensorRightId_natural`, `k5` by `compTensorRightId_comp` then `compTensorRightId_natural_left`, the cells under `R•_I ◁` by
`tensorIdCompRight_comp`/`tensorIdCompRight_natural`, the join by `compTensorRightId_natural_left` — and inside the slot `U ⊗ (−)` each
whiskered cell is its slot lift by `map₂_word_cell` (WordSplitCell) with `tensorRight_mapComp_eq`, the glue by `wordSplitIso_assoc`, the
splits telescoping; `w1` against `mergeSlotMirror` by `wordSplitIso_comp_pseudofunctor`, `w9Mirror`-`w12Mirror` against `k9MirrorGen`-`k12MirrorGen` by the rfl bridges of
`KappaMirrorGenericCells`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P)

set_option backward.isDefEq.respectTransparency false

local notation "f₁" => (𝟙 dR.dual ⊗ₘ M)
local notation "f₂" => (𝟙 dR.dual ⊗ₘ runitInv S)
local notation "f₃" => (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))
local notation "f₄" => (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
local notation "f₅" => (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))
local notation "f₆" => (𝟙 dR.dual ⊗ₘ lunit S)
local notation "f₇" => (𝟙 dR.dual ⊗ₘ N)
local notation "g₁" => (𝟙 dR.dual ⊗ₘ runitInv R)
local notation "g₂" => (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))
local notation "h₁" => (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev))
local notation "h₂" => (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S)))
local notation "LRR" => runitInv (dR.dual ⊗ R)
local notation "aIRR" => assoc dR.dual R (unitObj B)
local notation "pI" => runitInv (unitObj B)
local notation "qR" => (dR.coev ⊗ₘ 𝟙 (unitObj B))
local notation "cS1" => (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev)
local notation "aSRR" => assoc dR.dual R (dS.dual ⊗ S)
local notation "CCS" => (dR.coev ⊗ₘ dS.coev)
local notation "m₁" => ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
local notation "aSSR" => assoc dR.dual S (dS.dual ⊗ S)
local notation "n₀" => (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N))
local notation "rP" => (𝟙 dR.dual ⊗ₘ lunit P)
local notation "n₁" => (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N))
local notation "eP" => (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P))
local notation "n₂" => (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))
local notation "aP" => (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P)
local notation "n₃" => (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
local notation "aPSR" => assoc dR.dual S (dS.dual ⊗ P)
local notation "Abox" => ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
local notation "Cbox" => (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)
local notation "UP" => (dP.dual ⊗ P)


/-- `⊗.map₂ (e, 𝟙) ≫ ⊗.map₂ (e⁻¹, 𝟙) ≫ h = h`. -/
private theorem map₂_prod_hom_inv_id_assoc {X Y Y' : B} {u v : Y ⟶ Y'} (e : u ≅ v) {c : Y ⊗ X ⟶ Y' ⊗ X} (h : (u ⊗ₘ 𝟙 X) ⟶ c) :
    (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 X)) ≫ (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 X)) ≫ h = h := by
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  have k : (e.hom ×ₘ 𝟙 (𝟙 X)) ≫ (e.inv ×ₘ 𝟙 (𝟙 X)) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [k, PrelaxFunctor.map₂_id, Category.id_comp]

/-- bc's `mergeS` (the last cell of `coevMoveS`) and `splitS` (the first of `boxMoveN`) cancel in their common whisker context:
`X ≫ ⊗.map₂ (e, 𝟙)` then `⊗.map₂ (e⁻¹, 𝟙) ≫ X⁻¹`, whiskered. -/
private theorem cancel_liftR₄ {a₀ a₁ a₂ a₃ : B} (p : a₀ ⟶ a₁) (q : a₁ ⟶ a₂) (a : a₂ ⟶ a₃)
    {Z Y Y' a₅ : B} (b : a₃ ⟶ Y ⊗ Z) {x : Y ⊗ Z ⟶ Y' ⊗ Z} {u v : Y ⟶ Y'} (X : x ≅ u ⊗ₘ 𝟙 Z) (e : u ≅ v) (r : Y' ⊗ Z ⟶ a₅)
    {c : a₀ ⟶ a₅} (h : p ≫ q ≫ a ≫ b ≫ x ≫ r ⟶ c) :
    p ◁ (q ◁ (a ◁ (b ◁ (X.hom ▷ r)))) ≫ p ◁ (q ◁ (a ◁ (b ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 Z)) ▷ r)))) ≫
      p ◁ (q ◁ (a ◁ (b ◁ ((tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 Z)) ▷ r)))) ≫ p ◁ (q ◁ (a ◁ (b ◁ (X.inv ▷ r)))) ≫ h = h := by
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight]
  erw [map₂_prod_hom_inv_id_assoc, Iso.hom_inv_id]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]

/-- The front: `mergeSlotMirror` under `C'_R ⊗ C'_P`, the tensorator at the box and the lift of `w1` are the carrier at the chain word
(DS's `mergeSlotMirror_w1Mirror_split`). -/
theorem frontCarrierMirror :
    (dR.coev ⊗ₘ dP.coev) ◁ (mergeSlotMirror dR dS dP M N).hom ≫
      (compTensorRightId dP.coev dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)))).hom ≫
      (tensorFun B).map₂ ((dR.coev ◁ (w1Mirror dR dS M N).hom) ×ₘ 𝟙 dP.coev) =
    tensorCarrierRight dP.coev dR.coev (slotChainWordMirror dR dS M N) := by
  have h := mergeSlotMirror_w1Mirror_split dR dS dP M N
  rw [← Category.assoc] at h
  rw [← compTensorRightId_natural, ← whiskerLeft_comp_assoc, (Iso.comp_hom_eq_id _).mp h]
  rfl

/-- The end: the two-level carrier at the final slot word against `slotLift`'s two inverse tensorators and the slot split. -/
theorem endCarrierMirror :
    tensorCarrierRight₂ dP.coev pI CCS (swB₂₀Mirror dR dS M N) ≫
      (tensorIdCompRight dP.coev pI (CCS ≫ Abox ≫ aPSR ≫ Cbox)).inv ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ (compTensorRightId dP.coev CCS (Abox ≫ aPSR ≫ Cbox)).inv ≫
      (pI ⊗ₘ 𝟙 (unitObj B)) ◁ ((CCS ⊗ₘ dP.coev) ◁ (tensorRightComp₃ Abox aPSR Cbox UP).inv) = 𝟙 _ := by
  erw [reassoc_of% tensorCarrierRight₂_end dP.coev pI CCS (swB₂₀Mirror dR dS M N), splitRight_three_inv]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]

/-- PART B3a°, the slot identity: `(C'_P ⊗ C'_R) ◁ mergeSlot`, then `slotLift`, then the slot split `(A ⊙ B ⊙ C) ⊗ U ≅ (A ⊗ U) ⊙ (B ⊗ U) ⊙ (C ⊗ U)`
equal bc's slot cells `slotS ≪⊗≫ slotN` (`slotW1a ≅ slotW3`). -/
theorem matchB3coreMirror :
    whiskerLeftIso (dR.coev ⊗ₘ dP.coev) (mergeSlotMirror dR dS dP M N) ≪⊗≫ slotLiftMirror dR dS dP M N ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)
        (tensorRightComp₃ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (dP.dual ⊗ P)).symm) =
      Iso.refl _ ≪⊗≫ slotSMirror dR dS dP M N ≪⊗≫ slotNMirror dR dS dP M N ≪⊗≫ Iso.refl _ := by
  ext
  simp only [slotLiftMirror, slotSMirror, slotNMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp,
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  rw [map₂_innerOpenMirror_hom]
  simp only [Category.assoc]
  simp only [reassoc_of% frontCarrierMirror dR dS dP M N, reassoc_of% walkAMirror' dR dS dP M N, reassoc_of% walkB₁Mirror' dR dS dP M N,
    reassoc_of% walkB₂Mirror' dR dS dP M N, reassoc_of% walkB₃Mirror' dR dS dP M N, endCarrierMirror dR dS dP M N]
  rw [cancel_liftR₄]
  bicategory

end Cattrace.ShadowDatum
