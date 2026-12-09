import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqErase
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2

/-!
# (GEN_eq) step (C), kind 2 — the 10 slot moves of the landed prefix at `Z := 𝟙 X` are casts: `pentRnAStep16–23` (`Z past …`, `slotTopSinkPast` / `slotPast`) and `(pentRnBStep10)⁻¹`, `(pentRnBStep8)⁻¹`, each the cast of its two slot erasures, from the landed Core2 facts `slotTopSinkPast_id_hom_eqToHom` / `slotPast_id_hom_eqToHom`.

G1 hand RS, 2026-11-17 (node `lem_rcg_head_slot_casts`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- SLOT: `pentRnAStep16` (`Z` past `C2`) at `Z := 𝟙 X` is a cast (Core2 `slotTopSinkPast_id_hom_eqToHom`). -/
theorem rcgSlot_A16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep16 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA15 d M N P).trans (rcgEraseA16 d M N P).symm) := by
  simp only [pentRnAStep16, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotTopSinkPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT: `pentRnAStep17` (`Z` past `P`) at `Z := 𝟙 X` is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_A17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep17 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA16 d M N P).trans (rcgEraseA17 d M N P).symm) := by
  simp only [pentRnAStep17, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT: `pentRnAStep18` (`Z` past `Ed`) at `Z := 𝟙 X` is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_A18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep18 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA17 d M N P).trans (rcgEraseA18 d M N P).symm) := by
  simp only [pentRnAStep18, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT: `pentRnAStep19` (`Z` past `N`) at `Z := 𝟙 X` is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_A19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep19 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA18 d M N P).trans (rcgEraseA19 d M N P).symm) := by
  simp only [pentRnAStep19, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT: `pentRnAStep20` (`Z` past `Ca`) at `Z := 𝟙 X` is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_A20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep20 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA19 d M N P).trans (rcgEraseA20 d M N P).symm) := by
  simp only [pentRnAStep20, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT: `pentRnAStep21` (`Z` past `jEb`) at `Z := 𝟙 X` is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_A21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep21 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA20 d M N P).trans (rcgEraseA21 d M N P).symm) := by
  simp only [pentRnAStep21, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT: `pentRnAStep22` (`Z` past `bp`) at `Z := 𝟙 X` is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_A22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep22 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA21 d M N P).trans (rcgEraseA22 d M N P).symm) := by
  simp only [pentRnAStep22, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT: `pentRnAStep23` (`Z` past `jEy`) at `Z := 𝟙 X` is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_A23 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnAStep23 d M N P (𝟙 (A ⊗ d.dual))).hom = eqToHom ((rcgEraseA22 d M N P).trans (rcgEraseA23 d M N P).symm) := by
  simp only [pentRnAStep23, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT, B side read backwards: `(pentRnBStep10 (𝟙 X))⁻¹` (`Z` past `Z`) is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_B10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep10 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom ((rcgEraseB10 d M N P).trans (rcgEraseB9 d M N P).symm) := by
  simp only [pentRnBStep10, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

/-- SLOT, B side read backwards: `(pentRnBStep8 (𝟙 X))⁻¹` (`Z` past `Z`) is a cast (Core2 `slotPast_id_hom_eqToHom`). -/
theorem rcgSlot_B8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRnBStep8 d M N P (𝟙 (A ⊗ d.dual))).inv = eqToHom ((rcgEraseB8 d M N P).trans (rcgEraseB7 d M N P).symm) := by
  simp only [pentRnBStep8, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, slotPast_id_hom_eqToHom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

end TwoDualizableData

end Cattrace
