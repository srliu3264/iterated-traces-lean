import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-! # The slot carry of a right insertion through the pentagon (part `SlotUnitForms.SlotCarryPentagon`)

**(b-id)** `slotKappa_whiskerLeft_pentagonator_eq`: the slot carry of a left-whiskered right insertion `𝟙 Z ⊗ₘ S` against the
interchange `blockInterchange (assoc X Y Z) S` — the second letter of the short side `assoc (X ⊗ Y) Z _ ≫ assoc X Y (Z ⊗ _)`
of the pentagon carrying `S` is, up to the pentagonators at `unitObj B` and at `W`, the carry through the long side
`(assoc X Y Z ⊗ₘ 𝟙) ≫ assoc X (Y ⊗ Z) _ ≫ (𝟙 X ⊗ₘ assoc Y Z _)`: the interchange `blockInterchange (assoc X Y Z) S`, then
the two slot carries `slotKappa X (Y ⊗ Z) S`, `whiskerNatLeft (𝟙 X) (slotKappa Y Z S)`. It is the naturality of the
pentagonator in its last strand at the identity boxes, `pentagonator_isModif_unit_unit_rest` (`Modif`), read as an equation of
isos by `IsModif.conj_eq'` (`Hex25Unit`). Statement frozen by G3 worker a0426 (2026-10-26,
`lean/.sandbox/G3/g1blk/Blk25_bid_stmt.lean`), delivered as a part by G3 worker a450e.

**Where it is used.** The primed regroup end (E5') of block (25, 1) of `gamma1Slot_eq` (`τ25c'_eq`, DAG node
`lem_gamma1_slot_eq_block_25_ref_prime`, step 1) carries the nested right insertion `t = 𝟙 T₁ ⊗ₘ (runitInv T₂ ≫ (𝟙 T₂ ⊗ₘ S))`
through the regroup nest `srcNest z₁ z₂ r _` by `compNat (slotKappa z₁ (z₂ ⊗ r) t) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t))`
(`Hex25Rho`: `τ25ρc'`). After the un-nesting `split25 = topInsertUnnest' T₁ T₂ S ≪≫ α⁻¹ : t ≅ (runitInv (T₁ ⊗ T₂) ≫
(𝟙 (T₁ ⊗ T₂) ⊗ₘ S)) ≫ assoc T₁ T₂ V` and `slotKappa_comp` (`SrcCarry`), each nest letter carries three letters: (ri)
`runitInv (T₁ ⊗ T₂)` — `slotKappa_runitInv_eq` (`UnitCarry`, the a-id); (b-id) `𝟙 (T₁ ⊗ T₂) ⊗ₘ S` — this part; (a)
`assoc T₁ T₂ V` — `slotKappa X Y (assoc T₁ T₂ V)` is by definition `whiskerRightIso (tensorIdLeft X Y _).symm _ ≪≫
assocNat (𝟙 X) (𝟙 Y) (assoc T₁ T₂ V)`, already an explicit structural cell; its identification with the generated coherence
`coh25ρ'` is a rebracketing (`rebr_eq_cell`), block-specific, so no generic `a`-statement is stated here.

Namespace `Cattrace.MonoidalBicategory`, `[MonoidalBicategory B]`; axioms `propext, Classical.choice, Quot.sound`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **(b-id)** The slot carry of the right insertion `S` through the short side `a ≫ a` of the pentagon, whose second letter
is `slotKappa X Y (𝟙 Z ⊗ₘ S)`, is the carry through the long side — `blockInterchange (assoc X Y Z) S`, then the two slot
carries — conjugated by the pentagonators at `unitObj B` and at `W` (`pentagonator_isModif_unit_unit_rest`, as an equation of
isos). -/
theorem slotKappa_whiskerLeft_pentagonator_eq (X Y Z : B) {W : B} (S : unitObj B ⟶ W) :
    whiskerLeftIso (𝟙 ((X ⊗ Y) ⊗ Z) ⊗ₘ S) (pentagonator X Y Z W).symm ≪≫
        compNat (blockInterchange (assoc X Y Z) S)
          (compNat (slotKappa X (Y ⊗ Z) S) (whiskerNatLeft (𝟙 X) (slotKappa Y Z S))) ≪≫
        whiskerRightIso (pentagonator X Y Z (unitObj B)) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ S))) =
      compNat (slotKappa (X ⊗ Y) Z S) (slotKappa X Y (𝟙 Z ⊗ₘ S)) :=
  IsModif.conj_eq' (pentagonator_isModif_unit_unit_rest X Y Z S)

end Cattrace.MonoidalBicategory
