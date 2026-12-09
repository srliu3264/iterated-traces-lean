import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.G1XiOpenHelpers

/-! # `CompareThreeShadowsRearrangementCompatRight.XiOpen`: the right residue's two `Ξ` blocks on the opened words, and their exchange with `openF`

STATEMENT MODULE (G3, right residue worker, 2026-10-30; two `sorry`s, `rcR_openSlot_Xi` and `rcR_openPent_Xi`; prefix `rcR_`). Piece (1) of
RESIDUE_R.md, WIDENING_REQUEST.md §4–§5.1: the residue's `xi` square compares `gamma1SlotRXi d M N P (pentRZ0 d)` with
`pentRNA_eq_NB d M N P (d.coevDual ≫ d.coev)` across the bridges, and the bridges pass through the OPENED normal forms (`OpenF`: the slot
content `Z₀' = b ≫ E_6 ≫ E*_y ≫ b'`, resp. `Z₀ = C*_7 ≫ C_1`, opened into events). Both `Ξ`'s are whiskered chains acting on the braid parts
`Π` of their words with the slot in a passive factor, so the same chains act on the opened words: `rcR_XiSlotOpen` (the two halves of
`gamma1SlotRXi`, the second now under `14 = 7 + 3 + 4` factors instead of `11 = 7 + 3 + 1`, the slot having become four events) and
`rcR_XiPentOpen` (`pentRNA_eq_NB`'s chain under `9 = 4 + 2 + 3` factors instead of `8 = 4 + 1 + 3`). The two theorems say that `openF`
carries one `Ξ` to the other.

## Proofs (natural language; the statements are what the bridges consume)
* `rcR_openSlot_Xi`. Write `W_A = pre₇ ⊙ π₁ ⊙ π₂ ⊙ s ⊙ rest` (`pre₇` the seven factors `SRC' ⊙ BOXES`, `π₁ π₂` the crossings of `Π_1^A`,
  `s` the F-form slot under `[A, A*, A]`, `rest = Π_2^A ⊙ SINKS`), `openF_A = pre₇ ◁ π₁ ◁ π₂ ◁ (open ▷ rest ≪≫ split)` with
  `open = nestIso [A, A*, A] (openSlotFour b E_6 E*_y b')` and `split = nestSplit₄ [A, A*, A] e₁ e₂ e₃ e₄ rest`. The first half of
  `gamma1SlotRXi` is `pre₇ ◁ (α⁻¹ ≪≫ X ▷ (s ⊙ rest) ≪≫ (… α⁻¹ …)⁻¹)` with `X = PiA1_eq ≪≫ slotBraidCompatR1 ≪≫ PiB1_eq⁻¹` on `π₁ ⊙ π₂`,
  and the opened first half is the same with `e₁ ⊙ e₂ ⊙ e₃ ⊙ e₄ ⊙ rest` in place of `s ⊙ rest`. Under the common `pre₇ ◁ −`: the associators
  `α⁻¹` are natural in their last argument (`associator_inv_naturality_right`), so `π₁ ◁ π₂ ◁ o` passes them to become `(π₁ ⊙ π₂) ◁ o`
  (`o = (open ▷ rest ≪≫ split).hom`), and `X ▷ (s ⊙ rest) ≫ (Π_1^B ◁ o) = ((π₁ ⊙ π₂) ◁ o) ≫ X ▷ (e₁ ⊙ … ⊙ rest)` is one `whisker_exchange`;
  the regrouping `(… α⁻¹ …)⁻¹` of `Π_1^B`'s three crossings passes `o` by associator naturality again. This gives
  `openF_A ≫ Ξ₁^op = Ξ₁ ≫ openF_Mid` with `openF_Mid = pre₇ ◁ π₁' ◁ π₂' ◁ π₃' ◁ (open ▷ rest ≪≫ split)` (the opening of
  `gamma1SlotRNMid`). The second half of `gamma1SlotRXi` is `pre₁₁ ◁ c₂` with `pre₁₁ = pre₇ ⊙ Π_1^B ⊙ s`, `c₂` on `Π_2^A ⊙ SINKS`; its
  opened form is `pre₁₄ ◁ c₂` with `pre₁₄ = pre₇ ⊙ Π_1^B ⊙ e₁ ⊙ e₂ ⊙ e₃ ⊙ e₄`; so under `pre₇ ⊙ Π_1^B ◁ −` the claim is
  `(open ▷ rest ≫ split) ≫ (e₁ ◁ e₂ ◁ e₃ ◁ e₄ ◁ c₂) = (s ◁ c₂) ≫ (open ▷ rest' ≫ split')`: `whisker_exchange` for `open ▷ −` against
  `s ◁ c₂`, and the naturality of `nestSplit₄ [A, A*, A] e₁ e₂ e₃ e₄ −` in its last argument (`nestSplit₄` is `tensorLeftComp⁻¹`s and
  associators, each natural: `tensorLeftComp_inv_natural_right`, `associator_naturality_right`). Composing the two halves gives the claim.
* `rcR_openPent_Xi`. `W_A = pre₄ ⊙ s ⊙ boxes₃ ⊙ Π'_A ⊙ SINKS'`, `openF_A = pre₄ ◁ (slotSinkSrc ▷ _ ≪≫ α_)`, `pentRNA_eq_NB = pre₈ ◁ c`
  (`pre₈ = pre₄ ⊙ s ⊙ boxes₃`), opened `pre₉ ◁ c` (`pre₉ = pre₄ ⊙ sink C*_7 ⊙ src C_1 ⊙ boxes₃`): under `pre₄ ◁ −`,
  `(slotSinkSrc.hom ▷ r ≫ α_.hom) ≫ (sink ◁ src ◁ boxes₃ ◁ c) = (s ◁ boxes₃ ◁ c) ≫ (slotSinkSrc.hom ▷ r' ≫ α_.hom)`: `whisker_exchange`
  and `associator_naturality_right`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `gamma1SlotRXi` on the opened words: the same two whiskered chains (`slotBraidCompatR1` on `Π_1`, `slotBraidCompatR2` on `Π_2`), the
second under `7 + 3 + 4` factors (the slot's four events) instead of `7 + 3 + 1`. -/
def rcR_XiSlotOpen (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRWAslotText d M N P ≅ rcRWBslotText d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (gamma1SlotRPiA1_eq d ≪≫ slotBraidCompatR1 d ≪≫ (gamma1SlotRPiB1_eq d).symm) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (gamma1SlotRPiA2_eq d ≪≫ slotBraidCompatR2 d ≪≫ (gamma1SlotRPiB2_eq d).symm) _ ≪≫ α_ _ _ _)))))))))))))))

/-- `pentRNA_eq_NB` on the opened words: `pentRBraidCompat` whiskered under `4 + 2 + 3` factors (the slot's two events) instead of `4 + 1 + 3`. -/
def rcR_XiPentOpen (d : TwoDualizableData A) (M N P : A ⟶ A) : rcRWApentText d M N P ≅ rcRWBpentText d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (pentRPiA_eq d ≪≫ pentRBraidCompat d ≪≫ (pentRPiB_eq d).symm) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))))))

/-- **`openF` carries `Ξ'^{Z₀'}` to its opened form** (the slot side): the slot sits in a passive factor of both halves of
`gamma1SlotRXi`, so the opening commutes with them (`whisker_exchange`, the naturality of the associators and of `nestSplit₄` in the rest;
the module docstring). -/
theorem rcR_openSlot_Xi (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_openASlot d M N P).hom ≫ (rcR_XiSlotOpen d M N P).hom =
      (gamma1SlotRXi d M N P (pentRZ0 d)).hom ≫ (rcR_openBSlot d M N P).hom := by
  unfold rcR_openASlot rcR_XiSlotOpen gamma1SlotRXi rcR_openBSlot
  exact rcLg1_wL_hom_trans_eq (rcLg1_wL_hom_trans_eq (rcLg1_wL_hom_trans_eq (rcLg1_wL_hom_trans_eq (rcLg1_wL_hom_trans_eq (rcLg1_wL_hom_trans_eq (rcLg1_wL_hom_trans_eq (rcLg1_hom_of_iso_eq (rcLg1_assemble2 (rcLg1_assemble3 (rcLg1_reassocInv_base _) (whiskerLeftIso_whiskerRightIso_exchange _ _) (rcLg1_symm_nat (rcLg1_reassocInv_step (rcLg1_reassocInv_base _)))) (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcLg1_wL_trans_eq (rcRg1_openFour_exchange _ _ _ _ _ _ _))))))))))))

/-- **`openF` carries `pentRNA_eq_NB` at `Z₀` to its opened form** (the pentagon side): the slot sits before the boxes, in a passive factor of
the whiskered `pentRBraidCompat`, so the opening commutes with it (`whisker_exchange`, `associator_naturality_right`; the module docstring). -/
theorem rcR_openPent_Xi (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_openAPent d M N P).hom ≫ (rcR_XiPentOpen d M N P).hom =
      (pentRNA_eq_NB d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openBPent d M N P).hom := by
  unfold rcR_openAPent rcR_XiPentOpen pentRNA_eq_NB rcR_openBPent
  exact rcLg1_wL_hom_eq (rcLg1_wL_hom_eq (rcLg1_wL_hom_eq (rcLg1_wL_hom_eq (rcRg1_openPair_exchange_hom _ _))))

end

end TwoDualizableData

end Cattrace
