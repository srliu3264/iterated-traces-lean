import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPass
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingThd
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorNatural

/-!
# The pass through a passive letter `U_Y ⊗ m` (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The front `(L•_Y ⊗ U_K) ⊙ ((C ⊗ U_Y) ⊗ U_K)` acts on the factor `Y`;
a letter `U_Y ⊗ m` acting on the other factor passes it by two interchanges (`blockInterchange (L•_Y) m`, `blockInterchange (C ⊗ U_Y) m`),
after which the front is read at the block `Y ⊗ K` (`frontMerge C Y K`) and `m` is carried through `a•` into the slot (`assocInvNat`,
`tensorIdLeft`). `passFront_tensorLeft` says this equals `passFront C (U_Y ⊗ m)`: the naturality of `L•` at `U_Y ⊗ m` against the interchange
with `L•_Y` is the modification law of Stay's `λ` in its second variable (`lunitInvTensor_natural_right`, the weak twin of
`SlotUnitForms/Modif.lean`'s `lunitInvTensor_isModif`, stated with its sorry in `SortBotLevelsCoevUnitTensorNatural`), and the interchange of `C` with `U_Y ⊗ m` against the one of
`C ⊗ U_Y` with `m` is the pasting law of `a•`'s naturality at `(C, U_Y, U_K) ⊙ (U, U_Y, m) = (U, U_Y, m) ⊙ (C, U_Y, U_{K'})`
(`k6Gen_pass_tensorLeft`: both sides are `a•` at `(C, U_Y, m)` conjugated by the merges, `SortBotLevelsCoevPastingThd`'s
`assocInvNat_pass_thd_fst` and `assocInvNat_pass_fst_thd`, the two merges of `blockInterchange = unitBlockMerge ≪≫ blockUnitMerge⁻¹`
cancelling as in `assocInvNat_pass_interchange`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Pasting

variable {A A' : B} (C : unitObj B ⟶ A ⊗ A')

/-- **The pasting law of `a•`'s naturality at the composites `(U_I, U_Y, m) ⊙ (C, U_Y, U_{K'})` and `(C, U_Y, U_K) ⊙ (U_{A⊗A'}, U_Y, m)`**:
`m` carried through `a•_{I,Y,−}` (`assocInvNat (𝟙 I) (𝟙 Y) m`, `tensorIdLeft`), then `a•` past `C ⊗ U` (`k6Gen C Y K'`), then the interchange of
`C` with `U_Y ⊗ m`, equals the interchange of `C ⊗ U_Y` with `m`, `a•` past `C ⊗ U` (`k6Gen C Y K`), then `m` carried through `a•_{A⊗A',Y,−}`.
Both are `a•`'s cell at `(C, U_Y, m)` conjugated by the merges `unitBlockMerge`/`blockUnitMerge` (`assocInvNat_pass_thd_fst`,
`assocInvNat_pass_fst_thd`), the two merges of `blockInterchange` cancelling. -/
theorem k6Gen_pass_tensorLeft (Y : B) {K K' : B} (m : K ⟶ K') :
    (assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).inv) ▷
          ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ≫
        (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (k6Gen C Y K').hom ≫ (α_ _ _ _).inv ≫
        (blockInterchange C (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (A ⊗ A') Y K' ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) Y K ◁ (blockInterchange (C ⊗ₘ 𝟙 Y) m).hom ≫ (α_ _ _ _).inv ≫
        (k6Gen C Y K).hom ▷ (𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
        (C ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv (A ⊗ A') Y K ◁ (tensorIdLeft (A ⊗ A') Y m).inv ≫
          (assocInvNat (𝟙 (A ⊗ A')) (𝟙 Y) m).inv) := by
  have e1 : (unitBlockMerge C (𝟙 Y ⊗ₘ m)).inv ≫ (blockInterchange C (𝟙 Y ⊗ₘ m)).hom = (blockUnitMerge C (𝟙 Y ⊗ₘ m)).inv := by
    simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
  have e2 : (blockInterchange (C ⊗ₘ 𝟙 Y) m).hom ≫ (blockUnitMerge (C ⊗ₘ 𝟙 Y) m).hom = (unitBlockMerge (C ⊗ₘ 𝟙 Y) m).hom := by
    simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = ((assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).inv) ▷
            ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ≫ (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (k6Gen C Y K').hom) ≫ (α_ _ _ _).inv ≫
          (blockInterchange C (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (A ⊗ A') Y K' ≫ (α_ _ _ _).hom := by
        simp only [Category.assoc]
    _ = (α_ _ _ _).hom ≫ assocInv (unitObj B) Y K ◁ (unitBlockMerge (C ⊗ₘ 𝟙 Y) m).hom ≫ (assocInvNat C (𝟙 Y) m).inv ≫
          ((unitBlockMerge C (𝟙 Y ⊗ₘ m)).inv ≫ (blockInterchange C (𝟙 Y ⊗ₘ m)).hom) ▷ assocInv (A ⊗ A') Y K' ≫ (α_ _ _ _).hom := by
        rw [assocInvNat_pass_thd_fst C Y m]
        bicategory
    _ = (α_ _ _ _).hom ≫ assocInv (unitObj B) Y K ◁ ((blockInterchange (C ⊗ₘ 𝟙 Y) m).hom ≫ (blockUnitMerge (C ⊗ₘ 𝟙 Y) m).hom) ≫
          (assocInvNat C (𝟙 Y) m).inv ≫ (blockUnitMerge C (𝟙 Y ⊗ₘ m)).inv ▷ assocInv (A ⊗ A') Y K' ≫ (α_ _ _ _).hom := by
        rw [e1, e2]
    _ = (α_ _ _ _).hom ≫ assocInv (unitObj B) Y K ◁ (blockInterchange (C ⊗ₘ 𝟙 Y) m).hom ≫ (α_ _ _ _).inv ≫
          ((k6Gen C Y K).hom ▷ (𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
            (C ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv (A ⊗ A') Y K ◁ (tensorIdLeft (A ⊗ A') Y m).inv ≫
              (assocInvNat (𝟙 (A ⊗ A')) (𝟙 Y) m).inv)) := by
        rw [assocInvNat_pass_fst_thd C Y m]
        bicategory
    _ = _ := rfl

end Pasting

section Passive

variable {A A' : B} (C : unitObj B ⟶ A ⊗ A')

/-- **The pass through a passive letter `U_Y ⊗ m`**: `passFront C (U_Y ⊗ m)` is the interchange of `L•_Y` with `m`, the interchange of
`C ⊗ U_Y` with `m`, the front read at the block `Y ⊗ K` (`frontMerge C Y K`), and `m` carried through `a•_{A⊗A',Y,−}` into the slot
(`tensorIdLeft`, `assocInvNat (𝟙) (𝟙) m`) — by `lunitInvTensor_natural_right` and `k6Gen_pass_tensorLeft`. -/
theorem passFront_tensorLeft (Y : B) {K K' : B} (m : K ⟶ K') :
    (passFront C (𝟙 Y ⊗ₘ m)).hom =
      𝟙 _ ⊗≫ (blockInterchange (lunitInv Y) m).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ⊗≫
        (lunitInv Y ⊗ₘ 𝟙 K) ◁ (blockInterchange (C ⊗ₘ 𝟙 Y) m).hom ⊗≫
        (frontMerge C Y K).hom ▷ (𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ m) ⊗≫
        lunitInv (Y ⊗ K) ◁ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ◁
          (assocInv (A ⊗ A') Y K ◁ (tensorIdLeft (A ⊗ A') Y m).inv ≫ (assocInvNat (𝟙 (A ⊗ A')) (𝟙 Y) m).inv)) ⊗≫ 𝟙 _ := by
  have hW := lunitInvTensor_natural_right Y m
  have hK := k6Gen_pass_tensorLeft C Y m
  rw [passFront_hom, frontMerge_hom, frontMerge_hom, passCore_hom]
  calc _ = 𝟙 _ ⊗≫ (𝟙 Y ⊗ₘ m) ◁ ((lunitInvTensor Y K').hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K')) ⊗≫
        (((𝟙 Y ⊗ₘ m) ≫ lunitInv (Y ⊗ K')) ◁ (k6Gen C Y K').hom ≫
          (lunitInvNaturalityWeak (𝟙 Y ⊗ₘ m)).hom ▷ ((C ⊗ₘ 𝟙 (Y ⊗ K')) ≫ assocInv (A ⊗ A') Y K')) ⊗≫
        lunitInv (Y ⊗ K) ◁ ((blockInterchange C (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (A ⊗ A') Y K') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Y ⊗ₘ m) ◁ ((lunitInvTensor Y K').hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K')) ⊗≫
        ((lunitInvNaturalityWeak (𝟙 Y ⊗ₘ m)).hom ▷ (assocInv (unitObj B) Y K' ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K')) ≫
          (lunitInv (Y ⊗ K) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ m))) ◁ (k6Gen C Y K').hom) ⊗≫
        lunitInv (Y ⊗ K) ◁ ((blockInterchange C (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (A ⊗ A') Y K') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((𝟙 Y ⊗ₘ m) ◁ (lunitInvTensor Y K').hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturalityWeak (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (unitObj B) Y K' ≫ (α_ _ _ _).hom) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ⊗≫
        lunitInv (Y ⊗ K) ◁ ((α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (k6Gen C Y K').hom ≫ (α_ _ _ _).inv ≫
          (blockInterchange C (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (A ⊗ A') Y K' ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((blockInterchange (lunitInv Y) m).hom ≫ (lunitInvTensor Y K).hom ▷ (𝟙 (unitObj B ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
          lunitInv (Y ⊗ K) ◁ (assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).inv ≫
            (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).inv)) ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ⊗≫
        lunitInv (Y ⊗ K) ◁ ((α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (k6Gen C Y K').hom ≫ (α_ _ _ _).inv ≫
          (blockInterchange C (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (A ⊗ A') Y K' ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        rw [hW]
    _ = 𝟙 _ ⊗≫ (blockInterchange (lunitInv Y) m).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ⊗≫
        (lunitInvTensor Y K).hom ▷ ((𝟙 (unitObj B ⊗ Y) ⊗ₘ m) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K')) ⊗≫
        lunitInv (Y ⊗ K) ◁
          ((assocInv (unitObj B) Y K ◁ (tensorIdLeft (unitObj B) Y m).inv ≫ (assocInvNat (𝟙 (unitObj B)) (𝟙 Y) m).inv) ▷
              ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ≫
            (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ m)) ◁ (k6Gen C Y K').hom ≫ (α_ _ _ _).inv ≫
            (blockInterchange C (𝟙 Y ⊗ₘ m)).hom ▷ assocInv (A ⊗ A') Y K' ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (blockInterchange (lunitInv Y) m).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ⊗≫
        (lunitInvTensor Y K).hom ▷ ((𝟙 (unitObj B ⊗ Y) ⊗ₘ m) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K')) ⊗≫
        lunitInv (Y ⊗ K) ◁
          ((α_ _ _ _).hom ≫ assocInv (unitObj B) Y K ◁ (blockInterchange (C ⊗ₘ 𝟙 Y) m).hom ≫ (α_ _ _ _).inv ≫
            (k6Gen C Y K).hom ▷ (𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ m) ≫ (α_ _ _ _).hom ≫
            (C ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv (A ⊗ A') Y K ◁ (tensorIdLeft (A ⊗ A') Y m).inv ≫
              (assocInvNat (𝟙 (A ⊗ A')) (𝟙 Y) m).inv)) ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫ (blockInterchange (lunitInv Y) m).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ⊗≫
        ((lunitInvTensor Y K).hom ▷ ((𝟙 (unitObj B ⊗ Y) ⊗ₘ m) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K')) ≫
          (lunitInv (Y ⊗ K) ≫ assocInv (unitObj B) Y K) ◁ (blockInterchange (C ⊗ₘ 𝟙 Y) m).hom) ⊗≫
        lunitInv (Y ⊗ K) ◁ ((k6Gen C Y K).hom ▷ (𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ m)) ⊗≫
        lunitInv (Y ⊗ K) ◁ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv (A ⊗ A') Y K ◁ (tensorIdLeft (A ⊗ A') Y m).inv ≫
          (assocInvNat (𝟙 (A ⊗ A')) (𝟙 Y) m).inv)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (blockInterchange (lunitInv Y) m).hom ▷ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K') ⊗≫
        ((lunitInv Y ⊗ₘ 𝟙 K) ◁ (blockInterchange (C ⊗ₘ 𝟙 Y) m).hom ≫
          (lunitInvTensor Y K).hom ▷ (((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 K) ≫ (𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ m))) ⊗≫
        lunitInv (Y ⊗ K) ◁ ((k6Gen C Y K).hom ▷ (𝟙 ((A ⊗ A') ⊗ Y) ⊗ₘ m)) ⊗≫
        lunitInv (Y ⊗ K) ◁ ((C ⊗ₘ 𝟙 (Y ⊗ K)) ◁ (assocInv (A ⊗ A') Y K ◁ (tensorIdLeft (A ⊗ A') Y m).inv ≫
          (assocInvNat (𝟙 (A ⊗ A')) (𝟙 Y) m).inv)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

end Passive

end Cattrace.MonoidalBicategory
