import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The two cells of `κ°` that meet the outer source, at a source with a scalar head: the generic squares

Two definitions and three theorems (typed and proved by SHEAF G4 hand N3B, 2026-12-02). Generic, typed over and binding
`MonoidalBicategoryWeak`, no shadow datum: `c : I ⟶ X` and `g : I ⟶ Y` are two sources, `s : I ⟶ I` a scalar, `R•_X = runitInv X`,
`U_X` the identity 1-cell.

* `sourceHeadRunitInv c s : R•_I ≫ ((s ≫ c) ⊗ U_I) ≅ s ≫ (R•_I ≫ (c ⊗ U_I))` (definition) — the scalar head of a source under
  `R•_I ≫ (− ⊗ U_I)` taken out to the left: the tensorator `tensorRightComp s c I` (`Cattrace.Bicategory.Monoidal.Struct`), then
  `scalarRunitInvFst s` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`).
* `sourceHeadFstSplit c g s : R•_I ≫ (((s ≫ c) ⊗ U_I) ≫ (U_X ⊗ g)) ≅ s ≫ (R•_I ≫ ((c ⊗ U_I) ≫ (U_X ⊗ g)))` (definition) —
  `sourceHeadRunitInv c s` before the block `U_X ⊗ g`; `sourceHeadFstSplit_hom` unfolds it (`rfl`).
* `runitInvNaturality_sourceHeadRunitInv c s` — the pseudonaturality 2-cell of `R•` at `s ≫ c`, followed by
  `sourceHeadRunitInv c s`, is the associator followed by `s ◁` the pseudonaturality 2-cell of `R•` at `c`. From
  `runitInvNaturality_comp` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).
* `blockUnitMerge_sourceHeadFst c g s` —
  `R•_I ◁ (blockUnitMerge (s ≫ c) g).hom ≫ (sourceHeadFst c g s).hom = (sourceHeadFstSplit c g s).hom ≫ s ◁ R•_I ◁ (blockUnitMerge c g).hom`:
  the merge of two sources (`blockUnitMerge`, `Cattrace.Bicategory.Monoidal.ShadowRearrangement`) at a scalar-headed FIRST source,
  followed by the extraction `sourceHeadFst` (`…ScalarTail.Upper.Cells`), is the extraction `sourceHeadFstSplit` followed by the merge
  behind `s`. From `blockUnitMerge_comp_left_tensorIdCompRight`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp`) and one interchange.

**The consumer.** `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaOuter`: the two theorems are the squares of the fifth and
the seventh cell of `kappaMirror` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) — `(k5°)` and `(k7°)` in the declaration
docstrings, the only cells of `κ°` that meet its outer
source — at a scalar-headed outer source (the square (A°) of the upper scalar-tail ladder, called N3° in the declaration docstrings).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- The scalar head of a source under `R•_I ≫ (− ⊗ U_I)`, taken out to the left: `tensorRightComp s c I`, then `scalarRunitInvFst s`. -/
def sourceHeadRunitInv (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ≫ ((s ≫ c) ⊗ₘ 𝟙 (unitObj B)) ≅ s ≫ (runitInv (unitObj B) ≫ (c ⊗ₘ 𝟙 (unitObj B))) :=
  whiskerLeftIso (runitInv (unitObj B)) (tensorRightComp s c (unitObj B)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (scalarRunitInvFst s) (c ⊗ₘ 𝟙 (unitObj B)) ≪≫ α_ _ _ _

/-- `sourceHeadRunitInv` before a block `U_X ⊗ g`. -/
def sourceHeadFstSplit (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ≫ (((s ≫ c) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g)) ≅
      s ≫ (runitInv (unitObj B) ≫ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadRunitInv c s) (𝟙 X ⊗ₘ g) ≪⊗≫ Iso.refl _

/-- `sourceHeadFstSplit`, unfolded. -/
theorem sourceHeadFstSplit_hom (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (sourceHeadFstSplit c g s).hom = 𝟙 _ ⊗≫ (sourceHeadRunitInv c s).hom ▷ (𝟙 X ⊗ₘ g) ⊗≫ 𝟙 _ := rfl

/-- **(k5°), local, outer source**: `R•` natural at `s ≫ c`, followed by the extraction of the scalar, is `R•` natural at `c` behind
`s`. -/
theorem runitInvNaturality_sourceHeadRunitInv (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    (runitInvNaturality (s ≫ c)).hom ≫ (sourceHeadRunitInv c s).hom =
      (α_ s c (runitInv X)).hom ≫ s ◁ (runitInvNaturality c).hom := by
  rw [runitInvNaturality_comp]
  simp only [sourceHeadRunitInv, scalarRunitInvFst, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **(k7°), local, outer source**: the block-unit merge at the source `s ≫ c`, followed by the extraction `sourceHeadFst`, is the
extraction `sourceHeadFstSplit` followed by the block-unit merge at `c` behind `s`. -/
theorem blockUnitMerge_sourceHeadFst (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ◁ (blockUnitMerge (s ≫ c) g).hom ≫ (sourceHeadFst c g s).hom =
      (sourceHeadFstSplit c g s).hom ≫ s ◁ runitInv (unitObj B) ◁ (blockUnitMerge c g).hom := by
  have hm := blockUnitMerge_comp_left_tensorIdCompRight g s c
  have hex : (runitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ (blockUnitMerge c g).hom ≫
        (scalarRunitInvFst s).hom ▷ (c ⊗ₘ g) =
      (scalarRunitInvFst s).hom ▷ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g)) ≫
        (s ≫ runitInv (unitObj B)) ◁ (blockUnitMerge c g).hom := whisker_exchange _ _
  rw [hm, sourceHeadFstSplit_hom]
  simp only [sourceHeadFst, sourceHeadRunitInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp s c (unitObj B)).inv ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          (runitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ (blockUnitMerge c g).hom ⊗≫
          runitInv (unitObj B) ◁ ((tensorIdCompRight g s c).hom ≫ (tensorIdCompRight g s c).inv) ⊗≫
          (scalarRunitInvFst s).hom ▷ (c ⊗ₘ g) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp s c (unitObj B)).inv ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          (runitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ (blockUnitMerge c g).hom ⊗≫
          runitInv (unitObj B) ◁ 𝟙 ((s ⊗ₘ 𝟙 (unitObj B)) ≫ (c ⊗ₘ g)) ⊗≫
          (scalarRunitInvFst s).hom ▷ (c ⊗ₘ g) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp s c (unitObj B)).inv ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          ((runitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ (blockUnitMerge c g).hom ≫
            (scalarRunitInvFst s).hom ▷ (c ⊗ₘ g)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp s c (unitObj B)).inv ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          ((scalarRunitInvFst s).hom ▷ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g)) ≫
            (s ≫ runitInv (unitObj B)) ◁ (blockUnitMerge c g).hom) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory
