import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The two cells of `κ` that meet a scalar-headed outer source: the local squares of `L•`-naturality and of the unit-block merge

Two definitions and four theorems, proved (by SHEAF G4 hand N3C, 2026-12-02). Generic: two sources `c : I ⟶ X`, `g : I ⟶ Y` and a scalar
`s : I ⟶ I`; no events, no shadow datum. `L•_I` is the inverse left unitor at the unit 0-cell, `U_I` its identity 1-cell. The module is the
lower twin of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.OuterCells`. In the declaration docstrings (k5) is the pseudonaturality of
`L•` at a source and (k7) the unit-block merge of two sources: the two cells of the chain `κ` of the lower shadow that meet its outer
source.

The carriers (2-isomorphisms):
* `sourceHeadLunitInv c s : L•_I ⊙ (U_I ⊗ (s ⊙ c)) ≅ s ⊙ (L•_I ⊙ (U_I ⊗ c))` — the scalar head of a source under `L•_I ⊙ (U_I ⊗ −)`, taken out
  to the left: the inverse tensorator `tensorLeftComp I s c`, then `scalarLunitInvSnd s`;
* `sourceHeadLSndSplit g c s : L•_I ⊙ ((U_I ⊗ (s ⊙ c)) ⊙ (g ⊗ U_X)) ≅ s ⊙ (L•_I ⊙ ((U_I ⊗ c) ⊙ (g ⊗ U_X)))` — `sourceHeadLunitInv c s` whiskered
  by the block `g ⊗ U_X`; `sourceHeadLSndSplit_hom` unfolds it, by `rfl`.

The theorems:
* `lunitInvNaturality_comp_weak E₁ E₂` — the pseudonaturality of `L•` at a composite `E₁ ⊙ E₂` is the pasting (`squarePaste`) of its two
  components, followed by the tensorator `tensorLeftComp I E₁ E₂` behind `L•`. It has the statement and the proof of the landed
  `lunitInvNaturality_comp` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry`), which is typed over the quasistrict class
  `MonoidalBicategory`; here the class is `MonoidalBicategoryWeak`.
* `lunitInvNaturality_sourceHeadLunitInv c s` — the local square of (k5): `lunitInvNaturality (s ⊙ c)` followed by `sourceHeadLunitInv c s`
  is the associator followed by `s ◁ lunitInvNaturality c`. Proof: `lunitInvNaturality_comp_weak s c`; the component at `s` is the inverse
  of `scalarLunitInvSnd s`, and the tensorator cancels.
* `unitBlockMerge_sourceHeadLSnd g c s` — the local square of (k7):
  `L•_I ◁ (unitBlockMerge g (s ⊙ c)) ≫ sourceHeadLSnd g c s = sourceHeadLSndSplit g c s ≫ s ◁ L•_I ◁ (unitBlockMerge g c)`.
  Proof: the landed `unitBlockMerge_comp_right g s c` (the merge at a composite second block), one cancellation of a tensorator against
  its inverse, one interchange of the merge at `c` with `scalarLunitInvSnd s`, coherence.

**The class.** Typed over and binding `MonoidalBicategoryWeak`; no braiding occurs.

**The landed facts used.** `unitBlockMerge_comp_right` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2`); `squarePaste`
and `squarePaste_hom` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`); `tensorLeft_mapComp_eq` (`Cattrace.Bicategory.Monoidal.TensorWith`);
`lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`); `unitBlockMerge` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`);
`tensorLeftComp` (`Cattrace.Bicategory.Monoidal.Struct`). The cells of the route: `scalarLunitInvSnd` and `sourceHeadLSnd`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- The pseudonaturality of `L•` at a composite is the pasting of its two components, through `tensorLeftComp I`.
Class twin of `Cattrace.lunitInvNaturality_comp` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry`), removed by the in-place
record `weak_class_twins_inplace`. -/
theorem lunitInvNaturality_comp_weak {R R' R'' : B} (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    lunitInvNaturality (E₁ ≫ E₂) =
      squarePaste (lunitInvNaturality E₁) (lunitInvNaturality E₂) ≪≫
        whiskerLeftIso (lunitInv R) (tensorLeftComp (unitObj B) E₁ E₂) := by
  have hc : (lunitInvNaturality (E₁ ≫ E₂)).hom ≫ lunitInv R ◁ ((tensorLeft (unitObj B)).mapComp E₁ E₂).hom =
      (Iso.refl (E₁ ≫ E₂)).hom ▷ lunitInv R'' ≫ (α_ _ _ _).hom ≫ E₁ ◁ (lunitInvNaturality E₂).hom ≫
        (α_ _ _ _).inv ≫ (lunitInvNaturality E₁).hom ▷ (𝟙 (unitObj B) ⊗ₘ E₂) ≫ (α_ _ _ _).hom :=
    (lunitEquiv B).inv.naturality_comp E₁ E₂
  rw [tensorLeft_mapComp_eq] at hc
  simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom] at hc
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom]
  rw [← cancel_mono (lunitInv R ◁ (tensorLeftComp (unitObj B) E₁ E₂).inv)]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  exact hc

/-- The scalar head of a source under `L•_I ≫ (U_I ⊗ −)`, taken out to the left: `tensorLeftComp I s c`, then `scalarLunitInvSnd s`. -/
def sourceHeadLunitInv (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ (s ≫ c)) ≅ s ≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ c)) :=
  whiskerLeftIso (lunitInv (unitObj B)) (tensorLeftComp (unitObj B) s c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (scalarLunitInvSnd s) (𝟙 (unitObj B) ⊗ₘ c) ≪≫ α_ _ _ _

/-- `sourceHeadLunitInv` before a block `g ⊗ U_X`. -/
def sourceHeadLSndSplit (g : unitObj B ⟶ Y) (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (s ≫ c)) ≫ (g ⊗ₘ 𝟙 X)) ≅
      s ≫ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ c) ≫ (g ⊗ₘ 𝟙 X))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (sourceHeadLunitInv c s) (g ⊗ₘ 𝟙 X) ≪⊗≫ Iso.refl _

/-- `sourceHeadLSndSplit`, unfolded. -/
theorem sourceHeadLSndSplit_hom (g : unitObj B ⟶ Y) (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    (sourceHeadLSndSplit g c s).hom = 𝟙 _ ⊗≫ (sourceHeadLunitInv c s).hom ▷ (g ⊗ₘ 𝟙 X) ⊗≫ 𝟙 _ := rfl

/-- **(k5), local, outer source**: `L•` natural at `s ≫ c`, followed by the extraction of the scalar, is `L•` natural at `c` behind
`s`. -/
theorem lunitInvNaturality_sourceHeadLunitInv (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    (lunitInvNaturality (s ≫ c)).hom ≫ (sourceHeadLunitInv c s).hom =
      (α_ s c (lunitInv X)).hom ≫ s ◁ (lunitInvNaturality c).hom := by
  rw [lunitInvNaturality_comp_weak]
  simp only [sourceHeadLunitInv, scalarLunitInvSnd, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **(k7), local, outer source**: the unit-block merge at the source `s ≫ c` in its second argument, followed by the extraction
`sourceHeadLSnd`, is the extraction `sourceHeadLSndSplit` followed by the unit-block merge at `c` behind `s`. -/
theorem unitBlockMerge_sourceHeadLSnd (g : unitObj B ⟶ Y) (c : unitObj B ⟶ X) (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ◁ (unitBlockMerge g (s ≫ c)).hom ≫ (sourceHeadLSnd g c s).hom =
      (sourceHeadLSndSplit g c s).hom ≫ s ◁ lunitInv (unitObj B) ◁ (unitBlockMerge g c).hom := by
  have hm := unitBlockMerge_comp_right g s c
  have hex : (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (unitBlockMerge g c).hom ≫
        (scalarLunitInvSnd s).hom ▷ (g ⊗ₘ c) =
      (scalarLunitInvSnd s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ c) ≫ (g ⊗ₘ 𝟙 X)) ≫
        (s ≫ lunitInv (unitObj B)) ◁ (unitBlockMerge g c).hom := whisker_exchange _ _
  rw [hm, sourceHeadLSndSplit_hom]
  simp only [sourceHeadLSnd, sourceHeadLunitInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) s c).inv ▷ (g ⊗ₘ 𝟙 X)) ⊗≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (unitBlockMerge g c).hom ⊗≫
          lunitInv (unitObj B) ◁ ((tensorIdCompLeft g s c).hom ≫ (tensorIdCompLeft g s c).inv) ⊗≫
          (scalarLunitInvSnd s).hom ▷ (g ⊗ₘ c) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) s c).inv ▷ (g ⊗ₘ 𝟙 X)) ⊗≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (unitBlockMerge g c).hom ⊗≫
          lunitInv (unitObj B) ◁ 𝟙 ((𝟙 (unitObj B) ⊗ₘ s) ≫ (g ⊗ₘ c)) ⊗≫
          (scalarLunitInvSnd s).hom ▷ (g ⊗ₘ c) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) s c).inv ▷ (g ⊗ₘ 𝟙 X)) ⊗≫
          ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (unitBlockMerge g c).hom ≫
            (scalarLunitInvSnd s).hom ▷ (g ⊗ₘ c)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) s c).inv ▷ (g ⊗ₘ 𝟙 X)) ⊗≫
          ((scalarLunitInvSnd s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ c) ≫ (g ⊗ₘ 𝟙 X)) ≫
            (s ≫ lunitInv (unitObj B)) ◁ (unitBlockMerge g c).hom) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory
