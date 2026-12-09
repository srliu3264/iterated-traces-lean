import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The merge square of the cell (k7) of `κ` at the inner source with a scalar head

Three theorems, proved (by SHEAF G4 hand N3C, 2026-12-02). The head is

* `ShadowEvents.scalarHeadMergeSquareLo dR dS s M N : ScalarHeadMergeSquareLo dR dS s M N`

— the proposition `ScalarHeadMergeSquareLo` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`, one of the four named squares
of the ladder of `κ_{R,S}(M, N)` at the scalar-headed inner source `s ⊙ C_S`. There (k7) is the unit-block merge
`unitBlockMerge C_S C_R : (U_I ⊗ C_R) ⊙ (C_S ⊗ U) ≅ C_S ⊗ C_R` behind `L•_I`, with `s ⊙ C_S` in its first argument; the square stands
between the carrier at the seventh source word (`sourceHeadLFstSplit`, in front of the merge) and the carrier at the eighth
(`sourceHeadLFst`, behind it). The docstring of the head calls it square 1 of (C_h): (C_h) is the mark of the square
`KappaInnerHeadSquareSnd` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`), which the four named squares give.

The generic part (two sources `c : I ⟶ X`, `g : I ⟶ Y`, a scalar `s : I ⟶ I`; no events):
* `sourceHeadLFstSplit_hom c g s` — the carrier `sourceHeadLFstSplit c g s` unfolded into its three cells (the inverse tensorator
  `tensorRightComp s c Y`, the interchange `blockInterchange s g`, `scalarLunitInvFst s`), by `rfl`;
* `unitBlockMerge_sourceHeadLFst c g s` — the local square:
  `L•_I ◁ (unitBlockMerge (s ⊙ c) g) ≫ sourceHeadLFst c g s = sourceHeadLFstSplit c g s ≫ s ◁ L•_I ◁ (unitBlockMerge c g)`.
  Proof: `unitBlockMerge_comp_left s c g` (the merge at a composite first block); `tensorIdCompRight_eq_compTensorRightId g s c` (the two
  tensorators `compTensorRightId g s c` and `tensorIdCompRight g s c` compared); the definition of `blockInterchange s g` as the merge
  `unitBlockMerge s g` followed by the inverse of `blockUnitMerge s g`; one interchange (`whisker_exchange`) of the merge at `c` with
  `scalarLunitInvFst s`; coherence.

**Proof of the head.** `unitBlockMerge_sourceHeadLFst C_S C_R s`, whiskered by the word behind the two sources, after unfolding
`innerHeadCarrier₇` and `innerHeadCarrier₈`.

**The class.** The generic part is typed over and binds `MonoidalBicategoryWeak`; the head binds `SymmetricMonoidalBicategoryWeak`,
the class of the proposition it proves.

**The landed facts used.** `unitBlockMerge_comp_left` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp`);
`tensorIdCompRight_eq_compTensorRightId` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms`);
`unitBlockMerge`, `blockUnitMerge` and `blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `compTensorRightId` and
`tensorIdCompRight` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells`). The cells of the route: `sourceHeadLFst` and
`scalarLunitInvFst` (`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `sourceHeadLFstSplit`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells`); `innerHeadCarrier₇` and `innerHeadCarrier₈`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- `sourceHeadLFstSplit`, unfolded. -/
theorem sourceHeadLFstSplit_hom (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (sourceHeadLFstSplit c g s).hom =
      𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ g) ◁ (tensorRightComp s c Y).inv) ⊗≫
        lunitInv (unitObj B) ◁ ((blockInterchange s g).hom ▷ (c ⊗ₘ 𝟙 Y)) ⊗≫
        (scalarLunitInvFst s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ≫ (c ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := rfl

/-- **(k7), local, inner source**: the unit-block merge at the source `s ≫ c` in its first argument, followed by the extraction
`sourceHeadLFst`, is the extraction `sourceHeadLFstSplit` followed by the unit-block merge at `c` behind `s`. -/
theorem unitBlockMerge_sourceHeadLFst (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    lunitInv (unitObj B) ◁ (unitBlockMerge (s ≫ c) g).hom ≫ (sourceHeadLFst c g s).hom =
      (sourceHeadLFstSplit c g s).hom ≫ s ◁ lunitInv (unitObj B) ◁ (unitBlockMerge c g).hom := by
  have hm := unitBlockMerge_comp_left s c g
  have ht := tensorIdCompRight_eq_compTensorRightId g s c
  have ht' : (compTensorRightId g s c).hom ≫ (tensorIdCompRight g s c).inv =
      (blockUnitMerge s g).inv ▷ (c ⊗ₘ 𝟙 Y) ≫ (α_ _ _ _).hom ≫ (s ⊗ₘ 𝟙 (unitObj B)) ◁ (unitBlockMerge c g).hom := by
    rw [Iso.comp_inv_eq, ht]
    simp
  have hi : (unitBlockMerge s g).hom ≫ (blockUnitMerge s g).inv = (blockInterchange s g).hom := by
    simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom]
  have hex : (lunitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ (unitBlockMerge c g).hom ≫
        (scalarLunitInvFst s).hom ▷ (c ⊗ₘ g) =
      (scalarLunitInvFst s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ≫ (c ⊗ₘ 𝟙 Y)) ≫
        (s ≫ lunitInv (unitObj B)) ◁ (unitBlockMerge c g).hom := whisker_exchange _ _
  rw [hm, sourceHeadLFstSplit_hom]
  simp only [sourceHeadLFst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ g) ◁ (tensorRightComp s c Y).inv) ⊗≫
          lunitInv (unitObj B) ◁ ((unitBlockMerge s g).hom ▷ (c ⊗ₘ 𝟙 Y)) ⊗≫
          lunitInv (unitObj B) ◁ ((compTensorRightId g s c).hom ≫ (tensorIdCompRight g s c).inv) ⊗≫
          (scalarLunitInvFst s).hom ▷ (c ⊗ₘ g) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ g) ◁ (tensorRightComp s c Y).inv) ⊗≫
          lunitInv (unitObj B) ◁ ((unitBlockMerge s g).hom ▷ (c ⊗ₘ 𝟙 Y)) ⊗≫
          lunitInv (unitObj B) ◁ ((blockUnitMerge s g).inv ▷ (c ⊗ₘ 𝟙 Y) ≫ (α_ _ _ _).hom ≫
            (s ⊗ₘ 𝟙 (unitObj B)) ◁ (unitBlockMerge c g).hom) ⊗≫
          (scalarLunitInvFst s).hom ▷ (c ⊗ₘ g) ⊗≫ 𝟙 _ := by
        rw [ht']
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ g) ◁ (tensorRightComp s c Y).inv) ⊗≫
          lunitInv (unitObj B) ◁ (((unitBlockMerge s g).hom ≫ (blockUnitMerge s g).inv) ▷ (c ⊗ₘ 𝟙 Y)) ⊗≫
          ((lunitInv (unitObj B) ≫ (s ⊗ₘ 𝟙 (unitObj B))) ◁ (unitBlockMerge c g).hom ≫
            (scalarLunitInvFst s).hom ▷ (c ⊗ₘ g)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ g) ◁ (tensorRightComp s c Y).inv) ⊗≫
          lunitInv (unitObj B) ◁ ((blockInterchange s g).hom ▷ (c ⊗ₘ 𝟙 Y)) ⊗≫
          ((scalarLunitInvFst s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ g) ≫ (c ⊗ₘ 𝟙 Y)) ≫
            (s ≫ lunitInv (unitObj B)) ◁ (unitBlockMerge c g).hom) ⊗≫ 𝟙 _ := by
        rw [hi, hex]
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **Square 1 of (C_h), `(k7)`**: `ScalarHeadMergeSquareLo` holds — `unitBlockMerge_sourceHeadLFst` at the two sources `C_S`, `C_R`,
whiskered by the word behind the sources. -/
theorem scalarHeadMergeSquareLo : ScalarHeadMergeSquareLo dR dS s M N := by
  have key := unitBlockMerge_sourceHeadLFst dS.coev dR.coev s
  unfold ScalarHeadMergeSquareLo innerHeadCarrier₇ innerHeadCarrier₈
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id,
    Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ (lunitInv (unitObj B) ◁ (unitBlockMerge (s ≫ dS.coev) dR.coev).hom ≫
            (sourceHeadLFst dS.coev dR.coev s).hom) ▷
          (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadLFstSplit dS.coev dR.coev s).hom ≫
            s ◁ lunitInv (unitObj B) ◁ (unitBlockMerge dS.coev dR.coev).hom) ▷
          (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by
        bicategory

end Cattrace.ShadowEvents
