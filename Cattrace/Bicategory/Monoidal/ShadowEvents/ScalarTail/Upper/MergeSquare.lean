import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaInner
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrame
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.InnerCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The merge square of `κ°` at an inner source with a scalar head

Three theorems (typed and proved by SHEAF G4 hand N3D, 2026-12-02). The first two are generic and bind `MonoidalBicategoryWeak`; the
third takes raw events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) and
binds `SymmetricMonoidalBicategoryWeak`.

**The result.** `scalarHeadMergeSquare : ScalarHeadMergeSquare dR dS s M N` — the named square of the seventh cell `(k7°)` of `κ°`,
the merge `blockUnitMerge C'_R C'_S` of the two sources (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), at the inner source
`s ≫ C'_S` (the SECOND argument of the merge), between the carriers `innerCarrier_7` and `innerCarrier_8`; the proposition and the
carriers are those of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaInner`. It is one of the four squares of `κ°` at a
scalar-headed inner source (the square (C°) of the upper scalar-tail ladder, called N3° in the declaration docstrings). `s : I ⟶ I` is a scalar.

**The generic part** (two sources `c : I ⟶ X`, `g : I ⟶ Y`, a scalar `s`).
* `sourceHeadSndSplit_hom` — the carrier `sourceHeadSndSplit c g s`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.InnerCells`) unfolded (`rfl`).
* `blockUnitMerge_sourceHeadSnd` — the local square:
  `R•_I ◁ (blockUnitMerge c (s ≫ g)).hom ≫ (sourceHeadSnd c g s).hom = (sourceHeadSndSplit c g s).hom ≫ s ◁ R•_I ◁ (blockUnitMerge c g).hom`
  (`sourceHeadSnd` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Cells`). The proof uses `blockUnitMerge_comp_right`, the merge
  at a composite second block (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockUnitMergeComp`),
  `unitBlockMerge_blockUnitMerge_tensorIdCompLeft` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMergedFrame`) and one
  interchange (`whisker_exchange`).

**The proof of the result.** `blockUnitMerge_sourceHeadSnd` at the two sources `C'_R`, `C'_S`, whiskered by the word behind the
sources.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- `sourceHeadSndSplit`, unfolded. -/
theorem sourceHeadSndSplit_hom (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    (sourceHeadSndSplit c g s).hom =
      𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (tensorLeftComp X s g).inv) ⊗≫
        runitInv (unitObj B) ◁ ((blockInterchange c s).inv ▷ (𝟙 X ⊗ₘ g)) ⊗≫
        (scalarRunitInvSnd s).hom ▷ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g)) ⊗≫ 𝟙 _ := rfl

/-- **(k7°), local, inner source**: the block-unit merge at the source `s ≫ g` in its second argument, followed by the extraction
`sourceHeadSnd`, is the extraction `sourceHeadSndSplit` followed by the block-unit merge at `g` behind `s`. -/
theorem blockUnitMerge_sourceHeadSnd (c : unitObj B ⟶ X) (g : unitObj B ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    runitInv (unitObj B) ◁ (blockUnitMerge c (s ≫ g)).hom ≫ (sourceHeadSnd c g s).hom =
      (sourceHeadSndSplit c g s).hom ≫ s ◁ runitInv (unitObj B) ◁ (blockUnitMerge c g).hom := by
  have hm := blockUnitMerge_comp_right c s g
  have ht := unitBlockMerge_blockUnitMerge_tensorIdCompLeft c s g
  have hi : (blockUnitMerge c s).hom ≫ (unitBlockMerge c s).inv = (blockInterchange c s).inv := by
    simp only [blockInterchange, Iso.trans_inv, Iso.symm_inv]
  have hex : (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (blockUnitMerge c g).hom ≫
        (scalarRunitInvSnd s).hom ▷ (c ⊗ₘ g) =
      (scalarRunitInvSnd s).hom ▷ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g)) ≫
        (s ≫ runitInv (unitObj B)) ◁ (blockUnitMerge c g).hom := whisker_exchange _ _
  rw [hm, sourceHeadSndSplit_hom]
  simp only [sourceHeadSnd, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (tensorLeftComp X s g).inv) ⊗≫
          runitInv (unitObj B) ◁ ((blockUnitMerge c s).hom ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          runitInv (unitObj B) ◁ ((compTensorLeftId c s g).hom ≫ (tensorIdCompLeft c s g).inv) ⊗≫
          (scalarRunitInvSnd s).hom ▷ (c ⊗ₘ g) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (tensorLeftComp X s g).inv) ⊗≫
          runitInv (unitObj B) ◁ ((blockUnitMerge c s).hom ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          runitInv (unitObj B) ◁ ((unitBlockMerge c s).inv ▷ (𝟙 X ⊗ₘ g) ≫ (α_ _ _ _).hom ≫
            (𝟙 (unitObj B) ⊗ₘ s) ◁ (blockUnitMerge c g).hom) ⊗≫
          (scalarRunitInvSnd s).hom ▷ (c ⊗ₘ g) ⊗≫ 𝟙 _ := by
        rw [← ht]
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (tensorLeftComp X s g).inv) ⊗≫
          runitInv (unitObj B) ◁ (((blockUnitMerge c s).hom ≫ (unitBlockMerge c s).inv) ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ s)) ◁ (blockUnitMerge c g).hom ≫
            (scalarRunitInvSnd s).hom ▷ (c ⊗ₘ g)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (tensorLeftComp X s g).inv) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange c s).inv ▷ (𝟙 X ⊗ₘ g)) ⊗≫
          ((scalarRunitInvSnd s).hom ▷ ((c ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ g)) ≫
            (s ≫ runitInv (unitObj B)) ◁ (blockUnitMerge c g).hom) ⊗≫ 𝟙 _ := by
        rw [hi, hex]
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **Square 1 of (C°), `(k7°)`**: `ScalarHeadMergeSquare` holds — `blockUnitMerge_sourceHeadSnd` at the two sources `C'_R`, `C'_S`,
whiskered by the word behind the sources. -/
theorem scalarHeadMergeSquare : ScalarHeadMergeSquare dR dS s M N := by
  have key := blockUnitMerge_sourceHeadSnd dR.coev dS.coev s
  unfold ScalarHeadMergeSquare innerCarrier_7 innerCarrier_8
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id,
    Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ (runitInv (unitObj B) ◁ (blockUnitMerge dR.coev (s ≫ dS.coev)).hom ≫
            (sourceHeadSnd dR.coev dS.coev s).hom) ▷
          (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
            (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((sourceHeadSndSplit dR.coev dS.coev s).hom ≫
            s ◁ runitInv (unitObj B) ◁ (blockUnitMerge dR.coev dS.coev).hom) ▷
          (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
            (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev) ⊗≫ 𝟙 _ := by
        rw [key]
    _ = _ := by
        bicategory

end Cattrace.ShadowEventsUpper
