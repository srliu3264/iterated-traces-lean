import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.BoxSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.MergeSquare
import Cattrace.Bicategory.Monoidal.ScalarBoxLeftAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing

/-!
# The associator square of the cell (k4) of `κ` at the inner source with a scalar head

Six theorems, proved (by SHEAF G4 hand N3C, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G4/scalar_tail_N3C/gen/gen_assoc_lo.py`). The head is

* `ShadowEvents.scalarHeadAssocSquareLo dR dS s M N : ScalarHeadAssocSquareLo dR dS s M N`

— the proposition `ScalarHeadAssocSquareLo` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`, one of the four named squares
of the ladder of `κ_{R,S}(M, N)` at the scalar-headed inner source `s ⊙ C_S`. In the declaration docstrings (k4) is the cell
`lunitInvTensor A W : L•_A ⊗ U_W ≅ L•_{A⊗W} ⊙ a•_{I,A,W}` (at `R`, `R'` in the head), (k5) the pseudonaturality `lunitInvNaturality c` of
`L•` at a 1-cell `c` (the cell `k5 dR` at `C_R`), (k6) the generic cell `k6Gen` — the naturality of `a•` at `(g, U_A, U_W)` with the unit
constraint (the cell `k6 dR dS` at `C_S`) —, (U1_L) the unit square `boxOfLunitInv_scalarBoxLNat` of the left scalar box at a 1-cell, and
(C_h) the square `KappaInnerHeadSquareSnd` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`) which the four named squares give.
The square says: (k4) in front of the scalar-headed block, followed by the carrier at the fifth source word (the conjugate, by (k5) and
(k6), of `sourceHeadLFstSplit` at the seventh), is the carrier at the fourth source word (`innerHeadLo₄`: the left box in front of
`L•_R ⊗ U`, then the exit `boxExitHeadLo`) followed by `s ◁` (k4).

The generic part (no events; `s : I ⟶ I`; `rightStrandLift n W` is the lift of a 2-isomorphism into the slot `− ⊗ U_W`):
* `rightStrandLift_boxOfLunitInv_hom W A s`, `rightStrandLift_boxOfLunitInv_split W A s` — the slot lift of `boxOfLunitInv A s`, split
  back into its three letters by the two inverse tensorators, is the whiskered unit `lunitUnitR A W` behind the bare block
  `(L•_A ⊗ U_W) ⊙ ((s ⊗ U_A) ⊗ U_W)`, up to associators and a right unitor.
* `lunitInvTensor_boxOfLunitInv W A s` — the mate square at the scalar: (k4) in front of the bare block, `k6Gen s A W`, then the left
  box in front of `L•_{A⊗W}` (`boxOfLunitInv (A ⊗ W) s`), equal the slot lift of `boxOfLunitInv A s`, `scalarBoxLTensorRight A W s`, then
  (k4) behind the box. Proof: `leftTwoUnitor_mate A W`, `scalarBoxLTensorRight_hom`, the split lemma, interchanges.
* `lunitInvTensor_scalar_square W A c s` — the same with a 1-cell `c : V ⟶ A ⊗ W` in front: (k4), `lunitInvNaturality c`, `k6Gen s A W`,
  the interchange `blockInterchange s c`, then the box in front of `L•_V`, equal the slot lift of `boxOfLunitInv A s`,
  `scalarBoxLTensorRight A W s`, the box passing `c` (the inverse of `scalarBoxLNat c s`), then (k4) and `lunitInvNaturality c` behind the
  box. Proof: the mate square and the unit square `boxOfLunitInv_scalarBoxLNat` at `c`, interchanges.
* `lunitInvTensor_toBoxLHeadR W A c x s` — the same at a scalar-headed block `s ⊙ x`, `x : I ⟶ Z`, without the exit of the scalar:
  `k6Gen (s ⊙ x) A W` is cut by the landed `k6Gen_comp`, the block is split by `tensorRightComp s x (A ⊗ W)`, and the right side begins
  with `toBoxLHeadR W A x s` (in its pieces, `toBoxLHeadR_hom`).

**Proof of the head.** `lunitInvTensor_toBoxLHeadR` at `c = C_R`, `x = C_S`, `A = R`, `W = R'`; the carriers unfolded
(`sourceHeadLFstSplit_hom`; `scalarLunitInvFst s` is `boxOfLunitInv I s` followed by `scalarBoxLUnit s`, by `rfl`); one interchange with
the exit `scalarBoxLUnit s`; the cancellations of `k6 dR dS` and of `k5 dR` against their inverses, the two conjugating pairs of the
carrier; coherence.

**The class.** The generic part is typed over and binds `MonoidalBicategoryWeak`; the head binds `SymmetricMonoidalBicategoryWeak`,
the class of the proposition it proves.

**The landed facts used.** `rightStrandLift` and `rightStrandLift_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing`); `tensorRight_map₂_rightUnitor_inv`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots`); `tensorRight_map₂_whiskerLeft_weak` and
`tensorRight_map₂_whiskerRight_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`); `tensorRight_map₂_associator`
and `tensorRight_map₂_associator_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`); `map₂_mkHom_comp_id`
(`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`); `k6Gen` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells`);
`k6Gen_comp` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsComp`); `lunitInvTensor` and `blockInterchange`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); `lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`). The facts of
the route: `leftTwoUnitor_mate`, `scalarBoxLTensorRight_hom`, `lunitUnitR` and `k6Tau`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeftAssoc`); `boxOfLunitInv_scalarBoxLNat`, `splitHeadR` and `toBoxLHeadR_hom`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.BoxSquare`); `sourceHeadLFstSplit_hom`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.MergeSquare`); `toBoxLHeadR` and `innerHeadLo₄`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells`); `boxExitHeadLo` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`);
`boxOfLunitInv`, `scalarBoxLNat`, `scalarBoxLUnit`, `scalarBoxLTensorRight` and `scalarLunitInvFst`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The slot lift of `boxOfLunitInv A s` under `− ⊗ U_W`, in the letters of the whiskered unit `lunitUnitR A W`: merge the two
letters, insert the unit behind them, re-bracket inside the slot. -/
theorem rightStrandLift_boxOfLunitInv_hom (W A : B) (s : unitObj B ⟶ unitObj B) :
    (rightStrandLift (boxOfLunitInv A s) W).hom =
      (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).hom ≫ (ρ_ ((lunitInv A ≫ (s ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 W)).inv ≫ ((lunitInv A ≫ (s ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 W) ◁ (lunitUnitR A W).hom ≫ (α_ ((lunitInv A ≫ (s ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 W) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫ ((tensorRightComp (lunitInv A ≫ (s ⊗ₘ 𝟙 A)) (lunit A) W).hom ≫ (tensorFun B).map₂ ((α_ (lunitInv A) (s ⊗ₘ 𝟙 A) (lunit A)).hom ×ₘ 𝟙 (𝟙 W))) ▷ (lunitInv A ⊗ₘ 𝟙 W) := by
  simp only [rightStrandLift_hom, boxOfLunitInv, lunitUnitR, whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← map₂_mkHom_comp_id, ← map₂_mkHom_comp_id, ← map₂_mkHom_comp_id, tensorRight_map₂_rightUnitor_inv,
    tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The box in front, split back into its three letters, is the whiskered unit behind the bare block.** -/
theorem rightStrandLift_boxOfLunitInv_split (W A : B) (s : unitObj B ⟶ unitObj B) :
    (rightStrandLift (boxOfLunitInv A s) W).hom ≫ ((tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv ≫ (lunitInv A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv) ▷ (lunitInv A ⊗ₘ 𝟙 W) =
      (ρ_ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))).inv ≫ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (lunitUnitR A W).hom ≫ (α_ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫ (α_ (lunitInv A ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (lunit A ⊗ₘ 𝟙 W)).hom ▷ (lunitInv A ⊗ₘ 𝟙 W) := by
  have hBLU := rightStrandLift_boxOfLunitInv_hom W A s
  have hα : (tensorRightComp (lunitInv A ≫ (s ⊗ₘ 𝟙 A)) (lunit A) W).hom ≫ (tensorFun B).map₂ ((α_ (lunitInv A) (s ⊗ₘ 𝟙 A) (lunit A)).hom ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv ≫ (lunitInv A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv) =
      (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).inv ▷ (lunit A ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv A ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (lunit A ⊗ₘ 𝟙 W)).hom := by
    rw [tensorRight_map₂_associator]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hex : (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).hom ▷ 𝟙 ((unitObj B ⊗ A) ⊗ W) ≫ ((lunitInv A ≫ (s ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 W) ◁ (lunitUnitR A W).hom =
      ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (lunitUnitR A W).hom ≫ (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).hom ▷ ((lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W)) := (whisker_exchange _ _).symm
  have hφ : (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).hom ≫ (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).inv = 𝟙 _ := Iso.hom_inv_id _
  calc _ = 𝟙 _ ⊗≫ ((tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).hom ▷ 𝟙 ((unitObj B ⊗ A) ⊗ W) ≫ ((lunitInv A ≫ (s ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 W) ◁ (lunitUnitR A W).hom) ⊗≫ ((tensorRightComp (lunitInv A ≫ (s ⊗ₘ 𝟙 A)) (lunit A) W).hom ≫ (tensorFun B).map₂ ((α_ (lunitInv A) (s ⊗ₘ 𝟙 A) (lunit A)).hom ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv ≫ (lunitInv A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv)) ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [hBLU]
        bicategory
    _ = 𝟙 _ ⊗≫ (((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (lunitUnitR A W).hom ≫ (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).hom ▷ ((lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W))) ⊗≫ ((tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).inv ▷ (lunit A ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv A ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (lunit A ⊗ₘ 𝟙 W)).hom) ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [hex, hα]
    _ = 𝟙 _ ⊗≫ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (lunitUnitR A W).hom ⊗≫ (((tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).hom ≫ (tensorRightComp (lunitInv A) (s ⊗ₘ 𝟙 A) W).inv) ▷ (lunit A ⊗ₘ 𝟙 W)) ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫ 𝟙 (((lunitInv A ⊗ₘ 𝟙 W) ≫ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W))) ≫ (lunitInv A ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = _ := by
        rw [hφ]
        bicategory

/-- **The mate square at the scalar**: `(k4)` in front of the bare block, `(k6)` at `s`, then the box in front of `L•_{A⊗W}`, is
the box in front of `L•_A ⊗ U_W` (the slot lift of `boxOfLunitInv A s`), `scalarBoxLTensorRight`, then `(k4)` behind the
box — the mate `leftTwoUnitor_mate` and two interchanges. -/
theorem lunitInvTensor_boxOfLunitInv (W A : B) (s : unitObj B ⟶ unitObj B) :
    (lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom ⊗≫ (boxOfLunitInv (A ⊗ W) s).hom ▷ assocInv (unitObj B) A W =
      𝟙 _ ⊗≫ (rightStrandLift (boxOfLunitInv A s) W).hom ⊗≫ (scalarBoxLTensorRight A W s).hom ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫ scalarBoxL (X := A ⊗ W) s ◁ (lunitInvTensor A W).hom ⊗≫ 𝟙 _ := by
  have hb : (boxOfLunitInv (A ⊗ W) s).hom =
      ((ρ_ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W)))).inv ≫ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) ◁ (lUnit (A ⊗ W)).hom ≫ (α_ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) (lunit (A ⊗ W)) (lunitInv (A ⊗ W))).inv ≫ (α_ (lunitInv (A ⊗ W)) (s ⊗ₘ 𝟙 (A ⊗ W)) (lunit (A ⊗ W))).hom ▷ lunitInv (A ⊗ W)) := rfl
  have hk : k6Tau A W s =
      (k6Gen s A W).hom ▷ (lunit A ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (s ⊗ₘ 𝟙 (A ⊗ W)) ◁ (leftTwoUnitorAssocInv A W).hom := rfl
  have hBLS := rightStrandLift_boxOfLunitInv_split W A s
  have hexρ : (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ lunit (A ⊗ W) ◁ (lunitInvTensor A W).hom =
      (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ≫ (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W) := (whisker_exchange _ _).symm
  have hexU : ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (lunitUnitR A W).hom ≫ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).hom ≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom) ▷ ((lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W)) =
      ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).hom ≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom) ▷ 𝟙 ((unitObj B ⊗ A) ⊗ W) ≫ (lunitInv (A ⊗ W) ≫ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv (unitObj B) A W)) ◁ (lunitUnitR A W).hom := whisker_exchange _ _
  rw [hb, scalarBoxLTensorRight_hom, hk]
  symm
  calc _ = 𝟙 _ ⊗≫ ((rightStrandLift (boxOfLunitInv A s) W).hom ≫ ((tensorRightComp (lunitInv A) ((s ⊗ₘ 𝟙 A) ≫ lunit A) W).inv ≫ (lunitInv A ⊗ₘ 𝟙 W) ◁ (tensorRightComp (s ⊗ₘ 𝟙 A) (lunit A) W).inv) ▷ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvTensor A W).hom ▷ ((((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ≫ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ lunitInv (A ⊗ W) ◁ (((k6Gen s A W).hom ▷ (lunit A ⊗ₘ 𝟙 W)) ▷ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) ◁ ((leftTwoUnitorAssocInv A W).hom ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ lunit (A ⊗ W) ◁ (lunitInvTensor A W).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))).inv ≫ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (lunitUnitR A W).hom ≫ (α_ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) (lunit A ⊗ₘ 𝟙 W) (lunitInv A ⊗ₘ 𝟙 W)).inv ≫ (α_ (lunitInv A ⊗ₘ 𝟙 W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) (lunit A ⊗ₘ 𝟙 W)).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvTensor A W).hom ▷ ((((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (lunit A ⊗ₘ 𝟙 W)) ≫ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ lunitInv (A ⊗ W) ◁ (((k6Gen s A W).hom ▷ (lunit A ⊗ₘ 𝟙 W)) ▷ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) ◁ ((assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ≫ (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W)) ⊗≫ 𝟙 _ := by
        rw [hBLS, hexρ]
    _ = 𝟙 _ ⊗≫ (((lunitInv A ⊗ₘ 𝟙 W) ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ◁ (lunitUnitR A W).hom ≫ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).hom ≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom) ▷ ((lunit A ⊗ₘ 𝟙 W) ≫ (lunitInv A ⊗ₘ 𝟙 W))) ⊗≫ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) ◁ ((assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ≫ (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).hom ≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom) ▷ 𝟙 ((unitObj B ⊗ A) ⊗ W) ≫ (lunitInv (A ⊗ W) ≫ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv (unitObj B) A W)) ◁ (lunitUnitR A W).hom) ⊗≫ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) ◁ ((assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ≫ (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W)) ⊗≫ 𝟙 _ := by
        rw [hexU]
    _ = 𝟙 _ ⊗≫ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).hom ≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom) ⊗≫ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) ◁ (assocInv (unitObj B) A W ◁ (lunitUnitR A W).hom ⊗≫ (assocInv (unitObj B) A W ≫ (lunit A ⊗ₘ 𝟙 W)) ◁ (lunitInvTensor A W).hom ⊗≫ (leftTwoUnitorAssocInv A W).hom ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (α_ (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W) ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)).hom ≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom) ⊗≫ (lunitInv (A ⊗ W) ≫ (s ⊗ₘ 𝟙 (A ⊗ W))) ◁ ((lUnit (A ⊗ W)).hom ▷ assocInv (unitObj B) A W) ⊗≫ 𝟙 _ := by
        rw [leftTwoUnitor_mate]
        bicategory
    _ = _ := by
        bicategory

/-- **The scalar-level square with a 1-cell in front**: for `c : V ⟶ A ⊗ W`, `(k4)`, `(k5)` at `c`, `(k6)` at `s`, the
interchange of `c` and `s`, then the box in front of `L•_V`, is the box in front of `L•_A ⊗ U_W`, `scalarBoxLTensorRight`, the box
past `c`, then `(k4)` and `(k5)` behind the box — the mate square, the unit square (U1_L) at `c`, two interchanges. -/
theorem lunitInvTensor_scalar_square {V : B} (W A : B) (c : V ⟶ A ⊗ W) (s : unitObj B ⟶ unitObj B) :
    c ◁ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvNaturality c).hom ▷ (assocInv (unitObj B) A W ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen s A W).hom ⊗≫ lunitInv V ◁ ((blockInterchange s c).hom ▷ assocInv (unitObj B) A W) ⊗≫ (boxOfLunitInv V s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ c) ≫ assocInv (unitObj B) A W) =
      𝟙 _ ⊗≫ c ◁ (rightStrandLift (boxOfLunitInv A s) W).hom ⊗≫ (c ◁ (scalarBoxLTensorRight A W s).hom) ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫ (scalarBoxLNat c s).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ⊗≫ scalarBoxL (X := V) s ◁ (c ◁ (lunitInvTensor A W).hom) ⊗≫ scalarBoxL (X := V) s ◁ ((lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ⊗≫ 𝟙 _ := by
  have hU : c ◁ (boxOfLunitInv (A ⊗ W) s).hom ≫ ((α_ c (scalarBoxL s) (lunitInv (A ⊗ W))).inv ≫ (scalarBoxLNat c s).inv ▷ lunitInv (A ⊗ W) ≫ (α_ (scalarBoxL s) c (lunitInv (A ⊗ W))).hom) ≫ scalarBoxL s ◁ (lunitInvNaturality c).hom =
      ((α_ c (lunitInv (A ⊗ W)) (s ⊗ₘ 𝟙 (A ⊗ W))).inv ≫ (lunitInvNaturality c).hom ▷ (s ⊗ₘ 𝟙 (A ⊗ W)) ≫ (α_ (lunitInv V) (𝟙 (unitObj B) ⊗ₘ c) (s ⊗ₘ 𝟙 (A ⊗ W))).hom) ≫ lunitInv V ◁ (blockInterchange s c).hom ≫ ((α_ (lunitInv V) (s ⊗ₘ 𝟙 V) (𝟙 (unitObj B) ⊗ₘ c)).inv ≫ (boxOfLunitInv V s).hom ▷ (𝟙 (unitObj B) ⊗ₘ c) ≫ (α_ (scalarBoxL s) (lunitInv V) (𝟙 (unitObj B) ⊗ₘ c)).hom) := boxOfLunitInv_scalarBoxLNat c s
  have hM := lunitInvTensor_boxOfLunitInv W A s
  have hex1 : (lunitInvNaturality c).hom ▷ (assocInv (unitObj B) A W ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ≫ (lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen s A W).hom =
      (c ≫ lunitInv (A ⊗ W)) ◁ (k6Gen s A W).hom ≫ (lunitInvNaturality c).hom ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv (unitObj B) A W) := (whisker_exchange _ _).symm
  have hex2 : (scalarBoxLNat c s).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ (scalarBoxL (X := V) s ≫ c) ◁ (lunitInvTensor A W).hom =
      (c ≫ scalarBoxL (X := A ⊗ W) s) ◁ (lunitInvTensor A W).hom ≫ (scalarBoxLNat c s).inv ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W) := (whisker_exchange _ _).symm
  calc _ = 𝟙 _ ⊗≫ c ◁ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInvNaturality c).hom ▷ (assocInv (unitObj B) A W ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ≫ (lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen s A W).hom) ⊗≫ lunitInv V ◁ ((blockInterchange s c).hom ▷ assocInv (unitObj B) A W) ⊗≫ (boxOfLunitInv V s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ c) ≫ assocInv (unitObj B) A W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ c ◁ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ ((c ≫ lunitInv (A ⊗ W)) ◁ (k6Gen s A W).hom ≫ (lunitInvNaturality c).hom ▷ ((s ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv (unitObj B) A W)) ⊗≫ lunitInv V ◁ ((blockInterchange s c).hom ▷ assocInv (unitObj B) A W) ⊗≫ (boxOfLunitInv V s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ c) ≫ assocInv (unitObj B) A W) ⊗≫ 𝟙 _ := by
        rw [hex1]
    _ = 𝟙 _ ⊗≫ c ◁ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (c ≫ lunitInv (A ⊗ W)) ◁ (k6Gen s A W).hom ⊗≫ (((α_ c (lunitInv (A ⊗ W)) (s ⊗ₘ 𝟙 (A ⊗ W))).inv ≫ (lunitInvNaturality c).hom ▷ (s ⊗ₘ 𝟙 (A ⊗ W)) ≫ (α_ (lunitInv V) (𝟙 (unitObj B) ⊗ₘ c) (s ⊗ₘ 𝟙 (A ⊗ W))).hom) ≫ lunitInv V ◁ (blockInterchange s c).hom ≫ ((α_ (lunitInv V) (s ⊗ₘ 𝟙 V) (𝟙 (unitObj B) ⊗ₘ c)).inv ≫ (boxOfLunitInv V s).hom ▷ (𝟙 (unitObj B) ⊗ₘ c) ≫ (α_ (scalarBoxL s) (lunitInv V) (𝟙 (unitObj B) ⊗ₘ c)).hom)) ▷ assocInv (unitObj B) A W ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ c ◁ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (c ≫ lunitInv (A ⊗ W)) ◁ (k6Gen s A W).hom ⊗≫ (c ◁ (boxOfLunitInv (A ⊗ W) s).hom ≫ ((α_ c (scalarBoxL s) (lunitInv (A ⊗ W))).inv ≫ (scalarBoxLNat c s).inv ▷ lunitInv (A ⊗ W) ≫ (α_ (scalarBoxL s) c (lunitInv (A ⊗ W))).hom) ≫ scalarBoxL s ◁ (lunitInvNaturality c).hom) ▷ assocInv (unitObj B) A W ⊗≫ 𝟙 _ := by
        rw [← hU]
    _ = 𝟙 _ ⊗≫ c ◁ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫ lunitInv (A ⊗ W) ◁ (k6Gen s A W).hom ⊗≫ (boxOfLunitInv (A ⊗ W) s).hom ▷ assocInv (unitObj B) A W) ⊗≫ (scalarBoxLNat c s).inv ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W) ⊗≫ scalarBoxL (X := V) s ◁ ((lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ c ◁ (rightStrandLift (boxOfLunitInv A s) W).hom ⊗≫ c ◁ ((scalarBoxLTensorRight A W s).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ ((c ≫ scalarBoxL (X := A ⊗ W) s) ◁ (lunitInvTensor A W).hom ≫ (scalarBoxLNat c s).inv ▷ (lunitInv (A ⊗ W) ≫ assocInv (unitObj B) A W)) ⊗≫ scalarBoxL (X := V) s ◁ ((lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ⊗≫ 𝟙 _ := by
        rw [hM]
        bicategory
    _ = 𝟙 _ ⊗≫ c ◁ (rightStrandLift (boxOfLunitInv A s) W).hom ⊗≫ c ◁ ((scalarBoxLTensorRight A W s).hom ▷ (lunitInv A ⊗ₘ 𝟙 W)) ⊗≫ ((scalarBoxLNat c s).inv ▷ (lunitInv A ⊗ₘ 𝟙 W) ≫ (scalarBoxL (X := V) s ≫ c) ◁ (lunitInvTensor A W).hom) ⊗≫ scalarBoxL (X := V) s ◁ ((lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ⊗≫ 𝟙 _ := by
        rw [← hex2]
    _ = _ := by
        bicategory

/-- **The square of `(k4)` without the unit exits**: for `c : V ⟶ A ⊗ W` and a scalar-headed block `s ≫ x`: `(k4)`, `(k5)` at
`c`, `(k6)` at `s ≫ x`, the split of the block, the interchange of `c` and `s`, then the box in front of `L•_V`, is `toBoxLHeadR`,
`scalarBoxLTensorRight`, the box past `c`, then `(k4)`, `(k5)`, `(k6)` at `x` behind the box. -/
theorem lunitInvTensor_toBoxLHeadR {V Z : B} (W A : B) (c : V ⟶ A ⊗ W) (x : unitObj B ⟶ Z) (s : unitObj B ⟶ unitObj B) :
    c ◁ ((lunitInvTensor A W).hom ▷ (((s ≫ x) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvNaturality c).hom ▷ (assocInv (unitObj B) A W ≫ (((s ≫ x) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen (s ≫ x) A W).hom ⊗≫ lunitInv V ◁ (((𝟙 (unitObj B) ⊗ₘ c) ◁ (tensorRightComp s x (A ⊗ W)).inv) ▷ assocInv Z A W) ⊗≫ lunitInv V ◁ (((blockInterchange s c).hom ▷ (x ⊗ₘ 𝟙 (A ⊗ W))) ▷ assocInv Z A W) ⊗≫ (boxOfLunitInv V s).hom ▷ (((𝟙 (unitObj B) ⊗ₘ c) ≫ (x ⊗ₘ 𝟙 (A ⊗ W))) ≫ assocInv Z A W) =
      𝟙 _ ⊗≫ c ◁ (toBoxLHeadR W A x s).hom ⊗≫ (c ◁ (scalarBoxLTensorRight A W s).hom) ▷ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (scalarBoxLNat c s).inv ▷ ((lunitInv A ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ scalarBoxL (X := V) s ◁ (c ◁ ((lunitInvTensor A W).hom ▷ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))) ⊗≫ scalarBoxL (X := V) s ◁ ((lunitInvNaturality c).hom ▷ (assocInv (unitObj B) A W ≫ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))) ⊗≫ scalarBoxL (X := V) s ◁ ((lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen x A W).hom) ⊗≫ 𝟙 _ := by
  have hG := lunitInvTensor_scalar_square W A c s
  have hsp : (tensorFun B).map₂ ((tensorRightComp s x A).inv ×ₘ 𝟙 (𝟙 W)) ≫
      (tensorRightComp (s ⊗ₘ 𝟙 A) (x ⊗ₘ 𝟙 A) W).inv = (splitHeadR W A s x).hom := rfl
  have hexS : (c ◁ (lunitInvTensor A W).hom ≫ (α_ c (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W)).inv ≫ (lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ▷ (((s ≫ x) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ≫ assocInv (unitObj B) A W) ◁ (splitHeadR W A s x).hom =
      (c ≫ (lunitInv A ⊗ₘ 𝟙 W)) ◁ (splitHeadR W A s x).hom ≫ (c ◁ (lunitInvTensor A W).hom ≫ (α_ c (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W)).inv ≫ (lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) := (whisker_exchange _ _).symm
  have hcχ : (tensorRightComp s x (A ⊗ W)).hom ≫ (tensorRightComp s x (A ⊗ W)).inv = 𝟙 _ := Iso.hom_inv_id _
  have hexK : (lunitInv V ≫ ((𝟙 (unitObj B) ⊗ₘ c) ≫ (s ⊗ₘ 𝟙 (A ⊗ W)))) ◁ (k6Gen x A W).hom ≫ (lunitInv V ◁ (blockInterchange s c).hom ≫ (α_ (lunitInv V) (s ⊗ₘ 𝟙 V) (𝟙 (unitObj B) ⊗ₘ c)).inv ≫ (boxOfLunitInv V s).hom ▷ (𝟙 (unitObj B) ⊗ₘ c)) ▷ ((x ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Z A W) =
      (lunitInv V ◁ (blockInterchange s c).hom ≫ (α_ (lunitInv V) (s ⊗ₘ 𝟙 V) (𝟙 (unitObj B) ⊗ₘ c)).inv ≫ (boxOfLunitInv V s).hom ▷ (𝟙 (unitObj B) ⊗ₘ c)) ▷ (assocInv (unitObj B) A W ≫ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ≫ ((scalarBoxL (X := V) s ≫ lunitInv V) ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen x A W).hom := whisker_exchange _ _
  rw [k6Gen_comp W A s x, hsp, toBoxLHeadR_hom W A x s]
  calc _ = 𝟙 _ ⊗≫ ((c ◁ (lunitInvTensor A W).hom ≫ (α_ c (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W)).inv ≫ (lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ▷ (((s ≫ x) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ≫ assocInv (unitObj B) A W) ◁ (splitHeadR W A s x).hom) ⊗≫ (lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ ((k6Gen s A W).hom ▷ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv V ≫ ((𝟙 (unitObj B) ⊗ₘ c) ≫ (s ⊗ₘ 𝟙 (A ⊗ W)))) ◁ (k6Gen x A W).hom ⊗≫ lunitInv V ◁ (((𝟙 (unitObj B) ⊗ₘ c) ◁ ((tensorRightComp s x (A ⊗ W)).hom ≫ (tensorRightComp s x (A ⊗ W)).inv)) ▷ assocInv Z A W) ⊗≫ (lunitInv V ◁ (blockInterchange s c).hom ≫ (α_ (lunitInv V) (s ⊗ₘ 𝟙 V) (𝟙 (unitObj B) ⊗ₘ c)).inv ≫ (boxOfLunitInv V s).hom ▷ (𝟙 (unitObj B) ⊗ₘ c)) ▷ ((x ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Z A W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ (lunitInv A ⊗ₘ 𝟙 W)) ◁ (splitHeadR W A s x).hom ⊗≫ (c ◁ (lunitInvTensor A W).hom ≫ (α_ c (lunitInv (A ⊗ W)) (assocInv (unitObj B) A W)).inv ≫ (lunitInvNaturality c).hom ▷ assocInv (unitObj B) A W) ▷ (((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ ((k6Gen s A W).hom ▷ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ ((lunitInv V ≫ ((𝟙 (unitObj B) ⊗ₘ c) ≫ (s ⊗ₘ 𝟙 (A ⊗ W)))) ◁ (k6Gen x A W).hom ≫ (lunitInv V ◁ (blockInterchange s c).hom ≫ (α_ (lunitInv V) (s ⊗ₘ 𝟙 V) (𝟙 (unitObj B) ⊗ₘ c)).inv ≫ (boxOfLunitInv V s).hom ▷ (𝟙 (unitObj B) ⊗ₘ c)) ▷ ((x ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Z A W)) ⊗≫ 𝟙 _ := by
        rw [hexS, hcχ]
        bicategory
    _ = 𝟙 _ ⊗≫ (c ≫ (lunitInv A ⊗ₘ 𝟙 W)) ◁ (splitHeadR W A s x).hom ⊗≫ (c ◁ ((lunitInvTensor A W).hom ▷ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInvNaturality c).hom ▷ (assocInv (unitObj B) A W ≫ ((s ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) ⊗≫ (lunitInv V ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen s A W).hom ⊗≫ lunitInv V ◁ ((blockInterchange s c).hom ▷ assocInv (unitObj B) A W) ⊗≫ (boxOfLunitInv V s).hom ▷ ((𝟙 (unitObj B) ⊗ₘ c) ≫ assocInv (unitObj B) A W)) ▷ ((x ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ⊗≫ ((scalarBoxL (X := V) s ≫ lunitInv V) ≫ (𝟙 (unitObj B) ⊗ₘ c)) ◁ (k6Gen x A W).hom ⊗≫ 𝟙 _ := by
        rw [hexK]
        bicategory
    _ = _ := by
        rw [hG]
        bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **Square ASSOC of (C_h), `(k4)`, the associator square**: `ScalarHeadAssocSquareLo dR dS s M N` — `lunitInvTensor_toBoxLHeadR` at
`C_R` and `C_S`, one interchange with the exit `scalarBoxLUnit`, and the two conjugating pairs `(k6) ≫ (k6)⁻¹`,
`(k5) ≫ (k5)⁻¹` of the carrier. -/
theorem scalarHeadAssocSquareLo : ScalarHeadAssocSquareLo dR dS s M N := by
  have key : dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR (dS.withSource (s ≫ dS.coev))).hom ⊗≫ lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ (tensorRightComp s dS.coev (R ⊗ dR.dual)).inv) ▷ assocInv (S ⊗ dS.dual) R dR.dual) ⊗≫ lunitInv (unitObj B) ◁ (((blockInterchange s dR.coev).hom ▷ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ▷ assocInv (S ⊗ dS.dual) R dR.dual) ⊗≫ (boxOfLunitInv (unitObj B) s).hom ▷ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual) =
      𝟙 _ ⊗≫ dR.coev ◁ (toBoxLHeadR dR.dual R dS.coev s).hom ⊗≫ (dR.coev ◁ (scalarBoxLTensorRight R dR.dual s).hom) ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (scalarBoxLNat dR.coev s).inv ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ scalarBoxL (X := unitObj B) s ◁ (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ⊗≫ scalarBoxL (X := unitObj B) s ◁ ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ⊗≫ scalarBoxL (X := unitObj B) s ◁ ((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR dS).hom) ⊗≫ 𝟙 _ :=
    lunitInvTensor_toBoxLHeadR dR.dual R dR.coev dS.coev s
  have e5 : (innerHeadCarrier₅ dR dS s M N).hom =
      ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ (innerHeadCarrier₆ dR dS s M N).hom ⊗≫ s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) := rfl
  have e6 : (innerHeadCarrier₆ dR dS s M N).hom =
      (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR (dS.withSource (s ≫ dS.coev))).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ (innerHeadCarrier₇ dR dS s M N).hom ⊗≫
        s ◁ (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).inv ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) := rfl
  have e7 : (innerHeadCarrier₇ dR dS s M N).hom =
      𝟙 _ ⊗≫ (sourceHeadLFstSplit dS.coev dR.coev s).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := rfl
  have er : (scalarLunitInvFst s).hom = (boxOfLunitInv (unitObj B) s).hom ≫ (scalarBoxLUnit s).hom ▷ lunitInv (unitObj B) := rfl
  have e4 : (innerHeadCarrier₄ dR dS s M N).hom =
      𝟙 _ ⊗≫ (innerHeadLo₄ dR dS s).hom ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 _ := rfl
  have eh4 : (innerHeadLo₄ dR dS s).hom =
      𝟙 _ ⊗≫ dR.coev ◁ (toBoxLHeadR dR.dual R dS.coev s).hom ⊗≫ (boxExitHeadLo dR s).hom ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := rfl
  have ex : (boxExitHeadLo dR s).hom = dR.coev ◁ (scalarBoxLTensorRight R dR.dual s).hom ≫ (scalarBoxLNat dR.coev s).inv ≫ (scalarBoxLUnit s).hom ▷ dR.coev := rfl
  have hexB : scalarBoxL (X := unitObj B) s ◁ ((dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR dS).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (scalarBoxLUnit s).hom ▷ (((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ≫ ((dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ assocInv (S ⊗ dS.dual) R dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      (scalarBoxLUnit s).hom ▷ ((dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ s ◁ ((dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR dS).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) := whisker_exchange _ _
  have hc6 : (k6 dR dS).hom ≫ (k6 dR dS).inv = 𝟙 _ := Iso.hom_inv_id _
  have hc5 : (k5 dR).hom ≫ (k5 dR).inv = 𝟙 _ := Iso.hom_inv_id _
  unfold ScalarHeadAssocSquareLo
  rw [e5, e6, e7, sourceHeadLFstSplit_hom, er, e4, eh4, ex]
  calc _ = 𝟙 _ ⊗≫ (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR (dS.withSource (s ≫ dS.coev))).hom ⊗≫ lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ (tensorRightComp s dS.coev (R ⊗ dR.dual)).inv) ▷ assocInv (S ⊗ dS.dual) R dR.dual) ⊗≫ lunitInv (unitObj B) ◁ (((blockInterchange s dR.coev).hom ▷ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ▷ assocInv (S ⊗ dS.dual) R dR.dual) ⊗≫ (boxOfLunitInv (unitObj B) s).hom ▷ (((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual)) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ (scalarBoxLUnit s).hom ▷ (((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ≫ ((dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ assocInv (S ⊗ dS.dual) R dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ s ◁ (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).inv ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (dR.coev ◁ (toBoxLHeadR dR.dual R dS.coev s).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((dR.coev ◁ (scalarBoxLTensorRight R dR.dual s).hom) ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((scalarBoxLNat dR.coev s).inv ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ (scalarBoxL (X := unitObj B) s ◁ ((dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR dS).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ (scalarBoxLUnit s).hom ▷ (((lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ≫ ((dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ assocInv (S ⊗ dS.dual) R dR.dual)) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ s ◁ (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).inv ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 _ := by
        rw [key]
        bicategory
    _ = 𝟙 _ ⊗≫ (dR.coev ◁ (toBoxLHeadR dR.dual R dS.coev s).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((dR.coev ◁ (scalarBoxLTensorRight R dR.dual s).hom) ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((scalarBoxLNat dR.coev s).inv ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((scalarBoxLUnit s).hom ▷ ((dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ s ◁ ((dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual)) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev)) ◁ (k6 dR dS).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ s ◁ (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ ((k6 dR dS).inv ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 _ := by
        rw [hexB]
    _ = 𝟙 _ ⊗≫ (dR.coev ◁ (toBoxLHeadR dR.dual R dS.coev s).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((dR.coev ◁ (scalarBoxLTensorRight R dR.dual s).hom) ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((scalarBoxLNat dR.coev s).inv ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ (scalarBoxLUnit s).hom ▷ ((dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ s ◁ (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ ((k5 dR).hom ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ s ◁ (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ◁ (((k6 dR dS).hom ≫ (k6 dR dS).inv) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ ((k5 dR).inv ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (dR.coev ◁ (toBoxLHeadR dR.dual R dS.coev s).hom) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((dR.coev ◁ (scalarBoxLTensorRight R dR.dual s).hom) ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ ((scalarBoxLNat dR.coev s).inv ▷ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ▷ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ (scalarBoxLUnit s).hom ▷ ((dR.coev ≫ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual))) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫ s ◁ (dR.coev ◁ ((lunitInvTensor R dR.dual).hom ▷ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ⊗≫ s ◁ (((k5 dR).hom ≫ (k5 dR).inv) ▷ (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 _ := by
        rw [hc6]
        bicategory
    _ = _ := by
        rw [hc5]
        bicategory

end Cattrace.ShadowEvents
