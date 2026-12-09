import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopEmpty
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# BlockSwapSortL2

Part (B) of `rcL_blockSwap_eq_sort`, steps 12–22 of `rcL_blockSwapOp` against the letters of the sorted word (BLOCKSWAP_BRIEF_*.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section

/-- Step 12 (the bare crossing `bp` past the sink `Ex` of its whole rest (`crossTopSinkPast`).): the sorted letter `Σ_{bp,Ex}` against the engine cell `crossTopSinkPast` (depth 11). -/
theorem bss_step12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep12 d M N P).hom := by
  unfold rcLblockSwapOpStep12
  kit_closure

/-- Step 13 (`bp` past `b`.): the sorted letter `Σ_{bp,b}` against the engine cell `rcLblockSwapOpAux` (depth 10). -/
theorem bss_step13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep13 d M N P).hom := by
  unfold rcLblockSwapOpStep13
  kit_closure

/-- Step 14 (`bp` past `Ed`.): the sorted letter `Σ_{bp,Ed}` against the engine cell `rcLblockSwapOpAux` (depth 9). -/
theorem bss_step14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep14 d M N P).hom := by
  unfold rcLblockSwapOpStep14
  kit_closure

/-- Step 15 (`bp` past `Cc`.): the sorted letter `Σ_{bp,Cc}` against the engine cell `rcLblockSwapOpAux` (depth 8). -/
theorem bss_step15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep15 d M N P).hom := by
  unfold rcLblockSwapOpStep15
  kit_closure

/-- Step 16 (`bp` past `N`.): the sorted letter `Σ_{bp,N}` against the engine cell `rcLblockSwapOpAux` (depth 7). -/
theorem bss_step16_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep16 d M N P).hom := by
  unfold rcLblockSwapOpStep16
  kit_closure

/-- Step 17 (`bp` past `Ca`.): the sorted letter `Σ_{bp,Ca}` against the engine cell `rcLblockSwapOpAux` (depth 6). -/
theorem bss_step17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep17 d M N P).hom := by
  unfold rcLblockSwapOpStep17
  kit_closure

/-- Step 18 (`bp` past `Eb`.): the sorted letter `Σ_{bp,Eb}` against the engine cell `rcLblockSwapOpAux` (depth 5). -/
theorem bss_step18_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep18 d M N P).hom := by
  unfold rcLblockSwapOpStep18
  kit_closure

/-- Step 19 (`bp` past `E6`.): the sorted letter `Σ_{bp,E6}` against the engine cell `rcLblockSwapOpAux` (depth 4). -/
theorem bss_step19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep19 d M N P).hom := by
  unfold rcLblockSwapOpStep19
  kit_closure

/-- Step 20 (`bp` past `C5`.): the sorted letter `Σ_{bp,C5}` against the engine cell `rcLblockSwapOpAux` (depth 3). -/
theorem bss_step20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep20 d M N P).hom := by
  unfold rcLblockSwapOpStep20
  kit_closure

/-- Step 21 (`bp` past `M`.): the sorted letter `Σ_{bp,M}` against the engine cell `rcLblockSwapOpAux` (depth 2). -/
theorem bss_step21_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep21 d M N P).hom := by
  unfold rcLblockSwapOpStep21
  kit_closure

/-- Step 22 (the source `C1` (inserted below the pair) past the crossing `bp` (`crossTopInsert` backwards).): the sorted letter `Σ_{bp,C1}` against the engine cell `crossTopInsert` (depth 1). -/
theorem bss_step22_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCast (rcLblockSwapOpStep22 d M N P).hom := by
  unfold rcLblockSwapOpStep22
  kit_closure

end

end TwoDualizableData

end Cattrace
